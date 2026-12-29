// Class sets: students judge models, some with one line changed. The key never leaves the
// teacher's computer, and neither do students' answers.
//   node tools/class-set.mjs make --name oct-forces [--unit 2] [--objective ap1-04] [--count 6]
//       writes class/oct-forces.json (give to students) and class/oct-forces.key.json (keep)
//   node tools/class-set.mjs grade class/oct-forces.key.json model-review-*.json
//       writes class/oct-forces.report.md and class/oct-forces.suggestions.csv
import { execFileSync } from "node:child_process";
import { randomInt } from "node:crypto";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { pretty } from "../site/math.js";
import { omaphysics, readJson, root, source } from "./lib.mjs";

// One wrong line, of the kinds students really make. Lines where the change might not
// matter (a zero term, a "never negative" rule) are left alone.
const CHANGES = [
  ["sign", (t) => (/(^|[ (])0([ )]|$)/.test(t) ? null : / \+ /.test(t) ? t.replace(" + ", " - ") : / - /.test(t) ? t.replace(" - ", " + ") : null)],
  ["missing one half", (t) => (/1 \/ 2 \* /.test(t) ? t.replace("1 / 2 * ", "") : null)],
  ["sine or cosine", (t) => (/Real\.sin/.test(t) ? t.replace("Real.sin", "Real.cos") : /Real\.cos/.test(t) ? t.replace("Real.cos", "Real.sin") : null)],
  ["missing square", (t) => (/[A-Za-z]\w* \^ 2/.test(t) && !/^\w+ \^ 2 =/.test(t) ? t.replace(/([A-Za-z]\w*) \^ 2/, "$1") : null)],
];
export function alterations(model) {
  const out = [];
  model.conditions.forEach((c, line) => {
    if (c.role !== "law" || !/ = /.test(c.text) || /^∀/.test(c.text)) return;
    for (const [kind, change] of CHANGES) { const text = change(c.text); if (text && text !== c.text) out.push({ line, kind, text, was: c.text }); }
  });
  return out;
}
export function makeSet(name, items, count, pick = randomInt) {
  const pool = [...items], chosen = [];
  while (pool.length && chosen.length < count) chosen.push(...pool.splice(pick(pool.length), 1));
  const key = {}, out = [];
  // About half are changed, and always at least one of each kind when there are two or more.
  const order = chosen.map((_, i) => i).sort((a, b) => alterations(chosen[b].model).length - alterations(chosen[a].model).length);
  const altered = new Set(order.filter((i) => alterations(chosen[i].model).length).slice(0, Math.ceil(chosen.length / 2)));
  chosen.forEach((item, i) => {
    const model = structuredClone(item.model), options = altered.has(i) ? alterations(model) : [];
    let change = null;
    if (options.length) { change = options[pick(options.length)]; model.conditions[change.line].text = change.text; }
    key[item.id] = { objective: item.objective, change };
    out.push({ id: item.id, unit: item.unit, model });
  });
  return { set: { schema: "omaphysics.class-set/1", set: name, source, items: out }, key: { schema: "omaphysics.class-key/1", set: name, items: key } };
}

export function gradeOne(expected, answer) {
  if (!answer?.verdict) return "unanswered";
  if (!expected.change) return answer.verdict === "right" ? "right" : "false alarm";
  if (answer.verdict === "right") return "missed";
  return answer.line === expected.change.line ? "right" : "wrong line";
}
// Suggestions only, and never above Proficient. Extending is shown in person.
export function suggest(marks) {
  if (marks.length < 3) return null;
  const share = marks.filter((m) => m === "right").length / marks.length;
  return share === 1 ? "Proficient" : share >= 2 / 3 ? "Developing" : "Beginning";
}

const csv = (v) => (/^[=+\-@]/.test(v) ? `"'${v.replace(/"/g, '""')}"` : /[",\n]/.test(v) ? `"${v.replace(/"/g, '""')}"` : v);
export function gradeAll(key, files, date) {
  const seen = new Set(), rows = ["date,student,objective,level,evidence"], report = [`# ${key.set}`, "", "Suggestions for the teacher to review. A level is set only after an in-person check, with AI off."];
  for (const f of files) {
    if (f.schema !== "pacos.model-review/1" || f.set !== key.set) throw new Error(`a file isn't from the set ${key.set}`);
    if (!/^[\w.@-]{1,60}$/.test(f.student || "")) throw new Error("a file has no valid student name");
    if (seen.has(f.student)) throw new Error(`two files for ${f.student}: keep one`);
    seen.add(f.student);
    report.push("", `## ${f.student}`, "");
    const byObjective = {};
    for (const [id, expected] of Object.entries(key.items)) {
      const answer = f.answers?.[id], mark = gradeOne(expected, answer);
      (byObjective[expected.objective] ||= []).push(mark);
      report.push(`- **${mark}** ${id}${expected.change ? ` (${expected.change.kind}: \`${pretty(expected.change.text)}\` should be \`${pretty(expected.change.was)}\`)` : " (nothing changed)"}`);
      if (answer?.why) report.push(`  > ${String(answer.why).replace(/\s+/g, " ").replace(/[<>`]/g, "").slice(0, 1000)}`);
    }
    report.push("");
    for (const [objective, marks] of Object.entries(byObjective)) {
      const level = suggest(marks), right = marks.filter((m) => m === "right").length;
      report.push(`${objective}: ${right} of ${marks.length} right. ${level ? `Suggested: ${level}` : "Not enough for a suggestion (needs 3)."}`);
      if (level) rows.push([date, f.student, objective, level, `Judged ${right} of ${marks.length} models correctly (${key.set}); suggested, not yet checked in person`].map(csv).join(","));
    }
    report.push("", "In person: ask the student to explain one line they called right and one they called wrong. A student who can write a correct model for a new question, and defend it, has shown Extending.");
  }
  return { report: report.join("\n") + "\n", suggestions: rows.join("\n") + "\n" };
}

if (import.meta.filename === process.argv[1]) {
  const [command, ...rest] = process.argv.slice(2);
  const option = (n, d) => { const i = rest.indexOf(`--${n}`); return i < 0 ? d : rest[i + 1]; };
  mkdirSync(join(root, "class"), { recursive: true });
  if (command === "make") {
    const name = option("name", "");
    if (!/^[a-z0-9-]{1,40}$/.test(name)) throw new Error("--name needs lowercase letters, numbers and dashes");
    const map = JSON.parse(execFileSync("git", ["-C", omaphysics, "show", `${source.commit}:content/ap1-objective-map.json`], { encoding: "utf8" })).objectives;
    const objectiveOf = (skills) => map.find((o) => skills.some((s) => o.skills.includes(s)))?.id || "unmapped";
    const items = readJson("site/data.json").items.filter((i) => i.model && ["proved", "confirmed"].includes(i.state)).map((i) => ({ ...i, objective: objectiveOf(i.skills) }))
      .filter((i) => (!option("unit") || i.unit === Number(option("unit"))) && (!option("objective") || i.objective === option("objective")));
    if (items.length < 2) throw new Error("fewer than 2 proved questions fit that choice");
    const { set, key } = makeSet(name, items, Number(option("count", 6)));
    writeFileSync(join(root, "class", `${name}.json`), JSON.stringify(set), { flag: "wx" });
    writeFileSync(join(root, "class", `${name}.key.json`), JSON.stringify(key, null, 1), { flag: "wx" });
    console.log(`class/${name}.json is for students. class/${name}.key.json is for you: ${set.items.length} models, ${Object.values(key.items).filter((k) => k.change).length} with a wrong line. Read the key before using it.`);
  } else if (command === "grade") {
    const key = JSON.parse(readFileSync(rest[0], "utf8"));
    const { report, suggestions } = gradeAll(key, rest.slice(1).map((f) => JSON.parse(readFileSync(f, "utf8"))), new Date().toISOString().slice(0, 10));
    writeFileSync(join(root, "class", `${key.set}.report.md`), report); writeFileSync(join(root, "class", `${key.set}.suggestions.csv`), suggestions);
    console.log(`Wrote class/${key.set}.report.md and class/${key.set}.suggestions.csv`);
  } else throw new Error("usage: node tools/class-set.mjs make|grade ...");
}
