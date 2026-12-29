// Build the proofs, audit them, and say where every question stands.
//   node tools/check.mjs                 print the report and write results.json and site/data.json
//   node tools/check.mjs --ci            also fail if results.json was out of date
//   node tools/check.mjs --adopt NAME    a model was (re)written for the question as it now reads
import { execFileSync, spawnSync } from "node:child_process";
import { existsSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { leanName, modelPrint, questionPrint, questions, readJson, root, source } from "./lib.mjs";
import { STATES, statusOf, unusedNumbers } from "./status.mjs";

const run = (cmd, args) => {
  const r = spawnSync(cmd, args, { cwd: root, encoding: "utf8", maxBuffer: 1 << 28 });
  if (r.status !== 0) { console.error((r.stdout + r.stderr).slice(-6000)); process.exit(1); }
  return r.stdout;
};
const args = process.argv.slice(2);
execFileSync("node", ["tools/generate.mjs", "--check"], { cwd: root, stdio: ["ignore", "ignore", "inherit"] });
run("lake", ["build"]);
const models = new Map(JSON.parse(run("lake", ["env", "lean", "Export.lean"]).split("\n").find((l) => l.startsWith("MODELS ")).slice(7)).map((m) => [m.name, m]));

const prompts = readJson("prompts.json", {}), teacherOnly = readJson("teacher-only.json", {}), reviewers = readJson("reviewers.json");
const byName = new Map(questions().map((q) => [leanName(q.id), q]));
for (const name of [...models.keys(), ...Object.keys(teacherOnly)]) if (!byName.has(name)) throw new Error(`${name} is not a question`);
const adopt = args.indexOf("--adopt");
if (adopt >= 0) {
  for (const name of args.slice(adopt + 1)) {
    if (!models.has(name)) throw new Error(`${name} has no model`);
    prompts[name] = questionPrint(byName.get(name));
  }
  writeFileSync(join(root, "prompts.json"), JSON.stringify(Object.fromEntries(Object.entries(prompts).sort()), null, 1) + "\n");
}

const signoffs = readdirSync(join(root, "signoffs")).filter((f) => f.endsWith(".jsonl"))
  .flatMap((f) => readFileSync(join(root, "signoffs", f), "utf8").split("\n").filter(Boolean).map((l) => JSON.parse(l)));

const results = {}, items = [], count = Object.fromEntries(STATES.map((s) => [s, 0]));
for (const [name, q] of byName) {
  const model = models.get(name), qp = questionPrint(q), mp = model ? modelPrint(model) : null;
  const status = statusOf({ q: qp, m: mp, modelIsFor: prompts[name], teacherOnly: teacherOnly[name] }, signoffs.filter((s) => s.name === name), reviewers);
  count[status.state]++;
  if (["confirmed", "proved", "reviewed"].includes(status.state)) results[q.id] = { q: qp, state: status.state, teachers: status.teachers };
  if (model || teacherOnly[name]) {
    const unused = model ? unusedNumbers(q.prompt, model) : [];
    items.push({ id: q.id, unit: q.unit, type: q.type, skills: q.skills, q: qp, m: mp ?? "none", ...status, unused, why: teacherOnly[name], model });
  }
}
const resultsText = JSON.stringify({ schema: "omaphysics.checks/1", source, needed: reviewers.needed, checks: results }, null, 1) + "\n";
const path = join(root, "results.json");
const same = existsSync(path) && readFileSync(path, "utf8") === resultsText;
writeFileSync(path, resultsText);
writeFileSync(join(root, "site/data.json"), JSON.stringify({ source, needed: reviewers.needed, total: byName.size, count, items }));

const MEANING = { confirmed: "proved in Lean, and teachers agree the model matches", proved: "proved in Lean, waiting for teachers", reviewed: "can't be proved; teachers agree with the key", stale: "changed since it was checked", disputed: "someone disagrees", open: "not checked yet" };
for (const s of STATES) console.log(`${String(count[s]).padStart(5)}  ${s.padEnd(10)} ${MEANING[s]}`);
for (const i of items) {
  if (["stale", "disputed"].includes(i.state)) console.log(`  ${i.state}: ${i.id}`);
  if (i.unused.length) console.log(`  ${i.id} doesn't use: ${i.unused.join(", ")}`);
}
if (args.includes("--ci") && !same) { console.error("results.json was out of date: run node tools/check.mjs and commit it"); process.exit(1); }
