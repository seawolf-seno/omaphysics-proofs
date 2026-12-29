// Turn a sign-off issue into a record. GitHub says who wrote the issue; the text doesn't.
//   node tools/accept.mjs 12
import { execFileSync } from "node:child_process";
import { appendFileSync } from "node:fs";
import { join } from "node:path";
import { readJson, root } from "./lib.mjs";

export function parseSignoff(body, items) {
  const block = /```json\s*\n([\s\S]*?)\n```/.exec(body.replace(/\r/g, ""));
  if (!block) throw new Error("no JSON block");
  const data = JSON.parse(block[1]);
  if (data.schema !== "omaphysics.signoff/1" || !Array.isArray(data.reviews) || data.reviews.length > 50) throw new Error("not a sign-off");
  const known = new Map(items.map((i) => [i.id.replace(/^physics-1\.q\./, "").replace(/[^a-z0-9]+/gi, "_"), i]));
  const accepted = [], skipped = [];
  for (const r of data.reviews) {
    const [name, q, m, verdict, note] = Array.isArray(r) ? r : [];
    const item = known.get(name);
    if (!item) skipped.push(`${String(name).slice(0, 40)}: not a question under review`);
    else if (item.q !== q || item.m !== m) skipped.push(`${name}: the question or model has changed since`);
    else if (!["agree", "disagree", "unsure"].includes(verdict)) skipped.push(`${name}: unknown verdict`);
    else accepted.push({ name, q, m, verdict, note: String(note || "").replace(/\s+/g, " ").slice(0, 300) });
  }
  return { accepted, skipped };
}

if (import.meta.filename === process.argv[1]) {
  const number = process.argv[2];
  if (!/^\d+$/.test(number || "")) throw new Error("usage: node tools/accept.mjs <issue number>");
  const issue = JSON.parse(execFileSync("gh", ["issue", "view", number, "-R", "seawolf-seno/omaphysics-proofs", "--json", "author,body,createdAt"], { encoding: "utf8" }));
  const { accepted, skipped } = parseSignoff(issue.body, readJson("site/data.json").items);
  const reviewer = issue.author.login;
  if (!/^[A-Za-z0-9-]+$/.test(reviewer)) throw new Error("unexpected author name");
  const role = issue.body.startsWith("I teach, or have taught, physics.") ? "teacher" : "other";
  for (const a of accepted) appendFileSync(join(root, "signoffs", `${reviewer}.jsonl`), JSON.stringify({ ...a, role, reviewer, date: issue.createdAt.slice(0, 10), issue: Number(number) }) + "\n");
  console.log(`${accepted.length} recorded for ${reviewer} (${role}). Now run node tools/check.mjs, commit, and close the issue.`);
  for (const a of accepted) if (a.verdict !== "agree") console.log(`  ${a.verdict} ${a.name}: ${a.note}`);
  for (const s of skipped) console.log(`  skipped ${s}`);
}
