// Questions nobody has modeled yet, without their answer keys, so a model can be written blind.
//   node tools/open.mjs 3          open numeric and formula questions in unit 3
//   node tools/open.mjs 3 all      every type
import { leanName, questions, readJson } from "./lib.mjs";

const [unit, all] = process.argv.slice(2);
const done = new Set([...Object.keys(readJson("prompts.json", {})), ...Object.keys(readJson("teacher-only.json", {}))]);
const plain = (html) => html.replace(/<sup>([^<]*)<\/sup>⁄<sub>([^<]*)<\/sub>/g, "($1/$2)").replace(/<sup>(.*?)<\/sup>/g, "^$1").replace(/<sub>(.*?)<\/sub>/g, "_$1").replace(/<[^>]+>/g, " ")
  .replace(/&lt;/g, "<").replace(/&gt;/g, ">").replace(/&quot;/g, '"').replace(/&#39;/g, "'").replace(/&amp;/g, "&").replace(/\s+/g, " ").trim();
const open = questions().filter((q) => (!unit || q.unit === Number(unit)) && !done.has(leanName(q.id)) && (all || ["numeric", "expression"].includes(q.type)));
for (const q of open) {
  console.log(`${leanName(q.id)}  (${q.type.replace("_", " ")})\n  ${plain(q.prompt)}`);
  for (const c of q.choices || []) console.log(`    ${c.id}. ${plain(c.html)}`);
}
console.error(`${open.length} open`);
