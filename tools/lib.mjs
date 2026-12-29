// Reading the published questions, and the fingerprints that say when one has changed.
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, readFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

export const root = resolve(dirname(fileURLToPath(import.meta.url)), "..");
export const source = JSON.parse(readFileSync(join(root, "source.json"), "utf8"));
export const omaphysics = process.env.OMAPHYSICS || resolve(root, "../omaphysics");

// Always read the pinned commit, never whatever happens to be checked out.
export function questions(commit = source.commit) {
  const all = [];
  for (let unit = 1; unit <= 8; unit++) {
    const text = execFileSync("git", ["-C", omaphysics, "show", `${commit}:data/unit-${unit}.json`], { encoding: "utf8", maxBuffer: 1 << 28 });
    for (const q of Object.values(JSON.parse(text).questions)) all.push({ ...q, unit });
  }
  return all;
}

export const leanName = (id) => id.replace(/^physics-1\.q\./, "").replace(/[^a-z0-9]+/gi, "_");
const hash = (value) => createHash("sha256").update(JSON.stringify(value)).digest("hex").slice(0, 16);

// Everything a proof or a sign-off depends on. Hints, notes and worked solutions are left
// out: changing them doesn't change whether the key is right.
export const questionPrint = (q) => hash([
  q.type, q.prompt, q.answer ?? null, q.tolerance ?? null, q.variables ?? null, q.domain ?? null,
  (q.commonErrors || []).map((e) => e.value ?? e.expr),
  (q.choices || []).map((c) => [c.id, c.html]), q.correct ?? null, q.correctIds ?? null,
  q.items ?? null, q.correctOrder ?? null, q.left ?? null, q.right ?? null, q.pairs ?? null,
]);
// What a teacher agreed to: the model exactly as Lean printed it.
export const modelPrint = (m) => hash([m.plain, m.unknowns, m.conditions, m.answer ?? null, m.claims ?? null, m.helpers]);

export const readJson = (path, fallback) => {
  const full = join(root, path);
  return existsSync(full) ? JSON.parse(readFileSync(full, "utf8")) : fallback;
};
