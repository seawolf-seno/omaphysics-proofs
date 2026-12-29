// What state each question is in. Kept apart from reading files so it can be tested.
export const STATES = ["confirmed", "proved", "reviewed", "stale", "disputed", "open"];

// signoffs: {name, q, m, verdict, role, reviewer, date}. Only the reviewer's latest counts.
export function statusOf({ q, m, modelIsFor, teacherOnly }, signoffs, reviewers) {
  const latest = new Map();
  for (const s of signoffs) if (s.role === "teacher") latest.set(s.reviewer.toLowerCase(), s);
  const all = [...latest.values()];
  const current = all.filter((s) => s.q === q && s.m === (m ?? "none"));
  const agree = current.filter((s) => s.verdict === "agree"), disagree = current.filter((s) => s.verdict === "disagree");
  const known = new Set(reviewers.known.map((r) => r.toLowerCase()));
  const enough = agree.length >= reviewers.needed && agree.some((s) => known.has(s.reviewer.toLowerCase()));
  const out = (state) => ({ state, teachers: agree.length });
  if (disagree.length) return out("disputed");
  if (m) {
    if (modelIsFor !== q) return out("stale"); // the question changed after the model was written
    return out(enough ? "confirmed" : "proved");
  }
  if (enough) return out("reviewed");
  if (all.some((s) => s.q !== q)) return out("stale");
  return { ...out("open"), teacherOnly: Boolean(teacherOnly) };
}

// Numbers in the question that the model never uses. Powers of ten are ignored, so 5.0 cm
// matches 0.050 m. A warning for reviewers, not a failure: some numbers are distractors.
export function unusedNumbers(prompt, model) {
  const text = prompt.replace(/<su[bp]>.*?<\/su[bp]>/g, " ").replace(/<[^>]+>/g, " ").replace(/(\d)[ \u2009\u202f](?=\d{3}\b)/g, "$1");
  const digits = (s) => s.replace(".", "").replace(/^0+|0+$/g, "") || "0";
  const used = new Set((JSON.stringify([model.plain, model.conditions, model.claims]).match(/\d+(\.\d+)?/g) || []).map(digits));
  return [...new Set(text.match(/\d+(\.\d+)?/g) || [])].filter((n) => !used.has(digits(n)));
}
