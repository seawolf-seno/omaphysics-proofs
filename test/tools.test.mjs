import assert from "node:assert/strict";
import { test } from "node:test";
import { fraction, tolerance, toLean, factFor } from "../tools/generate.mjs";
import { statusOf, unusedNumbers } from "../tools/status.mjs";
import { parseSignoff } from "../tools/accept.mjs";
import { alterations, gradeAll, gradeOne, makeSet, suggest } from "../tools/class-set.mjs";
import { questionPrint } from "../tools/lib.mjs";
import { pretty } from "../site/math.js";

test("numbers become exact fractions", () => {
  assert.deepEqual(fraction(58.4), [292n, 5n]);
  assert.deepEqual(fraction(-0.05), [-1n, 20n]);
  assert.deepEqual(fraction(1e-7), [1n, 10000000n]);
  assert.deepEqual(fraction(6e24), [6n * 10n ** 24n, 1n]);
  assert.throws(() => fraction(NaN));
});
test("tolerance follows the tutor's grader", () => {
  assert.deepEqual(tolerance({ answer: -50, tolerance: { abs: 0, rel: 0.02 } }), [1n, 1n]);
  assert.deepEqual(tolerance({ answer: 50, tolerance: { abs: 3, rel: 0.02 } }), [3n, 1n]);
  assert.deepEqual(tolerance({ answer: 0, tolerance: { rel: 0.02 } }), [1n, 1000000000n]);
});
test("formulas translate, and anything unexpected stops the build", () => {
  assert.equal(toLean("2*pi*sqrt(L/g)", ["L", "g"]), "(2*Real.pi*Real.sqrt (v.L/v.g) : ℝ)");
  assert.throws(() => toLean("x^y", ["x", "y"]));
  assert.throws(() => toLean("foo(x)", ["x"]));
  assert.throws(() => toLean("x; import Evil", ["x", "import", "Evil"]));
});
test("every wrong choice is listed", () => {
  const q = { id: "physics-1.q.x-1", type: "multi_select", correctIds: ["a", "c"], choices: ["a", "b", "c", "d"].map((id) => ({ id })) };
  assert.equal(factFor(q), "def x_1 : ChoiceFacts := ⟨[.a, .c], [.b, .d]⟩");
});
test("fingerprints follow what matters", () => {
  const q = { type: "numeric", prompt: "A 2 kg box", answer: 3, tolerance: { abs: 0.1 } };
  assert.equal(questionPrint(q), questionPrint({ ...q, solution: "new wording", hints: ["x"] }));
  for (const change of [{ prompt: "A 3 kg box" }, { answer: 4 }, { tolerance: { abs: 1 } }, { commonErrors: [{ value: 9 }] }]) assert.notEqual(questionPrint(q), questionPrint({ ...q, ...change }));
});

const reviewers = { known: ["Known-Teacher"], needed: 2 };
const says = (reviewer, more = {}) => ({ reviewer, role: "teacher", verdict: "agree", q: "q", m: "m", ...more });
const state = (signoffs, more = {}) => statusOf({ q: "q", m: "m", modelIsFor: "q", ...more }, signoffs, reviewers).state;
test("a question is confirmed by two teachers, one of them known", () => {
  assert.equal(state([]), "proved");
  assert.equal(state([says("known-teacher")]), "proved");
  assert.equal(state([says("known-teacher"), says("KNOWN-teacher")]), "proved", "one person twice is one person");
  assert.equal(state([says("a"), says("b")]), "proved", "two strangers aren't enough");
  assert.equal(state([says("known-teacher"), says("a")]), "confirmed");
  assert.equal(state([says("known-teacher"), says("a", { role: "other" })]), "proved", "only teachers count");
});
test("one objection stops it, until that person changes their mind", () => {
  const no = says("b", { verdict: "disagree" });
  assert.equal(state([says("known-teacher"), says("a"), no]), "disputed");
  assert.equal(state([says("known-teacher"), says("a"), no, says("b")]), "confirmed");
});
test("old sign-offs don't carry over to a changed question or model", () => {
  const old = [says("known-teacher", { m: "old" }), says("a", { m: "old" })];
  assert.equal(state(old), "proved");
  assert.equal(state([], { modelIsFor: "before" }), "stale");
  const noModel = [says("known-teacher", { m: "none" }), says("a", { m: "none" })];
  assert.equal(state(noModel, { m: null }), "reviewed");
  assert.equal(state(noModel.map((s) => ({ ...s, q: "old" })), { m: null }), "stale");
});
test("unused numbers are pointed out", () => {
  const model = { plain: "", conditions: [{ text: "x = 0.050" }, { text: "k = 80" }] };
  assert.deepEqual(unusedNumbers("<p>k = 80 N/m, stretched 5.0 cm, mass 0.50 kg, m<sub>1</sub>, after 7 s</p>", model), ["7"]);
});

const items = [{ id: "physics-1.q.u2.eq-2", q: "q", m: "m" }];
const issue = (reviews) => "I teach, or have taught, physics.\n\n```json\n" + JSON.stringify({ schema: "omaphysics.signoff/1", reviews }) + "\n```";
test("a sign-off issue is read strictly", () => {
  assert.deepEqual(parseSignoff(issue([["u2_eq_2", "q", "m", "agree", "fine\nby me"]]), items).accepted, [{ name: "u2_eq_2", q: "q", m: "m", verdict: "agree", note: "fine by me" }]);
  const bad = parseSignoff(issue([["../../x", "q", "m", "agree"], ["u2_eq_2", "old", "m", "agree"], ["u2_eq_2", "q", "m", "yes"], null]), items);
  assert.equal(bad.accepted.length, 0); assert.equal(bad.skipped.length, 4);
  assert.throws(() => parseSignoff("hello", items));
});

const model = { conditions: [{ role: "given", text: "m = 2.0" }, { role: "law", text: "T - m * g = m * a" }, { role: "law", text: "0 ≤ v" }, { role: "law", text: "I = m * 0 ^ 2 + m * L ^ 2" }] };
test("class sets change one law and never a harmless line", () => {
  const all = alterations(model);
  assert.ok(all.some((a) => a.line === 1 && a.text === "T + m * g = m * a"));
  assert.ok(!all.some((a) => a.line === 0 || a.line === 2));
  assert.ok(!all.some((a) => a.line === 3 && a.kind === "sign"), "adding or subtracting zero changes nothing");
  const { set, key } = makeSet("s", [1, 2, 3, 4].map((n) => ({ id: "q" + n, unit: 2, objective: "ap1-04", model })), 4);
  assert.equal(Object.values(key.items).filter((k) => k.change).length, 2);
  assert.ok(!JSON.stringify(set).includes("change"), "the student file doesn't say which are wrong");
  assert.equal(model.conditions[1].text, "T - m * g = m * a", "the original is untouched");
});
test("grading suggests, and never above Proficient", () => {
  const change = { line: 1, kind: "sign", text: "a - b", was: "a + b" };
  assert.equal(gradeOne({ change }, { verdict: "wrong", line: 1 }), "right");
  assert.equal(gradeOne({ change }, { verdict: "wrong", line: 0 }), "wrong line");
  assert.equal(gradeOne({ change }, { verdict: "right" }), "missed");
  assert.equal(gradeOne({ change: null }, { verdict: "wrong", line: 1 }), "false alarm");
  assert.equal(gradeOne({ change: null }, undefined), "unanswered");
  assert.equal(suggest(["right", "right"]), null);
  assert.equal(suggest(["right", "right", "right"]), "Proficient");
  assert.equal(suggest(["right", "right", "missed"]), "Developing");
  const key = { set: "s", items: { a: { objective: "ap1-04", change }, b: { objective: "ap1-04", change: null }, c: { objective: "ap1-04", change: null } } };
  const file = { schema: "pacos.model-review/1", set: "s", student: "sam.example", answers: { a: { verdict: "wrong", line: 1, why: "=HYPERLINK <b>" }, b: { verdict: "right" }, c: { verdict: "right" } } };
  const { report, suggestions } = gradeAll(key, [file], "2027-01-10");
  assert.match(suggestions, /2027-01-10,sam\.example,ap1-04,Proficient,/);
  assert.ok(!report.includes("<b>"));
  assert.throws(() => gradeAll(key, [file, file], "2027-01-10"));
});
test("equations read like physics", () => {
  assert.equal(pretty("1 / 2 * k * A ^ 2 = 1 / 2 * m1 * v ^ 2"), "½ · k · A² = ½ · m₁ · v²");
  assert.equal(pretty("T = 2 * Real.pi * √(L / g)"), "T = 2 · π · √(L / g)");
  assert.equal(pretty("m * g * Real.sin theta = mu * N"), "m · g · sin θ = μ · N");
});
