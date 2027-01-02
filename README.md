# omaphysics-proofs

Is the answer key right? This project checks the 1,573 AP Physics 1 questions in
[Omaphysics](https://github.com/seawolf-seno/omaphysics), a free tutor for students, in two
steps:

1. **Lean**, a proof checker, proves that the answer follows from a set of physics equations.
2. **Physics teachers** confirm that those are the right equations for the question.

Lean can't read the question, and a teacher shouldn't have to redo the algebra. Each does
the part it is good at. Students see the result beside the answer in the tutor.

**[Review some questions](https://seawolf-seno.github.io/omaphysics-proofs/)**: no Lean, no
installation, a minute or two each.

## Where it stands

A pilot. 40 questions were drawn evenly across all 8 units: 39 are proved in Lean and one can only
be judged by a teacher. **None is confirmed yet:** each needs two teachers, and the
first sign-offs (3 questions, one teacher) came in on January 1, 2027. The other 1,533 are open. The pilot models were
drafted with AI that had already seen the keys and solutions, so the agreement is weaker evidence
than a model written blind. Teachers' judgment matters all the more.
`node tools/check.mjs` prints today's numbers.

| State | Meaning |
|---|---|
| confirmed | Proved in Lean, and two teachers agree the equations match the question. At least one of them is known to the maintainers |
| proved | Proved in Lean, waiting for teachers |
| reviewed | Can't be proved; two teachers agree with the key |
| stale | The question changed after it was checked |
| disputed | Someone says it is wrong; open until settled |
| open | Not checked yet |

## Ways to help

| You are | You can |
|---|---|
| A physics teacher | [Review models](https://seawolf-seno.github.io/omaphysics-proofs/) in the browser and send your answers |
| Someone who knows or is learning Lean | Write a model and proof for an open question: [CONTRIBUTING.md](CONTRIBUTING.md) |
| Good with words | Tell physics teachers about it: [docs/community.md](docs/community.md) |
| A teacher with a class | Have students find the wrong equation: [docs/class-sets.md](docs/class-sets.md) |

## How a question is checked

```lean
namespace u2_eq_2
/-- The toy stays at rest, so the forces add to zero. East is positive. -/
structure Model where
  /-- the third dog's pull, eastward (N) -/
  F : ℝ
  /-- the first dog's pull, eastward (N) -/
  east : ℝ
  /-- the second dog's pull, westward (N) -/
  west : ℝ
  given_east : east = 30
  given_west : west = 50
  /-- At rest, the net force is zero. -/
  law_balance : east + F - west = 0

theorem checked : CheckedNumeric Model.F Facts.u2_eq_2
```

`CheckedNumeric` ([Core.lean](OmaphysicsProofs/Core.lean)) says three things: the givens and
laws don't contradict each other, whatever satisfies them has an answer the tutor marks
right, and every wrong answer the tutor lists really is wrong. There is one such statement
for formulas and one for multiple choice.

`Facts` are generated from the published answer keys, so nobody retypes a number. What
teachers read on the review page is printed by Lean from the same `Model` the proof is
about, helper definitions included. It isn't a separate description that could drift.

## What this doesn't prove

- That the equations are the right ones. That is what teachers are for.
- That the worked solutions, hints and explanations are right. Not checked yet.
- That a real pulley behaves like an ideal one. Models state their idealizations.

## Run it

```bash
git clone https://github.com/seawolf-seno/omaphysics-proofs
git clone https://github.com/seawolf-seno/omaphysics     # beside it, for the questions
cd omaphysics-proofs
lake exe cache get        # prebuilt Mathlib, several GB
node tools/check.mjs      # build, audit, report
node --test "test/*.test.mjs"
```

| File | What it is |
|---|---|
| `source.json` | The exact Omaphysics commit being checked |
| `OmaphysicsProofs/Core.lean` | What "proved" means |
| `OmaphysicsProofs/Facts/` | Answer keys as exact fractions; generated |
| `OmaphysicsProofs/Models/` | The models and proofs |
| `OmaphysicsProofs/Planted.lean` | Deliberate mistakes our checks must reject |
| `Export.lean` | Audits each theorem and its axioms, and prints the models |
| `prompts.json` | Which version of each question its model was written for |
| `signoffs/`, `reviewers.json` | What teachers said, and which teachers the maintainers know |
| `results.json` | The states, read by Omaphysics |
| `site/` | The review page |

Built on [Lean 4](https://lean-lang.org) and
[Mathlib](https://github.com/leanprover-community/mathlib4). Questions by levihgibbons
([AceAP](https://github.com/levihgibbons/aceAP)); see [NOTICE.md](NOTICE.md).
