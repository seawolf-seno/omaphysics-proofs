# Contributing

## Physics teachers: review models

Open the [review page](https://seawolf-seno.github.io/omaphysics-proofs/). For each question,
compare it with the equations and given values underneath and ask:

- Are these the right laws for this situation?
- Do the given values match the question, with the right units and signs?
- Does "the answer is …" name what the question asks for?
- For multiple choice: does each claim say what the choice says?

Don't redo the algebra; Lean has. Press "Something's wrong" for any doubt you can put into
words, and "I can't tell" otherwise. Both help. The page fills in a GitHub issue for you to
send, so you need a free GitHub account. Your account name goes on the public record.

A question is confirmed when two teachers agree, at least one of whom the maintainers know.
To become a known reviewer, open an issue and say where you teach, or ask a known reviewer
to vouch for you. Please don't post private details. If a model or question later changes, its
sign-offs stop counting and it comes back for review.

## Lean: prove an open question

Pick an open question (`node tools/check.mjs` counts them; any id in Omaphysics'
`data/unit-N.json` without a model here is open). Say in an issue that you're taking it.

1. Add a `namespace <name>` with a `Model` and a `checked` theorem to
   `OmaphysicsProofs/Models/UnitN.lean`. `<name>` is the id with `physics-1.q.` removed and
   other punctuation turned into `_`.
2. Write the model **from the question, before looking at the key or the worked solution**.
   That is what makes agreement mean something.
3. Name fields `given_…` for values in the question, `law_…` for physics, `cond_…` for
   conditions such as "masses are positive". Describe every symbol with its unit, every law,
   and the whole model in one or two plain sentences for a teacher.
4. State each law as an equation a textbook would print. Keep intermediate quantities as
   symbols rather than substituting them away. Put cleverness in proofs, never in models.
5. Run `node tools/check.mjs --adopt <name>`, then `node --test "test/*.test.mjs"`, and open a pull request
   with `results.json`.

`sorry`, `native_decide` and extra axioms are refused. If the proof won't go through because
the key looks wrong, that is a real find: open an issue with your working. We report it to
the question's author; keys are never changed here.

AI tools may help with proofs, since Lean checks them. If one helped write a **model**, say so
in the pull request, and check that model yourself first.

## Students

Reviewing as a student happens through your teacher, with a [class set](docs/class-sets.md).
Please don't send reviews under your own name here. If you're 18 or have your family's and
school's permission, Lean contributions are welcome like anyone else's.

## Maintainers

- `node tools/accept.mjs <issue>` records a sign-off. The reviewer is whoever GitHub says
  wrote the issue. Old or malformed entries are skipped and listed.
- Pull requests that touch `Core.lean`, `Export.lean`, `Planted.lean`, `tools/`,
  `reviewers.json` or the workflows change what "proved" means. Read those line by line.
- For models, check that nothing (a `macro`, `notation`, `local instance`) changes what the
  printed equations mean.
- A new Omaphysics release: update `commit` in `source.json`, run `node tools/generate.mjs`,
  then `node tools/check.mjs`. Only questions that changed become stale.
