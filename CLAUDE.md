# omaphysics-proofs

Shared context: `~/.claude/CLAUDE.md`. This repo's one job: check Omaphysics' answer keys,
with Lean for the mathematics and physics teachers for whether the model fits the question.
Part of the Omaphysics block. Fizzy: PacOS board, card #78.

- `Facts/` and `results.json` are generated; never edit them. Never edit a key: report it.
- Write models from the question before looking at the key or solution, and say so when
  that didn't happen. The 40 pilot models were drafted by AI that had seen both.
- Teachers judge what `Export.lean` prints. Anything a model hides from that page is a bug.
- Always report proved, confirmed and reviewed separately. Never merge them into "verified".
- Don't post the drafts in `docs/community.md` anywhere unless seno asks.
- Never record a sign-off nobody gave. `signoffs/` comes only from `tools/accept.mjs`.
- Student work and class keys stay in `class/` (ignored). No student names anywhere here.
- Students get no AI; class sets and the review page have none.

## Status
- 2026-12-28: started. 40-question pilot, 5 per unit: 39 proved, 1 for teachers only
  (a sign convention). 0 sign-offs. No disagreement with any key. Review page, sign-off tool
  and class sets tested with made-up data in a headless browser; no teacher or student has
  used them.
- 2027-01-01: first sign-offs, from seno: 3 unit 1 questions agreed (issue #1). Still 0
  confirmed: each needs a second teacher.
- Next: sign-offs on the pilot (time them), then unit 1's numeric and expression questions.
- Not yet: worked-solution steps, ordering and matching questions, unit checking, a shared
  law library.
