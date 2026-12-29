# Building a community

A draft plan. Nothing here has been posted anywhere.

The work splits by skill, so people can help without learning each other's field:

| Who | What only they can do | What makes it easy |
|---|---|---|
| Physics teachers | Say whether the equations fit the question | A web page, one question at a time, nothing to install |
| Lean and Mathlib people, and people learning Lean | Write models and proofs | Small separate problems, a list of open ones, a build that says yes or no |
| Students | Find the wrong line and explain it | Class sets through their own teacher |

Nobody has to be trusted for the mathematics: Lean checks every proof the same way. Trust
matters for the models, so two teachers must agree, one of them known to the maintainers,
and every review is public.

## Order

1. **The maintainer signs off the pilot**, and times it.
2. **Two or three physics teachers they know** do the same. Fix what confuses them.
3. **Physics teacher groups**, such as AAPT sections and AP teacher communities. Start here
   before Lean groups: proofs already outnumber reviews 39 to 0.
4. **Lean groups**, once teachers are confirming: the Lean Zulip and Physlib.
5. **Report real mistakes upstream** to AceAP with the working. A found and fixed mistake is
   the best reason for anyone to join.

Check each group's rules on posting first. Ask AceAP's author before a wide announcement,
since the questions are theirs.

Watch two numbers: proofs waiting for a teacher, and days from a sign-off to its merge. If the
first grows, recruit teachers, not provers.

## Draft: to physics teachers

> We're checking the answer keys in a free, open source AP Physics 1 tutor. A proof checker
> has shown that 39 answers follow from their equations, but it can't tell whether we picked
> the right equations. Could you look at five? You read the question and the equations and
> press yes or no. It takes a minute or two each, with nothing to install. You need a free GitHub
> account to send your answers. https://seawolf-seno.github.io/omaphysics-proofs/

## Draft: to Lean groups

> omaphysics-proofs checks AP Physics 1 answer keys in Lean 4 with Mathlib. Each question is a
> small structure of givens and laws plus one theorem: the model is consistent, its answer is
> within the key's tolerance, and the listed wrong answers aren't. 39 of 1,573 are done, and
> physics teachers review the models on a web page. Many of the open ones suit beginners. We
> would like advice on units and on sharing laws with Physlib.
> https://github.com/seawolf-seno/omaphysics-proofs
