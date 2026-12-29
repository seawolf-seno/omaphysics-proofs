# Class sets: students verify, and show mastery

Deciding whether equations fit a situation is most of what AP Physics 1 asks for. A class
set gives students real models from this project, about half with one line changed: a sign, a
missing ½, sine for cosine, a missing square. For each one they decide whether it is right,
choose the wrong line, and explain how they know.

## Run one

```bash
node tools/check.mjs                                                    # once, to build the list
node tools/class-set.mjs make --name jan-forces --objective ap1-04 --count 6
```

1. **Read the key** (`class/jan-forces.key.json`) before class. Changed lines are picked by
   rule, and you are the judge of whether each one is clearly wrong.
2. Give students `class/jan-forces.json`. They open the
   [review page](https://seawolf-seno.github.io/omaphysics-proofs/), press "Open a class set",
   and choose the file.
3. They press "Save for my teacher" and hand in the file, for example in Canvas. Nothing is
   sent to us or to GitHub, and no account is needed.
4. Grade them together:

   ```bash
   node tools/class-set.mjs grade class/jan-forces.key.json model-review-*.json
   ```

   `class/jan-forces.report.md` has every answer with the student's explanation.
   `class/jan-forces.suggestions.csv` uses OmaMastery's `mastery.csv` columns.

`class/` and the students' files are ignored by git. Keep them on your computer.

## What it can show

A draft for the teacher to change:

| Evidence | Suggested level |
|---|---|
| Fewer than 3 models for an objective | None |
| Under two thirds judged correctly | Beginning |
| Two thirds or more | Developing |
| All correct, with the wrong line found each time | Proficient |
| Writes a correct model for a new question and defends it in person | Extending; only the teacher gives this |

The tool suggests and never records. A level still needs the short in-person check, with AI
off: ask the student to explain one line they called right and one they called wrong. The
models are public, so a determined student could look one up. The explanation is what counts.

**Real contributions.** If a student finds a real mistake in a question or model, that is worth
more than any set. The teacher can check it and report it, crediting "a student" unless the
student and their family want a name used.

Today only 39 questions have models, so most objectives have two or three. Sets get better as
more are proved.
