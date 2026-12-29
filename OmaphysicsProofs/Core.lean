import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
What "proved" means for each type of question.

`Facts/` is generated from the published answer keys. `Models/` holds one structure per
question: its fields are the unknowns, the given values and the physics laws. These three
statements tie a model to its facts.
-/

namespace OmaphysicsProofs

set_option linter.constructorNameAsVariable false

/-- A number to find. `tol` is what the tutor's grader accepts: the larger of the absolute
and relative tolerance. `wrong` lists the wrong answers the tutor explains. -/
structure NumericFacts where
  key : ℝ
  tol : ℝ
  wrong : List ℝ

/-- A formula to find, over the variables `V`, wherever `dom` holds. -/
structure ExprFacts (V : Type) where
  dom : V → Prop
  key : V → ℝ
  wrong : List (V → ℝ)

inductive Choice | a | b | c | d | e | f

/-- A multiple-choice or select-all question: which choices are right and which are wrong. -/
structure ChoiceFacts where
  right : List Choice
  wrong : List Choice

structure CheckedNumeric {M : Type} (answer : M → ℝ) (f : NumericFacts) : Prop where
  /-- The given values and laws don't contradict each other. -/
  solvable : Nonempty M
  /-- Whatever satisfies the laws has an answer the tutor marks right. -/
  key_ok : ∀ m, |answer m - f.key| ≤ f.tol
  /-- Every listed wrong answer really is wrong. -/
  wrong_ok : ∀ w ∈ f.wrong, ∀ m, f.tol < |w - answer m|

structure CheckedExpr {M V : Type} (vars : M → V) (answer : M → ℝ) (f : ExprFacts V) : Prop where
  /-- The laws can be satisfied for every value of the variables the tutor tests. -/
  solvable : ∀ v, f.dom v → ∃ m, vars m = v
  /-- The laws always give the key's formula. -/
  key_ok : ∀ m, f.dom (vars m) → answer m = f.key (vars m)
  /-- Every listed wrong formula differs from the key somewhere. -/
  wrong_ok : ∀ w ∈ f.wrong, ∃ v, f.dom v ∧ w v ≠ f.key v

structure CheckedChoice {M : Type} (claim : M → Choice → Prop) (f : ChoiceFacts) : Prop where
  /-- The given values and laws don't contradict each other. -/
  solvable : Nonempty M
  /-- Every keyed choice always holds. -/
  right_ok : ∀ c ∈ f.right, ∀ m, claim m c
  /-- Every other choice fails in at least one case the question allows. -/
  wrong_ok : ∀ c ∈ f.wrong, ∃ m, ¬ claim m c

/-- The usual route: trap the answer between `lo` and `hi`, then compare with the facts. -/
theorem CheckedNumeric.of_bounds {M : Type} {answer : M → ℝ} {f : NumericFacts} (lo hi : ℝ)
    (solvable : Nonempty M) (bounds : ∀ m, lo ≤ answer m ∧ answer m ≤ hi)
    (key_ok : f.key - f.tol ≤ lo ∧ hi ≤ f.key + f.tol)
    (wrong_ok : ∀ w ∈ f.wrong, w + f.tol < lo ∨ hi + f.tol < w) : CheckedNumeric answer f where
  solvable := solvable
  key_ok m := by
    have := bounds m
    rw [abs_le]; constructor <;> linarith [key_ok.1, key_ok.2]
  wrong_ok w hw m := by
    have := bounds m
    rcases wrong_ok w hw with h | h
    · rw [abs_sub_comm]; exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    · exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- When the answer comes out exactly. -/
theorem CheckedNumeric.of_eq {M : Type} {answer : M → ℝ} {f : NumericFacts} (x : ℝ)
    (solvable : Nonempty M) (exact_ans : ∀ m, answer m = x)
    (key_ok : f.key - f.tol ≤ x ∧ x ≤ f.key + f.tol)
    (wrong_ok : ∀ w ∈ f.wrong, w + f.tol < x ∨ x + f.tol < w) : CheckedNumeric answer f :=
  .of_bounds x x solvable (fun m => by simp [exact_ans m]) key_ok wrong_ok

/-- Bounds on a nonnegative number from bounds on its square. -/
theorem bounds_of_sq {x lo hi : ℝ} (hx : 0 ≤ x) (hhi : 0 ≤ hi)
    (h1 : lo ^ 2 ≤ x ^ 2) (h2 : x ^ 2 ≤ hi ^ 2) : lo ≤ x ∧ x ≤ hi :=
  ⟨le_of_sq_le_sq h1 hx, le_of_sq_le_sq h2 hhi⟩

end OmaphysicsProofs
