import OmaphysicsProofs.Models.Unit2

/-! Deliberate mistakes. Each theorem says that our checks reject one. If a check were ever
weakened until it let these through, this file would stop compiling. -/

namespace OmaphysicsProofs.Planted
open Q

/-- A wrong key is rejected (the right answer is 20). -/
theorem wrong_key : ¬ CheckedNumeric u2_eq_2.Model.F ⟨80, 1 / 10, []⟩ := fun h => by
  have := h.key_ok ⟨20, 30, 50, rfl, rfl, by norm_num⟩
  norm_num [abs_le] at this

/-- Calling the right answer wrong is rejected. -/
theorem right_answer_listed_as_wrong : ¬ CheckedNumeric u2_eq_2.Model.F ⟨20, 1 / 10, [20]⟩ := fun h => by
  have := h.wrong_ok 20 (by simp) ⟨20, 30, 50, rfl, rfl, by norm_num⟩
  norm_num at this

/-- A model whose givens contradict each other would "prove" anything. -/
structure Impossible where
  F : ℝ
  given_one : F = 1
  given_two : F = 2

theorem contradiction_rejected (f : NumericFacts) : ¬ CheckedNumeric Impossible.F f := fun h => by
  obtain ⟨⟨F, h1, h2⟩⟩ := h.solvable
  norm_num [h1] at h2

/-- Keying the wrong choice is rejected. -/
theorem wrong_choice : ¬ CheckedChoice u2_conn_2.claim ⟨[.a], [.b, .c, .d]⟩ := fun h => by
  have := h.right_ok .a (by simp) u2_conn_2.example1
  norm_num [u2_conn_2.claim, u2_conn_2.example1] at this

end OmaphysicsProofs.Planted
