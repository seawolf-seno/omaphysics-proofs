import OmaphysicsProofs.Facts.Unit7

namespace OmaphysicsProofs.Q

namespace u7_osc_11
/-- Equilibrium is halfway between the two turning points, and the amplitude is the distance
from equilibrium to a turning point. -/
structure Model where
  /-- amplitude (cm) -/
  A : ℝ
  /-- lowest mark reached (cm) -/
  low : ℝ
  /-- highest mark reached (cm) -/
  high : ℝ
  /-- equilibrium mark (cm) -/
  middle : ℝ
  given_low : low = 4
  given_high : high = 18
  /-- Equilibrium is in the middle of the motion. -/
  law_middle : middle = (low + high) / 2
  /-- Definition of amplitude -/
  law_amplitude : A = high - middle

theorem checked : CheckedNumeric Model.A Facts.u7_osc_11 := by
  refine .of_eq 7 ⟨⟨7, 4, 18, 11, rfl, rfl, by norm_num, by norm_num⟩⟩ ?_ ?_ ?_
  · rintro ⟨A, l, h, m, rfl, rfl, rfl, rfl⟩
    norm_num
  all_goals norm_num [Facts.u7_osc_11]
end u7_osc_11

namespace u7_pp_9
/-- A simple pendulum swinging through small angles. -/
structure Model where
  /-- length (m) -/
  L : ℝ
  /-- period (s) -/
  T : ℝ
  /-- gravitational acceleration (m/s²) -/
  g : ℝ
  given_T : T = 1.5
  given_g : g = 9.8
  /-- A length is never negative. -/
  law_size : 0 ≤ L
  /-- Period of a simple pendulum -/
  law_period : T = 2 * Real.pi * √(L / g)

theorem checked : CheckedNumeric Model.L Facts.u7_pp_9 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < Real.pi := Real.pi_pos
  refine .of_bounds 0.558 0.559
    ⟨⟨9.8 * (1.5 / (2 * Real.pi)) ^ 2, 1.5, 9.8, rfl, rfl, by positivity, ?_⟩⟩ ?_ ?_ ?_
  · rw [mul_div_cancel_left₀ _ (by norm_num), Real.sqrt_sq (by positivity)]; field_simp
  · rintro ⟨L, T, g, rfl, rfl, h0, h⟩
    have h1 : (1.5 : ℝ) ^ 2 = 4 * Real.pi ^ 2 * (L / 9.8) := by
      rw [h, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have h2 : 9.869 * L ≤ Real.pi ^ 2 * L := mul_le_mul_of_nonneg_right (by nlinarith) h0
    have h3 : Real.pi ^ 2 * L ≤ 9.8697 * L := mul_le_mul_of_nonneg_right (by nlinarith) h0
    have h4 : Real.pi ^ 2 * L = 5.5125 := by norm_num at h1 ⊢; linarith
    dsimp only
    constructor <;> norm_num at * <;> linarith
  all_goals norm_num [Facts.u7_pp_9]
end u7_pp_9

namespace u7_ec_4
/-- No friction. At greatest stretch all the energy is in the spring; at top speed it is all
kinetic. -/
structure Model where
  /-- maximum speed (m/s) -/
  v : ℝ
  /-- mass (kg) -/
  m : ℝ
  /-- spring constant (N/m) -/
  k : ℝ
  /-- amplitude (m) -/
  A : ℝ
  given_m : m = 0.20
  given_k : k = 20
  given_A : A = 0.30
  /-- A speed is never negative. -/
  law_size : 0 ≤ v
  /-- Conservation of energy -/
  law_energy : 1 / 2 * k * A ^ 2 = 1 / 2 * m * v ^ 2

theorem checked : CheckedNumeric Model.v Facts.u7_ec_4 := by
  refine .of_eq 3 ⟨⟨3, 0.20, 20, 0.30, rfl, rfl, rfl, by norm_num, by norm_num⟩⟩ ?_ ?_ ?_
  · rintro ⟨v, m, k, A, rfl, rfl, rfl, h0, h⟩
    dsimp only; norm_num at h; nlinarith
  all_goals norm_num [Facts.u7_ec_4]
end u7_ec_4

namespace u7_eq_6
/-- Released from rest at the greatest positive displacement, so the motion is a cosine that
starts at its maximum. -/
structure Model where
  /-- position at time t (m) -/
  x : ℝ
  /-- time (s) -/
  t : ℝ
  /-- amplitude (m) -/
  A : ℝ
  /-- period (s) -/
  T : ℝ
  given_A : A = 0.040
  given_T : T = 0.50
  /-- Simple harmonic motion released from rest at x = A -/
  law_shm : x = A * Real.cos (2 * Real.pi / T * t)

theorem checked : CheckedExpr (fun m : Model => ⟨m.t⟩) Model.x Facts.u7_eq_6 where
  solvable v _ := ⟨⟨_, v.t, 0.040, 0.50, rfl, rfl, rfl⟩, rfl⟩
  key_ok := by
    rintro ⟨x, t, A, T, rfl, rfl, rfl⟩ _
    simp only [Facts.u7_eq_6]
    have : 2 * Real.pi / 0.50 * t = 4 * Real.pi * t := by
      rw [div_mul_eq_mul_div, div_eq_iff (by norm_num)]; ring
    rw [this]; norm_num
  wrong_ok := by
    simp only [Facts.u7_eq_6, List.forall_mem_singleton]
    refine ⟨⟨1 / 2⟩, by norm_num, ?_⟩
    have h1 : Real.pi * (1 / 2) = Real.pi / 2 := by ring
    have h2 : 4 * Real.pi * (1 / 2) = 2 * Real.pi := by ring
    rw [h1, h2, Real.cos_pi_div_two, Real.cos_two_pi]; norm_num
end u7_eq_6

namespace u7_cyc_6
/-- The spring always pulls the block back toward x = 0. Speeding up means velocity and
acceleration point the same way. Right is positive. -/
structure Model where
  /-- velocity -/
  v : ℝ
  /-- acceleration -/
  a : ℝ
  /-- position -/
  x : ℝ
  /-- amplitude -/
  A : ℝ
  /-- mass -/
  m : ℝ
  /-- spring constant -/
  k : ℝ
  given_x : x = -A / 2
  /-- "Moving to the right" -/
  given_v : 0 < v
  cond_positive : 0 < A ∧ 0 < m ∧ 0 < k
  /-- Newton's second law with the spring force -/
  law_spring : m * a = -k * x

def claim (m : Model) : Choice → Prop
  | .a => 0 < m.v ∧ 0 < m.a
  | .b => 0 < m.v ∧ m.a < 0
  | .c => 0 < m.v ∧ m.a = 0
  | .d => m.v < 0 ∧ 0 < m.a
  | _ => False

noncomputable def example1 : Model := ⟨1, 1, -1, 2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem checked : CheckedChoice claim Facts.u7_cyc_6 where
  solvable := ⟨example1⟩
  right_ok := by
    simp only [Facts.u7_cyc_6, List.forall_mem_singleton]
    rintro ⟨v, a, x, A, m, k, rfl, hv, ⟨hA, hm, hk⟩, h⟩
    refine ⟨hv, ?_⟩
    have : 0 < m * a := by rw [h]; have := mul_pos hk hA; linarith
    exact (mul_pos_iff_of_pos_left hm).mp this
  wrong_ok := by
    simp only [Facts.u7_cyc_6, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨example1, ?_⟩, ⟨example1, ?_⟩, ⟨example1, ?_⟩⟩ <;> norm_num [claim, example1]
end u7_cyc_6

end OmaphysicsProofs.Q
