import OmaphysicsProofs.Facts.Unit3

namespace OmaphysicsProofs.Q

namespace u3_ws_8
/-- Level floor and a horizontal rope, so the normal force equals the weight. Gravity and the
normal force do no work because they are perpendicular to the motion. -/
structure Model where
  /-- total work done on the crate (J) -/
  W : ℝ
  /-- mass of the crate (kg) -/
  m : ℝ
  /-- distance moved (m) -/
  d : ℝ
  /-- rope tension (N) -/
  T : ℝ
  /-- coefficient of kinetic friction -/
  mu : ℝ
  /-- gravitational acceleration (m/s²) -/
  g : ℝ
  /-- normal force (N) -/
  N : ℝ
  /-- friction force (N) -/
  f : ℝ
  given_m : m = 30
  given_d : d = 5.0
  given_T : T = 140
  given_mu : mu = 0.40
  given_g : g = 9.8
  /-- Vertical forces balance. -/
  law_normal : N = m * g
  /-- Kinetic friction -/
  law_friction : f = mu * N
  /-- Work: the rope pulls along the motion, friction against it -/
  law_work : W = T * d - f * d

theorem checked : CheckedNumeric Model.W Facts.u3_ws_8 := by
  refine .of_eq 112 ⟨⟨112, 30, 5.0, 140, 0.40, 9.8, 294, 117.6, rfl, rfl, rfl, rfl, rfl, by norm_num, by norm_num, by norm_num⟩⟩ ?_ ?_ ?_
  · rintro ⟨W, m, d, T, mu, g, N, f, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    norm_num
  all_goals norm_num [Facts.u3_ws_8]
end u3_ws_8

namespace u3_spe_6
/-- Energy stored in an ideal spring. -/
structure Model where
  /-- compression (m) -/
  x : ℝ
  /-- spring constant (N/m) -/
  k : ℝ
  /-- stored energy (J) -/
  U : ℝ
  given_k : k = 2000
  given_U : U = 9.0
  /-- "How much" is a size, so it isn't negative. -/
  law_size : 0 ≤ x
  /-- Elastic potential energy -/
  law_energy : U = 1 / 2 * k * x ^ 2

theorem checked : CheckedNumeric Model.x Facts.u3_spe_6 := by
  refine .of_bounds 0.0948 0.0949 ⟨⟨√0.009, 2000, 9.0, rfl, rfl, Real.sqrt_nonneg _, ?_⟩⟩ ?_ ?_ ?_
  · rw [Real.sq_sqrt (by norm_num)]; norm_num
  · rintro ⟨x, k, U, rfl, rfl, h0, h⟩
    have hx : x ^ 2 = 0.009 := by linarith
    exact bounds_of_sq h0 (by norm_num) (by rw [hx]; norm_num) (by rw [hx]; norm_num)
  all_goals norm_num [Facts.u3_spe_6]
end u3_spe_6

namespace u3_nc_19
/-- The cart starts at rest. Whatever potential energy doesn't become kinetic energy becomes
internal energy. -/
structure Model where
  /-- energy converted to internal energy (J) -/
  E : ℝ
  /-- mass (kg) -/
  m : ℝ
  /-- drop in height (m) -/
  h : ℝ
  /-- speed at the bottom (m/s) -/
  v : ℝ
  /-- gravitational acceleration (m/s²) -/
  g : ℝ
  given_m : m = 0.80
  given_h : h = 1.25
  given_v : v = 4.0
  given_g : g = 9.8
  /-- Conservation of energy -/
  law_energy : m * g * h = 1 / 2 * m * v ^ 2 + E

theorem checked : CheckedNumeric Model.E Facts.u3_nc_19 := by
  refine .of_eq 3.4 ⟨⟨3.4, 0.80, 1.25, 4.0, 9.8, rfl, rfl, rfl, rfl, by norm_num⟩⟩ ?_ ?_ ?_
  · rintro ⟨E, m, h, v, g, rfl, rfl, rfl, rfl, he⟩
    dsimp only; norm_num at he ⊢; linarith
  all_goals norm_num [Facts.u3_nc_19]
end u3_nc_19

namespace u3_spe_10
/-- An ideal spring held still: the holding force equals the spring force. -/
structure Model where
  /-- stored energy -/
  U : ℝ
  /-- holding force -/
  F : ℝ
  /-- spring constant -/
  k : ℝ
  /-- compression -/
  x : ℝ
  /-- Hooke's law -/
  law_hooke : F = k * x
  /-- Elastic potential energy -/
  law_energy : U = 1 / 2 * k * x ^ 2

theorem checked : CheckedExpr (fun m : Model => ⟨m.F, m.k⟩) Model.U Facts.u3_spe_10 where
  solvable v h := by
    have hk : v.k ≠ 0 := by have := h.2.1; intro h0; rw [h0] at this; norm_num at this
    exact ⟨⟨_, v.F, v.k, v.F / v.k, by field_simp, rfl⟩, rfl⟩
  key_ok := by
    rintro ⟨U, F, k, x, rfl, rfl⟩ h
    have hk : k ≠ 0 := by have := h.2.1; intro h0; simp only [h0] at this; norm_num at this
    simp only [Facts.u3_spe_10]; field_simp
  wrong_ok := by
    simp only [Facts.u3_spe_10, List.forall_mem_singleton]
    exact ⟨⟨1, 1⟩, by norm_num, by norm_num⟩
end u3_spe_10

namespace u3_gpe_8
/-- Each lift's gain in potential energy is mass × g × height raised. A choice is right if its
lift gains more than every other lift. -/
structure Model where
  /-- gravitational acceleration (m/s²) -/
  g : ℝ
  /-- energy gained in lift a (J) -/
  Ua : ℝ
  /-- energy gained in lift b (J) -/
  Ub : ℝ
  /-- energy gained in lift c (J) -/
  Uc : ℝ
  /-- energy gained in lift d (J) -/
  Ud : ℝ
  given_g : g = 9.8
  /-- Potential energy gained, 2.0 kg raised 4.0 m -/
  law_a : Ua = 2.0 * g * 4.0
  /-- Potential energy gained, 1.0 kg raised 7.0 m -/
  law_b : Ub = 1.0 * g * 7.0
  /-- Potential energy gained, 5.0 kg raised 1.5 m -/
  law_c : Uc = 5.0 * g * 1.5
  /-- Potential energy gained, 3.0 kg raised 3.0 m -/
  law_d : Ud = 3.0 * g * 3.0

def claim (m : Model) : Choice → Prop
  | .a => m.Ub < m.Ua ∧ m.Uc < m.Ua ∧ m.Ud < m.Ua
  | .b => m.Ua < m.Ub ∧ m.Uc < m.Ub ∧ m.Ud < m.Ub
  | .c => m.Ua < m.Uc ∧ m.Ub < m.Uc ∧ m.Ud < m.Uc
  | .d => m.Ua < m.Ud ∧ m.Ub < m.Ud ∧ m.Uc < m.Ud
  | _ => False

noncomputable def example1 : Model := ⟨9.8, _, _, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem checked : CheckedChoice claim Facts.u3_gpe_8 where
  solvable := ⟨example1⟩
  right_ok := by
    simp only [Facts.u3_gpe_8, List.forall_mem_singleton]
    rintro ⟨g, a, b, c, d, rfl, rfl, rfl, rfl, rfl⟩
    norm_num [claim]
  wrong_ok := by
    simp only [Facts.u3_gpe_8, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨example1, ?_⟩, ⟨example1, ?_⟩, ⟨example1, ?_⟩⟩ <;> norm_num [claim, example1]
end u3_gpe_8

end OmaphysicsProofs.Q
