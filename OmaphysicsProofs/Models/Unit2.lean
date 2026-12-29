import OmaphysicsProofs.Facts.Unit2

namespace OmaphysicsProofs.Q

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

theorem checked : CheckedNumeric Model.F Facts.u2_eq_2 := by
  refine .of_eq 20 ⟨⟨20, 30, 50, rfl, rfl, by norm_num⟩⟩ ?_ ?_ ?_
  · rintro ⟨F, e, w, rfl, rfl, h⟩
    dsimp only; linarith
  all_goals norm_num [Facts.u2_eq_2]
end u2_eq_2

namespace u2_grav_5
/-- Field strength falls with the square of the distance from Earth's center. An altitude of
2 Earth radii is 3 radii from the center. -/
structure Model where
  /-- field strength at the probe (m/s²) -/
  g : ℝ
  /-- field strength at the surface (m/s²) -/
  g0 : ℝ
  /-- Earth's radius (m) -/
  R : ℝ
  /-- distance of the probe from Earth's center (m) -/
  r : ℝ
  /-- G times Earth's mass (m³/s²) -/
  GM : ℝ
  given_g0 : g0 = 9.8
  /-- Earth has some radius. -/
  law_radius : 0 < R
  /-- Altitude is measured from the surface. -/
  law_distance : r = R + 2 * R
  /-- Gravitational field at the surface -/
  law_surface : g0 = GM / R ^ 2
  /-- Gravitational field at the probe -/
  law_probe : g = GM / r ^ 2

theorem checked : CheckedNumeric Model.g Facts.u2_grav_5 := by
  refine .of_eq (9.8 / 9) ⟨⟨9.8 / 9, 9.8, 1, 3, 9.8, rfl, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩ ?_ ?_ ?_
  · rintro ⟨g, g0, R, r, GM, rfl, hR, rfl, h1, rfl⟩
    have h : GM = 9.8 * R ^ 2 := by field_simp at h1; linarith
    dsimp only; rw [h]; field_simp; ring
  all_goals norm_num [Facts.u2_grav_5]
end u2_grav_5

namespace u2_spr_13
/-- Frictionless and level, so the spring is the only horizontal force on the cart. -/
structure Model where
  /-- size of the acceleration (m/s²) -/
  a : ℝ
  /-- spring constant (N/m) -/
  k : ℝ
  /-- mass of the cart (kg) -/
  m : ℝ
  /-- stretch (m) -/
  x : ℝ
  /-- size of the spring force (N) -/
  F : ℝ
  given_k : k = 80
  given_m : m = 0.50
  given_x : x = 0.050
  /-- Hooke's law -/
  law_hooke : F = k * x
  /-- Newton's second law -/
  law_newton : F = m * a

theorem checked : CheckedNumeric Model.a Facts.u2_spr_13 := by
  refine .of_eq 8 ⟨⟨8, 80, 0.50, 0.050, 4, rfl, rfl, rfl, by norm_num, by norm_num⟩⟩ ?_ ?_ ?_
  · rintro ⟨a, k, m, x, F, rfl, rfl, rfl, h1, h2⟩
    dsimp only; linarith
  all_goals norm_num [Facts.u2_spr_13]
end u2_spr_13

namespace u2_inc_9
/-- Along the slope only gravity's component mg sin θ acts; the normal force is
perpendicular to it. -/
structure Model where
  /-- size of the acceleration down the ramp -/
  a : ℝ
  /-- gravitational acceleration -/
  g : ℝ
  /-- angle of the ramp -/
  theta : ℝ
  /-- mass of the block -/
  m : ℝ
  /-- The block has some mass. -/
  law_mass : 0 < m
  /-- Newton's second law along the ramp -/
  law_newton : m * g * Real.sin theta = m * a

theorem checked : CheckedExpr (fun m : Model => ⟨m.g, m.theta⟩) Model.a Facts.u2_inc_9 where
  solvable v _ := ⟨⟨v.g * Real.sin v.theta, v.g, v.theta, 1, one_pos, by ring⟩, rfl⟩
  key_ok := by
    rintro ⟨a, g, th, m, hm, h⟩ _
    simp only [Facts.u2_inc_9]
    exact mul_left_cancel₀ hm.ne' (by linarith)
  wrong_ok := by
    simp only [Facts.u2_inc_9, List.forall_mem_singleton]
    refine ⟨⟨1, 1⟩, by norm_num, ?_⟩
    have h1 := Real.cos_one_le
    have h2 := Real.sin_sq_add_cos_sq 1
    have h3 := Real.cos_one_pos
    intro h
    norm_num at h
    rw [h] at h1 h3
    rw [h] at h2
    nlinarith
end u2_inc_9

namespace u2_conn_2
/-- The string is light and the pulley frictionless, so the tension T is the same on both
sides. The lighter mass speeds up upward and the heavier one downward, at the same rate. -/
structure Model where
  /-- tension in the string (N) -/
  T : ℝ
  /-- the lighter mass (kg) -/
  m1 : ℝ
  /-- the heavier mass (kg) -/
  m2 : ℝ
  /-- size of the acceleration of each mass (m/s²) -/
  a : ℝ
  /-- gravitational acceleration (m/s²) -/
  g : ℝ
  given_m1 : m1 = 2.0
  given_m2 : m2 = 3.0
  given_g : g = 9.8
  /-- Newton's second law for the lighter mass, up positive -/
  law_light : T - m1 * g = m1 * a
  /-- Newton's second law for the heavier mass, down positive -/
  law_heavy : m2 * g - T = m2 * a

def claim (m : Model) : Choice → Prop
  | .a => m.T = 29.4
  | .b => m.T = 19.6
  | .c => 19.6 < m.T ∧ m.T < 29.4
  | .d => m.T = 49
  | _ => False

theorem tension (m : Model) : m.T = 23.52 := by
  obtain ⟨T, m1, m2, a, g, rfl, rfl, rfl, h1, h2⟩ := m
  dsimp only; linarith

noncomputable def example1 : Model :=
  ⟨23.52, 2.0, 3.0, 1.96, 9.8, rfl, rfl, rfl, by norm_num, by norm_num⟩

theorem checked : CheckedChoice claim Facts.u2_conn_2 where
  solvable := ⟨example1⟩
  right_ok := by
    simp only [Facts.u2_conn_2, List.forall_mem_singleton]
    intro m; simp only [claim, tension m]; norm_num
  wrong_ok := by
    simp only [Facts.u2_conn_2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨example1, ?_⟩, ⟨example1, ?_⟩, ⟨example1, ?_⟩⟩ <;> norm_num [claim, example1]
end u2_conn_2

end OmaphysicsProofs.Q
