import OmaphysicsProofs.Facts.Unit4

namespace OmaphysicsProofs.Q

namespace u4_imp_6
/-- The car's direction of motion is positive, and the car ends at rest. -/
structure Model where
  /-- time to stop (s) -/
  t : ℝ
  /-- mass (kg) -/
  m : ℝ
  /-- starting speed (m/s) -/
  v : ℝ
  /-- size of the average net force (N) -/
  F : ℝ
  given_m : m = 1500
  given_v : v = 20
  given_F : F = 6000
  /-- Impulse equals change in momentum -/
  law_impulse : -F * t = m * 0 - m * v

theorem checked : CheckedNumeric Model.t Facts.u4_imp_6 := by
  refine .of_eq 5 ⟨⟨5, 1500, 20, 6000, rfl, rfl, rfl, by norm_num⟩⟩ ?_ ?_ ?_
  · rintro ⟨t, m, v, F, rfl, rfl, rfl, h⟩
    dsimp only; linarith
  all_goals norm_num [Facts.u4_imp_6]
end u4_imp_6

namespace u4_stick_4
/-- They hold on to each other, so they move together after the tackle. -/
structure Model where
  /-- velocity just after the tackle (m/s) -/
  v : ℝ
  /-- running back's mass (kg) -/
  m1 : ℝ
  /-- running back's velocity (m/s) -/
  v1 : ℝ
  /-- linebacker's mass (kg) -/
  m2 : ℝ
  /-- linebacker's velocity (m/s) -/
  v2 : ℝ
  given_m1 : m1 = 90
  given_v1 : v1 = 5.0
  given_m2 : m2 = 110
  given_v2 : v2 = -4.0
  /-- Conservation of momentum -/
  law_momentum : m1 * v1 + m2 * v2 = (m1 + m2) * v

theorem checked : CheckedNumeric Model.v Facts.u4_stick_4 := by
  refine .of_eq 0.05 ⟨⟨0.05, 90, 5.0, 110, -4.0, rfl, rfl, rfl, rfl, by norm_num⟩⟩ ?_ ?_ ?_
  · rintro ⟨v, m1, v1, m2, v2, rfl, rfl, rfl, rfl, h⟩
    dsimp only; linarith
  all_goals norm_num [Facts.u4_stick_4]
end u4_stick_4

namespace u4_twod_16
/-- Momentum is conserved separately along x and y. Puck A comes in along +x and leaves
along +y; puck B starts at rest. -/
structure Model where
  /-- puck B's speed after the collision (m/s) -/
  vB : ℝ
  /-- puck A's mass (kg) -/
  mA : ℝ
  /-- puck B's mass (kg) -/
  mB : ℝ
  /-- puck A's speed before, along x (m/s) -/
  u : ℝ
  /-- puck A's speed after, along y (m/s) -/
  w : ℝ
  /-- puck B's velocity along x after (m/s) -/
  vBx : ℝ
  /-- puck B's velocity along y after (m/s) -/
  vBy : ℝ
  given_mA : mA = 0.20
  given_mB : mB = 0.40
  given_u : u = 3.0
  given_w : w = 1.0
  /-- Momentum along x -/
  law_x : mA * u = mB * vBx
  /-- Momentum along y, zero before -/
  law_y : 0 = mA * w + mB * vBy
  /-- A speed is never negative. -/
  law_size : 0 ≤ vB
  /-- Speed from perpendicular components -/
  law_speed : vB ^ 2 = vBx ^ 2 + vBy ^ 2

theorem checked : CheckedNumeric Model.vB Facts.u4_twod_16 := by
  refine .of_bounds 1.581 1.582
    ⟨⟨√2.5, 0.20, 0.40, 3.0, 1.0, 1.5, -0.5, rfl, rfl, rfl, rfl, by norm_num, by norm_num, Real.sqrt_nonneg _, ?_⟩⟩ ?_ ?_ ?_
  · rw [Real.sq_sqrt (by norm_num)]; norm_num
  · rintro ⟨vB, mA, mB, u, w, x, y, rfl, rfl, rfl, rfl, hx, hy, h0, h⟩
    have h1 : x = 1.5 := by linarith
    have h2 : y = -0.5 := by linarith
    subst h1 h2
    exact bounds_of_sq h0 (by norm_num) (by rw [h]; norm_num) (by rw [h]; norm_num)
  all_goals norm_num [Facts.u4_twod_16]
end u4_twod_16

namespace u4_stick_7
/-- The second object is at rest, and the two move together afterwards. -/
structure Model where
  /-- speed of the combined objects -/
  w : ℝ
  /-- mass of the moving object -/
  m : ℝ
  /-- mass of the object at rest -/
  M : ℝ
  /-- speed of the moving object before -/
  v : ℝ
  /-- Conservation of momentum -/
  law_momentum : m * v + M * 0 = (m + M) * w

theorem checked : CheckedExpr (fun m : Model => ⟨m.m, m.M, m.v⟩) Model.w Facts.u4_stick_7 where
  solvable v h := by
    have h1 := h.1.1; have h2 := h.2.1.1
    have : v.m + v.M ≠ 0 := by linarith
    exact ⟨⟨v.m * v.v / (v.m + v.M), v.m, v.M, v.v, by field_simp; ring⟩, rfl⟩
  key_ok := by
    rintro ⟨w, m, M, v, hp⟩ h
    have h1 := h.1.1; have h2 := h.2.1.1
    dsimp only at h1 h2
    have : m + M ≠ 0 := by linarith
    simp only [Facts.u4_stick_7]; rw [eq_div_iff this]; linarith
  wrong_ok := by
    simp only [Facts.u4_stick_7, List.forall_mem_singleton]
    exact ⟨⟨1, 2, 1⟩, by norm_num, by norm_num⟩
end u4_stick_7

namespace u4_cons_8
/-- With friction ignored, the only horizontal forces are the ones the vehicles exert on each
other: equal and opposite, for the same time. Choices b and d both claim the total ends up
smaller; choice c claims it ends up larger. The truck moves forward and the car starts at rest. -/
structure Model where
  /-- total momentum before -/
  before : ℝ
  /-- total momentum after -/
  after : ℝ
  /-- truck's mass -/
  m1 : ℝ
  /-- car's mass -/
  m2 : ℝ
  /-- truck's velocity before -/
  u1 : ℝ
  /-- truck's velocity after -/
  v1 : ℝ
  /-- car's velocity after -/
  v2 : ℝ
  /-- impulse the truck gives the car -/
  J : ℝ
  /-- Masses are positive, and the truck is heavier. -/
  cond_masses : 0 < m2 ∧ m2 < m1
  /-- The truck moves forward and pushes the car forward. -/
  cond_push : 0 < u1 ∧ 0 < J
  /-- Impulse on the car, which starts at rest -/
  law_car : m2 * v2 - m2 * 0 = J
  /-- Newton's third law: the opposite impulse on the truck -/
  law_truck : m1 * v1 - m1 * u1 = -J
  /-- Total momentum before -/
  law_before : before = m1 * u1 + m2 * 0
  /-- Total momentum after -/
  law_after : after = m1 * v1 + m2 * v2

def claim (m : Model) : Choice → Prop
  | .a => m.after = m.before
  | .b => m.after < m.before
  | .c => m.before < m.after
  | .d => m.after < m.before
  | _ => False

theorem conserved (m : Model) : m.after = m.before := by
  have h1 := m.law_car; have h2 := m.law_truck; have h3 := m.law_before; have h4 := m.law_after
  linarith

def example1 : Model := ⟨4, 4, 2, 1, 2, 1.5, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem checked : CheckedChoice claim Facts.u4_cons_8 where
  solvable := ⟨example1⟩
  right_ok := by
    simp only [Facts.u4_cons_8, List.forall_mem_singleton]
    exact conserved
  wrong_ok := by
    simp only [Facts.u4_cons_8, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨example1, ?_⟩, ⟨example1, ?_⟩, ⟨example1, ?_⟩⟩ <;> norm_num [claim, example1]
end u4_cons_8

end OmaphysicsProofs.Q
