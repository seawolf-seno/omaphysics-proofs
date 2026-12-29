import OmaphysicsProofs.Facts.Unit1

namespace OmaphysicsProofs.Q

namespace sv_2
/-- East and north are perpendicular, so the displacement is the long side of a right triangle. -/
structure Model where
  /-- size of the displacement (m) -/
  d : ℝ
  /-- distance walked east (m) -/
  east : ℝ
  /-- distance walked north (m) -/
  north : ℝ
  given_east : east = 300
  given_north : north = 400
  /-- A size is never negative. -/
  law_size : 0 ≤ d
  /-- Pythagoras -/
  law_pythagoras : d ^ 2 = east ^ 2 + north ^ 2

theorem checked : CheckedNumeric Model.d Facts.sv_2 := by
  refine .of_eq 500 ⟨⟨500, 300, 400, rfl, rfl, by norm_num, by norm_num⟩⟩ ?_ ?_ ?_
  · rintro ⟨d, e, n, rfl, rfl, h0, h⟩
    dsimp only; nlinarith
  all_goals norm_num [Facts.sv_2]
end sv_2

namespace u1_constant_acceleration_calc_9
/-- Constant acceleration in a straight line, forward positive. -/
structure Model where
  /-- distance travelled (m) -/
  x : ℝ
  /-- starting velocity (m/s) -/
  v0 : ℝ
  /-- final velocity (m/s) -/
  v : ℝ
  /-- time (s) -/
  t : ℝ
  /-- acceleration (m/s²) -/
  a : ℝ
  given_v0 : v0 = 9.0
  given_v : v = 3.0
  given_t : t = 4.0
  /-- Velocity with constant acceleration -/
  law_velocity : v = v0 + a * t
  /-- Position with constant acceleration -/
  law_position : x = v0 * t + 1 / 2 * a * t ^ 2

theorem checked : CheckedNumeric Model.x Facts.u1_constant_acceleration_calc_9 := by
  refine .of_eq 24 ⟨⟨24, 9.0, 3.0, 4.0, -1.5, rfl, rfl, rfl, by norm_num, by norm_num⟩⟩ ?_ ?_ ?_
  · rintro ⟨x, v0, v, t, a, rfl, rfl, rfl, h1, h2⟩
    dsimp only; linarith
  all_goals norm_num [Facts.u1_constant_acceleration_calc_9]
end u1_constant_acceleration_calc_9

namespace u1_horizontal_launch_9
/-- The horizontal velocity never changes. Vertically, the stone falls from rest. -/
structure Model where
  /-- speed just before hitting the water (m/s) -/
  v : ℝ
  /-- horizontal velocity (m/s) -/
  vx : ℝ
  /-- vertical velocity just before hitting the water (m/s) -/
  vy : ℝ
  /-- height of the bridge (m) -/
  h : ℝ
  /-- gravitational acceleration (m/s²) -/
  g : ℝ
  given_vx : vx = 6.0
  given_h : h = 9.8
  given_g : g = 9.8
  /-- Free fall from rest through a height h -/
  law_fall : vy ^ 2 = 2 * g * h
  /-- A speed is never negative. -/
  law_size : 0 ≤ v
  /-- Speed from perpendicular components -/
  law_speed : v ^ 2 = vx ^ 2 + vy ^ 2

theorem checked : CheckedNumeric Model.v Facts.u1_horizontal_launch_9 := by
  refine .of_bounds 15.10 15.11
    ⟨⟨√228.08, 6.0, √192.08, 9.8, 9.8, rfl, rfl, rfl, ?_, Real.sqrt_nonneg _, ?_⟩⟩ ?_ ?_ ?_
  · rw [Real.sq_sqrt (by norm_num)]; norm_num
  · rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  · rintro ⟨v, vx, vy, h, g, rfl, rfl, rfl, h1, h0, h2⟩
    exact bounds_of_sq h0 (by norm_num) (by rw [h2, h1]; norm_num) (by rw [h2, h1]; norm_num)
  all_goals norm_num [Facts.u1_horizontal_launch_9]
end u1_horizontal_launch_9

namespace u1_multi_stage_3
/-- Two stages: constant acceleration from rest for a time T, then constant velocity for
another time T. -/
structure Model where
  /-- total distance -/
  d : ℝ
  /-- acceleration in the first stage -/
  a : ℝ
  /-- length of each stage -/
  T : ℝ
  /-- distance in the first stage -/
  d1 : ℝ
  /-- velocity at the end of the first stage -/
  v : ℝ
  /-- distance in the second stage -/
  d2 : ℝ
  /-- Position with constant acceleration, from rest -/
  law_stage1 : d1 = 1 / 2 * a * T ^ 2
  /-- Velocity with constant acceleration, from rest -/
  law_velocity : v = a * T
  /-- Constant velocity -/
  law_stage2 : d2 = v * T
  /-- The distances add. -/
  law_total : d = d1 + d2

theorem checked : CheckedExpr (fun m : Model => ⟨m.a, m.T⟩) Model.d Facts.u1_multi_stage_3 where
  solvable v _ := ⟨⟨_, v.a, v.T, _, _, _, rfl, rfl, rfl, rfl⟩, rfl⟩
  key_ok := by
    rintro ⟨d, a, T, d1, v, d2, rfl, rfl, rfl, rfl⟩ _
    simp only [Facts.u1_multi_stage_3]; ring
  wrong_ok := by
    simp only [Facts.u1_multi_stage_3, List.forall_mem_singleton]
    exact ⟨⟨1, 1⟩, by norm_num, by norm_num⟩
end u1_multi_stage_3

namespace u1_motion_diagrams_8
/-- The graph is a straight line through the two given points, right positive. "Dots getting
closer together" means the speed is falling; "spreading apart" means it is rising. -/
structure Model where
  /-- velocity at each time (m/s) -/
  v : ℝ → ℝ
  /-- acceleration, the slope of the graph (m/s²) -/
  a : ℝ
  given_start : v 0 = -6
  given_end : v 3 = 0
  /-- A straight velocity–time graph has a constant slope. -/
  law_line : ∀ t, v t = v 0 + a * t

/-- The velocity is negative throughout the 3 seconds. -/
def movingLeft (v : ℝ → ℝ) : Prop := ∀ t, 0 < t → t < 3 → v t < 0
/-- The velocity is positive throughout the 3 seconds. -/
def movingRight (v : ℝ → ℝ) : Prop := ∀ t, 0 < t → t < 3 → 0 < v t
/-- At any later moment the speed is smaller: the dots get closer together. -/
def speedFalls (v : ℝ → ℝ) : Prop := ∀ s t, 0 < s → s < t → t < 3 → |v t| < |v s|
/-- At any later moment the speed is larger: the dots spread apart. -/
def speedRises (v : ℝ → ℝ) : Prop := ∀ s t, 0 < s → s < t → t < 3 → |v s| < |v t|

def claim (m : Model) : Choice → Prop
  | .a => movingLeft m.v ∧ speedFalls m.v ∧ 0 < m.a
  | .b => movingLeft m.v ∧ speedFalls m.v ∧ m.a < 0
  | .c => movingRight m.v ∧ speedRises m.v ∧ 0 < m.a
  | .d => movingLeft m.v ∧ speedRises m.v ∧ m.a < 0
  | _ => False

theorem slope (m : Model) : m.a = 2 ∧ ∀ t, m.v t = -6 + 2 * t := by
  have h := m.law_line 3
  rw [m.given_end, m.given_start] at h
  have ha : m.a = 2 := by linarith
  exact ⟨ha, fun t => by rw [m.law_line t, m.given_start, ha]⟩

noncomputable def example1 : Model := ⟨fun t => -6 + 2 * t, 2, by norm_num, by norm_num, by intro t; norm_num⟩

theorem checked : CheckedChoice claim Facts.u1_motion_diagrams_8 where
  solvable := ⟨example1⟩
  right_ok := by
    simp only [Facts.u1_motion_diagrams_8, List.forall_mem_singleton]
    intro m
    obtain ⟨ha, hv⟩ := slope m
    refine ⟨fun t _ h => by rw [hv]; linarith, fun s t h0 h1 h2 => ?_, by rw [ha]; norm_num⟩
    rw [hv, hv, abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
  wrong_ok := by
    simp only [Facts.u1_motion_diagrams_8, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨example1, fun h => ?_⟩, ⟨example1, fun h => ?_⟩, ⟨example1, fun h => ?_⟩⟩
    · have := h.2.2; norm_num [example1] at this
    · have := h.1 1 (by norm_num) (by norm_num); norm_num [example1] at this
    · have := h.2.2; norm_num [example1] at this
end u1_motion_diagrams_8

end OmaphysicsProofs.Q
