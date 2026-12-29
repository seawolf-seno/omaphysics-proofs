import OmaphysicsProofs.Facts.Unit8

namespace OmaphysicsProofs.Q

namespace u8_pd_1
/-- Absolute pressure includes the atmosphere. -/
structure Model where
  /-- absolute pressure (Pa) -/
  P : ℝ
  /-- depth (m) -/
  h : ℝ
  /-- atmospheric pressure (Pa) -/
  P0 : ℝ
  /-- density of fresh water (kg/m³) -/
  rho : ℝ
  /-- gravitational acceleration (m/s²) -/
  g : ℝ
  given_h : h = 5.0
  given_P0 : P0 = 1.01 * 10 ^ 5
  given_rho : rho = 1000
  given_g : g = 9.8
  /-- Pressure at a depth -/
  law_depth : P = P0 + rho * g * h

theorem checked : CheckedNumeric Model.P Facts.u8_pd_1 := by
  refine .of_eq 150000 ⟨⟨150000, 5.0, 1.01 * 10 ^ 5, 1000, 9.8, rfl, rfl, rfl, rfl, by norm_num⟩⟩ ?_ ?_ ?_
  · rintro ⟨P, h, P0, rho, g, rfl, rfl, rfl, rfl, rfl⟩
    norm_num
  all_goals norm_num [Facts.u8_pd_1]
end u8_pd_1

namespace u8_bf_5
/-- The displaced fluid is the surrounding air, so the air's density counts, not helium's. -/
structure Model where
  /-- buoyant force (N) -/
  F : ℝ
  /-- density of the surrounding air (kg/m³) -/
  rho : ℝ
  /-- volume of the balloon (m³) -/
  V : ℝ
  /-- gravitational acceleration (m/s²) -/
  g : ℝ
  given_rho : rho = 1.2
  given_V : V = 4.0
  given_g : g = 9.8
  /-- Archimedes' principle -/
  law_buoyancy : F = rho * V * g

theorem checked : CheckedNumeric Model.F Facts.u8_bf_5 := by
  refine .of_eq 47.04 ⟨⟨47.04, 1.2, 4.0, 9.8, rfl, rfl, rfl, by norm_num⟩⟩ ?_ ?_ ?_
  · rintro ⟨F, rho, V, g, rfl, rfl, rfl, rfl⟩
    norm_num
  all_goals norm_num [Facts.u8_bf_5]
end u8_bf_5

namespace u8_ber_2
/-- The pipe is horizontal, so the height terms in Bernoulli's equation cancel. -/
structure Model where
  /-- pressure in the wide section minus the narrow section (Pa) -/
  difference : ℝ
  /-- pressure in the wide section (Pa) -/
  P1 : ℝ
  /-- pressure in the narrow section (Pa) -/
  P2 : ℝ
  /-- speed in the wide section (m/s) -/
  v1 : ℝ
  /-- speed in the narrow section (m/s) -/
  v2 : ℝ
  /-- density of water (kg/m³) -/
  rho : ℝ
  given_v1 : v1 = 2.0
  given_v2 : v2 = 6.0
  given_rho : rho = 1000
  /-- Bernoulli's equation at one height -/
  law_bernoulli : P1 + 1 / 2 * rho * v1 ^ 2 = P2 + 1 / 2 * rho * v2 ^ 2
  /-- "How much higher in the wide section than in the narrow" -/
  law_difference : difference = P1 - P2

theorem checked : CheckedNumeric Model.difference Facts.u8_ber_2 := by
  refine .of_eq 16000 ⟨⟨16000, 16000, 0, 2.0, 6.0, 1000, rfl, rfl, rfl, by norm_num, by norm_num⟩⟩ ?_ ?_ ?_
  · rintro ⟨d, P1, P2, v1, v2, rho, rfl, rfl, rfl, h, rfl⟩
    dsimp only; norm_num at h ⊢; linarith
  all_goals norm_num [Facts.u8_ber_2]
end u8_ber_2

namespace u8_bf_13
/-- The liquid pushes up on the bottom face and down on the top face; the pushes on the sides
cancel. -/
structure Model where
  /-- buoyant force -/
  F : ℝ
  /-- density of the liquid -/
  rho : ℝ
  /-- gravitational acceleration -/
  g : ℝ
  /-- edge of the cube -/
  L : ℝ
  /-- pressure at the top face -/
  Ptop : ℝ
  /-- pressure at the bottom face -/
  Pbottom : ℝ
  /-- The bottom face is deeper by one edge length. -/
  law_depth : Pbottom = Ptop + rho * g * L
  /-- Force is pressure times area, up on the bottom and down on the top -/
  law_force : F = Pbottom * L ^ 2 - Ptop * L ^ 2

theorem checked : CheckedExpr (fun m : Model => ⟨m.rho, m.g, m.L⟩) Model.F Facts.u8_bf_13 where
  solvable v _ := ⟨⟨_, v.rho, v.g, v.L, 0, _, rfl, rfl⟩, rfl⟩
  key_ok := by
    rintro ⟨F, rho, g, L, P1, P2, rfl, rfl⟩ _
    simp only [Facts.u8_bf_13]; ring
  wrong_ok := by
    simp only [Facts.u8_bf_13, List.forall_mem_singleton]
    exact ⟨⟨1, 1, 2⟩, by norm_num, by norm_num⟩
end u8_bf_13

namespace u8_pas_9
/-- The fluid carries the same pressure to both pistons. Only the small piston's area changes. -/
structure Model where
  /-- output force at first -/
  Fout1 : ℝ
  /-- output force with the bigger input piston -/
  Fout2 : ℝ
  /-- input force -/
  Fin : ℝ
  /-- area of the input piston at first -/
  Ain : ℝ
  /-- area of the output piston -/
  Aout : ℝ
  cond_positive : 0 < Fin ∧ 0 < Ain ∧ 0 < Aout
  /-- Pascal's principle at first -/
  law_first : Fin / Ain = Fout1 / Aout
  /-- Pascal's principle with double the input area -/
  law_second : Fin / (2 * Ain) = Fout2 / Aout

def claim (m : Model) : Choice → Prop
  | .a => m.Fout2 = m.Fout1 / 2
  | .b => m.Fout2 = 2 * m.Fout1
  | .c => m.Fout2 = m.Fout1
  | .d => m.Fout2 = m.Fout1 / 4
  | _ => False

noncomputable def example1 : Model := ⟨2, 1, 2, 1, 1, by norm_num, by norm_num, by norm_num⟩

theorem checked : CheckedChoice claim Facts.u8_pas_9 where
  solvable := ⟨example1⟩
  right_ok := by
    simp only [Facts.u8_pas_9, List.forall_mem_singleton]
    rintro ⟨F1, F2, Fi, Ai, Ao, ⟨hF, hA, hB⟩, h1, h2⟩
    simp only [claim]
    rw [div_eq_div_iff (by positivity) (by positivity)] at h1 h2
    have : Ai * F2 = Ai * (F1 / 2) := by linarith
    exact mul_left_cancel₀ hA.ne' this
  wrong_ok := by
    simp only [Facts.u8_pas_9, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨example1, ?_⟩, ⟨example1, ?_⟩, ⟨example1, ?_⟩⟩ <;> norm_num [claim, example1]
end u8_pas_9

end OmaphysicsProofs.Q
