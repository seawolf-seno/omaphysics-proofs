import OmaphysicsProofs.Facts.Unit5

namespace OmaphysicsProofs.Q

namespace u5_rk_quiz_1
/-- Constant angular acceleration from rest, so the average angular velocity is halfway
between the start and the end. -/
structure Model where
  /-- angle turned (rad) -/
  angle : ℝ
  /-- starting angular velocity (rad/s) -/
  w0 : ℝ
  /-- final angular velocity (rad/s) -/
  w : ℝ
  /-- time (s) -/
  t : ℝ
  /-- "Starts from rest" -/
  given_w0 : w0 = 0
  given_w : w = 12
  given_t : t = 4.0
  /-- Angle with constant angular acceleration -/
  law_angle : angle = 1 / 2 * (w0 + w) * t

theorem checked : CheckedNumeric Model.angle Facts.u5_rk_quiz_1 := by
  refine .of_eq 24 ⟨⟨24, 0, 12, 4.0, rfl, rfl, rfl, by norm_num⟩⟩ ?_ ?_ ?_
  · rintro ⟨θ, w0, w, t, rfl, rfl, rfl, rfl⟩
    norm_num
  all_goals norm_num [Facts.u5_rk_quiz_1]
end u5_rk_quiz_1

namespace u5_ip_4
/-- The rod is light, so only the two masses count. One mass is on the axis; the other is a
full rod length away. -/
structure Model where
  /-- rotational inertia (kg·m²) -/
  I : ℝ
  /-- each mass (kg) -/
  m : ℝ
  /-- length of the rod (m) -/
  L : ℝ
  given_m : m = 1.5
  given_L : L = 0.80
  /-- Rotational inertia of point masses, Σ m r² -/
  law_inertia : I = m * 0 ^ 2 + m * L ^ 2

theorem checked : CheckedNumeric Model.I Facts.u5_ip_4 := by
  refine .of_eq 0.96 ⟨⟨0.96, 1.5, 0.80, rfl, rfl, by norm_num⟩⟩ ?_ ?_ ?_
  · rintro ⟨I, m, L, rfl, rfl, rfl⟩
    norm_num
  all_goals norm_num [Facts.u5_ip_4]
end u5_ip_4

namespace u5_rs_8
/-- The force is tangential, so its lever arm is the full radius. The axle is frictionless, so
it is the only torque. -/
structure Model where
  /-- angular acceleration (rad/s²) -/
  alpha : ℝ
  /-- mass of the disc (kg) -/
  M : ℝ
  /-- radius (m) -/
  R : ℝ
  /-- force at the rim (N) -/
  F : ℝ
  /-- rotational inertia (kg·m²) -/
  I : ℝ
  /-- torque (N·m) -/
  torque : ℝ
  given_M : M = 2.0
  given_R : R = 0.25
  given_F : F = 5.0
  /-- Rotational inertia of a solid disc, as the question gives it -/
  given_disc : I = 1 / 2 * M * R ^ 2
  /-- Torque of a tangential force -/
  law_torque : torque = R * F
  /-- Newton's second law for rotation -/
  law_rotation : torque = I * alpha

theorem checked : CheckedNumeric Model.alpha Facts.u5_rs_8 := by
  refine .of_eq 20 ⟨⟨20, 2.0, 0.25, 5.0, 0.0625, 1.25, rfl, rfl, rfl, by norm_num, by norm_num, by norm_num⟩⟩ ?_ ?_ ?_
  · rintro ⟨al, M, R, F, I, tq, rfl, rfl, rfl, rfl, rfl, h⟩
    dsimp only; linarith
  all_goals norm_num [Facts.u5_rs_8]
end u5_rs_8

namespace u5_nt_8
/-- Both ropes pull tangentially, so each lever arm is the full radius. Counterclockwise is
positive: the inner rope's torque is positive and the outer rope's is negative. -/
structure Model where
  /-- net torque -/
  net : ℝ
  /-- tension in the inner rope -/
  T : ℝ
  /-- radius of the inner drum -/
  r : ℝ
  /-- force on the outer rope -/
  F : ℝ
  /-- radius of the outer rim -/
  R : ℝ
  /-- torque of the inner rope, counterclockwise -/
  inner : ℝ
  /-- torque of the outer rope, clockwise -/
  outer : ℝ
  /-- Torque of a tangential force -/
  law_inner : inner = r * T
  /-- Torque of a tangential force, negative because it is clockwise -/
  law_outer : outer = -(R * F)
  /-- Torques add. -/
  law_net : net = inner + outer

theorem checked : CheckedExpr (fun m : Model => ⟨m.T, m.r, m.F, m.R⟩) Model.net Facts.u5_nt_8 where
  solvable v _ := ⟨⟨_, v.T, v.r, v.F, v.R, _, _, rfl, rfl, rfl⟩, rfl⟩
  key_ok := by
    rintro ⟨n, T, r, F, R, i, o, rfl, rfl, rfl⟩ _
    simp only [Facts.u5_nt_8]; ring
  wrong_ok := by
    simp only [Facts.u5_nt_8, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨⟨1, 1, 1, 2⟩, by norm_num, by norm_num⟩, ⟨⟨1, 1, 1, 2⟩, by norm_num, by norm_num⟩⟩
end u5_nt_8

end OmaphysicsProofs.Q
