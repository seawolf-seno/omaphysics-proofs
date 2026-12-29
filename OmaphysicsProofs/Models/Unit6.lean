import OmaphysicsProofs.Facts.Unit6

namespace OmaphysicsProofs.Q

namespace u6_tke_17
/-- The string doesn't slip, so the pulley's rim moves at the block's speed. The axle is
frictionless and everything starts at rest, so the potential energy lost becomes kinetic
energy of the block and the pulley. -/
structure Model where
  /-- speed of the block (m/s) -/
  v : ℝ
  /-- mass of the block (kg) -/
  m : ℝ
  /-- mass of the pulley (kg) -/
  M : ℝ
  /-- distance fallen (m) -/
  h : ℝ
  /-- gravitational acceleration (m/s²) -/
  g : ℝ
  /-- radius of the pulley (m) -/
  R : ℝ
  /-- rotational inertia of the pulley (kg·m²) -/
  I : ℝ
  /-- angular velocity of the pulley (rad/s) -/
  w : ℝ
  given_m : m = 4.0
  given_M : M = 4.0
  given_h : h = 0.50
  given_g : g = 9.8
  /-- Rotational inertia of a solid disk, as the question gives it -/
  given_disk : I = 1 / 2 * M * R ^ 2
  /-- The string doesn't slip. -/
  law_string : v = R * w
  /-- A speed is never negative. -/
  law_size : 0 ≤ v
  /-- Conservation of energy -/
  law_energy : m * g * h = 1 / 2 * m * v ^ 2 + 1 / 2 * I * w ^ 2

theorem checked : CheckedNumeric Model.v Facts.u6_tke_17 := by
  refine .of_bounds 2.55 2.56
    ⟨⟨√(19.6 / 3), 4.0, 4.0, 0.50, 9.8, 1, 2, √(19.6 / 3), rfl, rfl, rfl, rfl, by norm_num, by ring, Real.sqrt_nonneg _, ?_⟩⟩ ?_ ?_ ?_
  · rw [Real.sq_sqrt (by norm_num)]; norm_num
  · rintro ⟨v, m, M, h, g, R, I, w, rfl, rfl, rfl, rfl, rfl, hs, h0, he⟩
    have hv : v ^ 2 = 19.6 / 3 := by
      have : v ^ 2 = R ^ 2 * w ^ 2 := by rw [hs]; ring
      norm_num at he ⊢; nlinarith
    exact bounds_of_sq h0 (by norm_num) (by rw [hv]; norm_num) (by rw [hv]; norm_num)
  all_goals norm_num [Facts.u6_tke_17]
end u6_tke_17

namespace u6_ai_13
/-- Friction acts the whole time. First the motor's torque minus friction spins the flywheel
up; then friction alone takes away all the angular momentum. -/
structure Model where
  /-- time to stop after the motor is switched off (s) -/
  t2 : ℝ
  /-- motor torque (N·m) -/
  motor : ℝ
  /-- friction torque (N·m) -/
  friction : ℝ
  /-- time the motor runs (s) -/
  t1 : ℝ
  /-- angular momentum when the motor is switched off (kg·m²/s) -/
  L : ℝ
  given_motor : motor = 3.0
  given_friction : friction = 0.50
  given_t1 : t1 = 4.0
  /-- Angular impulse equals change in angular momentum, from rest -/
  law_spin_up : (motor - friction) * t1 = L - 0
  /-- Angular impulse equals change in angular momentum, to rest -/
  law_coast : -friction * t2 = 0 - L

theorem checked : CheckedNumeric Model.t2 Facts.u6_ai_13 := by
  refine .of_eq 20 ⟨⟨20, 3.0, 0.50, 4.0, 10, rfl, rfl, rfl, by norm_num, by norm_num⟩⟩ ?_ ?_ ?_
  · rintro ⟨t2, mo, f, t1, L, rfl, rfl, rfl, h1, h2⟩
    dsimp only; norm_num at h1 h2; linarith
  all_goals norm_num [Facts.u6_ai_13]
end u6_ai_13

namespace u6_re_19
/-- Rolling without slipping loses no mechanical energy, so all the kinetic energy, moving
and spinning, becomes potential energy. -/
structure Model where
  /-- distance along the incline (m) -/
  d : ℝ
  /-- speed on the level floor (m/s) -/
  v : ℝ
  /-- angle of the incline (rad); π/6 is 30° -/
  angle : ℝ
  /-- gravitational acceleration (m/s²) -/
  g : ℝ
  /-- mass of the hoop (kg) -/
  M : ℝ
  /-- radius of the hoop (m) -/
  R : ℝ
  /-- rotational inertia (kg·m²) -/
  I : ℝ
  /-- angular velocity on the floor (rad/s) -/
  w : ℝ
  /-- height gained (m) -/
  h : ℝ
  given_v : v = 3.0
  given_angle : angle = 30 * (Real.pi / 180)
  given_g : g = 9.8
  /-- Rotational inertia of a hoop, as the question gives it -/
  given_hoop : I = M * R ^ 2
  /-- The hoop has some mass. -/
  law_mass : 0 < M
  /-- Rolling without slipping -/
  law_rolling : v = R * w
  /-- Conservation of energy -/
  law_energy : 1 / 2 * M * v ^ 2 + 1 / 2 * I * w ^ 2 = M * g * h
  /-- Height from distance along the incline -/
  law_incline : h = d * Real.sin angle

theorem angle30 : (30 : ℝ) * (Real.pi / 180) = Real.pi / 6 := by ring

theorem checked : CheckedNumeric Model.d Facts.u6_re_19 := by
  refine .of_eq (9 / 4.9) ⟨⟨9 / 4.9, 3.0, _, 9.8, 1, 1, 1, 3.0, 9 / 9.8, rfl, rfl, rfl, by norm_num, one_pos, by norm_num, by norm_num, ?_⟩⟩ ?_ ?_ ?_
  · rw [angle30, Real.sin_pi_div_six]; norm_num
  · rintro ⟨d, v, an, g, M, R, I, w, h, rfl, rfl, rfl, rfl, hM, hr, he, hi⟩
    rw [angle30, Real.sin_pi_div_six] at hi
    have h1 : R ^ 2 * w ^ 2 = 9 := by rw [← mul_pow, ← hr]; norm_num
    have h2 : M * 9 = M * (9.8 * h) := by
      have : 1 / 2 * (M * R ^ 2) * w ^ 2 = 1 / 2 * M * (R ^ 2 * w ^ 2) := by ring
      rw [this, h1] at he; linarith
    have h3 := mul_left_cancel₀ hM.ne' h2
    dsimp only; rw [eq_div_iff (by norm_num)]; rw [hi] at h3; linarith
  all_goals norm_num [Facts.u6_re_19]
end u6_re_19

namespace u6_ai_10
/-- Friction is the only torque, and it takes away all the angular momentum. -/
structure Model where
  /-- stopping time -/
  t : ℝ
  /-- rotational inertia -/
  I : ℝ
  /-- starting angular velocity -/
  w : ℝ
  /-- size of the friction torque -/
  tau : ℝ
  /-- Angular impulse equals change in angular momentum, to rest -/
  law_impulse : -tau * t = I * 0 - I * w

theorem checked : CheckedExpr (fun m : Model => ⟨m.I, m.w, m.tau⟩) Model.t Facts.u6_ai_10 where
  solvable v h := by
    have h1 := h.2.2.1
    have : v.tau ≠ 0 := by linarith
    exact ⟨⟨v.I * v.w / v.tau, v.I, v.w, v.tau, by field_simp; ring⟩, rfl⟩
  key_ok := by
    rintro ⟨t, I, w, tau, hi⟩ h
    have h1 := h.2.2.1
    dsimp only at h1
    have : tau ≠ 0 := by linarith
    simp only [Facts.u6_ai_10]; rw [eq_div_iff this]; linarith
  wrong_ok := by simp [Facts.u6_ai_10]
end u6_ai_10

namespace u6_cam_12
/-- In mid-air nothing exerts a torque about her center of mass, so angular momentum stays the
same while her rotational inertia grows. -/
structure Model where
  /-- rotational kinetic energy before -/
  K1 : ℝ
  /-- rotational kinetic energy after -/
  K2 : ℝ
  /-- rotational inertia before -/
  I1 : ℝ
  /-- rotational inertia after -/
  I2 : ℝ
  /-- angular velocity before -/
  w1 : ℝ
  /-- angular velocity after -/
  w2 : ℝ
  /-- She is turning, and opening out increases her rotational inertia. -/
  cond_opens : 0 < w1 ∧ 0 < I1 ∧ I1 < I2
  /-- Conservation of angular momentum -/
  law_momentum : I1 * w1 = I2 * w2
  /-- Rotational kinetic energy before -/
  law_before : K1 = 1 / 2 * I1 * w1 ^ 2
  /-- Rotational kinetic energy after -/
  law_after : K2 = 1 / 2 * I2 * w2 ^ 2

def claim (m : Model) : Choice → Prop
  | .a => m.K2 < m.K1
  | .b => m.K2 = m.K1
  | .c => m.K1 < m.K2
  | .d => m.K2 = 0
  | _ => False

noncomputable def example1 : Model :=
  ⟨2, 1, 1, 2, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem checked : CheckedChoice claim Facts.u6_cam_12 where
  solvable := ⟨example1⟩
  right_ok := by
    simp only [Facts.u6_cam_12, List.forall_mem_singleton]
    rintro ⟨K1, K2, I1, I2, w1, w2, ⟨hw, hI, hlt⟩, hL, rfl, rfl⟩
    have h2 : 0 < w2 := by
      by_contra hn
      have : I2 * w2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      nlinarith [mul_pos hI hw]
    have h3 : w2 < w1 := by nlinarith
    simp only [claim]
    have e1 : 1 / 2 * I1 * w1 ^ 2 = 1 / 2 * (I1 * w1) * w1 := by ring
    have e2 : 1 / 2 * I2 * w2 ^ 2 = 1 / 2 * (I1 * w1) * w2 := by rw [hL]; ring
    rw [e1, e2]
    exact mul_lt_mul_of_pos_left h3 (by have := mul_pos hI hw; linarith)
  wrong_ok := by
    simp only [Facts.u6_cam_12, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨example1, ?_⟩, ⟨example1, ?_⟩, ⟨example1, ?_⟩⟩ <;> norm_num [claim, example1]
end u6_cam_12

end OmaphysicsProofs.Q
