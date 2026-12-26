/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluPoliticalInstitutions.PersistenceEquilibrium

/-!
# Propositions 23.10 and 23.11 are false as printed for `M > 1` (Acemoglu, pp. 1077–1080)

Acemoglu, *Introduction to Modern Economic Growth*, Section 23.5.1, MS pp. 1077–1080
(Correction 20 of this project). The proofs of Propositions 23.10–23.11 rule out
`θ^E_N = 0` using Condition 23.3, which presumes `ΔR + βΔV^E ≥ ΔR`. When `ΔV^E < 0` and
`M > 1` there is a *corner* symmetric MPE: the elite do not invest in nondemocracy
(`θ^E_N = 0`, below the mode of `f`), while in democracy the other elites' investments put the
power index beyond the mode, where the FOC holds.

* Shifted distributions keep the shape assumptions: `deFacto_shape_shift`.
* The logistic density compared with its value at `log q`: `deFacto_logisticDensity_le_log`,
  `deFacto_logisticDensity_ge_log`.
* A three-piece sign argument for the derivative: `institutionsPersist_threePiece`; for the
  logistic shifted by `log(5/2)`: `F(u) − F(0) ≤ (12/49)u` for `u ≥ 0`
  (`institutionsPersist_cornerF_secant`), although `max f = 1/4 > 12/49`.
* Sufficient conditions for a corner symmetric MPE with `θ^E_N = θ^C = 0`, `θ^E_D ≥ 0`
  (global optimality of every action): `institutionsPersist_corner_mpe`.
* The counterexample to Proposition 23.10 (`φ^E_N = φ^E_D = 1`, `M = 50`, logistic `F`
  shifted by `log(5/2)`, `η = log(51/50)`, `β = 9/10`): Condition 23.3 holds, the corner MPE
  has `p_N = 2/7 ≠ p_D = 4/7` and `ΔV^E < 0` (`proposition_23_10_corner_instance`); the
  printed statement is false (`proposition_23_10_printed_false`), and the MPE is not unique,
  since the interior MPE of `proposition_23_10_exists` also exists
  (`proposition_23_10_printed_not_unique`).
* The counterexample to Proposition 23.11 (`φ^E_N = 245/243 > φ^E_D = 1`): a corner MPE with
  `p_D = 5/9 > p_N = 2/7` (`proposition_23_11_corner_instance`,
  `proposition_23_11_printed_false`).
-/

namespace Acemoglu.PoliticalInstitutions

open Set Filter Topology

section ShiftedLogistic

/-- The shape assumptions of MS p. 1072 are invariant under shifting the distribution:
`x ↦ F(x − c)` has support `(ωlo + c, ∞)` and mode `ωs + c`. -/
theorem deFacto_shape_shift {F f : ℝ → ℝ} {ωlo ωs : ℝ} (c : ℝ)
    (h : deFacto_ShapeAssumptions F f ωlo ωs) :
    deFacto_ShapeAssumptions (fun x => F (x - c)) (fun x => f (x - c)) (ωlo + c) (ωs + c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨fun x hx => (h1 (x - c) (by linarith)).comp_sub_const x c,
    fun x hx => h2 (x - c) (by linarith), fun x hx => h3 (x - c) (by linarith), ?_, ?_, ?_, ?_⟩
  · exact h4.comp (continuous_id.sub continuous_const).continuousOn
      (fun x hx => mem_Ioi.2 (by have := mem_Ioi.1 hx; linarith))
  · intro x hx y hy hxy
    exact h5 ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      (by linarith)
  · intro x hx y hy hxy
    exact h6 (mem_Ici.2 (by linarith [mem_Ici.1 hx])) (mem_Ici.2 (by linarith [mem_Ici.1 hy]))
      (by linarith)
  · have : Tendsto (fun x : ℝ => x - c) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-c) tendsto_id
    exact h7.comp this

/-- The logistic density is at most its value at `log q` (`q ≥ 1`) when `|x| ≥ log q`. -/
theorem deFacto_logisticDensity_le_log {x q : ℝ} (hq : 1 ≤ q) (h : Real.log q ≤ |x|) :
    deFacto_logisticDensity x ≤ deFacto_logisticDensity (Real.log q) := by
  rw [deFacto_logisticDensity_eq_cosh, deFacto_logisticDensity_eq_cosh]
  have : Real.cosh (Real.log q) ≤ Real.cosh x := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (Real.log_nonneg hq)]; exact h
  apply one_div_le_one_div_of_le (by positivity); linarith

/-- The logistic density is at least its value at `log q` (`q ≥ 1`) when `|x| ≤ log q`. -/
theorem deFacto_logisticDensity_ge_log {x q : ℝ} (hq : 1 ≤ q) (h : |x| ≤ Real.log q) :
    deFacto_logisticDensity (Real.log q) ≤ deFacto_logisticDensity x := by
  rw [deFacto_logisticDensity_eq_cosh, deFacto_logisticDensity_eq_cosh]
  have : Real.cosh x ≤ Real.cosh (Real.log q) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (Real.log_nonneg hq)]; exact h
  apply one_div_le_one_div_of_le (by positivity); linarith

/-- A function whose derivative is `≤ 0` on `[0, a₁]`, `≥ 0` on `[a₁, a₂]` and `≤ 0` on
`[a₂, ∞)` is bounded on `[0, ∞)` by its value at `0`, provided `h a₂ ≤ h 0`. -/
theorem institutionsPersist_threePiece {h h' : ℝ → ℝ} {a1 a2 : ℝ} (h0 : 0 ≤ a1)
    (h12 : a1 ≤ a2) (hd : ∀ x, HasDerivAt h (h' x) x)
    (hA : ∀ x, 0 ≤ x → x ≤ a1 → h' x ≤ 0) (hB : ∀ x, a1 ≤ x → x ≤ a2 → 0 ≤ h' x)
    (hC : ∀ x, a2 ≤ x → h' x ≤ 0) (hend : h a2 ≤ h 0) : ∀ u, 0 ≤ u → h u ≤ h 0 := by
  have hcont : Continuous h := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hAn : AntitoneOn h (Icc 0 a1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 a1) hcont.continuousOn
      (fun x _ => (hd x).hasDerivWithinAt)
    intro x hx; rw [interior_Icc] at hx; exact hA x hx.1.le hx.2.le
  have hBm : MonotoneOn h (Icc a1 a2) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a1 a2) hcont.continuousOn
      (fun x _ => (hd x).hasDerivWithinAt)
    intro x hx; rw [interior_Icc] at hx; exact hB x hx.1.le hx.2.le
  have hCa : AntitoneOn h (Ici a2) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a2) hcont.continuousOn
      (fun x _ => (hd x).hasDerivWithinAt)
    intro x hx; rw [interior_Ici] at hx; exact hC x (le_of_lt hx)
  intro u hu
  rcases le_total u a1 with h1 | h1
  · exact hAn ⟨le_refl 0, h0⟩ ⟨hu, h1⟩ hu
  rcases le_total u a2 with h2 | h2
  · exact le_trans (hBm ⟨h1, h2⟩ ⟨h12, le_refl a2⟩ h2) hend
  · exact le_trans (hCa (mem_Ici.2 (le_refl a2)) (mem_Ici.2 h2) h2) hend

theorem institutionsPersist_log_ten_thirds : 7 / 6 ≤ Real.log (10 / 3) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 6) (by norm_num) (by norm_num)
  have : Real.exp (7 / 6) = Real.exp 1 * Real.exp (1 / 6) := by
    rw [← Real.exp_add]; norm_num
  rw [this]
  have h3 : 0 < Real.exp (1 / 6) := Real.exp_pos _
  norm_num at h1 h2 ⊢
  nlinarith

theorem institutionsPersist_log_split :
    Real.log (15 / 8) = Real.log (5 / 2) - Real.log (4 / 3) ∧
      Real.log (10 / 3) = Real.log (5 / 2) + Real.log (4 / 3) ∧
      (0 : ℝ) - Real.log (5 / 2) = Real.log (2 / 5) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  · rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  · rw [zero_sub, ← Real.log_inv]; norm_num

/-- The secant bound behind the corner `θ^E_N = 0`: for the logistic shifted by `c = log(5/2)`,
`F(u) − F(0) ≤ (12/49) u` for all `u ≥ 0`, although `f` exceeds `12/49` on
`(log(15/8), log(10/3))`. -/
theorem institutionsPersist_cornerF_secant (u : ℝ) (hu : 0 ≤ u) :
    deFacto_logisticF (u - Real.log (5 / 2)) - deFacto_logisticF (0 - Real.log (5 / 2)) ≤
      12 / 49 * u := by
  obtain ⟨h15, h10, h0⟩ := institutionsPersist_log_split
  have hq : (1 : ℝ) ≤ 4 / 3 := by norm_num
  have hk : deFacto_logisticDensity (Real.log (4 / 3)) = 12 / 49 := by
    rw [deFacto_logisticDensity_log (by norm_num)]; norm_num
  have hl43 : 0 ≤ Real.log (4 / 3) := Real.log_nonneg hq
  set c := Real.log (5 / 2)
  set g := fun x => deFacto_logisticF (x - c) - 12 / 49 * x with hg
  have hd : ∀ x, HasDerivAt g (deFacto_logisticDensity (x - c) - 12 / 49) x := fun x => by
    have h1 := (deFacto_logistic_hasDerivAt (x - c)).comp_sub_const x c
    have h2 := (hasDerivAt_id x).const_mul (12 / 49 : ℝ)
    have h3 := h1.sub h2
    simp only [id, mul_one] at h3
    exact h3
  have key := institutionsPersist_threePiece (h := g) (a1 := Real.log (15 / 8))
    (a2 := Real.log (10 / 3)) (Real.log_nonneg (by norm_num))
    (Real.log_le_log (by norm_num) (by norm_num)) hd
    (fun x _ hx => by
      have := deFacto_logisticDensity_le_log hq (x := x - c)
        (le_abs.2 (Or.inr (by rw [h15] at hx; linarith)))
      linarith)
    (fun x hx1 hx2 => by
      have := deFacto_logisticDensity_ge_log hq (x := x - c)
        (abs_le.2 ⟨by rw [h15] at hx1; linarith, by rw [h10] at hx2; linarith⟩)
      linarith)
    (fun x hx => by
      have := deFacto_logisticDensity_le_log hq (x := x - c)
        (le_abs.2 (Or.inl (by rw [h10] at hx; linarith)))
      linarith)
    (by
      simp only [hg]
      rw [h0, h10, add_sub_cancel_left, deFacto_logisticF_log (by norm_num),
        deFacto_logisticF_log (by norm_num), ← h10]
      have := institutionsPersist_log_ten_thirds
      norm_num
      linarith) u hu
  simp only [hg, mul_zero, sub_zero] at key
  linarith

/-- The logistic shifted by `c` is `1/4`-Lipschitz. -/
theorem deFacto_logistic_shift_lipschitz (c y z : ℝ) (hzy : z ≤ y) :
    deFacto_logisticF (y - c) - deFacto_logisticF (z - c) ≤ 1 / 4 * (y - z) := by
  calc _ ≤ 1 / 4 * ((y - c) - (z - c)) := deFacto_logistic_lipschitz _ _ (by linarith)
    _ = _ := by ring

end ShiftedLogistic

section CornerMPE

/-- Sufficient conditions for a *corner* symmetric MPE with `θ^E_N = θ^C_N = θ^C_D = 0` and
`θ^E_D = (x_D + η)/(φ^E_D M)` (Acemoglu, Section 23.5.1, MS pp. 1074–1077). In democracy: the
FOC (23.55) at `x_D` on the decreasing branch, with marginal benefit at least one at the
deviation point `x_D − φ^E_D θ^E_D = φ^E_D(M − 1)θ^E_D − η`. In nondemocracy: the global
no-investment condition `(F(φ^E_N t) − F(0)) B ≤ t`. `B = ΔR + βΔV^E` solves the fixed point
with `ΔV^E = θ^E_D + (p_N − p_D) B`; the citizens' condition is as in
`institutionsPersist_mpe_of_foc`. Every action is checked against all deviations `t ≥ 0`. -/
theorem institutionsPersist_corner_mpe (E : PersistenceEconomy) {xD B BC fbar ωlo ωs : ℝ}
    (hshape : deFacto_ShapeAssumptions E.F E.f ωlo ωs)
    (hβ1 : E.β < 1) (hM : 1 ≤ E.M) (hφD : 0 < E.φED)
    (hφCN : 0 ≤ E.φCN) (hφCD : 0 ≤ E.φCD) (hxD : -E.η ≤ xD)
    (hdev : ωlo < xD - (xD + E.η) / E.M)
    (hfocD : E.φED * E.f xD * B = 1) (hbrD : ωs ≤ xD)
    (hdevD : 1 ≤ E.φED * E.f (xD - (xD + E.η) / E.M) * B)
    (hN : ∀ t, 0 ≤ t → (E.F (E.φEN * t) - E.F 0) * B ≤ t)
    (hBfix : B = (E.Re - E.Rc) + E.β * ((xD + E.η) / (E.φED * E.M) + (E.F 0 - E.F xD) * B))
    (hBC : BC * (1 - E.β * (E.F 0 - E.F xD)) = E.wc - E.we) (hBC0 : 0 ≤ BC)
    (hlip : ∀ y z, z ≤ y → E.F y - E.F z ≤ fbar * (y - z))
    (hcitN : E.φCN * fbar * BC ≤ 1) (hcitD : E.φCD * fbar * BC ≤ 1) :
    ∃ VN VD UN UD, IsSymmetricMPEWith E 0 ((xD + E.η) / (E.φED * E.M)) 0 0 VN VD UN UD ∧
      VN - VD = (xD + E.η) / (E.φED * E.M) + (E.F 0 - E.F xD) * B ∧
      UD - UN = (E.F 0 - E.F xD) * BC := by
  obtain ⟨hF, hfpos, -, -, hmono, hanti, -⟩ := hshape
  have hM0 : 0 < E.M := by linarith
  have hdevle : xD - (xD + E.η) / E.M ≤ xD := by
    have : 0 ≤ (xD + E.η) / E.M := div_nonneg (by linarith) hM0.le
    linarith
  obtain ⟨θD, hθD⟩ : ∃ v, v = (xD + E.η) / (E.φED * E.M) := ⟨_, rfl⟩
  obtain ⟨pN, hpN⟩ : ∃ v, v = E.F 0 := ⟨_, rfl⟩
  obtain ⟨pD, hpD⟩ : ∃ v, v = E.F xD := ⟨_, rfl⟩
  obtain ⟨ΔV, hΔV⟩ : ∃ v, v = θD + (pN - pD) * B := ⟨_, rfl⟩
  have hβ1' : 0 < 1 - E.β := by linarith
  obtain ⟨VD, hVDdef⟩ : ∃ v, v = (-θD + pD * E.Re + (1 - pD) * E.Rc + E.β * pD * ΔV) / (1 - E.β) :=
    ⟨_, rfl⟩
  obtain ⟨VN, hVNdef⟩ : ∃ v, v = VD + ΔV := ⟨_, rfl⟩
  obtain ⟨UD, hUDdef⟩ : ∃ v, v = (E.wc - pD * BC) / (1 - E.β) := ⟨_, rfl⟩
  obtain ⟨UN, hUNdef⟩ : ∃ v, v = UD - (pN - pD) * BC := ⟨_, rfl⟩
  rw [← hθD, ← hpN, ← hpD]
  rw [← hθD, ← hpN, ← hpD, ← hΔV] at hBfix
  rw [← hpN, ← hpD] at hBC
  simp only [← hpN] at hN
  have hVD1 : (1 - E.β) * VD = -θD + pD * E.Re + (1 - pD) * E.Rc + E.β * pD * ΔV := by
    rw [hVDdef]; field_simp
  have hUD1 : (1 - E.β) * UD = E.wc - pD * BC := by rw [hUDdef]; field_simp
  have hθD0 : 0 ≤ θD := by rw [hθD]; exact div_nonneg (by linarith) (by positivity)
  have hselfD : E.φED * E.M * θD - E.η = xD := by rw [hθD]; field_simp; ring
  have hdevpt : E.φED * ((E.M - 1) * θD) - E.η = xD - (xD + E.η) / E.M := by
    rw [hθD]; field_simp; ring
  have hBpos : 0 < B := by
    by_contra hneg
    have : E.φED * E.f xD * B ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hφD (hfpos xD (by linarith))).le (not_lt.1 hneg)
    linarith
  have hB : (E.Re + E.β * VN) - (E.Rc + E.β * VD) = B := by
    rw [hVNdef]; linear_combination -hBfix
  -- elite, state N (corner)
  have hxtN : ∀ t, deFacto_eliteIndexN E 0 0 t = E.φEN * t := fun t => by
    unfold deFacto_eliteIndexN; ring
  have hVNeq : VN = deFacto_stagePayoff E.F (deFacto_eliteIndexN E 0 0 0) 0
      (E.Re + E.β * VN) (E.Rc + E.β * VD) := by
    rw [hxtN, mul_zero]; unfold deFacto_stagePayoff; rw [← hpN]
    linear_combination (1 - E.β * pN) * hVNdef + hVD1 + hΔV + (pN - pD) * hBfix
  have hoEN : ∀ t, 0 ≤ t → deFacto_stagePayoff E.F (deFacto_eliteIndexN E 0 0 t) t
      (E.Re + E.β * VN) (E.Rc + E.β * VD) ≤ VN := fun t ht => by
    have hv := hVNeq
    rw [hxtN, mul_zero, deFacto_stagePayoff_eq, hB, ← hpN] at hv
    rw [hxtN, deFacto_stagePayoff_eq, hB]
    have := hN t ht
    linarith
  -- elite, state D
  have hxD' : ∀ t, deFacto_eliteIndexD E θD 0 t =
      (E.φED * ((E.M - 1) * θD) - E.η) + E.φED * t :=
    fun t => by unfold deFacto_eliteIndexD; ring
  have hxtD : deFacto_eliteIndexD E θD 0 θD = xD := by
    unfold deFacto_eliteIndexD; rw [← hselfD]; ring
  have hVDeq : VD = deFacto_stagePayoff E.F (deFacto_eliteIndexD E θD 0 θD) θD
      (E.Re + E.β * VN) (E.Rc + E.β * VD) := by
    rw [hxtD]; unfold deFacto_stagePayoff; rw [← hpD]
    linear_combination (-E.β * pD) * hVNdef + hVD1
  have hoED := deFacto_elite_global_max hxD' hφD hB hθD0
    (fun y hy => hF y (by rw [hdevpt] at hy; linarith))
    (fun y hy1 hy2 => by
      rw [hxtD] at hy2
      rw [hdevpt] at hy1
      have hm := deFacto_singlePeaked_ge_min hmono hanti hdev hy1 hy2
      have hfy : E.φED * min (E.f (xD - (xD + E.η) / E.M)) (E.f xD) * B ≤ E.φED * E.f y * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hφD.le) hBpos.le
      rcases min_choice (E.f (xD - (xD + E.η) / E.M)) (E.f xD) with hc | hc <;> rw [hc] at hfy <;>
        linarith)
    (fun y hy => by
      rw [hxtD] at hy
      have hfy : E.f y ≤ E.f xD :=
        hanti.antitoneOn (mem_Ici.2 hbrD) (mem_Ici.2 (le_trans hbrD hy)) hy
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfy hφD.le) hBpos.le
      linarith)
  -- citizens
  have hBCeq : (E.wc + E.β * UD) - (E.we + E.β * UN) = BC := by
    rw [hUNdef]; linear_combination -hBC
  have hxCN : ∀ t, deFacto_citizenIndexN E 0 0 t = 0 - E.φCN * t := fun t => by
    unfold deFacto_citizenIndexN; ring
  have hxCD : ∀ t, deFacto_citizenIndexD E θD 0 t = xD - E.φCD * t := fun t => by
    unfold deFacto_citizenIndexD; rw [← hselfD]; ring
  have hUNeq : UN = deFacto_stagePayoff E.F (deFacto_citizenIndexN E 0 0 0) 0
      (E.we + E.β * UN) (E.wc + E.β * UD) := by
    rw [hxCN, mul_zero, sub_zero]; unfold deFacto_stagePayoff; rw [← hpN]
    linear_combination (1 - E.β * pN) * hUNdef + hUD1 - pN * hBC
  have hUDeq : UD = deFacto_stagePayoff E.F (deFacto_citizenIndexD E θD 0 0) 0
      (E.we + E.β * UN) (E.wc + E.β * UD) := by
    rw [hxCD, mul_zero, sub_zero]; unfold deFacto_stagePayoff; rw [← hpD]
    linear_combination (- E.β * pD) * hUNdef + hUD1 - pD * hBC
  have hoCN := deFacto_citizen_global_max (hi := E.we + E.β * UN) (lo := E.wc + E.β * UD)
    hxCN hφCN hBCeq hBC0 hlip hcitN
  have hoCD := deFacto_citizen_global_max (hi := E.we + E.β * UN) (lo := E.wc + E.β * UD)
    hxCD hφCD hBCeq hBC0 hlip hcitD
  refine ⟨VN, VD, UN, UD, ⟨le_rfl, hθD0, le_rfl, le_rfl, hVNeq, hVDeq, hUNeq, hUDeq,
    hoEN, fun t ht => (hoED t ht).trans_eq hVDeq.symm,
    fun t ht => (hoCN t ht).trans_eq hUNeq.symm, fun t ht => (hoCD t ht).trans_eq hUDeq.symm⟩,
    by rw [hVNdef, hΔV]; ring, by rw [hUNdef]; ring⟩

end CornerMPE

section Counterexample10

/-- The counterexample economy for Proposition 23.10: logistic `F` shifted by `log(5/2)` (mode
`log(5/2)`, so `F(0) = 2/7`), `φ^E_N = φ^E_D = φ^C_N = φ^C_D = 1`, `η = log(51/50)`, `M = 50`,
`L = 1000`, `β = 9/10`, `R^e = 77/15 − (9/500) log(17/5)`, `R^c = 0`, `w^e = 1/2`, `w^c = 1`. -/
noncomputable def institutionsPersist_cornerEconomy : PersistenceEconomy where
  F := fun x => deFacto_logisticF (x - Real.log (5 / 2))
  f := fun x => deFacto_logisticDensity (x - Real.log (5 / 2))
  φEN := 1
  φED := 1
  φCN := 1
  φCD := 1
  η := Real.log (51 / 50)
  M := 50
  L := 1000
  β := 9 / 10
  Re := 77 / 15 - 9 / 500 * Real.log (17 / 5)
  Rc := 0
  we := 1 / 2
  wc := 1

/-- Logarithm facts used by the counterexamples. -/
theorem institutionsPersist_corner_logs :
    Real.log (10 / 3) + Real.log (51 / 50) = Real.log (17 / 5) ∧
      Real.log (25 / 8) + Real.log (51 / 50) = Real.log (51 / 16) ∧
      -Real.log (51 / 50) - Real.log (5 / 2) = Real.log (20 / 51) ∧
      Real.log (25 / 8) - Real.log (5 / 2) = Real.log (5 / 4) ∧
      Real.log (10 / 3) - Real.log (5 / 2) = Real.log (4 / 3) ∧
      -2 + Real.log (5 / 2) < -Real.log (51 / 50) ∧ 0 < Real.log (51 / 50) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Real.log_pos (by norm_num)⟩
  · rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  · rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  · rw [← neg_add', ← Real.log_mul (by norm_num) (by norm_num), ← Real.log_inv]; norm_num
  · rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  · rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  · have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 2)
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 51 / 50)
    linarith

/-- Acemoglu, Proposition 23.10, MS p. 1077 (counterexample for `M > 1`): in the corner economy
the shape assumptions hold with mode `log(5/2)` and `ω̲ = log(5/2) − 2 < −η`, Condition 23.3
holds, `φ^E_N = φ^E_D`, the citizens' global no-investment condition holds, and there is a
symmetric MPE with `θ^C = 0`, `θ^E_N = 0`, `θ^E_D > 0`, `ΔV^E < 0`, `p_N = 2/7`, `p_D = 4/7`. -/
theorem proposition_23_10_corner_instance :
    let E := institutionsPersist_cornerEconomy
    deFacto_ShapeAssumptions E.F E.f (-2 + Real.log (5 / 2)) (0 + Real.log (5 / 2)) ∧
    -2 + Real.log (5 / 2) < -E.η ∧ 0 < E.η ∧ E.φEN = E.φED ∧
    (1 < E.φEN * E.f 0 * (E.Re - E.Rc) ∧ 1 < E.φED * E.f (-E.η) * (E.Re - E.Rc)) ∧
    (∀ y z, z ≤ y → E.F y - E.F z ≤ 1 / 4 * (y - z)) ∧
    E.φCN * (1 / 4) * (E.wc - E.we) ≤ 1 ∧ E.φCD * (1 / 4) * (E.wc - E.we) ≤ 1 ∧
    ∃ θED VN VD UN UD, IsSymmetricMPEWith E 0 θED 0 0 VN VD UN UD ∧ 0 < θED ∧ VN - VD < 0 ∧
      E.F (E.φEN * E.M * 0) = 2 / 7 ∧ E.F (E.φED * E.M * θED - E.η) = 4 / 7 := by
  intro E
  obtain ⟨hs1, -, hs3, -, hs5, hωη, hη⟩ := institutionsPersist_corner_logs
  obtain ⟨-, -, h0⟩ := institutionsPersist_log_split
  have hl17 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 17 / 5)
  have hl17p : 0 < Real.log (17 / 5) := Real.log_pos (by norm_num)
  have hl43 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
  have hF0 : E.F 0 = 2 / 7 := by
    simp only [E, institutionsPersist_cornerEconomy]
    rw [h0, deFacto_logisticF_log (by norm_num)]; norm_num
  have hFD : E.F (Real.log (10 / 3)) = 4 / 7 := by
    simp only [E, institutionsPersist_cornerEconomy]
    rw [hs5, deFacto_logisticF_log (by norm_num)]; norm_num
  have hf0 : E.f 0 = 10 / 49 := by
    simp only [E, institutionsPersist_cornerEconomy]
    rw [h0, deFacto_logisticDensity_log (by norm_num)]; norm_num
  have hfη : E.f (-E.η) = 1020 / 5041 := by
    simp only [E, institutionsPersist_cornerEconomy]
    rw [hs3, deFacto_logisticDensity_log (by norm_num)]; norm_num
  have hfD : E.f (Real.log (10 / 3)) = 12 / 49 := by
    simp only [E, institutionsPersist_cornerEconomy]
    rw [hs5, deFacto_logisticDensity_log (by norm_num)]; norm_num
  have hshape : deFacto_ShapeAssumptions E.F E.f (-2 + Real.log (5 / 2)) (0 + Real.log (5 / 2)) :=
    deFacto_shape_shift (Real.log (5 / 2)) (deFacto_logistic_shape (-2))
  have hlip : ∀ y z, z ≤ y → E.F y - E.F z ≤ 1 / 4 * (y - z) :=
    fun y z h => deFacto_logistic_shift_lipschitz _ y z h
  have hR : E.Re - E.Rc = 77 / 15 - 9 / 500 * Real.log (17 / 5) := by
    simp only [E, institutionsPersist_cornerEconomy, sub_zero]
  have hdevpt : Real.log (10 / 3) - (Real.log (10 / 3) + E.η) / E.M - Real.log (5 / 2) =
      Real.log (4 / 3) - Real.log (17 / 5) / 50 := by
    simp only [E, institutionsPersist_cornerEconomy]; rw [hs1, ← hs5]; ring
  obtain ⟨VN, VD, UN, UD, hmpe, hdV, -⟩ := institutionsPersist_corner_mpe E
    (xD := Real.log (10 / 3)) (B := 49 / 12) (BC := 35 / 88) (fbar := 1 / 4) hshape
    (by norm_num [E, institutionsPersist_cornerEconomy])
    (by norm_num [E, institutionsPersist_cornerEconomy])
    (by norm_num [E, institutionsPersist_cornerEconomy])
    (by norm_num [E, institutionsPersist_cornerEconomy])
    (by norm_num [E, institutionsPersist_cornerEconomy])
    (by simp only [E, institutionsPersist_cornerEconomy]
        have := Real.log_pos (by norm_num : (1 : ℝ) < 10 / 3); linarith)
    (by
      have h1 : Real.log (10 / 3) - (Real.log (10 / 3) + E.η) / E.M =
          Real.log (10 / 3) - Real.log (17 / 5) / 50 := by
        simp only [E, institutionsPersist_cornerEconomy]; rw [hs1]
      rw [h1]
      have h2 : Real.log (5 / 2) ≤ Real.log (10 / 3) := Real.log_le_log (by norm_num) (by norm_num)
      linarith)
    (by simp only [E, institutionsPersist_cornerEconomy] at hfD ⊢; rw [hfD]; norm_num)
    (by rw [zero_add]; exact Real.log_le_log (by norm_num) (by norm_num))
    (by
      have hge := deFacto_logisticDensity_ge_log (by norm_num : (1 : ℝ) ≤ 4 / 3)
        (x := Real.log (4 / 3) - Real.log (17 / 5) / 50)
        (abs_le.2 ⟨by linarith, by linarith⟩)
      rw [deFacto_logisticDensity_log (by norm_num)] at hge
      have : E.f (Real.log (10 / 3) - (Real.log (10 / 3) + E.η) / E.M) =
          deFacto_logisticDensity (Real.log (4 / 3) - Real.log (17 / 5) / 50) := by
        rw [← hdevpt]; rfl
      rw [this]
      simp only [E, institutionsPersist_cornerEconomy]
      norm_num at hge ⊢
      linarith)
    (fun t ht => by
      have := institutionsPersist_cornerF_secant t ht
      simp only [E, institutionsPersist_cornerEconomy, one_mul]
      linarith)
    (by
      rw [hF0, hFD, hR]
      simp only [E, institutionsPersist_cornerEconomy]
      rw [hs1]; ring)
    (by rw [hF0, hFD]; norm_num [E, institutionsPersist_cornerEconomy])
    (by norm_num) hlip
    (by norm_num [E, institutionsPersist_cornerEconomy])
    (by norm_num [E, institutionsPersist_cornerEconomy])
  refine ⟨hshape, by simpa [E, institutionsPersist_cornerEconomy] using hωη,
    by simpa [E, institutionsPersist_cornerEconomy] using hη,
    by simp [E, institutionsPersist_cornerEconomy], ⟨?_, ?_⟩, hlip,
    by norm_num [E, institutionsPersist_cornerEconomy],
    by norm_num [E, institutionsPersist_cornerEconomy], _, VN, VD, UN, UD, hmpe, ?_, ?_, ?_, ?_⟩
  · rw [hf0, hR]; simp only [E, institutionsPersist_cornerEconomy]; nlinarith
  · rw [hfη, hR]; simp only [E, institutionsPersist_cornerEconomy]; nlinarith
  · simp only [E, institutionsPersist_cornerEconomy]; rw [hs1]; positivity
  · rw [hdV, hF0, hFD]; simp only [E, institutionsPersist_cornerEconomy]; rw [hs1]; nlinarith
  · rw [mul_zero]; exact hF0
  · have : E.φED * E.M * ((Real.log (10 / 3) + E.η) / (E.φED * E.M)) - E.η =
        Real.log (10 / 3) := by
      simp only [E, institutionsPersist_cornerEconomy]; field_simp; ring
    rw [this, hFD]

/-- Acemoglu, Proposition 23.10, MS p. 1077, as printed (restricted to MPE with `θ^C = 0`, and
with the citizens' global no-investment condition standing in for `L ≫ M`): "in any symmetric
MPE `p_D = p_N`" is false. Counterexample: `proposition_23_10_corner_instance`, where
`p_N = 2/7` and `p_D = 4/7`. -/
theorem proposition_23_10_printed_false :
    ¬ ∀ (E : PersistenceEconomy) (ωlo ωs fbar θEN θED VN VD UN UD : ℝ),
      deFacto_ShapeAssumptions E.F E.f ωlo ωs → E.φEN = E.φED → ωlo < -E.η → 0 < E.η →
      1 ≤ E.M → 0 < E.φEN → 0 ≤ E.β → E.β < 1 → 0 < E.Re - E.Rc → E.we ≤ E.wc →
      1 < E.φEN * E.f 0 * (E.Re - E.Rc) → 1 < E.φED * E.f (-E.η) * (E.Re - E.Rc) →
      (∀ y z, z ≤ y → E.F y - E.F z ≤ fbar * (y - z)) →
      E.φCN * fbar * (E.wc - E.we) ≤ 1 → E.φCD * fbar * (E.wc - E.we) ≤ 1 →
      IsSymmetricMPEWith E θEN θED 0 0 VN VD UN UD →
      E.F (E.φEN * E.M * θEN) = E.F (E.φED * E.M * θED - E.η) := by
  intro h
  obtain ⟨hshape, hωη, hη, hφ, ⟨hc1, hc2⟩, hlip, hcit1, hcit2, θED, VN, VD, UN, UD, hmpe, -, -,
    hpN, hpD⟩ := proposition_23_10_corner_instance
  have hl17 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 17 / 5)
  have := h _ _ _ _ 0 θED VN VD UN UD hshape hφ hωη hη
    (by norm_num [institutionsPersist_cornerEconomy])
    (by norm_num [institutionsPersist_cornerEconomy])
    (by norm_num [institutionsPersist_cornerEconomy])
    (by norm_num [institutionsPersist_cornerEconomy])
    (by simp only [institutionsPersist_cornerEconomy]; linarith)
    (by norm_num [institutionsPersist_cornerEconomy]) hc1 hc2 hlip hcit1 hcit2 hmpe
  rw [hpN, hpD] at this
  norm_num at this

/-- Acemoglu, Proposition 23.10, MS p. 1077, as printed: "there exists a unique symmetric MPE"
is false. The corner economy has the corner MPE (`θ^E_N = 0`) and the interior MPE of
`proposition_23_10_exists` (`θ^E_N > 0`, `p_D = p_N`), both with `θ^C = 0`. -/
theorem proposition_23_10_printed_not_unique :
    let E := institutionsPersist_cornerEconomy
    ∃ θEN θED VN VD UN UD θEN' θED' VN' VD' UN' UD',
      IsSymmetricMPEWith E θEN θED 0 0 VN VD UN UD ∧
      IsSymmetricMPEWith E θEN' θED' 0 0 VN' VD' UN' UD' ∧ θEN ≠ θEN' ∧
      E.F (E.φEN * E.M * θEN) ≠ E.F (E.φED * E.M * θED - E.η) ∧
      E.F (E.φEN * E.M * θEN') = E.F (E.φED * E.M * θED' - E.η) := by
  intro E
  obtain ⟨hshape, hωη, hη, hφ, ⟨hc1, hc2⟩, hlip, hcit1, hcit2, θED, VN, VD, UN, UD, hmpe, -, -,
    hpN, hpD⟩ := proposition_23_10_corner_instance
  have hl17 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 17 / 5)
  obtain ⟨θEN', θED', VN', VD', UN', UD', hmpe', hpos', hθ', -, -⟩ :=
    proposition_23_10_exists E hshape hφ
      (by norm_num [E, institutionsPersist_cornerEconomy])
      (by norm_num [E, institutionsPersist_cornerEconomy])
      (by norm_num [E, institutionsPersist_cornerEconomy])
      (by norm_num [E, institutionsPersist_cornerEconomy])
      (by norm_num [E, institutionsPersist_cornerEconomy])
      (by norm_num [E, institutionsPersist_cornerEconomy]) hη hωη
      (by simp only [E, institutionsPersist_cornerEconomy]; linarith)
      (by norm_num [E, institutionsPersist_cornerEconomy]) hc1 hc2 hlip hcit1 hcit2
  refine ⟨0, θED, VN, VD, UN, UD, θEN', θED', VN', VD', UN', UD', hmpe, hmpe', hpos'.ne,
    by rw [hpN, hpD]; norm_num, ?_⟩
  rw [hθ', ← hφ]
  congr 1
  simp only [E, institutionsPersist_cornerEconomy]
  ring

end Counterexample10

section Counterexample11

/-- The counterexample economy for Proposition 23.11: as `institutionsPersist_cornerEconomy`
but `φ^E_N = 245/243 > φ^E_D = 1` and `R^e = 7047/1400 − (9/500) log(51/16)`. -/
noncomputable def institutionsPersist_cornerSwitchingEconomy : PersistenceEconomy where
  F := fun x => deFacto_logisticF (x - Real.log (5 / 2))
  f := fun x => deFacto_logisticDensity (x - Real.log (5 / 2))
  φEN := 245 / 243
  φED := 1
  φCN := 1
  φCD := 1
  η := Real.log (51 / 50)
  M := 50
  L := 1000
  β := 9 / 10
  Re := 7047 / 1400 - 9 / 500 * Real.log (51 / 16)
  Rc := 0
  we := 1 / 2
  wc := 1

/-- Acemoglu, Proposition 23.11, MS p. 1079 (counterexample for `M > 1`): with
`φ^E_N = 245/243 > φ^E_D = 1`, the shape assumptions and Condition 23.3 hold, and there is a
symmetric MPE with `θ^C = 0`, `θ^E_N = 0`, `θ^E_D > 0`, `ΔV^E < 0`, `p_N = 2/7 < p_D = 5/9`. -/
theorem proposition_23_11_corner_instance :
    let E := institutionsPersist_cornerSwitchingEconomy
    deFacto_ShapeAssumptions E.F E.f (-2 + Real.log (5 / 2)) (0 + Real.log (5 / 2)) ∧
    -2 + Real.log (5 / 2) < -E.η ∧ 0 < E.η ∧ E.φED < E.φEN ∧
    (1 < E.φEN * E.f 0 * (E.Re - E.Rc) ∧ 1 < E.φED * E.f (-E.η) * (E.Re - E.Rc)) ∧
    (∀ y z, z ≤ y → E.F y - E.F z ≤ 1 / 4 * (y - z)) ∧
    E.φCN * (1 / 4) * (E.wc - E.we) ≤ 1 ∧ E.φCD * (1 / 4) * (E.wc - E.we) ≤ 1 ∧
    ∃ θED VN VD UN UD, IsSymmetricMPEWith E 0 θED 0 0 VN VD UN UD ∧ 0 < θED ∧ VN - VD < 0 ∧
      E.F (E.φEN * E.M * 0) = 2 / 7 ∧ E.F (E.φED * E.M * θED - E.η) = 5 / 9 := by
  intro E
  obtain ⟨-, hs2, hs3, hs4, -, hωη, hη⟩ := institutionsPersist_corner_logs
  obtain ⟨-, -, h0⟩ := institutionsPersist_log_split
  have hl51 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 51 / 16)
  have hl51p : 0 < Real.log (51 / 16) := Real.log_pos (by norm_num)
  have hl54 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
  have hF0 : E.F 0 = 2 / 7 := by
    simp only [E, institutionsPersist_cornerSwitchingEconomy]
    rw [h0, deFacto_logisticF_log (by norm_num)]; norm_num
  have hFD : E.F (Real.log (25 / 8)) = 5 / 9 := by
    simp only [E, institutionsPersist_cornerSwitchingEconomy]
    rw [hs4, deFacto_logisticF_log (by norm_num)]; norm_num
  have hf0 : E.f 0 = 10 / 49 := by
    simp only [E, institutionsPersist_cornerSwitchingEconomy]
    rw [h0, deFacto_logisticDensity_log (by norm_num)]; norm_num
  have hfη : E.f (-E.η) = 1020 / 5041 := by
    simp only [E, institutionsPersist_cornerSwitchingEconomy]
    rw [hs3, deFacto_logisticDensity_log (by norm_num)]; norm_num
  have hfD : E.f (Real.log (25 / 8)) = 20 / 81 := by
    simp only [E, institutionsPersist_cornerSwitchingEconomy]
    rw [hs4, deFacto_logisticDensity_log (by norm_num)]; norm_num
  have hshape : deFacto_ShapeAssumptions E.F E.f (-2 + Real.log (5 / 2)) (0 + Real.log (5 / 2)) :=
    deFacto_shape_shift (Real.log (5 / 2)) (deFacto_logistic_shape (-2))
  have hlip : ∀ y z, z ≤ y → E.F y - E.F z ≤ 1 / 4 * (y - z) :=
    fun y z h => deFacto_logistic_shift_lipschitz _ y z h
  have hR : E.Re - E.Rc = 7047 / 1400 - 9 / 500 * Real.log (51 / 16) := by
    simp only [E, institutionsPersist_cornerSwitchingEconomy, sub_zero]
  have hdevpt : Real.log (25 / 8) - (Real.log (25 / 8) + E.η) / E.M - Real.log (5 / 2) =
      Real.log (5 / 4) - Real.log (51 / 16) / 50 := by
    simp only [E, institutionsPersist_cornerSwitchingEconomy]; rw [hs2, ← hs4]; ring
  obtain ⟨VN, VD, UN, UD, hmpe, hdV, -⟩ := institutionsPersist_corner_mpe E
    (xD := Real.log (25 / 8)) (B := 81 / 20) (BC := 35 / 87) (fbar := 1 / 4) hshape
    (by norm_num [E, institutionsPersist_cornerSwitchingEconomy])
    (by norm_num [E, institutionsPersist_cornerSwitchingEconomy])
    (by norm_num [E, institutionsPersist_cornerSwitchingEconomy])
    (by norm_num [E, institutionsPersist_cornerSwitchingEconomy])
    (by norm_num [E, institutionsPersist_cornerSwitchingEconomy])
    (by simp only [E, institutionsPersist_cornerSwitchingEconomy]
        have := Real.log_pos (by norm_num : (1 : ℝ) < 25 / 8); linarith)
    (by
      have h1 : Real.log (25 / 8) - (Real.log (25 / 8) + E.η) / E.M =
          Real.log (25 / 8) - Real.log (51 / 16) / 50 := by
        simp only [E, institutionsPersist_cornerSwitchingEconomy]; rw [hs2]
      rw [h1]
      have h2 : Real.log (5 / 2) ≤ Real.log (25 / 8) := Real.log_le_log (by norm_num) (by norm_num)
      linarith)
    (by simp only [E, institutionsPersist_cornerSwitchingEconomy] at hfD ⊢; rw [hfD]; norm_num)
    (by rw [zero_add]; exact Real.log_le_log (by norm_num) (by norm_num))
    (by
      have hge := deFacto_logisticDensity_ge_log (by norm_num : (1 : ℝ) ≤ 5 / 4)
        (x := Real.log (5 / 4) - Real.log (51 / 16) / 50)
        (abs_le.2 ⟨by linarith, by linarith⟩)
      rw [deFacto_logisticDensity_log (by norm_num)] at hge
      have : E.f (Real.log (25 / 8) - (Real.log (25 / 8) + E.η) / E.M) =
          deFacto_logisticDensity (Real.log (5 / 4) - Real.log (51 / 16) / 50) := by
        rw [← hdevpt]; rfl
      rw [this]
      simp only [E, institutionsPersist_cornerSwitchingEconomy]
      norm_num at hge ⊢
      linarith)
    (fun t ht => by
      have := institutionsPersist_cornerF_secant (245 / 243 * t) (by positivity)
      simp only [E, institutionsPersist_cornerSwitchingEconomy]
      linarith)
    (by
      rw [hF0, hFD, hR]
      simp only [E, institutionsPersist_cornerSwitchingEconomy]
      rw [hs2]; ring)
    (by rw [hF0, hFD]; norm_num [E, institutionsPersist_cornerSwitchingEconomy])
    (by norm_num) hlip
    (by norm_num [E, institutionsPersist_cornerSwitchingEconomy])
    (by norm_num [E, institutionsPersist_cornerSwitchingEconomy])
  refine ⟨hshape, by simpa [E, institutionsPersist_cornerSwitchingEconomy] using hωη,
    by simpa [E, institutionsPersist_cornerSwitchingEconomy] using hη,
    by norm_num [E, institutionsPersist_cornerSwitchingEconomy], ⟨?_, ?_⟩, hlip,
    by norm_num [E, institutionsPersist_cornerSwitchingEconomy],
    by norm_num [E, institutionsPersist_cornerSwitchingEconomy], _, VN, VD, UN, UD, hmpe,
    ?_, ?_, ?_, ?_⟩
  · rw [hf0, hR]; simp only [E, institutionsPersist_cornerSwitchingEconomy]; nlinarith
  · rw [hfη, hR]; simp only [E, institutionsPersist_cornerSwitchingEconomy]; nlinarith
  · simp only [E, institutionsPersist_cornerSwitchingEconomy]; rw [hs2]; positivity
  · rw [hdV, hF0, hFD]; simp only [E, institutionsPersist_cornerSwitchingEconomy]; rw [hs2]
    nlinarith
  · rw [mul_zero]; exact hF0
  · have : E.φED * E.M * ((Real.log (25 / 8) + E.η) / (E.φED * E.M)) - E.η =
        Real.log (25 / 8) := by
      simp only [E, institutionsPersist_cornerSwitchingEconomy]; field_simp; ring
    rw [this, hFD]

/-- Acemoglu, Proposition 23.11, MS p. 1079, as printed (restricted to MPE with `θ^C = 0`, the
citizens' global condition standing in for `L ≫ M`): "if `φ^E_N > φ^E_D` then `p_D < p_N` in
any symmetric MPE" is false. Counterexample: `proposition_23_11_corner_instance`
(`p_D = 5/9 > p_N = 2/7`). -/
theorem proposition_23_11_printed_false :
    ¬ ∀ (E : PersistenceEconomy) (ωlo ωs fbar θEN θED VN VD UN UD : ℝ),
      deFacto_ShapeAssumptions E.F E.f ωlo ωs → E.φED < E.φEN → ωlo < -E.η → 0 < E.η →
      1 ≤ E.M → 0 < E.φED → 0 ≤ E.β → E.β < 1 → 0 < E.Re - E.Rc → E.we ≤ E.wc →
      1 < E.φEN * E.f 0 * (E.Re - E.Rc) → 1 < E.φED * E.f (-E.η) * (E.Re - E.Rc) →
      (∀ y z, z ≤ y → E.F y - E.F z ≤ fbar * (y - z)) →
      E.φCN * fbar * (E.wc - E.we) ≤ 1 → E.φCD * fbar * (E.wc - E.we) ≤ 1 →
      IsSymmetricMPEWith E θEN θED 0 0 VN VD UN UD →
      E.F (E.φED * E.M * θED - E.η) < E.F (E.φEN * E.M * θEN) := by
  intro h
  obtain ⟨hshape, hωη, hη, hφ, ⟨hc1, hc2⟩, hlip, hcit1, hcit2, θED, VN, VD, UN, UD, hmpe, -, -,
    hpN, hpD⟩ := proposition_23_11_corner_instance
  have hl51 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 51 / 16)
  have := h _ _ _ _ 0 θED VN VD UN UD hshape hφ hωη hη
    (by norm_num [institutionsPersist_cornerSwitchingEconomy])
    (by norm_num [institutionsPersist_cornerSwitchingEconomy])
    (by norm_num [institutionsPersist_cornerSwitchingEconomy])
    (by norm_num [institutionsPersist_cornerSwitchingEconomy])
    (by simp only [institutionsPersist_cornerSwitchingEconomy]; linarith)
    (by norm_num [institutionsPersist_cornerSwitchingEconomy]) hc1 hc2 hlip hcit1 hcit2 hmpe
  rw [hpN, hpD] at this
  norm_num at this

end Counterexample11

end Acemoglu.PoliticalInstitutions
