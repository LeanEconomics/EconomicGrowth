/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

/-! # Inappropriate technologies and the dual economy (Acemoglu, §21.3.3, MS pp. 874–876;
Exercise 21.6)

Technology `h ∈ [0, h̄]` is Leontief: it produces `A_h` per unskilled worker and needs `h` skilled
workers per unskilled worker. The allocation problem (21.30) is posed over finite measures `μ` on
`[0, h̄]` (an allocation `L(h)` of unskilled workers that may put point masses on technologies),
with `μ([0,h̄]) = L` and `∫ h dμ = H`. Over densities the supremum is in general not attained
(`section_21_3_3_density_lt`).

* Feasibility and optimality: `dualEconomyFeasible`, `dualEconomyOptimal`; first-order
  conditions (21.31): `dualEconomyKKT`.
* (21.31) is sufficient (weak duality): `equation_21_31_weak_duality`, `equation_21_31_sufficient`;
  complementary slackness: `equation_21_31_support`, `equation_21_31_support_of_optimal`.
* The two-point (dual-economy) allocation `(L − H/h̄)δ₀ + (H/h̄)δ_{h̄}`: `dualEconomyTwoPoint`,
  `section_21_3_3_twoPoint_feasible`, `section_21_3_3_twoPoint_value`. It is optimal **iff** the
  chord condition `A_h ≤ A_0 + (h/h̄)(A_{h̄} − A_0)` holds (`section_21_3_3_twoPoint_optimal_iff`);
  the printed "if `A_{h̄}` is sufficiently high and `A_0 > 0`" is refuted by
  `section_21_3_3_printed_false`.
* Densities never attain the optimum under the strict chord condition:
  `section_21_3_3_density_lt`, `section_21_3_3_density_not_attained`.
* Exercise 21.6: (1) supporting prices `exercise_21_6_1`; (2) the multipliers of the two-point
  solution `exercise_21_6_2`; (3) sufficient conditions `exercise_21_6_3`,
  `exercise_21_6_3_convex`; (4) `exercise_21_6_4` (no worker at `h̄` although `A_{h̄}` is the
  highest); (5) three technologies with ties `exercise_21_6_5`, and only with ties
  (`equation_21_31_support`).
-/

namespace Acemoglu.DevelopmentTraps

open Set Filter Topology MeasureTheory

section InappropriateTechnology

/-- Acemoglu, (21.30), MS p. 875: `μ` is a feasible allocation of the `L` unskilled workers over
technologies `[0, h̄]` using exactly `H` skilled workers. -/
def dualEconomyFeasible (hbar L H : ℝ) (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧ μ (Icc 0 hbar)ᶜ = 0 ∧ μ.real univ = L ∧
    Integrable (fun h : ℝ => h) μ ∧ ∫ h, h ∂μ = H

/-- Acemoglu, (21.30), MS p. 875: `μ` maximises output `∫ A_h dμ` among feasible allocations. -/
def dualEconomyOptimal (A : ℝ → ℝ) (hbar L H : ℝ) (μ : Measure ℝ) : Prop :=
  dualEconomyFeasible hbar L H μ ∧ Integrable A μ ∧
    ∀ ν, dualEconomyFeasible hbar L H ν → Integrable A ν → ∫ h, A h ∂ν ≤ ∫ h, A h ∂μ

/-- Acemoglu, (21.31), MS p. 875: `A_h ≤ λ_L + h λ_H` for all `h ∈ [0, h̄]`. -/
def dualEconomyKKT (A : ℝ → ℝ) (hbar lamL lamH : ℝ) : Prop :=
  ∀ h ∈ Icc 0 hbar, A h ≤ lamL + lamH * h

/-- The chord condition: `A` lies below the chord joining `(0, A_0)` and `(h̄, A_{h̄})`. -/
def dualEconomyChord (A : ℝ → ℝ) (hbar : ℝ) : Prop :=
  ∀ h ∈ Icc 0 hbar, A h ≤ A 0 + h / hbar * (A hbar - A 0)

/-- An atom of mass `w` at technology `x`. -/
noncomputable def dualEconomyAtom (w x : ℝ) : Measure ℝ := ENNReal.ofReal w • Measure.dirac x

/-- Acemoglu, §21.3.3, MS p. 875: the dual-economy allocation, `H/h̄` unskilled workers at `h̄`
with all skilled workers, the remaining `L − H/h̄` at `h = 0`. -/
noncomputable def dualEconomyTwoPoint (hbar L H : ℝ) : Measure ℝ :=
  dualEconomyAtom (L - H / hbar) 0 + dualEconomyAtom (H / hbar) hbar

theorem dualEconomyAtom_integrable (w x : ℝ) (f : ℝ → ℝ) : Integrable f (dualEconomyAtom w x) :=
  (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

theorem dualEconomyAtom_integral {w : ℝ} (hw : 0 ≤ w) (x : ℝ) (f : ℝ → ℝ) :
    ∫ h, f h ∂(dualEconomyAtom w x) = w * f x := by
  unfold dualEconomyAtom
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hw, smul_eq_mul]

theorem dualEconomyAtom_compl {hbar w x : ℝ} (hx : x ∈ Icc 0 hbar) :
    dualEconomyAtom w x (Icc 0 hbar)ᶜ = 0 := by
  unfold dualEconomyAtom
  rw [Measure.smul_apply, Measure.dirac_apply' _ isClosed_Icc.measurableSet.compl,
    indicator_of_notMem (by simpa using hx)]
  simp

theorem dualEconomyAtom_isFinite (w x : ℝ) : IsFiniteMeasure (dualEconomyAtom w x) := by
  refine ⟨?_⟩
  unfold dualEconomyAtom
  rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.ofReal_lt_top

/-- A sum of two atoms in `[0, h̄]` with weights `w₁, w₂ ≥ 0` is feasible for `L = w₁ + w₂` and
`H = w₁x₁ + w₂x₂`, with output `w₁A(x₁) + w₂A(x₂)`. -/
theorem dualEconomy_pair {hbar w1 x1 w2 x2 : ℝ} (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (hx1 : x1 ∈ Icc 0 hbar) (hx2 : x2 ∈ Icc 0 hbar) (A : ℝ → ℝ) :
    dualEconomyFeasible hbar (w1 + w2) (w1 * x1 + w2 * x2)
        (dualEconomyAtom w1 x1 + dualEconomyAtom w2 x2) ∧
      Integrable A (dualEconomyAtom w1 x1 + dualEconomyAtom w2 x2) ∧
      ∫ h, A h ∂(dualEconomyAtom w1 x1 + dualEconomyAtom w2 x2) = w1 * A x1 + w2 * A x2 := by
  have hint : ∀ f : ℝ → ℝ, Integrable f (dualEconomyAtom w1 x1 + dualEconomyAtom w2 x2) :=
    fun f => (dualEconomyAtom_integrable _ _ f).add_measure (dualEconomyAtom_integrable _ _ f)
  have hval : ∀ f : ℝ → ℝ,
      ∫ h, f h ∂(dualEconomyAtom w1 x1 + dualEconomyAtom w2 x2) = w1 * f x1 + w2 * f x2 :=
    fun f => by
      rw [integral_add_measure (dualEconomyAtom_integrable _ _ f)
        (dualEconomyAtom_integrable _ _ f), dualEconomyAtom_integral hw1,
        dualEconomyAtom_integral hw2]
  have := dualEconomyAtom_isFinite w1 x1
  have := dualEconomyAtom_isFinite w2 x2
  refine ⟨⟨inferInstance, ?_, ?_, hint _, hval _⟩, hint A, hval A⟩
  · rw [Measure.add_apply, dualEconomyAtom_compl hx1, dualEconomyAtom_compl hx2, add_zero]
  · have := hval (fun _ => 1)
    rw [integral_const, smul_eq_mul, mul_one] at this
    rw [this]; ring

/-- Acemoglu, (21.31), MS p. 875 (sufficiency, weak duality): if `A_h ≤ λ_L + hλ_H` on
`[0, h̄]`, every feasible allocation produces at most `λ_L L + λ_H H`. -/
theorem equation_21_31_weak_duality {A : ℝ → ℝ} {hbar L H lamL lamH : ℝ} {μ : Measure ℝ}
    (hk : dualEconomyKKT A hbar lamL lamH) (hμ : dualEconomyFeasible hbar L H μ)
    (hA : Integrable A μ) : ∫ h, A h ∂μ ≤ lamL * L + lamH * H := by
  obtain ⟨hfin, hc, hL, hid, hH⟩ := hμ
  have hae : ∀ᵐ h ∂μ, h ∈ Icc 0 hbar := ae_iff.mpr hc
  have hline : Integrable (fun h : ℝ => lamL + lamH * h) μ :=
    (integrable_const _).add (hid.const_mul _)
  calc ∫ h, A h ∂μ ≤ ∫ h, (lamL + lamH * h) ∂μ :=
        integral_mono_ae hA hline (hae.mono fun h hh => hk h hh)
    _ = lamL * L + lamH * H := by
        rw [integral_add (integrable_const _) (hid.const_mul _), integral_const,
          integral_const_mul, hL, hH, smul_eq_mul, mul_comm]

/-- Acemoglu, (21.31), MS p. 875: a feasible allocation attaining the dual bound is optimal. -/
theorem equation_21_31_sufficient {A : ℝ → ℝ} {hbar L H lamL lamH : ℝ} {μ : Measure ℝ}
    (hk : dualEconomyKKT A hbar lamL lamH) (hμ : dualEconomyFeasible hbar L H μ)
    (hA : Integrable A μ) (heq : ∫ h, A h ∂μ = lamL * L + lamH * H) :
    dualEconomyOptimal A hbar L H μ :=
  ⟨hμ, hA, fun _ hν hAν => heq ▸ equation_21_31_weak_duality hk hν hAν⟩

/-- Acemoglu, (21.31), MS p. 875 (complementary slackness): an allocation attaining the dual
bound puts no mass on technologies with `A_h < λ_L + hλ_H`. -/
theorem equation_21_31_support {A : ℝ → ℝ} {hbar L H lamL lamH : ℝ} {μ : Measure ℝ}
    (hk : dualEconomyKKT A hbar lamL lamH) (hμ : dualEconomyFeasible hbar L H μ)
    (hA : Integrable A μ) (heq : ∫ h, A h ∂μ = lamL * L + lamH * H) :
    μ {h | A h < lamL + lamH * h} = 0 := by
  obtain ⟨hfin, hc, hL, hid, hH⟩ := hμ
  have hae : ∀ᵐ h ∂μ, h ∈ Icc 0 hbar := ae_iff.mpr hc
  have hline : Integrable (fun h : ℝ => lamL + lamH * h) μ :=
    (integrable_const _).add (hid.const_mul _)
  have hf : Integrable (fun h => lamL + lamH * h - A h) μ := hline.sub hA
  have hnn : 0 ≤ᵐ[μ] fun h => lamL + lamH * h - A h :=
    hae.mono fun h hh => sub_nonneg.mpr (hk h hh)
  have hint : ∫ h, (lamL + lamH * h - A h) ∂μ = 0 := by
    rw [integral_sub hline hA, integral_add (integrable_const _) (hid.const_mul _),
      integral_const, integral_const_mul, hL, hH, heq, smul_eq_mul]
    ring
  have hsupp := (integral_pos_iff_support_of_nonneg_ae hnn hf).not.mp (by rw [hint]; simp)
  have h0 : μ (Function.support fun h => lamL + lamH * h - A h) = 0 := by
    simpa using hsupp
  refine measure_mono_null (fun h hh => ?_) h0
  simp only [mem_ofPred_eq] at hh
  simp only [Function.mem_support]
  linarith

/-- Complementary slackness for an optimal allocation when some feasible allocation attains
the dual bound. -/
theorem equation_21_31_support_of_optimal {A : ℝ → ℝ} {hbar L H lamL lamH : ℝ}
    {μ μ0 : Measure ℝ} (hk : dualEconomyKKT A hbar lamL lamH)
    (hopt : dualEconomyOptimal A hbar L H μ)
    (hμ0 : dualEconomyFeasible hbar L H μ0) (hA0 : Integrable A μ0)
    (heq0 : ∫ h, A h ∂μ0 = lamL * L + lamH * H) :
    μ {h | A h < lamL + lamH * h} = 0 := by
  obtain ⟨hμ, hA, hmax⟩ := hopt
  have h1 := hmax μ0 hμ0 hA0
  have h2 := equation_21_31_weak_duality hk hμ hA
  exact equation_21_31_support hk hμ hA (le_antisymm h2 (heq0 ▸ h1))

/-- Acemoglu, §21.3.3, MS p. 875: the two-point allocation is feasible when `0 ≤ H ≤ h̄L`. -/
theorem section_21_3_3_twoPoint_feasible {hbar L H : ℝ} (hh : 0 < hbar) (hH : 0 ≤ H)
    (hHL : H ≤ L * hbar) : dualEconomyFeasible hbar L H (dualEconomyTwoPoint hbar L H) := by
  have hw1 : 0 ≤ L - H / hbar := by rw [sub_nonneg, div_le_iff₀ hh]; exact hHL
  have := (dualEconomy_pair (A := fun _ => 0) hw1 (div_nonneg hH hh.le)
    ⟨le_rfl, hh.le⟩ ⟨hh.le, le_rfl⟩).1
  rw [show L - H / hbar + H / hbar = L by ring,
    show (L - H / hbar) * 0 + H / hbar * hbar = H by rw [mul_zero, zero_add]; field_simp] at this
  exact this

/-- Acemoglu, §21.3.3, MS p. 875: output of the two-point allocation. -/
theorem section_21_3_3_twoPoint_value {A : ℝ → ℝ} {hbar L H : ℝ} (hh : 0 < hbar) (hH : 0 ≤ H)
    (hHL : H ≤ L * hbar) :
    Integrable A (dualEconomyTwoPoint hbar L H) ∧
      ∫ h, A h ∂(dualEconomyTwoPoint hbar L H) = (L - H / hbar) * A 0 + H / hbar * A hbar := by
  have hw1 : 0 ≤ L - H / hbar := by rw [sub_nonneg, div_le_iff₀ hh]; exact hHL
  have := dualEconomy_pair (A := A) hw1 (div_nonneg hH hh.le) ⟨le_rfl, hh.le⟩ ⟨hh.le, le_rfl⟩
  exact ⟨this.2.1, this.2.2⟩

/-- Acemoglu, Exercise 21.6(3), MS p. 917: under the chord condition the two-point (dual-economy)
allocation is optimal, supported by `λ_L = A_0`, `λ_H = (A_{h̄} − A_0)/h̄`. -/
theorem exercise_21_6_3 {A : ℝ → ℝ} {hbar L H : ℝ} (hh : 0 < hbar) (hH : 0 ≤ H)
    (hHL : H ≤ L * hbar) (hc : dualEconomyChord A hbar) :
    dualEconomyOptimal A hbar L H (dualEconomyTwoPoint hbar L H) := by
  obtain ⟨hint, hval⟩ := section_21_3_3_twoPoint_value (A := A) hh hH hHL
  refine equation_21_31_sufficient (lamL := A 0) (lamH := (A hbar - A 0) / hbar) (fun h hm => ?_)
    (section_21_3_3_twoPoint_feasible hh hH hHL) hint ?_
  · have := hc h hm
    calc A h ≤ A 0 + h / hbar * (A hbar - A 0) := this
      _ = A 0 + (A hbar - A 0) / hbar * h := by ring
  · rw [hval]; field_simp; ring

/-- Acemoglu, Exercise 21.6(3), MS p. 917: a convex `A` satisfies the chord condition. -/
theorem exercise_21_6_3_convex {A : ℝ → ℝ} {hbar : ℝ} (hh : 0 < hbar)
    (hA : ConvexOn ℝ (Icc 0 hbar) A) : dualEconomyChord A hbar := by
  intro h hm
  have hb0 : 0 ≤ h / hbar := div_nonneg hm.1 hh.le
  have hb1 : h / hbar ≤ 1 := (div_le_one hh).mpr hm.2
  have := hA.2 (x := 0) (y := hbar) ⟨le_rfl, hh.le⟩ ⟨hh.le, le_rfl⟩ (sub_nonneg.mpr hb1) hb0
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add] at this
  rw [show h / hbar * hbar = h by field_simp] at this
  linarith

/-- Acemoglu, §21.3.3, MS p. 875 (corrected), with Exercise 21.6(2): for `0 < H < h̄L` the
two-point dual-economy allocation is optimal **iff** the chord condition holds. When it fails at
some `h`, mixing in technology `h` raises output. -/
theorem section_21_3_3_twoPoint_optimal_iff {A : ℝ → ℝ} {hbar L H : ℝ} (hh : 0 < hbar)
    (hH : 0 < H) (hHL : H < L * hbar) :
    dualEconomyOptimal A hbar L H (dualEconomyTwoPoint hbar L H) ↔ dualEconomyChord A hbar := by
  refine ⟨fun hopt => ?_, exercise_21_6_3 hh hH.le hHL.le⟩
  obtain ⟨-, -, hmax⟩ := hopt
  obtain ⟨-, hval⟩ := section_21_3_3_twoPoint_value (A := A) hh hH.le hHL.le
  intro h0 hm
  by_contra hcon
  push Not at hcon
  have hL : 0 < L := by
    by_contra h; push Not at h; nlinarith
  have hh0 : 0 < h0 := by
    rcases hm.1.lt_or_eq with h | h
    · exact h
    · subst h; simp at hcon
  have hh1 : h0 < hbar := by
    rcases hm.2.lt_or_eq with h | h
    · exact h
    · subst h; rw [div_self hh.ne'] at hcon; linarith
  set s := (A hbar - A 0) / hbar
  have hcon' : A 0 + s * h0 < A h0 := by
    have : h0 / hbar * (A hbar - A 0) = s * h0 := by simp only [s]; ring
    linarith
  have htwo : ∫ h, A h ∂(dualEconomyTwoPoint hbar L H) = L * A 0 + H * s := by
    rw [hval]; simp only [s]; field_simp; ring
  rcases le_or_gt H (L * h0) with hc | hc
  · -- mean below `h₀`: mix technologies `0` and `h₀`
    have hw1 : 0 ≤ L - H / h0 := by rw [sub_nonneg, div_le_iff₀ hh0]; exact hc
    have hw2 : 0 < H / h0 := div_pos hH hh0
    obtain ⟨hf, hi, hv⟩ := dualEconomy_pair (A := A) hw1 hw2.le ⟨le_rfl, hh.le⟩
      ⟨hh0.le, hh1.le⟩
    rw [show L - H / h0 + H / h0 = L by ring,
      show (L - H / h0) * 0 + H / h0 * h0 = H by rw [mul_zero, zero_add]; field_simp] at hf
    have := hmax _ hf hi
    rw [hv, htwo] at this
    have : H / h0 * (A 0 + s * h0) < H / h0 * A h0 := mul_lt_mul_of_pos_left hcon' hw2
    have e : H / h0 * (s * h0) = H * s := by field_simp
    nlinarith
  · -- mean above `h₀`: mix technologies `h₀` and `h̄`
    have hd : 0 < hbar - h0 := by linarith
    have hw1 : 0 < (L * hbar - H) / (hbar - h0) := div_pos (by linarith) hd
    have hw2 : 0 ≤ (H - L * h0) / (hbar - h0) := div_nonneg (by linarith) hd.le
    obtain ⟨hf, hi, hv⟩ := dualEconomy_pair (A := A) hw1.le hw2 ⟨hh0.le, hh1.le⟩
      ⟨hh.le, le_rfl⟩
    rw [show (L * hbar - H) / (hbar - h0) + (H - L * h0) / (hbar - h0) = L by
        field_simp; ring,
      show (L * hbar - H) / (hbar - h0) * h0 + (H - L * h0) / (hbar - h0) * hbar = H by
        field_simp; ring] at hf
    have := hmax _ hf hi
    rw [hv, htwo] at this
    have h1 := mul_lt_mul_of_pos_left hcon' hw1
    have e : (L * hbar - H) / (hbar - h0) * (A 0 + s * h0) +
        (H - L * h0) / (hbar - h0) * A hbar = L * A 0 + H * s := by
      simp only [s]; field_simp; ring
    linarith

/-- Acemoglu, §21.3.3, MS p. 875: "if `A_{h̄}` is sufficiently high and `A_0 > 0`" the two-point
allocation is optimal — false. With `h̄ = 1`, `L = 1`, `H = 1/2` and the increasing concave
technologies `A_h = 1 + c√h` (`A_0 = 1`), the two-point allocation is not optimal for any
`c > 0`, however high `A_{h̄} = 1 + c`. -/
theorem section_21_3_3_printed_false :
    ¬ ∃ M : ℝ, ∀ c : ℝ, 0 < c → M ≤ 1 + c * Real.sqrt 1 →
      dualEconomyOptimal (fun h => 1 + c * Real.sqrt h) 1 1 (1 / 2)
        (dualEconomyTwoPoint 1 1 (1 / 2)) := by
  rintro ⟨M, hM⟩
  have hc : 0 < |M| + 1 := by positivity
  have hopt := hM (|M| + 1) hc (by rw [Real.sqrt_one]; linarith [le_abs_self M])
  have hchord := (section_21_3_3_twoPoint_optimal_iff (A := fun h => 1 + (|M| + 1) * Real.sqrt h)
    one_pos (by norm_num) (by norm_num)).mp hopt
  have := hchord (1 / 4) ⟨by norm_num, by norm_num⟩
  have hs : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [hs, Real.sqrt_one, Real.sqrt_zero, mul_zero, add_zero, div_one] at this
  nlinarith

/-- Acemoglu, §21.3.3, MS p. 875 (densities): if `A` lies strictly below the chord on `(0, h̄)`,
any feasible allocation without atoms at `0` and `h̄` (e.g. one given by a density `L(h)`)
produces strictly less than the two-point allocation. -/
theorem section_21_3_3_density_lt {A : ℝ → ℝ} {hbar L H : ℝ} {μ : Measure ℝ} (hh : 0 < hbar)
    (hL : 0 < L) (hstrict : ∀ h ∈ Ioo 0 hbar, A h < A 0 + h / hbar * (A hbar - A 0))
    (hμ : dualEconomyFeasible hbar L H μ) (hA : Integrable A μ) (h0 : μ {0} = 0)
    (h1 : μ {hbar} = 0) :
    ∫ h, A h ∂μ < (L - H / hbar) * A 0 + H / hbar * A hbar := by
  set lamL := A 0
  set lamH := (A hbar - A 0) / hbar
  have hk : dualEconomyKKT A hbar lamL lamH := by
    intro h hm
    rcases hm.1.lt_or_eq with h' | h'
    · rcases hm.2.lt_or_eq with h'' | h''
      · have := hstrict h ⟨h', h''⟩
        have e : h / hbar * (A hbar - A 0) = lamH * h := by simp only [lamH]; ring
        linarith
      · subst h''; simp only [lamL, lamH]; field_simp; linarith
    · subst h'; simp [lamL]
  have hle := equation_21_31_weak_duality hk hμ hA
  have hval : lamL * L + lamH * H = (L - H / hbar) * A 0 + H / hbar * A hbar := by
    simp only [lamL, lamH]; field_simp; ring
  rw [← hval]
  refine lt_of_le_of_ne hle fun heq => ?_
  have hnull := equation_21_31_support hk hμ hA heq
  obtain ⟨hfin, hc, hLμ, -, -⟩ := hμ
  have hsub : (univ : Set ℝ) ⊆ (Icc 0 hbar)ᶜ ∪ {0} ∪ {hbar} ∪ {h | A h < lamL + lamH * h} := by
    intro h _
    by_cases hm : h ∈ Icc 0 hbar
    · rcases hm.1.lt_or_eq with h' | h'
      · rcases hm.2.lt_or_eq with h'' | h''
        · right
          have := hstrict h ⟨h', h''⟩
          have e : h / hbar * (A hbar - A 0) = lamH * h := by simp only [lamH]; ring
          simp only [mem_ofPred_eq]; linarith
        · left; right; exact h''
      · left; left; right; exact h'.symm
    · left; left; left; exact hm
  have hzero : μ univ = 0 := measure_mono_null hsub (measure_union_null
    (measure_union_null (measure_union_null hc h0) h1) hnull)
  have : μ.real univ = 0 := by simp [Measure.real, hzero]
  linarith

/-- Acemoglu, §21.3.3, MS p. 875: over allocations given by densities (`μ ≪` Lebesgue) the
optimum is not attained when `A` is strictly below the chord on `(0, h̄)`: every such allocation
is strictly beaten by the two-point allocation. -/
theorem section_21_3_3_density_not_attained {A : ℝ → ℝ} {hbar L H : ℝ} {μ : Measure ℝ}
    (hh : 0 < hbar) (hL : 0 < L) (hH : 0 ≤ H) (hHL : H ≤ L * hbar)
    (hstrict : ∀ h ∈ Ioo 0 hbar, A h < A 0 + h / hbar * (A hbar - A 0))
    (hμ : dualEconomyFeasible hbar L H μ) (hA : Integrable A μ) (hac : μ ≪ volume) :
    ∫ h, A h ∂μ < ∫ h, A h ∂(dualEconomyTwoPoint hbar L H) := by
  rw [(section_21_3_3_twoPoint_value hh hH hHL).2]
  exact section_21_3_3_density_lt hh hL hstrict hμ hA (hac (Real.volume_singleton))
    (hac Real.volume_singleton)

/-- Acemoglu, Exercise 21.6(1), MS p. 917: competitive prices supporting an allocation — an
unskilled wage `w_L` and skilled wage `w_H` such that no technology makes positive profits
`A_h − w_L − h w_H` and active technologies break even — make that allocation output-maximising
(this is why (21.30) describes the competitive equilibrium). -/
theorem exercise_21_6_1 {A : ℝ → ℝ} {hbar L H wL wH : ℝ} {μ : Measure ℝ}
    (hk : dualEconomyKKT A hbar wL wH) (hμ : dualEconomyFeasible hbar L H μ)
    (hA : Integrable A μ) (hzero : μ {h | A h < wL + wH * h} = 0) :
    dualEconomyOptimal A hbar L H μ := by
  refine equation_21_31_sufficient hk hμ hA ?_
  obtain ⟨hfin, hc, hL, hid, hH⟩ := hμ
  have hae : ∀ᵐ h ∂μ, A h = wL + wH * h := by
    have h1 : ∀ᵐ h ∂μ, h ∈ Icc 0 hbar := ae_iff.mpr hc
    have h2 : ∀ᵐ h ∂μ, ¬ A h < wL + wH * h := ae_iff.mpr (by simpa using hzero)
    filter_upwards [h1, h2] with h hh1 hh2
    exact le_antisymm (hk h hh1) (not_lt.mp hh2)
  rw [integral_congr_ae hae, integral_add (integrable_const _) (hid.const_mul _),
    integral_const, integral_const_mul, hL, hH, smul_eq_mul, mul_comm]

/-- Acemoglu, Exercise 21.6(2), MS p. 917: if the two-point allocation is optimal (with
`0 < H < h̄L`) then the first-order conditions (21.31) hold with `λ_L = A_0` and
`λ_H = (A_{h̄} − A_0)/h̄`. -/
theorem exercise_21_6_2 {A : ℝ → ℝ} {hbar L H : ℝ} (hh : 0 < hbar) (hH : 0 < H)
    (hHL : H < L * hbar) (hopt : dualEconomyOptimal A hbar L H (dualEconomyTwoPoint hbar L H)) :
    dualEconomyKKT A hbar (A 0) ((A hbar - A 0) / hbar) := by
  intro h hm
  have := (section_21_3_3_twoPoint_optimal_iff hh hH hHL).mp hopt h hm
  calc A h ≤ A 0 + h / hbar * (A hbar - A 0) := this
    _ = A 0 + (A hbar - A 0) / hbar * h := by ring

/-- Acemoglu, Exercise 21.6(4), MS p. 917: with `A_h = 1 + h(2 − h)` on `[0,1]`, `L = 1`,
`H = 1/2`, technology `h̄ = 1` is strictly the most productive, the allocation putting everyone at
`h = 1/2` is optimal, and every optimal allocation employs nobody at `h̄`. -/
theorem exercise_21_6_4 :
    (∀ h ∈ Ico (0 : ℝ) 1, 1 + h * (2 - h) < 1 + 1 * (2 - 1)) ∧
      dualEconomyOptimal (fun h => 1 + h * (2 - h)) 1 1 (1 / 2) (dualEconomyAtom 1 (1 / 2)) ∧
      ∀ μ, dualEconomyOptimal (fun h => 1 + h * (2 - h)) 1 1 (1 / 2) μ → μ {1} = 0 := by
  have hk : dualEconomyKKT (fun h => 1 + h * (2 - h)) 1 (5 / 4) 1 := by
    intro h _; nlinarith [sq_nonneg (h - 1 / 2)]
  have hpair := dualEconomy_pair (A := fun h => 1 + h * (2 - h)) (hbar := 1)
    (w1 := 1) (x1 := 1 / 2) (w2 := 0) (x2 := 1) zero_le_one le_rfl ⟨by norm_num, by norm_num⟩
    ⟨zero_le_one, le_rfl⟩
  have hzero : dualEconomyAtom 0 1 = 0 := by simp [dualEconomyAtom]
  simp only [hzero, add_zero] at hpair
  obtain ⟨hf, hi, hv⟩ := hpair
  rw [show (1 : ℝ) * (1 / 2) + 0 * 1 = 1 / 2 by norm_num] at hf
  have hv' : ∫ h, (1 + h * (2 - h)) ∂(dualEconomyAtom 1 (1 / 2)) = 5 / 4 * 1 + 1 * (1 / 2) := by
    rw [hv]; norm_num
  refine ⟨fun h hm => by nlinarith [hm.1, hm.2], equation_21_31_sufficient hk hf hi hv',
    fun μ hopt => ?_⟩
  have := equation_21_31_support_of_optimal hk hopt hf hi hv'
  refine measure_mono_null (fun h hh => ?_) this
  simp only [mem_singleton_iff] at hh
  subst hh
  simp only [mem_ofPred_eq]; norm_num

/-- Acemoglu, Exercise 21.6(5), MS p. 917: more than two technologies can be used only with ties
(`equation_21_31_support`); e.g. with the linear `A_h = 1 + h` on `[0,1]`, `L = 1`, `H = 1/2`, the
allocation spreading workers equally over `h ∈ {0, 1/2, 1}` is optimal. -/
theorem exercise_21_6_5 :
    dualEconomyOptimal (fun h => 1 + h) 1 1 (1 / 2)
      (dualEconomyAtom (1 / 3) 0 + dualEconomyAtom (1 / 3) (1 / 2) +
        dualEconomyAtom (1 / 3) 1) := by
  have hk : dualEconomyKKT (fun h => 1 + h) 1 1 1 := fun h _ => by linarith
  obtain ⟨⟨hfin, hc, hL, hid, hH⟩, hi, hv⟩ := dualEconomy_pair (A := fun h => 1 + h) (hbar := 1)
    (w1 := 1 / 3) (x1 := 0) (w2 := 1 / 3) (x2 := 1 / 2) (by norm_num) (by norm_num)
    ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩
  set μ2 := dualEconomyAtom (1 / 3) 0 + dualEconomyAtom (1 / 3) (1 / 2)
  have hint3 : ∀ f : ℝ → ℝ, Integrable f (μ2 + dualEconomyAtom (1 / 3) 1) := by
    intro f
    exact ((dualEconomyAtom_integrable _ _ f).add_measure
      (dualEconomyAtom_integrable _ _ f)).add_measure (dualEconomyAtom_integrable _ _ f)
  have hval3 : ∀ f : ℝ → ℝ, ∫ h, f h ∂(μ2 + dualEconomyAtom (1 / 3) 1) =
      1 / 3 * f 0 + 1 / 3 * f (1 / 2) + 1 / 3 * f 1 := by
    intro f
    rw [integral_add_measure ((dualEconomyAtom_integrable _ _ f).add_measure
      (dualEconomyAtom_integrable _ _ f)) (dualEconomyAtom_integrable _ _ f),
      integral_add_measure (dualEconomyAtom_integrable _ _ f) (dualEconomyAtom_integrable _ _ f),
      dualEconomyAtom_integral (by norm_num), dualEconomyAtom_integral (by norm_num),
      dualEconomyAtom_integral (by norm_num)]
  have := dualEconomyAtom_isFinite (1 / 3) 1
  have hf : dualEconomyFeasible 1 1 (1 / 2) (μ2 + dualEconomyAtom (1 / 3) 1) := by
    refine ⟨inferInstance, ?_, ?_, hint3 _, ?_⟩
    · rw [Measure.add_apply, hc, dualEconomyAtom_compl ⟨zero_le_one, le_rfl⟩, add_zero]
    · have := hval3 (fun _ => 1)
      rw [integral_const, smul_eq_mul, mul_one] at this
      rw [this]; norm_num
    · rw [hval3]; norm_num
  refine equation_21_31_sufficient hk hf (hint3 _) ?_
  rw [hval3]; norm_num

end InappropriateTechnology

end Acemoglu.DevelopmentTraps
