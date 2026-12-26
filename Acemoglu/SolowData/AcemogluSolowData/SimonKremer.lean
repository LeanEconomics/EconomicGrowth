/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

/-!
# The Simon–Kremer model of population and technology (Acemoglu §4.2)

Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript), Chapter 4, MS pp. 133–135,
and Exercises 4.1–4.3, MS pp. 174–175.

The book's technology is `Y = A L^α Z^{1−α}` with `Z = 1`, population `L = φ Y` (4.2), and either
`Ȧ = λ L` (4.1) or `Ȧ/A = λ L` (4.6). The printed consequences (4.3)–(4.5) and (4.7) are **not**
implied by this technology: they hold for `Y = (A Z)^{1−α} L^α`. With the printed technology the
law of motion is `Ȧ = λ φ^{1/(1−α)} A^{1/(1−α)}`, which explodes in finite time.

All variants are handled by one model `simonKremerModel θ β μ α φ λ`: `Y = A^θ L^α`,
`L = φ Y^β`, `Ȧ = λ L A^μ` (corrected technology `θ = 1 − α`, printed `θ = 1`; (4.2) is `β = 1`;
(4.1) is `μ = 0`, (4.6) is `μ = 1`). It reduces to the scalar ODE `Ȧ = c A^p`
(`simonKremer_reduction`), which is solved exactly for `p ≠ 1` (`simonKremer_power_invariant`,
`simonKremer_power_unique`, `simonKremer_powerPath_hasDerivAt`), explodes at
`T* = A(0)^{1−p}/((p−1)c)` for `p > 1` (`simonKremer_power_lifespan`,
`simonKremer_powerPath_tendsto`)
and grows without bound but with vanishing growth rate for `p < 1` (`simonKremer_power_sublinear`).

* (4.3), corrected technology: `equation_4_3` (`L = φ^{1/(1−α)} A`, `Ȧ = λ φ^{1/(1−α)} A`).
* (4.4): `equation_4_4` (every solution is `A(t) = exp(λ φ^{1/(1−α)} t) A(0)`), existence
  `equation_4_4_exists`.
* (4.5): `equation_4_5` (`Y = φ^{α/(1−α)} A`, growing at rate `λ φ^{1/(1−α)}`).
* (4.7): `equation_4_7` (every solution of the corrected model on `[0, T)` is
  `1/(A(0)^{−1} − λ φ^{1/(1−α)} t)` and `T ≤ t* = 1/(λ φ^{1/(1−α)} A(0))`),
  `equation_4_7_exists` (a solution on `[0, t*)` exists and `A → ∞` as `t → t*`),
  `equation_4_7_unique` (the reduced ODE `Ȧ = c A²`, unique without assuming positivity).
* Refutations of the printed formulas under the printed technology: `equation_4_3_printed_false`,
  `equation_4_5_printed_false`, `equation_4_4_printed_false` (no solution on `[0, ∞)` at all),
  `equation_4_7_printed_false`; the printed model's actual dynamics:
  `simonKremer_printed_reduction`,
  `simonKremer_printed_blowup`.
* Exercise 4.1: `exercise_4_1`. Exercise 4.2 (analytic part): `exercise_4_2`.
* Exercise 4.3(1) (income per capita constant): `exercise_4_3_1`.
* Exercise 4.3(2) (`L = φ Y^β`, `β ∈ (0,1)`): `exercise_4_3_2_population`,
  `exercise_4_3_2_income`, `exercise_4_3_2_linear` (under (4.1) technology grows without bound,
  with growth rate tending to zero), `exercise_4_3_2_scale` (under (4.6) finite-time explosion).
-/

open Set Filter Topology

namespace Acemoglu.SolowData

section SimonKremer

/-! ### The scalar ODE `Ȧ = c A^p` -/

/-- For a positive solution of `Ȧ = c A^p` on `[0, T)`, `A^{1−p}` is affine:
`A(t)^{1−p} = A(0)^{1−p} + (1−p) c t`. -/
theorem simonKremer_power_invariant {c p T : ℝ} {A : ℝ → ℝ}
    (hpos : ∀ t ∈ Ico 0 T, 0 < A t) (hd : ∀ t ∈ Ico 0 T, HasDerivAt A (c * A t ^ p) t) :
    ∀ t ∈ Ico 0 T, A t ^ (1 - p) = A 0 ^ (1 - p) + (1 - p) * c * t := by
  have hG : ∀ u ∈ Ico 0 T, HasDerivAt (fun u => A u ^ (1 - p) - (1 - p) * c * u) 0 u := by
    intro u hu
    have hA := hpos u hu
    have hAp : 0 < A u ^ p := Real.rpow_pos_of_pos hA p
    have h1 := (hd u hu).rpow_const (p := 1 - p) (Or.inl hA.ne')
    have h2 : HasDerivAt (fun u => (1 - p) * c * u) ((1 - p) * c) u := by
      simpa using (hasDerivAt_id u).const_mul ((1 - p) * c)
    refine (h1.sub h2).congr_deriv ?_
    rw [show 1 - p - 1 = -p by ring, Real.rpow_neg hA.le]
    field_simp
    ring
  intro t ht
  have hsub : Icc 0 t ⊆ Ico 0 T := fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩
  have hc := constant_of_has_deriv_right_zero
    (f := fun u => A u ^ (1 - p) - (1 - p) * c * u) (a := 0) (b := t)
    (fun u hu => (hG u (hsub hu)).continuousAt.continuousWithinAt)
    (fun u hu => (hG u (hsub (Ico_subset_Icc_self hu))).hasDerivWithinAt) t
    ⟨ht.1, le_rfl⟩
  simp only [mul_zero, sub_zero] at hc
  linarith

/-- Uniqueness: a positive solution of `Ȧ = c A^p` (`p ≠ 1`) on `[0, T)` is
`A(t) = (A(0)^{1−p} + (1−p) c t)^{1/(1−p)}`. -/
theorem simonKremer_power_unique {c p T : ℝ} (hp : p ≠ 1) {A : ℝ → ℝ}
    (hpos : ∀ t ∈ Ico 0 T, 0 < A t) (hd : ∀ t ∈ Ico 0 T, HasDerivAt A (c * A t ^ p) t) :
    ∀ t ∈ Ico 0 T, A t = (A 0 ^ (1 - p) + (1 - p) * c * t) ^ (1 - p)⁻¹ := by
  intro t ht
  rw [← simonKremer_power_invariant hpos hd t ht,
    Real.rpow_rpow_inv (hpos t ht).le (sub_ne_zero.mpr hp.symm)]

/-- Finite lifespan: for `p > 1`, `c > 0`, a positive solution of `Ȧ = c A^p` on `[0, T)` has
`T ≤ A(0)^{1−p} / ((p−1) c)`. -/
theorem simonKremer_power_lifespan {c p T : ℝ} (hc : 0 < c) (hp : 1 < p) {A : ℝ → ℝ}
    (hA0 : 0 < A 0) (hpos : ∀ t ∈ Ico 0 T, 0 < A t)
    (hd : ∀ t ∈ Ico 0 T, HasDerivAt A (c * A t ^ p) t) :
    T ≤ A 0 ^ (1 - p) / ((p - 1) * c) := by
  by_contra hT
  push Not at hT
  have hp1 : p - 1 ≠ 0 := by linarith
  have hpc : 0 < (p - 1) * c := mul_pos (by linarith) hc
  have hA0p : 0 < A 0 ^ (1 - p) := Real.rpow_pos_of_pos hA0 _
  have hmem : A 0 ^ (1 - p) / ((p - 1) * c) ∈ Ico 0 T := ⟨by positivity, hT⟩
  have hinv := simonKremer_power_invariant hpos hd _ hmem
  have hpos' := Real.rpow_pos_of_pos (hpos _ hmem) (1 - p)
  rw [hinv] at hpos'
  have : A 0 ^ (1 - p) + (1 - p) * c * (A 0 ^ (1 - p) / ((p - 1) * c)) = 0 := by
    field_simp [hc.ne']
    ring
  linarith

/-- The explicit solution `(A₀^{1−p} + (1−p) c t)^{1/(1−p)}` of `Ȧ = c A^p`. -/
noncomputable def simonKremerPowerPath (c p A0 t : ℝ) : ℝ :=
  (A0 ^ (1 - p) + (1 - p) * c * t) ^ (1 - p)⁻¹

theorem simonKremerPowerPath_zero {c p A0 : ℝ} (hp : p ≠ 1) (hA0 : 0 < A0) :
    simonKremerPowerPath c p A0 0 = A0 := by
  unfold simonKremerPowerPath
  rw [mul_zero, add_zero, Real.rpow_rpow_inv hA0.le (sub_ne_zero.mpr hp.symm)]

/-- Existence: wherever `A₀^{1−p} + (1−p) c t > 0`, the explicit path is positive and solves
`Ȧ = c A^p`. -/
theorem simonKremer_powerPath_hasDerivAt {c p A0 t : ℝ} (hp : p ≠ 1)
    (hb : 0 < A0 ^ (1 - p) + (1 - p) * c * t) :
    0 < simonKremerPowerPath c p A0 t ∧
      HasDerivAt (simonKremerPowerPath c p A0) (c * simonKremerPowerPath c p A0 t ^ p) t := by
  have h1p : (1 - p) ≠ 0 := sub_ne_zero.mpr hp.symm
  refine ⟨Real.rpow_pos_of_pos hb _, ?_⟩
  have hbd : HasDerivAt (fun t => A0 ^ (1 - p) + (1 - p) * c * t) ((1 - p) * c) t := by
    simpa using ((hasDerivAt_id t).const_mul ((1 - p) * c)).const_add (A0 ^ (1 - p))
  have h := hbd.rpow_const (p := (1 - p)⁻¹) (Or.inl hb.ne')
  unfold simonKremerPowerPath
  convert h using 1
  rw [← Real.rpow_mul hb.le, show (1 - p)⁻¹ - 1 = (1 - p)⁻¹ * p by field_simp; ring]
  field_simp

/-- Blow-up: for `p > 1`, `c > 0`, the explicit path tends to `+∞` as `t ↑ T*`, where
`T* = A₀^{1−p} / ((p−1) c)`. -/
theorem simonKremer_powerPath_tendsto {c p A0 : ℝ} (hc : 0 < c) (hp : 1 < p) :
    Tendsto (simonKremerPowerPath c p A0) (𝓝[<] (A0 ^ (1 - p) / ((p - 1) * c))) atTop := by
  set Ts := A0 ^ (1 - p) / ((p - 1) * c)
  have hp1 : p - 1 ≠ 0 := by linarith
  set b : ℝ → ℝ := fun t => A0 ^ (1 - p) + (1 - p) * c * t with hbdef
  have hbT : b Ts = 0 := by
    simp only [hbdef, Ts]
    field_simp [hc.ne']
    ring
  have hcont : Continuous b := by fun_prop
  have hlim : Tendsto b (𝓝[<] Ts) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [← hbT]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t < Ts := ht
      have : b t - b Ts = (p - 1) * c * (Ts - t) := by simp only [hbdef]; ring
      have hpos : 0 < (p - 1) * c * (Ts - t) := mul_pos (mul_pos (by linarith) hc) (by linarith)
      simp only [mem_Ioi]
      linarith
  have hq : (1 - p)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
  exact (tendsto_rpow_neg_nhdsGT_zero hq).comp hlim

/-- Sublinear case `p < 1`, `c > 0`, `A₀ > 0`: the explicit path is a global positive solution on
`[0, ∞)`, it tends to `+∞`, and its growth rate `Ȧ/A = c/(A₀^{1−p} + (1−p) c t)` tends to `0`. -/
theorem simonKremer_power_sublinear {c p A0 : ℝ} (hc : 0 < c) (hp : p < 1) (hA0 : 0 < A0) :
    (∀ t, 0 ≤ t → 0 < simonKremerPowerPath c p A0 t ∧
      HasDerivAt (simonKremerPowerPath c p A0) (c * simonKremerPowerPath c p A0 t ^ p) t ∧
      c * simonKremerPowerPath c p A0 t ^ p / simonKremerPowerPath c p A0 t =
        c / (A0 ^ (1 - p) + (1 - p) * c * t)) ∧
      Tendsto (simonKremerPowerPath c p A0) atTop atTop ∧
      Tendsto (fun t => c / (A0 ^ (1 - p) + (1 - p) * c * t)) atTop (𝓝 0) := by
  have h1p : 0 < 1 - p := by linarith
  have hA0p : 0 < A0 ^ (1 - p) := Real.rpow_pos_of_pos hA0 _
  have hb : ∀ t, 0 ≤ t → 0 < A0 ^ (1 - p) + (1 - p) * c * t := fun t ht => by positivity
  have hbtop : Tendsto (fun t => A0 ^ (1 - p) + (1 - p) * c * t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (mul_pos h1p hc))
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨hpos, hder⟩ := simonKremer_powerPath_hasDerivAt (ne_of_lt hp) (hb t ht)
    refine ⟨hpos, hder, ?_⟩
    have hbt := hb t ht
    unfold simonKremerPowerPath
    rw [← Real.rpow_mul hbt.le, div_eq_div_iff (Real.rpow_pos_of_pos hbt _).ne' hbt.ne',
      mul_assoc, ← Real.rpow_add_one hbt.ne']
    congr 2
    field_simp
    ring
  · exact (tendsto_rpow_atTop (inv_pos.mpr h1p)).comp hbtop
  · simpa [div_eq_mul_inv] using hbtop.inv_tendsto_atTop.const_mul c

/-- For `p = 1`: every solution of `Ȧ = c A` on `[0, ∞)` is `A(t) = exp(c t) A(0)`. -/
theorem simonKremer_exp_unique {c : ℝ} {A : ℝ → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivAt A (c * A t) t) : ∀ t, 0 ≤ t → A t = Real.exp (c * t) * A 0 := by
  have hG : ∀ u, 0 ≤ u → HasDerivAt (fun u => A u * Real.exp (-(c * u))) 0 u := by
    intro u hu
    have he : HasDerivAt (fun u => Real.exp (-(c * u))) (Real.exp (-(c * u)) * -(c * 1)) u :=
      (((hasDerivAt_id u).const_mul c).neg).exp
    refine ((hd u hu).mul he).congr_deriv ?_
    ring
  intro t ht
  have hc := constant_of_has_deriv_right_zero
    (f := fun u => A u * Real.exp (-(c * u))) (a := 0) (b := t)
    (fun u hu => (hG u hu.1).continuousAt.continuousWithinAt)
    (fun u hu => (hG u hu.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at hc
  rw [← hc, mul_comm, mul_assoc, ← Real.exp_add]
  simp

/-! ### The model and its reduction to `Ȧ = c A^p` -/

/-- The Simon–Kremer economy on a set of dates `S` (Acemoglu §4.2): technology `Y = A^θ L^α`
(`Z = 1`; the formulas (4.3)–(4.5), (4.7) need `θ = 1 − α`, the printed technology is `θ = 1`),
population `L = φ Y^β` ((4.2) is `β = 1`; Exercise 4.3(2) has `β ∈ (0,1)`), and accumulation of
ideas `Ȧ = λ L A^μ` ((4.1) is `μ = 0`, (4.6) `Ȧ/A = λ L` is `μ = 1`). -/
def simonKremerModel (θ β μ α φ lam : ℝ) (A L Y : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, 0 < A t ∧ 0 < L t ∧ Y t = A t ^ θ * L t ^ α ∧ L t = φ * Y t ^ β ∧
    HasDerivAt A (lam * L t * A t ^ μ) t

/-- Solving `L = a X L^γ` (`γ < 1`) for `L`: `L = a^{1/(1−γ)} X^{1/(1−γ)}`. -/
theorem simonKremer_fixedPoint {a X L γ : ℝ} (ha : 0 < a) (hX : 0 < X) (hL : 0 < L) (hγ : γ < 1)
    (h : L = a * X * L ^ γ) : L = a ^ (1 - γ)⁻¹ * X ^ (1 - γ)⁻¹ := by
  have h1 : L ^ (1 - γ) = a * X := by
    rw [Real.rpow_sub hL, Real.rpow_one, div_eq_iff (Real.rpow_pos_of_pos hL γ).ne']
    exact h
  calc L = (L ^ (1 - γ)) ^ (1 - γ)⁻¹ := (Real.rpow_rpow_inv hL.le (by linarith)).symm
    _ = a ^ (1 - γ)⁻¹ * X ^ (1 - γ)⁻¹ := by rw [h1, Real.mul_rpow ha.le hX.le]

/-- Reduction of the model: population is `L = φ^{1/(1−αβ)} A^{θβ/(1−αβ)}` and technology obeys
`Ȧ = λ φ^{1/(1−αβ)} A^{θβ/(1−αβ) + μ}`. -/
theorem simonKremer_reduction {θ β μ α φ lam : ℝ} {A L Y : ℝ → ℝ} {S : Set ℝ}
    (hαβ : α * β < 1) (hφ : 0 < φ) (h : simonKremerModel θ β μ α φ lam A L Y S) :
    ∀ t ∈ S, L t = φ ^ (1 - α * β)⁻¹ * A t ^ (θ * β * (1 - α * β)⁻¹) ∧
      HasDerivAt A (lam * φ ^ (1 - α * β)⁻¹ * A t ^ (θ * β * (1 - α * β)⁻¹ + μ)) t := by
  intro t ht
  obtain ⟨hA, hL, hY, hLY, hd⟩ := h t ht
  have hfix : L t = φ * A t ^ (θ * β) * L t ^ (α * β) := by
    calc L t = φ * Y t ^ β := hLY
      _ = φ * (A t ^ θ * L t ^ α) ^ β := by rw [hY]
      _ = φ * A t ^ (θ * β) * L t ^ (α * β) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul hA.le,
          Real.rpow_mul hL.le]
        ring
  have hL' := simonKremer_fixedPoint hφ (Real.rpow_pos_of_pos hA _) hL hαβ hfix
  rw [← Real.rpow_mul hA.le] at hL'
  refine ⟨hL', ?_⟩
  convert hd using 1
  rw [hL', Real.rpow_add hA]
  ring

/-- Conversely, any positive solution of the reduced equation gives a model path, with
`L = φ^{1/(1−αβ)} A^{θβ/(1−αβ)}` and `Y = A^θ L^α`. -/
theorem simonKremer_model_of_path {θ β μ α φ lam : ℝ} {S : Set ℝ} (hαβ : α * β < 1)
    (hφ : 0 < φ) {A : ℝ → ℝ} (hA : ∀ t ∈ S, 0 < A t)
    (hd : ∀ t ∈ S,
      HasDerivAt A (lam * φ ^ (1 - α * β)⁻¹ * A t ^ (θ * β * (1 - α * β)⁻¹ + μ)) t) :
    simonKremerModel θ β μ α φ lam A
      (fun t => φ ^ (1 - α * β)⁻¹ * A t ^ (θ * β * (1 - α * β)⁻¹))
      (fun t => A t ^ θ * (φ ^ (1 - α * β)⁻¹ * A t ^ (θ * β * (1 - α * β)⁻¹)) ^ α) S := by
  intro t ht
  have hAt := hA t ht
  have he : (1 - α * β)⁻¹ * (1 - α * β) = 1 := inv_mul_cancel₀ (by linarith)
  refine ⟨hAt, by positivity, rfl, ?_, ?_⟩
  · apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
    linear_combination (Real.log φ + θ * β * Real.log (A t)) * he
  · convert hd t ht using 1
    rw [Real.rpow_add hAt]
    ring

/-! ### Corrected technology `Y = (A Z)^{1−α} L^α`: equations (4.3)–(4.5) and (4.7) -/

/-- Acemoglu (4.3), MS p. 134, with the technology `Y = A^{1−α} L^α` (corrected; `Z = 1`):
population is `L = φ^{1/(1−α)} A` and `Ȧ = λ φ^{1/(1−α)} A`. -/
theorem equation_4_3 {α φ lam : ℝ} {A L Y : ℝ → ℝ} {S : Set ℝ} (hα1 : α < 1) (hφ : 0 < φ)
    (h : simonKremerModel (1 - α) 1 0 α φ lam A L Y S) :
    ∀ t ∈ S, L t = φ ^ (1 - α)⁻¹ * A t ∧ HasDerivAt A (lam * φ ^ (1 - α)⁻¹ * A t) t := by
  intro t ht
  have h' := simonKremer_reduction (by linarith) hφ h t ht
  have he : (1 - α) * 1 * (1 - α * 1)⁻¹ = 1 := by
    rw [mul_one, mul_one, mul_inv_cancel₀ (by linarith)]
  rw [he, add_zero, Real.rpow_one, mul_one] at h'
  exact h'

/-- Acemoglu (4.4), MS p. 134: every path of the corrected model on `[0, ∞)` is
`A(t) = exp(λ φ^{1/(1−α)} t) A(0)`. -/
theorem equation_4_4 {α φ lam : ℝ} {A L Y : ℝ → ℝ} (hα1 : α < 1) (hφ : 0 < φ)
    (h : simonKremerModel (1 - α) 1 0 α φ lam A L Y (Ici 0)) :
    ∀ t, 0 ≤ t → A t = Real.exp (lam * φ ^ (1 - α)⁻¹ * t) * A 0 :=
  simonKremer_exp_unique fun t ht => (equation_4_3 hα1 hφ h t ht).2

/-- Existence for (4.4): from any `A(0) > 0` the exponential path, with `L = φ^{1/(1−α)} A` and
`Y = A^{1−α} L^α`, is a path of the corrected model for all dates. -/
theorem equation_4_4_exists {α φ lam A0 : ℝ} (hα1 : α < 1) (hφ : 0 < φ) (hA0 : 0 < A0) :
    ∃ A L Y : ℝ → ℝ, simonKremerModel (1 - α) 1 0 α φ lam A L Y univ ∧ A 0 = A0 ∧
      ∀ t, A t = Real.exp (lam * φ ^ (1 - α)⁻¹ * t) * A0 := by
  have he : (1 - α) * 1 * (1 - α * 1)⁻¹ + 0 = 1 := by
    rw [mul_one, mul_one, mul_inv_cancel₀ (by linarith), add_zero]
  refine ⟨_, _, _, simonKremer_model_of_path (S := univ) (μ := 0) (θ := 1 - α) (β := 1)
    (lam := lam) (by linarith) hφ (A := fun t => Real.exp (lam * φ ^ (1 - α)⁻¹ * t) * A0)
    (fun t _ => by positivity) (fun t _ => ?_), by simp, fun t => rfl⟩
  rw [he, Real.rpow_one, mul_one]
  have := (((hasDerivAt_id t).const_mul (lam * φ ^ (1 - α)⁻¹)).exp).mul_const A0
  refine this.congr_deriv ?_
  simp only [id, mul_one]
  ring

/-- Acemoglu (4.5), MS p. 135 (corrected technology): `Y = φ^{α/(1−α)} A`; on an open set of
dates income grows at the constant rate `λ φ^{1/(1−α)}` (the text's "constant level" means
"rate"). -/
theorem equation_4_5 {α φ lam : ℝ} {A L Y : ℝ → ℝ} {S : Set ℝ} (hα1 : α < 1) (hφ : 0 < φ)
    (h : simonKremerModel (1 - α) 1 0 α φ lam A L Y S) :
    (∀ t ∈ S, Y t = φ ^ (α / (1 - α)) * A t) ∧
      (IsOpen S → ∀ t ∈ S, HasDerivAt Y (lam * φ ^ (1 - α)⁻¹ * Y t) t) := by
  have hY : ∀ t ∈ S, Y t = φ ^ (α / (1 - α)) * A t := by
    intro t ht
    obtain ⟨-, -, -, hLY, -⟩ := h t ht
    have hL := (equation_4_3 hα1 hφ h t ht).1
    rw [Real.rpow_one] at hLY
    have h1 : 1 - α ≠ 0 := by linarith
    have hexp : α / (1 - α) = (1 - α)⁻¹ - 1 := by field_simp; ring
    rw [hexp, Real.rpow_sub_one hφ.ne', div_mul_eq_mul_div, eq_div_iff hφ.ne', ← hL, hLY]
    ring
  refine ⟨hY, fun hS t ht => ?_⟩
  have hd := ((equation_4_3 hα1 hφ h t ht).2.const_mul (φ ^ (α / (1 - α))))
  have hev : Y =ᶠ[𝓝 t] fun u => φ ^ (α / (1 - α)) * A u :=
    Filter.eventually_of_mem (hS.mem_nhds ht) hY
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hY t ht]
  ring

/-- Acemoglu (4.7), MS p. 135 (corrected technology with (4.6)): any path on `[0, T)` with
`A(0) > 0` has `T ≤ t* = 1/(λ φ^{1/(1−α)} A(0))` and `A(t) = 1/(A(0)^{−1} − λ φ^{1/(1−α)} t)`. -/
theorem equation_4_7 {α φ lam T : ℝ} {A L Y : ℝ → ℝ} (hα1 : α < 1) (hφ : 0 < φ) (hlam : 0 < lam)
    (h0 : (0 : ℝ) ∈ Ico 0 T) (h : simonKremerModel (1 - α) 1 1 α φ lam A L Y (Ico 0 T)) :
    T ≤ (lam * φ ^ (1 - α)⁻¹ * A 0)⁻¹ ∧
      ∀ t ∈ Ico 0 T, A t = ((A 0)⁻¹ - lam * φ ^ (1 - α)⁻¹ * t)⁻¹ := by
  have hred := simonKremer_reduction (by linarith) hφ h
  have he : (1 - α) * 1 * (1 - α * 1)⁻¹ + 1 = 2 := by
    rw [mul_one, mul_one, mul_inv_cancel₀ (by linarith)]; norm_num
  have hd : ∀ t ∈ Ico 0 T, HasDerivAt A (lam * φ ^ (1 - α)⁻¹ * A t ^ (2 : ℝ)) t := by
    intro t ht
    have := (hred t ht).2
    rwa [he, mul_one] at this
  have hpos : ∀ t ∈ Ico 0 T, 0 < A t := fun t ht => (h t ht).1
  have hA0 := hpos 0 h0
  have hc : 0 < lam * φ ^ (1 - α)⁻¹ := by positivity
  constructor
  · have := simonKremer_power_lifespan hc (by norm_num : (1 : ℝ) < 2) hA0 hpos hd
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one] at this
    rw [mul_inv]
    convert this using 1
    field_simp
    ring
  · intro t ht
    rw [simonKremer_power_unique (by norm_num : (2 : ℝ) ≠ 1) hpos hd t ht,
      show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, show (-1 : ℝ)⁻¹ = -1 by norm_num,
      Real.rpow_neg_one]
    ring

/-- Existence and blow-up for (4.7): from any `A(0) > 0` the path
`A(t) = 1/(A(0)^{−1} − λ φ^{1/(1−α)} t)` is a path of the corrected model with (4.6) on all dates
`t < t* = 1/(λ φ^{1/(1−α)} A(0))`, and `A(t) → ∞` as `t ↑ t*` ("take-off"). -/
theorem equation_4_7_exists {α φ lam A0 : ℝ} (hα1 : α < 1) (hφ : 0 < φ) (hlam : 0 < lam)
    (hA0 : 0 < A0) :
    ∃ A L Y : ℝ → ℝ,
      simonKremerModel (1 - α) 1 1 α φ lam A L Y (Iio (lam * φ ^ (1 - α)⁻¹ * A0)⁻¹) ∧
      A 0 = A0 ∧ (∀ t < (lam * φ ^ (1 - α)⁻¹ * A0)⁻¹, A t = (A0⁻¹ - lam * φ ^ (1 - α)⁻¹ * t)⁻¹) ∧
      Tendsto A (𝓝[<] (lam * φ ^ (1 - α)⁻¹ * A0)⁻¹) atTop := by
  set c := lam * φ ^ (1 - α)⁻¹ with hcdef
  have hc : 0 < c := by positivity
  have he : (1 - α) * 1 * (1 - α * 1)⁻¹ + 1 = 2 := by
    rw [mul_one, mul_one, mul_inv_cancel₀ (by linarith)]; norm_num
  have hTs : A0 ^ ((1 : ℝ) - 2) / ((2 - 1) * c) = (c * A0)⁻¹ := by
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    field_simp
    ring
  have hpath : ∀ t, simonKremerPowerPath c 2 A0 t = (A0⁻¹ - c * t)⁻¹ := by
    intro t
    unfold simonKremerPowerPath
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, show (-1 : ℝ)⁻¹ = -1 by norm_num,
      Real.rpow_neg_one]
    ring
  have hb : ∀ t < (c * A0)⁻¹, 0 < A0 ^ ((1 : ℝ) - 2) + (1 - 2) * c * t := by
    intro t ht
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    rw [mul_inv] at ht
    have : c * t < A0⁻¹ := by
      calc c * t < c * (c⁻¹ * A0⁻¹) := mul_lt_mul_of_pos_left ht hc
        _ = A0⁻¹ := by field_simp
    linarith
  refine ⟨_, _, _, simonKremer_model_of_path (S := Iio (c * A0)⁻¹) (μ := 1) (θ := 1 - α)
    (β := 1) (lam := lam) (by linarith) hφ (A := simonKremerPowerPath c 2 A0)
    (fun t ht => (simonKremer_powerPath_hasDerivAt (by norm_num) (hb t ht)).1)
    (fun t ht => ?_), simonKremerPowerPath_zero (by norm_num) hA0, fun t _ => hpath t, ?_⟩
  · rw [he, mul_one]
    exact (simonKremer_powerPath_hasDerivAt (by norm_num) (hb t ht)).2
  · rw [← hTs]
    exact simonKremer_powerPath_tendsto hc (by norm_num)

/-- Uniqueness for the reduced equation `Ȧ = c A²` behind (4.7), without assuming positivity:
any solution on `[0, T)` with `A(0) > 0` is increasing, hence positive, so `T ≤ 1/(c A(0))` and
`A(t) = 1/(A(0)^{−1} − c t)`. -/
theorem equation_4_7_unique {c T : ℝ} (hc : 0 < c) {A : ℝ → ℝ} (hA0 : 0 < A 0)
    (hd : ∀ t ∈ Ico 0 T, HasDerivAt A (c * A t ^ 2) t) :
    T ≤ (c * A 0)⁻¹ ∧ ∀ t ∈ Ico 0 T, A t = ((A 0)⁻¹ - c * t)⁻¹ := by
  have hmono : MonotoneOn A (Ico 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 T)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    · intro t ht
      rw [interior_Ico] at ht
      exact (hd t (Ioo_subset_Ico_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      rw [(hd t (Ioo_subset_Ico_self ht)).deriv]
      positivity
  rcases le_or_gt T 0 with hT | hT
  · refine ⟨hT.trans (by positivity), fun t ht => absurd (ht.1.trans_lt ht.2) (by linarith)⟩
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hpos : ∀ t ∈ Ico 0 T, 0 < A t := fun t ht => hA0.trans_le (hmono h0 ht ht.1)
  have hd' : ∀ t ∈ Ico 0 T, HasDerivAt A (c * A t ^ (2 : ℝ)) t := by
    intro t ht
    rw [Real.rpow_two]
    exact hd t ht
  constructor
  · have := simonKremer_power_lifespan hc (by norm_num : (1 : ℝ) < 2) hA0 hpos hd'
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one] at this
    convert this using 1
    field_simp
    ring
  · intro t ht
    rw [simonKremer_power_unique (by norm_num : (2 : ℝ) ≠ 1) hpos hd' t ht,
      show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, show (-1 : ℝ)⁻¹ = -1 by norm_num,
      Real.rpow_neg_one]
    ring

/-- General existence with blow-up for `p > 1`, `c > 0`, `A₀ > 0`: the explicit path solves
`Ȧ = c A^p` on `t < T* = A₀^{1−p}/((p−1)c)`, starts at `A₀` and tends to `+∞` at `T*`. -/
theorem simonKremer_power_exists_blowup {c p A0 : ℝ} (hc : 0 < c) (hp : 1 < p) (hA0 : 0 < A0) :
    (∀ t < A0 ^ (1 - p) / ((p - 1) * c), 0 < simonKremerPowerPath c p A0 t ∧
      HasDerivAt (simonKremerPowerPath c p A0) (c * simonKremerPowerPath c p A0 t ^ p) t) ∧
      simonKremerPowerPath c p A0 0 = A0 ∧
      Tendsto (simonKremerPowerPath c p A0) (𝓝[<] (A0 ^ (1 - p) / ((p - 1) * c))) atTop := by
  refine ⟨fun t ht => simonKremer_powerPath_hasDerivAt (ne_of_gt hp) ?_,
    simonKremerPowerPath_zero (ne_of_gt hp) hA0, simonKremer_powerPath_tendsto hc hp⟩
  have hpc : 0 < (p - 1) * c := mul_pos (by linarith) hc
  rw [lt_div_iff₀ hpc] at ht
  nlinarith

/-! ### The printed technology `Y = A L^α` -/

theorem simonKremer_rpow_half_four : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- With the printed technology `Y = A L^α` (`θ = 1`), population is
`L = (φ A)^{1/(1−α)}` and `Ȧ = λ φ^{1/(1−α)} A^{1/(1−α) + μ}`: superlinear in `A`. -/
theorem simonKremer_printed_reduction {μ α φ lam : ℝ} {A L Y : ℝ → ℝ} {S : Set ℝ} (hα1 : α < 1)
    (hφ : 0 < φ) (h : simonKremerModel 1 1 μ α φ lam A L Y S) :
    ∀ t ∈ S, L t = φ ^ (1 - α)⁻¹ * A t ^ (1 - α)⁻¹ ∧
      HasDerivAt A (lam * φ ^ (1 - α)⁻¹ * A t ^ ((1 - α)⁻¹ + μ)) t := by
  intro t ht
  have := simonKremer_reduction (by linarith) hφ h t ht
  simp only [mul_one, one_mul] at this
  exact this

/-- Acemoglu (4.3), MS p. 134, is false for the printed technology `Y = A L^α`: with `α = 1/2`,
`φ = 1`, `A = 2` the population is `L = 4`, not `φ^{1/(1−α)} A = 2` (so `Ȧ = λ L ≠ λ φ^{1/(1−α)} A`
for `λ ≠ 0`). -/
theorem equation_4_3_printed_false :
    ¬ ∀ α φ A L Y : ℝ, 0 < α → α < 1 → 0 < φ → 0 < A → 0 < L → Y = A * L ^ α → L = φ * Y →
      L = φ ^ (1 - α)⁻¹ * A := by
  intro h
  have := h (1 / 2) 1 2 4 4 (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
    (by rw [simonKremer_rpow_half_four]; norm_num) (by norm_num)
  rw [Real.one_rpow] at this
  norm_num at this

/-- Acemoglu (4.5), MS p. 135, is false for the printed technology: in the same example
`Y = 4 ≠ φ^{α/(1−α)} A = 2`. -/
theorem equation_4_5_printed_false :
    ¬ ∀ α φ A L Y : ℝ, 0 < α → α < 1 → 0 < φ → 0 < A → 0 < L → Y = A * L ^ α → L = φ * Y →
      Y = φ ^ (α / (1 - α)) * A := by
  intro h
  have := h (1 / 2) 1 2 4 4 (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
    (by rw [simonKremer_rpow_half_four]; norm_num) (by norm_num)
  rw [Real.one_rpow] at this
  norm_num at this

/-- Acemoglu (4.4), MS p. 134, fails for the printed technology in the strongest sense: with
`Y = A L^α`, (4.1) and (4.2), there is **no** path on `[0, ∞)` at all (it explodes in finite
time, `simonKremer_printed_blowup`), so in particular not the exponential one. -/
theorem equation_4_4_printed_false {α φ lam : ℝ} (hα : 0 < α) (hα1 : α < 1) (hφ : 0 < φ)
    (hlam : 0 < lam) : ¬ ∃ A L Y : ℝ → ℝ, simonKremerModel 1 1 0 α φ lam A L Y (Ici 0) := by
  rintro ⟨A, L, Y, h⟩
  have hred := simonKremer_printed_reduction hα1 hφ h
  have hp : 1 < (1 - α)⁻¹ + 0 := by
    rw [add_zero]
    exact (one_lt_inv₀ (by linarith)).mpr (by linarith)
  have hc : 0 < lam * φ ^ (1 - α)⁻¹ := by positivity
  have hsub : Ico 0 (A 0 ^ (1 - ((1 - α)⁻¹ + 0)) / (((1 - α)⁻¹ + 0 - 1) * (lam * φ ^ (1 - α)⁻¹))
      + 1) ⊆ Ici 0 := fun t ht => ht.1
  have := simonKremer_power_lifespan hc hp (h 0 (Set.mem_Ici.mpr le_rfl)).1
    (fun t ht => (h t (hsub ht)).1)
    (fun t ht => (hred t (hsub ht)).2)
  linarith

/-- The printed model's actual dynamics: with `Y = A L^α`, (4.1), (4.2) and `A(0) = A₀ > 0`, every
path on `[0, T)` has `T ≤ T₁ = A₀^{1−p}/((p−1) λ φ^{1/(1−α)})` with `p = 1/(1−α)` (that is,
`T₁ = (1−α)/(α λ φ^{1/(1−α)} A₀^{α/(1−α)})`), and a path on `[0, T₁)` exists along which `A → ∞`
as `t ↑ T₁`. -/
theorem simonKremer_printed_blowup {α φ lam A0 : ℝ} (hα : 0 < α) (hα1 : α < 1) (hφ : 0 < φ)
    (hlam : 0 < lam) (hA0 : 0 < A0) :
    (∀ (A L Y : ℝ → ℝ) (T : ℝ), simonKremerModel 1 1 0 α φ lam A L Y (Ico 0 T) → A 0 = A0 →
      T ≤ A0 ^ (1 - (1 - α)⁻¹) / (((1 - α)⁻¹ - 1) * (lam * φ ^ (1 - α)⁻¹))) ∧
    ∃ A L Y : ℝ → ℝ, simonKremerModel 1 1 0 α φ lam A L Y
      (Iio (A0 ^ (1 - (1 - α)⁻¹) / (((1 - α)⁻¹ - 1) * (lam * φ ^ (1 - α)⁻¹)))) ∧ A 0 = A0 ∧
      Tendsto A (𝓝[<] (A0 ^ (1 - (1 - α)⁻¹) / (((1 - α)⁻¹ - 1) * (lam * φ ^ (1 - α)⁻¹))))
        atTop := by
  have hp : 1 < (1 - α)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
  have hc : 0 < lam * φ ^ (1 - α)⁻¹ := by positivity
  have hTs : 0 < A0 ^ (1 - (1 - α)⁻¹) / (((1 - α)⁻¹ - 1) * (lam * φ ^ (1 - α)⁻¹)) := by
    have := Real.rpow_pos_of_pos hA0 (1 - (1 - α)⁻¹)
    have : 0 < (1 - α)⁻¹ - 1 := by linarith
    positivity
  obtain ⟨hex, h0, hlim⟩ := simonKremer_power_exists_blowup hc hp hA0
  refine ⟨fun A L Y T h hA => ?_, ?_⟩
  · rcases le_or_gt T 0 with hT | hT
    · linarith
    have hred := simonKremer_printed_reduction hα1 hφ h
    have := simonKremer_power_lifespan hc hp (by rw [hA]; exact hA0) (fun t ht => (h t ht).1)
      (fun t ht => by simpa using (hred t ht).2)
    rwa [hA] at this
  · refine ⟨_, _, _, simonKremer_model_of_path (μ := 0) (θ := 1) (β := 1) (lam := lam)
      (A := simonKremerPowerPath (lam * φ ^ (1 - α)⁻¹) (1 - α)⁻¹ A0)
      (by linarith) hφ (fun t ht => (hex t ht).1) (fun t ht => ?_), h0, hlim⟩
    simp only [mul_one, one_mul, add_zero]
    exact (hex t ht).2

/-- Acemoglu (4.7), MS p. 135, is false for the printed technology with (4.6): for `α = 1/2`,
`φ = λ = 1`, `A(0) = 2` the printed model reduces to `Ȧ = A³` and has a path on `[0, 1/8)`;
at `t = 1/16` it equals `√8`, while (4.7) gives `16/7`. -/
theorem equation_4_7_printed_false :
    ¬ ∀ α φ lam : ℝ, 0 < α → α < 1 → 0 < φ → 0 < lam → ∀ (A L Y : ℝ → ℝ) (T : ℝ),
      simonKremerModel 1 1 1 α φ lam A L Y (Ico 0 T) →
      ∀ t ∈ Ico 0 T, A t = ((A 0)⁻¹ - lam * φ ^ (1 - α)⁻¹ * t)⁻¹ := by
  intro h
  have hb : ∀ t ∈ Ico (0 : ℝ) (1 / 8), 0 < (2 : ℝ) ^ (1 - (3 : ℝ)) + (1 - 3) * 1 * t := by
    intro t ht
    rw [show (1 : ℝ) - 3 = -2 by norm_num, Real.rpow_neg (by norm_num), Real.rpow_two]
    linarith [ht.2]
  have hmodel := simonKremer_model_of_path (μ := 1) (θ := 1) (β := 1) (α := 1 / 2) (φ := 1)
    (lam := 1) (S := Ico 0 (1 / 8)) (by norm_num) one_pos
    (A := simonKremerPowerPath 1 3 2)
    (fun t ht => (simonKremer_powerPath_hasDerivAt (by norm_num) (hb t ht)).1) (fun t ht => by
      have he : (1 : ℝ) * 1 * (1 - 1 / 2 * 1)⁻¹ + 1 = 3 := by norm_num
      rw [he, Real.one_rpow, mul_one]
      exact (simonKremer_powerPath_hasDerivAt (by norm_num) (hb t ht)).2)
  have := h (1 / 2) 1 1 (by norm_num) (by norm_num) one_pos one_pos _ _ _ _ hmodel (1 / 16)
    ⟨by norm_num, by norm_num⟩
  rw [simonKremerPowerPath_zero (by norm_num) (by norm_num), Real.one_rpow] at this
  unfold simonKremerPowerPath at this
  rw [show (1 : ℝ) - 3 = -2 by norm_num, Real.rpow_neg (by norm_num), Real.rpow_two] at this
  have h2 := congrArg (fun x : ℝ => x ^ (-2 : ℝ)) this
  rw [Real.rpow_inv_rpow (by norm_num) (by norm_num), Real.rpow_neg (by norm_num),
    Real.rpow_two] at h2
  norm_num at h2

/-! ### Exercises 4.1–4.3 -/

/-- Acemoglu, Exercise 4.1, MS p. 174: derive (4.3) and (4.4) (corrected technology). -/
theorem exercise_4_1 {α φ lam : ℝ} {A L Y : ℝ → ℝ} (hα1 : α < 1) (hφ : 0 < φ)
    (h : simonKremerModel (1 - α) 1 0 α φ lam A L Y (Ici 0)) :
    (∀ t, 0 ≤ t → HasDerivAt A (lam * φ ^ (1 - α)⁻¹ * A t) t) ∧
      ∀ t, 0 ≤ t → A t = Real.exp (lam * φ ^ (1 - α)⁻¹ * t) * A 0 :=
  ⟨fun t ht => (equation_4_3 hα1 hφ h t ht).2, equation_4_4 hα1 hφ h⟩

/-- Acemoglu, Exercise 4.2 (analytic part), MS p. 174: derive (4.7) (corrected technology). In
contrast to (4.4), whose path exists for all dates (`equation_4_4_exists`), every path explodes
by `t* = 1/(λ φ^{1/(1−α)} A(0))`, and one exists up to `t*` (`equation_4_7_exists`). -/
theorem exercise_4_2 {α φ lam T : ℝ} {A L Y : ℝ → ℝ} (hα1 : α < 1) (hφ : 0 < φ) (hlam : 0 < lam)
    (h0 : (0 : ℝ) ∈ Ico 0 T) (h : simonKremerModel (1 - α) 1 1 α φ lam A L Y (Ico 0 T)) :
    T ≤ (lam * φ ^ (1 - α)⁻¹ * A 0)⁻¹ ∧
      ∀ t ∈ Ico 0 T, A t = ((A 0)⁻¹ - lam * φ ^ (1 - α)⁻¹ * t)⁻¹ :=
  equation_4_7 hα1 hφ hlam h0 h

/-- Acemoglu, Exercise 4.3(1), MS p. 174: under (4.2) income per capita is `Y/L = 1/φ` at every
date, whatever the technology and whether (4.1) or (4.6) holds. -/
theorem exercise_4_3_1 {θ μ α φ lam : ℝ} {A L Y : ℝ → ℝ} {S : Set ℝ} (hφ : 0 < φ)
    (h : simonKremerModel θ 1 μ α φ lam A L Y S) : ∀ t ∈ S, Y t / L t = φ⁻¹ := by
  intro t ht
  obtain ⟨-, hL, -, hLY, -⟩ := h t ht
  rw [Real.rpow_one] at hLY
  have hY : Y t ≠ 0 := by
    rintro hY
    rw [hY, mul_zero] at hLY
    linarith
  rw [hLY]
  field_simp

/-- Acemoglu, Exercise 4.3(2), MS p. 175, population: with `L = φ Y^β`, `β ∈ (0,1)` and the
corrected technology, `L = φ^{1/(1−αβ)} A^{(1−α)β/(1−αβ)}`, and the exponent lies in `(0, 1)`. -/
theorem exercise_4_3_2_population {β μ α φ lam : ℝ} {A L Y : ℝ → ℝ} {S : Set ℝ} (hα : 0 ≤ α)
    (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1) (hφ : 0 < φ)
    (h : simonKremerModel (1 - α) β μ α φ lam A L Y S) :
    (0 < (1 - α) * β * (1 - α * β)⁻¹ ∧ (1 - α) * β * (1 - α * β)⁻¹ < 1) ∧
      ∀ t ∈ S, L t = φ ^ (1 - α * β)⁻¹ * A t ^ ((1 - α) * β * (1 - α * β)⁻¹) := by
  have hαβ : α * β < 1 := by nlinarith
  have h1 : 0 < 1 - α * β := by linarith
  have h1α : 0 < 1 - α := by linarith
  refine ⟨⟨by positivity, ?_⟩, fun t ht => (simonKremer_reduction hαβ hφ h t ht).1⟩
  rw [mul_inv_lt_iff₀ h1]
  nlinarith

/-- Acemoglu, Exercise 4.3(2), income per capita: `Y/L = φ^{−(1−α)/(1−αβ)} A^{(1−α)(1−β)/(1−αβ)}`
with a positive exponent, so income per capita rises with technology (unlike Exercise 4.3(1)). -/
theorem exercise_4_3_2_income {β μ α φ lam : ℝ} {A L Y : ℝ → ℝ} {S : Set ℝ} (hα : 0 ≤ α)
    (hα1 : α < 1) (hβ1 : β < 1) (hφ : 0 < φ)
    (h : simonKremerModel (1 - α) β μ α φ lam A L Y S) :
    0 < (1 - α) * (1 - β) * (1 - α * β)⁻¹ ∧
      ∀ t ∈ S, Y t / L t =
        φ ^ (-((1 - α) * (1 - α * β)⁻¹)) * A t ^ ((1 - α) * (1 - β) * (1 - α * β)⁻¹) := by
  have hαβ : α * β < 1 := by nlinarith
  have h1 : 0 < 1 - α * β := by linarith
  have h1α : 0 < 1 - α := by linarith
  have h1β : 0 < 1 - β := by linarith
  refine ⟨by positivity, fun t ht => ?_⟩
  obtain ⟨hA, hL, hY, -, -⟩ := h t ht
  have hLf := (simonKremer_reduction hαβ hφ h t ht).1
  have he : (1 - α * β)⁻¹ * (1 - α * β) = 1 := inv_mul_cancel₀ h1.ne'
  have hlogL : Real.log (L t) = (1 - α * β)⁻¹ * Real.log φ +
      (1 - α) * β * (1 - α * β)⁻¹ * Real.log (A t) := by
    rw [hLf]
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
  have hlogY : Real.log (Y t) = (1 - α) * Real.log (A t) + α * Real.log (L t) := by
    rw [hY]
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
  have hYpos : 0 < Y t := by rw [hY]; positivity
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_rpow]
  linear_combination hlogY + (α - 1) * hlogL - (1 - α) * Real.log (A t) * he

/-- Acemoglu, Exercise 4.3(2) under (4.1): with `p = (1−α)β/(1−αβ) < 1` and
`c = λ φ^{1/(1−αβ)}`, every path on `[0, ∞)` is the explicit sublinear path, technology grows
without bound, and its growth rate `Ȧ/A = c A^{p−1}` tends to zero (no take-off). -/
theorem exercise_4_3_2_linear {β α φ lam : ℝ} {A L Y : ℝ → ℝ} (hα : 0 ≤ α) (hα1 : α < 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hφ : 0 < φ) (hlam : 0 < lam)
    (h : simonKremerModel (1 - α) β 0 α φ lam A L Y (Ici 0)) :
    (∀ t, 0 ≤ t → A t = simonKremerPowerPath (lam * φ ^ (1 - α * β)⁻¹)
      ((1 - α) * β * (1 - α * β)⁻¹) (A 0) t) ∧ Tendsto A atTop atTop ∧
      Tendsto (fun t => lam * φ ^ (1 - α * β)⁻¹ * A t ^ ((1 - α) * β * (1 - α * β)⁻¹) / A t)
        atTop (𝓝 0) := by
  have hαβ : α * β < 1 := by nlinarith
  obtain ⟨⟨-, hp1⟩, -⟩ := exercise_4_3_2_population hα hα1 hβ hβ1 hφ h
  have hred := simonKremer_reduction hαβ hφ h
  set c := lam * φ ^ (1 - α * β)⁻¹ with hcdef
  set p := (1 - α) * β * (1 - α * β)⁻¹ with hpdef
  have hc : 0 < c := by positivity
  have hA0 : 0 < A 0 := (h 0 (Set.mem_Ici.mpr le_rfl)).1
  have hd : ∀ t, 0 ≤ t → HasDerivAt A (c * A t ^ p) t := fun t ht => by
    simpa using (hred t ht).2
  have huniq : ∀ t, 0 ≤ t → A t = simonKremerPowerPath c p (A 0) t := by
    intro t ht
    exact simonKremer_power_unique (T := t + 1) (ne_of_lt hp1) (fun u hu => (h u hu.1).1)
      (fun u hu => hd u hu.1) t ⟨ht, by linarith⟩
  obtain ⟨hsol, htop, hrate⟩ := simonKremer_power_sublinear hc hp1 hA0
  have hev : ∀ᶠ t in atTop, simonKremerPowerPath c p (A 0) t = A t :=
    Filter.eventually_atTop.mpr ⟨0, fun t ht => (huniq t ht).symm⟩
  refine ⟨huniq, htop.congr' hev, hrate.congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 0] with t ht
  rw [huniq t ht]
  exact ((hsol t ht).2.2).symm

/-- Existence for Exercise 4.3(2) under (4.1): from any `A(0) > 0` a path on `[0, ∞)` exists. -/
theorem exercise_4_3_2_linear_exists {β α φ lam A0 : ℝ} (hα : 0 ≤ α) (hα1 : α < 1)
    (hβ1 : β < 1) (hφ : 0 < φ) (hlam : 0 < lam) (hA0 : 0 < A0) :
    ∃ A L Y : ℝ → ℝ, simonKremerModel (1 - α) β 0 α φ lam A L Y (Ici 0) ∧ A 0 = A0 := by
  have hαβ : α * β < 1 := by nlinarith
  have h1 : 0 < 1 - α * β := by linarith
  have hp1 : (1 - α) * β * (1 - α * β)⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ h1]
    nlinarith
  have hc : 0 < lam * φ ^ (1 - α * β)⁻¹ := by positivity
  obtain ⟨hsol, -, -⟩ := simonKremer_power_sublinear hc hp1 hA0
  refine ⟨_, _, _, simonKremer_model_of_path (μ := 0) (θ := 1 - α) (β := β) (lam := lam)
    hαβ hφ (fun t ht => (hsol t ht).1) (fun t ht => ?_),
    simonKremerPowerPath_zero (ne_of_lt hp1) hA0⟩
  rw [add_zero]
  exact (hsol t ht).2.1

/-- Acemoglu, Exercise 4.3(2) under (4.6): `Ȧ = c A^{1+p}` with `1 + p > 1`, so every path on
`[0, T)` has `T ≤ A(0)^{−p}/(p c)` (finite-time take-off persists), and a path exploding at that
date exists. -/
theorem exercise_4_3_2_scale {β α φ lam A0 : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hβ : 0 < β)
    (hβ1 : β < 1) (hφ : 0 < φ) (hlam : 0 < lam) (hA0 : 0 < A0) :
    (∀ (A L Y : ℝ → ℝ) (T : ℝ), simonKremerModel (1 - α) β 1 α φ lam A L Y (Ico 0 T) →
      A 0 = A0 → T ≤ A0 ^ (1 - ((1 - α) * β * (1 - α * β)⁻¹ + 1)) /
        (((1 - α) * β * (1 - α * β)⁻¹ + 1 - 1) * (lam * φ ^ (1 - α * β)⁻¹))) ∧
    ∃ A L Y : ℝ → ℝ, simonKremerModel (1 - α) β 1 α φ lam A L Y
      (Iio (A0 ^ (1 - ((1 - α) * β * (1 - α * β)⁻¹ + 1)) /
        (((1 - α) * β * (1 - α * β)⁻¹ + 1 - 1) * (lam * φ ^ (1 - α * β)⁻¹)))) ∧ A 0 = A0 ∧
      Tendsto A (𝓝[<] (A0 ^ (1 - ((1 - α) * β * (1 - α * β)⁻¹ + 1)) /
        (((1 - α) * β * (1 - α * β)⁻¹ + 1 - 1) * (lam * φ ^ (1 - α * β)⁻¹)))) atTop := by
  have hαβ : α * β < 1 := by nlinarith
  have h1 : 0 < 1 - α * β := by linarith
  have h1α : 0 < 1 - α := by linarith
  have hp0 : 0 < (1 - α) * β * (1 - α * β)⁻¹ := by positivity
  have hp : 1 < (1 - α) * β * (1 - α * β)⁻¹ + 1 := by linarith
  have hc : 0 < lam * φ ^ (1 - α * β)⁻¹ := by positivity
  have hTs : 0 < A0 ^ (1 - ((1 - α) * β * (1 - α * β)⁻¹ + 1)) /
      (((1 - α) * β * (1 - α * β)⁻¹ + 1 - 1) * (lam * φ ^ (1 - α * β)⁻¹)) := by
    have := Real.rpow_pos_of_pos hA0 (1 - ((1 - α) * β * (1 - α * β)⁻¹ + 1))
    have : 0 < (1 - α) * β * (1 - α * β)⁻¹ + 1 - 1 := by linarith
    positivity
  obtain ⟨hex, h0, hlim⟩ := simonKremer_power_exists_blowup hc hp hA0
  refine ⟨fun A L Y T h hA => ?_, ⟨_, _, _, simonKremer_model_of_path (μ := 1) (θ := 1 - α)
    (β := β) (lam := lam) hαβ hφ (fun t ht => (hex t ht).1) (fun t ht => (hex t ht).2), h0,
    hlim⟩⟩
  rcases le_or_gt T 0 with hT | hT
  · linarith
  have hred := simonKremer_reduction hαβ hφ h
  have := simonKremer_power_lifespan hc hp (by rw [hA]; exact hA0) (fun t ht => (h t ht).1)
    (fun t ht => (hred t ht).2)
  rwa [hA] at this

end SimonKremer

end Acemoglu.SolowData
