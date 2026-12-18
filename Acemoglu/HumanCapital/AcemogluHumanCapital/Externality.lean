/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluHumanCapital.WarmGlow

/-! # Physical and human capital with imperfect labour markets (Acemoglu, §10.6)

Acemoglu, *Introduction to Modern Economic Growth*, §10.6 (MS pp. 401–406) and Exercise 10.19.
The production function is written in intensive form, `F(k, h) = h f(k/h)` (`externalityF`),
with `f` a Chapter 2 `IntensiveTechnology`; then `F_k = f'(k/h)` and `F_h = w(k/h)`, with
`w = f − κ f'` (`externality_hasDerivAt_k`, `externality_hasDerivAt_h`). The distribution of
abilities `aᵢ` is a finite one (types `j : ι` with weights `π j > 0`); the book's continuum of
dynasties is replaced by finitely many types.

* Firm problem (10.38): `externality_firm_foc` (an interior optimum satisfies
  `(1 − λ) Σ π_j F_k(k, h_j) = R`), `externality_firm_unique` (all firms choose the same `k̂`).
* Worker first-order condition (10.40) `λ a F_h(k, h) = γ'(h/a)` (`externalityWorkerFOC`):
  `equation_10_40` (necessity), uniqueness `externality_foc_unique`, `ĥ` strictly increasing in
  `k` (`externality_foc_mono_k`), `k/ĥ(k)` strictly increasing (`externality_foc_ratio_mono`),
  `ĥ` increasing in ability `a` (`externality_foc_mono_a`) and in `λ`
  (`externality_foc_mono_lam`). Monotonicity is proved by an order argument, without the
  implicit function theorem (no differentiability of `γ'` needed).
* (10.39), Proposition 10.3 (corrected proof): `externalityRate`, `equation_10_39`
  (strictly decreasing), `proposition_10_3` (at most one `k̂ > 0`, uniqueness of `ĥ_i(k̂)`,
  `ĥ_i` increasing, a lower `R*` raises `k̂` and every `ĥ_i`), `proposition_10_3_no_activity`.
  The proof's claim that `ĥ_i` is concave is false: `proposition_10_3_concavity_printed_false`.
  Instances: `externality_cobbDouglas_foc` (Cobb–Douglas, quadratic cost), and existence of the
  positive-activity equilibrium in `proposition_10_5`.
* Proposition 10.4 (underinvestment): `proposition_10_4`.
* Proposition 10.5, Exercise 10.19 (one type, Cobb–Douglas, quadratic cost): output vanishes at
  `λ ∈ {0, 1}` and is maximised at some `λ* ∈ (0, 1)`: `externalityOutput`, `proposition_10_5`,
  `proposition_10_5_endpoints`, `exercise_10_19`.
* (10.41)–(10.42), Proposition 10.6 (two types): `equation_10_41`, `proposition_10_6`.
* Exercise 10.18 (closed economy, dynamic externality from a rise in `a₁`): `exercise_10_18`
  (with `externality_F_pos`).
-/

namespace Acemoglu.HumanCapital

open Set Filter Topology Acemoglu.Solow Solow1956.Neoclassical
open Solow1956.DiscreteTime (wage)

section Technology

/-- The firm–worker production function in intensive form, `F(k, h) = h f(k/h)`. -/
noncomputable def externalityF (f : ℝ → ℝ) (k h : ℝ) : ℝ := h * f (k / h)

/-- `F_k(k, h) = f'(k/h)`. -/
theorem externality_hasDerivAt_k {f : ℝ → ℝ} {k h : ℝ} (hh : 0 < h)
    (hd : DifferentiableAt ℝ f (k / h)) :
    HasDerivAt (fun k => externalityF f k h) (deriv f (k / h)) k := by
  have : HasDerivAt (fun k => h * f (k / h)) (h * (deriv f (k / h) * (1 / h))) k := by
    have hc := hd.hasDerivAt.comp k ((hasDerivAt_id' k).div_const h)
    exact hc.const_mul h
  unfold externalityF
  convert this using 1
  field_simp

/-- `F_h(k, h) = w(k/h) = f(k/h) − (k/h) f'(k/h)`. -/
theorem externality_hasDerivAt_h {f : ℝ → ℝ} {k h : ℝ} (hh : 0 < h)
    (hd : DifferentiableAt ℝ f (k / h)) :
    HasDerivAt (fun h => externalityF f k h) (wage f (k / h)) h := by
  have hinv : HasDerivAt (fun h => k / h) (-(k / h ^ 2)) h := by
    have := (hasDerivAt_inv hh.ne').const_mul k
    convert this using 1
    · ext x
      simp [div_eq_mul_inv]
    · field_simp
  have : HasDerivAt (fun h => h * f (k / h))
      (1 * f (k / h) + h * (deriv f (k / h) * -(k / h ^ 2))) h := by
    have hc := hd.hasDerivAt.comp h hinv
    exact (hasDerivAt_id' h).mul hc
  unfold externalityF wage
  convert this using 1
  field_simp
  ring

/-- `f'` is strictly decreasing on `(0, ∞)`. -/
theorem externality_deriv_strictAnti {f : ℝ → ℝ} (hf : IntensiveTechnology f) :
    StrictAntiOn (deriv f) (Ioi 0) :=
  (hf.concave.subset Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv
    fun x hx => hf.differentiable x hx

/-- `F(k, h)` is strictly increasing in `k ≥ 0` for `h > 0`. -/
theorem externality_F_strictMono_k {f : ℝ → ℝ} (hf : IntensiveTechnology f) {h : ℝ}
    (hh : 0 < h) : StrictMonoOn (fun k => externalityF f k h) (Ici 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) ≤ x := hx
  have := warmGlow_f_strictMono hf (show x / h ∈ Ici 0 from div_nonneg hx' hh.le)
    (show y / h ∈ Ici 0 from div_nonneg (hx'.trans hxy.le) hh.le)
    (div_lt_div_of_pos_right hxy hh)
  exact mul_lt_mul_of_pos_left this hh

/-- `F(k, h)` is strictly increasing in `h > 0` for `k > 0` (the average product `f(κ)/κ` is
strictly decreasing). -/
theorem externality_F_strictMono_h {f : ℝ → ℝ} (hf : IntensiveTechnology f) {k : ℝ}
    (hk : 0 < k) : StrictMonoOn (fun h => externalityF f k h) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) < x := hx
  have hy' : (0 : ℝ) < y := hy
  have hlt : k / y < k / x := div_lt_div_of_pos_left hk hx' hxy
  have := hf.toWeak.average_strictAnti (show k / y ∈ Ioi 0 from div_pos hk hy')
    (show k / x ∈ Ioi 0 from div_pos hk hx') hlt
  simp only at this
  rw [div_div_eq_mul_div, div_div_eq_mul_div, div_lt_div_iff₀ hk hk] at this
  unfold externalityF
  nlinarith

end Technology

section Workers

/-- The worker's first-order condition (10.40): `λ a F_h(k, h) = γ'(h/a)`, with
`F_h(k, h) = w(k/h)`. -/
def externalityWorkerFOC (f γ' : ℝ → ℝ) (lam a k h : ℝ) : Prop :=
  lam * a * wage f (k / h) = γ' (h / a)

/-- Acemoglu, (10.40), MS p. 402: an interior maximiser `h > 0` of the worker's objective
`λ F(k, h) + R b − γ(h/a)` satisfies `λ a F_h(k, h) = γ'(h/a)`. -/
theorem equation_10_40 {f γ γ' : ℝ → ℝ} {lam a k R b hs : ℝ} (ha : 0 < a) (hs0 : 0 < hs)
    (hdf : DifferentiableAt ℝ f (k / hs)) (hd : HasDerivAt γ (γ' (hs / a)) (hs / a))
    (hmax : ∀ h, 0 < h → lam * externalityF f k h + R * b - γ (h / a) ≤
      lam * externalityF f k hs + R * b - γ (hs / a)) :
    externalityWorkerFOC f γ' lam a k hs := by
  have hloc : IsLocalMax (fun h => lam * externalityF f k h + R * b - γ (h / a)) hs := by
    filter_upwards [Ioi_mem_nhds hs0] with h hh
    exact hmax h hh
  have hD : HasDerivAt (fun h => lam * externalityF f k h + R * b - γ (h / a))
      (lam * wage f (k / hs) - γ' (hs / a) / a) hs := by
    have h1 := ((externality_hasDerivAt_h hs0 hdf).const_mul lam).add_const (R * b)
    have h2 := hd.comp hs ((hasDerivAt_id' hs).div_const a)
    refine (h1.sub h2).congr_deriv ?_
    ring
  have := hloc.hasDerivAt_eq_zero hD
  unfold externalityWorkerFOC
  field_simp at this
  linarith

/-- Uniqueness of `ĥ(k)`: for `k > 0`, at most one `h > 0` satisfies (10.40) (`w` strictly
increasing, `γ'` strictly increasing, `λ a > 0`). -/
theorem externality_foc_unique {f γ' : ℝ → ℝ} (hf : IntensiveTechnology f)
    (hγ' : StrictMonoOn γ' (Ioi 0)) {lam a k h₁ h₂ : ℝ} (hlam : 0 < lam) (ha : 0 < a)
    (hk : 0 < k) (h₁0 : 0 < h₁) (h₂0 : 0 < h₂) (e₁ : externalityWorkerFOC f γ' lam a k h₁)
    (e₂ : externalityWorkerFOC f γ' lam a k h₂) : h₁ = h₂ := by
  unfold externalityWorkerFOC at e₁ e₂
  have hw := hf.wage_strictMono
  have hla : 0 < lam * a := mul_pos hlam ha
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 := hγ' (show h₁ / a ∈ Ioi 0 from div_pos h₁0 ha)
      (show h₂ / a ∈ Ioi 0 from div_pos h₂0 ha) (div_lt_div_of_pos_right h ha)
    have h2 := hw (show k / h₂ ∈ Ioi 0 from div_pos hk h₂0)
      (show k / h₁ ∈ Ioi 0 from div_pos hk h₁0) (div_lt_div_of_pos_left hk h₁0 h)
    rw [← e₁, ← e₂] at h1
    nlinarith
  · have h1 := hγ' (show h₂ / a ∈ Ioi 0 from div_pos h₂0 ha)
      (show h₁ / a ∈ Ioi 0 from div_pos h₁0 ha) (div_lt_div_of_pos_right h ha)
    have h2 := hw (show k / h₁ ∈ Ioi 0 from div_pos hk h₁0)
      (show k / h₂ ∈ Ioi 0 from div_pos hk h₂0) (div_lt_div_of_pos_left hk h₂0 h)
    rw [← e₁, ← e₂] at h1
    nlinarith

/-- Acemoglu, MS p. 402 (by (10.29)): `ĥ(k)` is strictly increasing in `k`. -/
theorem externality_foc_mono_k {f γ' : ℝ → ℝ} (hf : IntensiveTechnology f)
    (hγ' : StrictMonoOn γ' (Ioi 0)) {lam a k₁ k₂ h₁ h₂ : ℝ} (hlam : 0 < lam) (ha : 0 < a)
    (hk₁ : 0 < k₁) (hk : k₁ < k₂) (h₁0 : 0 < h₁) (h₂0 : 0 < h₂)
    (e₁ : externalityWorkerFOC f γ' lam a k₁ h₁) (e₂ : externalityWorkerFOC f γ' lam a k₂ h₂) :
    h₁ < h₂ := by
  unfold externalityWorkerFOC at e₁ e₂
  have hla : 0 < lam * a := mul_pos hlam ha
  by_contra hle
  rw [not_lt] at hle
  have h1 : γ' (h₂ / a) ≤ γ' (h₁ / a) :=
    hγ'.monotoneOn (show h₂ / a ∈ Ioi 0 from div_pos h₂0 ha)
      (show h₁ / a ∈ Ioi 0 from div_pos h₁0 ha) (div_le_div_of_nonneg_right hle ha.le)
  have hr : k₁ / h₁ < k₂ / h₂ :=
    (div_le_div_of_nonneg_left hk₁.le h₂0 hle).trans_lt (div_lt_div_of_pos_right hk h₂0)
  have h2 := hf.wage_strictMono (show k₁ / h₁ ∈ Ioi 0 from div_pos hk₁ h₁0)
    (show k₂ / h₂ ∈ Ioi 0 from div_pos (hk₁.trans hk) h₂0) hr
  rw [← e₁, ← e₂] at h1
  nlinarith

/-- The effective capital–skill ratio `k/ĥ(k)` is strictly increasing in `k` (this, not concavity
of `ĥ`, is what makes the left side of (10.39) decreasing). -/
theorem externality_foc_ratio_mono {f γ' : ℝ → ℝ} (hf : IntensiveTechnology f)
    (hγ' : StrictMonoOn γ' (Ioi 0)) {lam a k₁ k₂ h₁ h₂ : ℝ} (hlam : 0 < lam) (ha : 0 < a)
    (hk₁ : 0 < k₁) (hk : k₁ < k₂) (h₁0 : 0 < h₁) (h₂0 : 0 < h₂)
    (e₁ : externalityWorkerFOC f γ' lam a k₁ h₁) (e₂ : externalityWorkerFOC f γ' lam a k₂ h₂) :
    k₁ / h₁ < k₂ / h₂ := by
  have hh := externality_foc_mono_k hf hγ' hlam ha hk₁ hk h₁0 h₂0 e₁ e₂
  unfold externalityWorkerFOC at e₁ e₂
  have hla : 0 < lam * a := mul_pos hlam ha
  have h1 := hγ' (show h₁ / a ∈ Ioi 0 from div_pos h₁0 ha)
    (show h₂ / a ∈ Ioi 0 from div_pos h₂0 ha) (div_lt_div_of_pos_right hh ha)
  rw [← e₁, ← e₂] at h1
  have h2 : wage f (k₁ / h₁) < wage f (k₂ / h₂) := lt_of_mul_lt_mul_left h1 hla.le
  by_contra hle
  rw [not_lt] at hle
  have := hf.toWeak.wage_monotoneOn (show k₂ / h₂ ∈ Ioi 0 from div_pos (hk₁.trans hk) h₂0)
    (show k₁ / h₁ ∈ Ioi 0 from div_pos hk₁ h₁0) hle
  linarith

/-- Acemoglu, MS p. 405 ("`ĥ₁(k) > ĥ₂(k)` since `a₁ > a₂`"): `ĥ(k)` is strictly increasing in
ability `a`. -/
theorem externality_foc_mono_a {f γ' : ℝ → ℝ} (hf : IntensiveTechnology f)
    (hγ' : StrictMonoOn γ' (Ioi 0)) {lam a₁ a₂ k h₁ h₂ : ℝ} (hlam : 0 < lam) (ha₂ : 0 < a₂)
    (ha : a₂ < a₁) (hk : 0 < k) (h₁0 : 0 < h₁) (h₂0 : 0 < h₂)
    (e₁ : externalityWorkerFOC f γ' lam a₁ k h₁) (e₂ : externalityWorkerFOC f γ' lam a₂ k h₂) :
    h₂ < h₁ := by
  unfold externalityWorkerFOC at e₁ e₂
  have ha₁ : 0 < a₁ := ha₂.trans ha
  by_contra hle
  rw [not_lt] at hle
  have hlt : h₁ / a₁ < h₂ / a₂ := by
    rw [div_lt_div_iff₀ ha₁ ha₂]
    nlinarith
  have h1 := hγ' (show h₁ / a₁ ∈ Ioi 0 from div_pos h₁0 ha₁)
    (show h₂ / a₂ ∈ Ioi 0 from div_pos h₂0 ha₂) hlt
  have h2 := hf.toWeak.wage_monotoneOn (show k / h₂ ∈ Ioi 0 from div_pos hk h₂0)
    (show k / h₁ ∈ Ioi 0 from div_pos hk h₁0) (div_le_div_of_nonneg_left hk.le h₁0 hle)
  have hw : 0 < wage f (k / h₂) := hf.toWeak.wage_pos (div_pos hk h₂0)
  rw [← e₁, ← e₂] at h1
  have : lam * a₂ * wage f (k / h₂) < lam * a₁ * wage f (k / h₂) := by
    have := mul_pos hlam hw
    nlinarith
  have : lam * a₁ * wage f (k / h₂) ≤ lam * a₁ * wage f (k / h₁) :=
    mul_le_mul_of_nonneg_left h2 (mul_pos hlam ha₁).le
  linarith

/-- Acemoglu, MS p. 404: `ĥ(k)` is strictly increasing in the worker's share `λ`; in particular
the planner's `h̄(k)` (the condition with `λ` replaced by `1`) exceeds `ĥ(k)` for `λ < 1`. -/
theorem externality_foc_mono_lam {f γ' : ℝ → ℝ} (hf : IntensiveTechnology f)
    (hγ' : StrictMonoOn γ' (Ioi 0)) {lam₁ lam₂ a k h₁ h₂ : ℝ} (hlam₁ : 0 < lam₁)
    (hlam : lam₁ < lam₂) (ha : 0 < a) (hk : 0 < k) (h₁0 : 0 < h₁) (h₂0 : 0 < h₂)
    (e₁ : externalityWorkerFOC f γ' lam₁ a k h₁) (e₂ : externalityWorkerFOC f γ' lam₂ a k h₂) :
    h₁ < h₂ := by
  unfold externalityWorkerFOC at e₁ e₂
  by_contra hle
  rw [not_lt] at hle
  have h1 : γ' (h₂ / a) ≤ γ' (h₁ / a) :=
    hγ'.monotoneOn (show h₂ / a ∈ Ioi 0 from div_pos h₂0 ha)
      (show h₁ / a ∈ Ioi 0 from div_pos h₁0 ha) (div_le_div_of_nonneg_right hle ha.le)
  have h2 := hf.toWeak.wage_monotoneOn (show k / h₁ ∈ Ioi 0 from div_pos hk h₁0)
    (show k / h₂ ∈ Ioi 0 from div_pos hk h₂0) (div_le_div_of_nonneg_left hk.le h₂0 hle)
  have hw : 0 < wage f (k / h₁) := hf.toWeak.wage_pos (div_pos hk h₁0)
  rw [← e₁, ← e₂] at h1
  have : lam₁ * a * wage f (k / h₁) < lam₂ * a * wage f (k / h₁) := by
    have := mul_pos ha hw
    nlinarith
  have : lam₂ * a * wage f (k / h₁) ≤ lam₂ * a * wage f (k / h₂) :=
    mul_le_mul_of_nonneg_left h2 (mul_pos (hlam₁.trans hlam) ha).le
  linarith

end Workers

section Firms

variable {ι : Type*} [Fintype ι]

/-- Acemoglu, (10.38), MS p. 402: an interior optimum `k > 0` of the firm's expected profit
`(1 − λ) Σ_j π_j F(k, h_j) − R k` satisfies `(1 − λ) Σ_j π_j F_k(k, h_j) = R`. -/
theorem externality_firm_foc {f : ℝ → ℝ} (hf : IntensiveTechnology f) {lam R ks : ℝ}
    {π hj : ι → ℝ} (hks : 0 < ks) (hh : ∀ j, 0 < hj j)
    (hmax : ∀ k, 0 < k → (1 - lam) * ∑ j, π j * externalityF f k (hj j) - R * k ≤
      (1 - lam) * ∑ j, π j * externalityF f ks (hj j) - R * ks) :
    (1 - lam) * ∑ j, π j * deriv f (ks / hj j) = R := by
  have hloc : IsLocalMax (fun k => (1 - lam) * ∑ j, π j * externalityF f k (hj j) - R * k) ks := by
    filter_upwards [Ioi_mem_nhds hks] with k hk
    exact hmax k hk
  have hD : HasDerivAt (fun k => (1 - lam) * ∑ j, π j * externalityF f k (hj j) - R * k)
      ((1 - lam) * ∑ j, π j * deriv f (ks / hj j) - R) ks := by
    have hs : HasDerivAt (fun k => ∑ j, π j * externalityF f k (hj j))
        (∑ j, π j * deriv f (ks / hj j)) ks := by
      have := HasDerivAt.fun_sum (u := Finset.univ) (A := fun j k => π j * externalityF f k (hj j))
        (A' := fun j => π j * deriv f (ks / hj j)) (x := ks) fun j _ =>
        (externality_hasDerivAt_k (hh j) (hf.differentiable _ (div_pos hks (hh j)))).const_mul
          (π j)
      exact this
    exact ((hs.const_mul (1 - lam)).sub ((hasDerivAt_id' ks).const_mul R)).congr_deriv
      (by ring)
  have := hloc.hasDerivAt_eq_zero hD
  linarith

/-- Acemoglu, MS p. 402: the left side of the firm's condition, `Σ_j π_j F_k(k, h_j)`, is strictly
decreasing in `k` for given `h_j > 0` (weights `π_j > 0`), so all firms choose the same `k̂`. -/
theorem externality_firm_unique [Nonempty ι] {f : ℝ → ℝ} (hf : IntensiveTechnology f)
    {c R k₁ k₂ : ℝ} {π hj : ι → ℝ} (hc : 0 < c) (hπ : ∀ j, 0 < π j) (hh : ∀ j, 0 < hj j)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (e₁ : c * ∑ j, π j * deriv f (k₁ / hj j) = R)
    (e₂ : c * ∑ j, π j * deriv f (k₂ / hj j) = R) : k₁ = k₂ := by
  have hanti : ∀ x y, 0 < x → x < y →
      c * ∑ j, π j * deriv f (y / hj j) < c * ∑ j, π j * deriv f (x / hj j) := by
    intro x y hx hxy
    refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      fun j _ => mul_lt_mul_of_pos_left ?_ (hπ j)) hc
    exact externality_deriv_strictAnti hf (show x / hj j ∈ Ioi 0 from div_pos hx (hh j))
      (show y / hj j ∈ Ioi 0 from div_pos (hx.trans hxy) (hh j))
      (div_lt_div_of_pos_right hxy (hh j))
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hanti _ _ hk₁ h
    linarith
  · have := hanti _ _ hk₂ h
    linarith

end Firms

section Equilibrium

variable {ι : Type*} [Fintype ι]

/-- The left side of (10.39) with a general coefficient `c` (`c = 1 − λ` in equilibrium, `c = 1`
for the planner): `k ↦ c Σ_j π_j F_k(k, ĥ_j(k)) = c Σ_j π_j f'(k/ĥ_j(k))`. -/
noncomputable def externalityRate (f : ℝ → ℝ) (c : ℝ) (π : ι → ℝ) (hh : ι → ℝ → ℝ) (k : ℝ) :
    ℝ :=
  c * ∑ j, π j * deriv f (k / hh j k)

/-- Acemoglu, (10.39), MS p. 403 (corrected argument): if every `ĥ_j` solves (10.40) at every
`k > 0`, the left side of (10.39) is strictly decreasing in `k`. The reason is that `k/ĥ_j(k)`
is strictly increasing (`externality_foc_ratio_mono`), not that `ĥ_j` is concave. -/
theorem equation_10_39 [Nonempty ι] {f γ' : ℝ → ℝ} (hf : IntensiveTechnology f)
    (hγ' : StrictMonoOn γ' (Ioi 0)) {lam c : ℝ} {π a : ι → ℝ} {hh : ι → ℝ → ℝ} (hlam : 0 < lam)
    (hc : 0 < c) (hπ : ∀ j, 0 < π j) (ha : ∀ j, 0 < a j) (hpos : ∀ j k, 0 < k → 0 < hh j k)
    (hfoc : ∀ j k, 0 < k → externalityWorkerFOC f γ' lam (a j) k (hh j k)) :
    StrictAntiOn (externalityRate f c π hh) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) < x := hx
  have hy' : (0 : ℝ) < y := hy
  refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    fun j _ => mul_lt_mul_of_pos_left ?_ (hπ j)) hc
  exact externality_deriv_strictAnti hf (show x / hh j x ∈ Ioi 0 from div_pos hx' (hpos j x hx'))
    (show y / hh j y ∈ Ioi 0 from div_pos hy' (hpos j y hy'))
    (externality_foc_ratio_mono hf hγ' hlam (ha j) hx' hxy (hpos j x hx') (hpos j y hy')
      (hfoc j x hx') (hfoc j y hy'))

/-- Acemoglu, Proposition 10.3, MS p. 403 (open economy, corrected proof): (i) at most one
`k̂ > 0` satisfies (10.39); (ii) given `k̂`, each `ĥ_i(k̂)` is the unique positive solution of
(10.40); (iii) `ĥ_i` is strictly increasing in `k`; (iv) a lower `R*` gives a strictly higher
`k̂` and strictly higher `ĥ_i(k̂)` for every type. Existence of `k̂` needs range conditions not
stated in the book (an instance: `proposition_10_5`). -/
theorem proposition_10_3 [Nonempty ι] {f γ' : ℝ → ℝ} (hf : IntensiveTechnology f)
    (hγ' : StrictMonoOn γ' (Ioi 0)) {lam : ℝ} {π a : ι → ℝ} {hh : ι → ℝ → ℝ} (hlam : 0 < lam)
    (hlam1 : lam < 1) (hπ : ∀ j, 0 < π j) (ha : ∀ j, 0 < a j)
    (hpos : ∀ j k, 0 < k → 0 < hh j k)
    (hfoc : ∀ j k, 0 < k → externalityWorkerFOC f γ' lam (a j) k (hh j k)) :
    (∀ R k₁ k₂, 0 < k₁ → 0 < k₂ → externalityRate f (1 - lam) π hh k₁ = R →
      externalityRate f (1 - lam) π hh k₂ = R → k₁ = k₂) ∧
    (∀ j k h, 0 < k → 0 < h → externalityWorkerFOC f γ' lam (a j) k h → h = hh j k) ∧
    (∀ j, StrictMonoOn (hh j) (Ioi 0)) ∧
    (∀ R₁ R₂ k₁ k₂, 0 < k₁ → 0 < k₂ → R₁ < R₂ → externalityRate f (1 - lam) π hh k₁ = R₁ →
      externalityRate f (1 - lam) π hh k₂ = R₂ → k₂ < k₁ ∧ ∀ j, hh j k₂ < hh j k₁) := by
  have hanti := equation_10_39 hf hγ' hlam (by linarith : (0 : ℝ) < 1 - lam) hπ ha hpos hfoc
  have hmono : ∀ j, StrictMonoOn (hh j) (Ioi 0) := fun j x hx y hy hxy =>
    externality_foc_mono_k hf hγ' hlam (ha j) hx hxy (hpos j x hx) (hpos j y hy)
      (hfoc j x hx) (hfoc j y hy)
  refine ⟨fun R k₁ k₂ hk₁ hk₂ e₁ e₂ => hanti.injOn hk₁ hk₂ (e₁.trans e₂.symm),
    fun j k h hk h0 e => externality_foc_unique hf hγ' hlam (ha j) hk h0 (hpos j k hk) e
      (hfoc j k hk), hmono, fun R₁ R₂ k₁ k₂ hk₁ hk₂ hR e₁ e₂ => ?_⟩
  have hlt : k₂ < k₁ := by
    by_contra hle
    rw [not_lt] at hle
    have := hanti.antitoneOn hk₁ hk₂ hle
    linarith
  exact ⟨hlt, fun j => hmono j hk₂ hk₁ hlt⟩

/-- Acemoglu, Proposition 10.3, MS p. 403 (no-activity equilibrium): if `F(0, h) = 0` and
`F(k, 0) = 0` and `γ` is nondecreasing on `[0, ∞)`, then `h = 0` is a best response to `k = 0`
and `k = 0` is a best response to `h_j = 0` for all `j` (with `R > 0`). -/
theorem proposition_10_3_no_activity {F : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {lam a R b : ℝ} {π : ι → ℝ}
    (hF0h : ∀ h, F 0 h = 0) (hFk0 : ∀ k, F k 0 = 0) (hγ : MonotoneOn γ (Ici 0)) (ha : 0 < a)
    (hR : 0 < R) :
    (∀ h, 0 ≤ h → lam * F 0 h + R * b - γ (h / a) ≤ lam * F 0 0 + R * b - γ (0 / a)) ∧
    (∀ k, 0 ≤ k → (1 - lam) * ∑ j, π j * F k 0 - R * k ≤
      (1 - lam) * ∑ j, π j * F 0 0 - R * 0) := by
  refine ⟨fun h hh => ?_, fun k hk => ?_⟩
  · have := hγ (show (0 : ℝ) / a ∈ Ici 0 by simp) (show h / a ∈ Ici 0 from div_nonneg hh ha.le)
      (by rw [zero_div]; exact div_nonneg hh ha.le)
    rw [hF0h, hF0h]
    linarith
  · simp only [hFk0, mul_zero, Finset.sum_const_zero, sub_zero, zero_sub, neg_nonpos]
    exact mul_nonneg hR.le hk

/-- Acemoglu, Proposition 10.4, MS p. 404 (underinvestment): let `h̄_j` solve the planner's
condition (10.40) with `λ` replaced by `1`, and `k̄` solve `Σ_j π_j F_k(k̄, h̄_j(k̄)) = R*`. Then
`h̄_j(k) > ĥ_j(k)` for all `k > 0`, `k̄ > k̂` and `h̄_j(k̄) > ĥ_j(k̂)`. -/
theorem proposition_10_4 [Nonempty ι] {f γ' : ℝ → ℝ} (hf : IntensiveTechnology f)
    (hγ' : StrictMonoOn γ' (Ioi 0)) {lam R kh kb : ℝ} {π a : ι → ℝ} {hh hb : ι → ℝ → ℝ}
    (hlam : 0 < lam) (hlam1 : lam < 1) (hπ : ∀ j, 0 < π j) (ha : ∀ j, 0 < a j)
    (hpos : ∀ j k, 0 < k → 0 < hh j k)
    (hfoc : ∀ j k, 0 < k → externalityWorkerFOC f γ' lam (a j) k (hh j k))
    (hbpos : ∀ j k, 0 < k → 0 < hb j k)
    (hbfoc : ∀ j k, 0 < k → externalityWorkerFOC f γ' 1 (a j) k (hb j k))
    (hkh : 0 < kh) (hkb : 0 < kb) (eh : externalityRate f (1 - lam) π hh kh = R)
    (eb : externalityRate f 1 π hb kb = R) :
    (∀ j k, 0 < k → hh j k < hb j k) ∧ kh < kb ∧ ∀ j, hh j kh < hb j kb := by
  have hlt : ∀ j k, 0 < k → hh j k < hb j k := fun j k hk =>
    externality_foc_mono_lam hf hγ' hlam hlam1 (ha j) hk (hpos j k hk) (hbpos j k hk)
      (hfoc j k hk) (hbfoc j k hk)
  have hbanti := equation_10_39 hf hγ' one_pos one_pos hπ ha hbpos hbfoc
  -- the planner's rate exceeds the equilibrium rate at `k̂`
  have hgt : externalityRate f (1 - lam) π hh kh < externalityRate f 1 π hb kh := by
    unfold externalityRate
    have hS : 0 < ∑ j, π j * deriv f (kh / hh j kh) := by
      refine Finset.sum_pos (fun j _ => mul_pos (hπ j) ?_) Finset.univ_nonempty
      exact hf.marginal_positive _ (div_pos hkh (hpos j kh hkh))
    have hle : ∑ j, π j * deriv f (kh / hh j kh) < ∑ j, π j * deriv f (kh / hb j kh) := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ =>
        mul_lt_mul_of_pos_left ?_ (hπ j)
      exact externality_deriv_strictAnti hf
        (show kh / hb j kh ∈ Ioi 0 from div_pos hkh (hbpos j kh hkh))
        (show kh / hh j kh ∈ Ioi 0 from div_pos hkh (hpos j kh hkh))
        (div_lt_div_of_pos_left hkh (hpos j kh hkh) (hlt j kh hkh))
    nlinarith
  have hk : kh < kb := by
    by_contra hle
    rw [not_lt] at hle
    have := hbanti.antitoneOn hkb hkh hle
    linarith
  refine ⟨hlt, hk, fun j => (hlt j kh hkh).trans ?_⟩
  exact externality_foc_mono_k hf hγ' one_pos (ha j) hkh hk (hbpos j kh hkh) (hbpos j kb hkb)
    (hbfoc j kh hkh) (hbfoc j kb hkb)

end Equilibrium

section Instances

/-- The Cobb–Douglas wage `w(u) = (1 − α) u^α` for `f(u) = u^α`. -/
theorem externality_cobbDouglas_wage {α u : ℝ} (hu : 0 < u) :
    wage (fun y => y ^ α) u = (1 - α) * u ^ α := by
  have := warmGlow_cobbDouglas_foc (α := α) one_pos hu
  simpa using this

/-- Non-vacuity of the hypotheses of `equation_10_39` and `proposition_10_3`: with `f(u) = u^α`
and `γ(e) = e²/2` (`γ' = id`), `ĥ(k) = (λ a² (1 − α) k^α)^{1/(1+α)}` solves (10.40) at every
`k > 0`. -/
theorem externality_cobbDouglas_foc {α lam a k : ℝ} (hα : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    (ha : 0 < a) (hk : 0 < k) :
    0 < (lam * a ^ 2 * (1 - α) * k ^ α) ^ (1 + α)⁻¹ ∧
      externalityWorkerFOC (fun y => y ^ α) id lam a k
        ((lam * a ^ 2 * (1 - α) * k ^ α) ^ (1 + α)⁻¹) := by
  have hkα := Real.rpow_pos_of_pos hk α
  have hc : 0 < lam * a ^ 2 * (1 - α) * k ^ α := by
    have : 0 < 1 - α := by linarith
    positivity
  set h := (lam * a ^ 2 * (1 - α) * k ^ α) ^ (1 + α)⁻¹ with hdef
  have hh : 0 < h := Real.rpow_pos_of_pos hc _
  refine ⟨hh, ?_⟩
  have e1 : h ^ (1 + α) = lam * a ^ 2 * (1 - α) * k ^ α :=
    Real.rpow_inv_rpow hc.le (by linarith)
  have e2 : h ^ (1 + α) = h * h ^ α := by rw [Real.rpow_add hh, Real.rpow_one]
  have hhα := Real.rpow_pos_of_pos hh α
  have key : h * h ^ α = lam * a ^ 2 * (1 - α) * k ^ α := by rw [← e2, e1]
  unfold externalityWorkerFOC
  rw [externality_cobbDouglas_wage (div_pos hk hh), Real.div_rpow hk.le hh.le]
  simp only [id]
  field_simp
  linarith [key]

/-- The marginal cost `γ'(e) = e/√(1+e²)` of `γ(e) = √(1+e²)` is strictly increasing on `(0, ∞)`. -/
theorem externality_sqrtCost_strictMono :
    StrictMonoOn (fun e : ℝ => e / Real.sqrt (1 + e ^ 2)) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) < x := hx
  have hs : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have ht : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + x ^ 2 by positivity)
  have ht2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + y ^ 2 by positivity)
  simp only
  rw [div_lt_div_iff₀ hs ht]
  by_contra hle
  rw [not_lt] at hle
  have hy' : 0 < y := hx'.trans hxy
  have h1 : 0 ≤ y * Real.sqrt (1 + x ^ 2) := by positivity
  have h2 := mul_le_mul hle hle h1 (by positivity)
  nlinarith [mul_pos hx' hy', mul_pos (sub_pos.mpr hxy) (add_pos hx' hy')]

/-- `γ(e) = √(1+e²)` has derivative `e/√(1+e²)`. -/
theorem externality_sqrtCost_hasDerivAt (e : ℝ) :
    HasDerivAt (fun e : ℝ => Real.sqrt (1 + e ^ 2)) (e / Real.sqrt (1 + e ^ 2)) e := by
  have hpos : (0 : ℝ) < 1 + e ^ 2 := by positivity
  have h : HasDerivAt (fun e : ℝ => Real.sqrt (1 + e ^ 2))
      (1 / (2 * Real.sqrt (1 + e ^ 2)) * ((2 : ℕ) * e ^ (2 - 1))) e := by
    have := (Real.hasDerivAt_sqrt hpos.ne').comp e ((hasDerivAt_pow 2 e).const_add 1)
    exact this
  refine h.congr_deriv ?_
  have : Real.sqrt (1 + e ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  push_cast
  field_simp

/-- `γ(e) = √(1+e²)` is strictly convex on `[0, ∞)`. -/
theorem externality_sqrtCost_strictConvex :
    StrictConvexOn ℝ (Ici 0) (fun e : ℝ => Real.sqrt (1 + e ^ 2)) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) (by fun_prop) ?_
  rw [interior_Ici]
  intro x hx y hy hxy
  rw [(externality_sqrtCost_hasDerivAt x).deriv, (externality_sqrtCost_hasDerivAt y).deriv]
  exact externality_sqrtCost_strictMono hx hy hxy

/-- In the counterexample (`f(u) = u^{1/2}`, `λ = 1/2`, `a = 1`, `γ' (e) = e/√(1+e²)`), the
condition (10.40) at `(k, h)` is equivalent to the polynomial identity `k (1 + h²) = 16 h³`. -/
theorem externality_sqrt_foc_iff {k h : ℝ} (hk : 0 < k) (hh : 0 < h) :
    externalityWorkerFOC (fun y => y ^ (1 / 2 : ℝ)) (fun e => e / Real.sqrt (1 + e ^ 2)) (1 / 2) 1
      k h → k * (1 + h ^ 2) = 16 * h ^ 3 := by
  intro e
  unfold externalityWorkerFOC at e
  rw [externality_cobbDouglas_wage (div_pos hk hh), div_one, ← Real.sqrt_eq_rpow] at e
  simp only at e
  have hq : 0 ≤ k / h := (div_pos hk hh).le
  have h1 : (0 : ℝ) ≤ 1 + h ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + h ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have e' : Real.sqrt (k / h) * Real.sqrt (1 + h ^ 2) = 4 * h := by
    field_simp at e
    linarith
  have h3 : k / h * (1 + h ^ 2) = 16 * h ^ 2 := by
    rw [← Real.sq_sqrt hq, ← Real.sq_sqrt h1]
    calc Real.sqrt (k / h) ^ 2 * Real.sqrt (1 + h ^ 2) ^ 2
        = (Real.sqrt (k / h) * Real.sqrt (1 + h ^ 2)) ^ 2 := by ring
      _ = 16 * h ^ 2 := by rw [e']; ring
  field_simp at h3
  linarith

/-- Acemoglu, proof of Proposition 10.3, MS p. 403, as printed: "since `γ` is strictly convex,
`ĥ_i(k)` is strictly concave" is false. With `F(k, h) = √(k h)` (Cobb–Douglas, Assumptions 1–2),
`λ = 1/2`, `a = 1` and the strictly convex `γ(e) = √(1+e²)`, the solutions of (10.40) at
`k = 128/5, 216/5, 1024/17` are `h = 2, 3, 4`, and no function through these three points is
concave. (The conclusion of the proposition survives: see `equation_10_39`.) -/
theorem proposition_10_3_concavity_printed_false :
    StrictConvexOn ℝ (Ici 0) (fun e : ℝ => Real.sqrt (1 + e ^ 2)) ∧
    (∀ e, HasDerivAt (fun e : ℝ => Real.sqrt (1 + e ^ 2)) (e / Real.sqrt (1 + e ^ 2)) e) ∧
    (∃ hh : ℝ → ℝ, ∀ k ∈ ({128 / 5, 216 / 5, 1024 / 17} : Set ℝ), 0 < hh k ∧
      externalityWorkerFOC (fun y => y ^ (1 / 2 : ℝ)) (fun e => e / Real.sqrt (1 + e ^ 2))
        (1 / 2) 1 k (hh k)) ∧
    ∀ hh : ℝ → ℝ, (∀ k ∈ ({128 / 5, 216 / 5, 1024 / 17} : Set ℝ), 0 < hh k ∧
      externalityWorkerFOC (fun y => y ^ (1 / 2 : ℝ)) (fun e => e / Real.sqrt (1 + e ^ 2))
        (1 / 2) 1 k (hh k)) → ¬ ConcaveOn ℝ (Ioi 0) hh := by
  -- the three solutions
  have sol : ∀ k h : ℝ, 0 < k → 0 < h → k * (1 + h ^ 2) = 16 * h ^ 3 →
      externalityWorkerFOC (fun y => y ^ (1 / 2 : ℝ)) (fun e => e / Real.sqrt (1 + e ^ 2))
        (1 / 2) 1 k h := by
    intro k h hk hh e
    unfold externalityWorkerFOC
    rw [externality_cobbDouglas_wage (div_pos hk hh), div_one, ← Real.sqrt_eq_rpow]
    have hk' : k = 16 * h ^ 3 / (1 + h ^ 2) := by
      field_simp
      linarith
    have hq : k / h = (4 * h / Real.sqrt (1 + h ^ 2)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity), hk']
      field_simp
      ring
    rw [hq, Real.sqrt_sq (by positivity)]
    have hs : 0 < Real.sqrt (1 + h ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp
    ring
  refine ⟨externality_sqrtCost_strictConvex, externality_sqrtCost_hasDerivAt, ?_, ?_⟩
  · refine ⟨fun k => if k = 128 / 5 then 2 else if k = 216 / 5 then 3 else 4, ?_⟩
    intro k hk
    simp only [mem_insert_iff, mem_singleton_iff] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨by norm_num, by simpa using sol (128 / 5) 2 (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num, by simpa using sol (216 / 5) 3 (by norm_num) (by norm_num) (by norm_num)⟩
    · refine ⟨by norm_num, ?_⟩
      have := sol (1024 / 17) 4 (by norm_num) (by norm_num) (by norm_num)
      simpa [show (1024 / 17 : ℝ) ≠ 128 / 5 by norm_num, show (1024 / 17 : ℝ) ≠ 216 / 5 by norm_num]
        using this
  · intro hh hfoc hconc
    have p1 := hfoc (128 / 5) (by simp)
    have p2 := hfoc (216 / 5) (by simp)
    have p3 := hfoc (1024 / 17) (by simp)
    have q1 := externality_sqrt_foc_iff (by norm_num) p1.1 p1.2
    have q2 := externality_sqrt_foc_iff (by norm_num) p2.1 p2.2
    have q3 := externality_sqrt_foc_iff (by norm_num) p3.1 p3.2
    have hp1 := p1.1
    have hp2 := p2.1
    have hp3 := p3.1
    have v1 : hh (128 / 5) = 2 := by
      nlinarith [sq_nonneg (hh (128 / 5)), sq_nonneg (hh (128 / 5) - 2)]
    have v2 : hh (216 / 5) = 3 := by
      nlinarith [sq_nonneg (hh (216 / 5)), sq_nonneg (hh (216 / 5) - 3)]
    have v3 : hh (1024 / 17) = 4 := by
      nlinarith [sq_nonneg (hh (1024 / 17)), sq_nonneg (hh (1024 / 17) - 4)]
    have := hconc.2 (show (128 / 5 : ℝ) ∈ Ioi 0 by norm_num)
      (show (1024 / 17 : ℝ) ∈ Ioi 0 by norm_num) (show (0 : ℝ) ≤ 181 / 368 by norm_num)
      (show (0 : ℝ) ≤ 187 / 368 by norm_num) (by norm_num)
    rw [show (181 / 368 : ℝ) • (128 / 5 : ℝ) + (187 / 368 : ℝ) • (1024 / 17 : ℝ) = 216 / 5 by
      norm_num, smul_eq_mul, smul_eq_mul, v1, v2, v3] at this
    norm_num at this

end Instances

section OutputAndBalance

/-- The equilibrium capital–skill ratio `u(λ) = ((1 − λ) α / R)^{1/(1−α)}` in the one-type
Cobb–Douglas economy (from the firm's condition `(1 − λ) α u^{α−1} = R`). -/
noncomputable def externalityRatio (α R lam : ℝ) : ℝ := ((1 - lam) * α / R) ^ (1 / (1 - α))

/-- Equilibrium output `Y(λ) = h f(u) = λ a² (1 − α) u(λ)^{2α}` in the one-type Cobb–Douglas
economy with `γ(e) = e²/2` (Proposition 10.5). -/
noncomputable def externalityOutput (α a R lam : ℝ) : ℝ :=
  lam * a ^ 2 * (1 - α) * (externalityRatio α R lam ^ α * externalityRatio α R lam ^ α)

/-- Acemoglu, Proposition 10.5 and Exercise 10.19, MS p. 404 (one type of worker, `f(u) = u^α`,
`γ(e) = e²/2`): (i) for every `λ ∈ (0, 1)` there is a positive-activity equilibrium and every
positive-activity equilibrium has output `Y(λ)`; (ii) `Y(0) = Y(1) = 0`; (iii) some
`λ* ∈ (0, 1)` maximises `Y` on `[0, 1]`. -/
theorem proposition_10_5 {α a R : ℝ} (hα : 0 < α) (hα1 : α < 1) (ha : 0 < a) (hR : 0 < R) :
    (∀ lam ∈ Ioo (0 : ℝ) 1,
      (∃ k h, 0 < k ∧ 0 < h ∧ externalityWorkerFOC (fun y => y ^ α) id lam a k h ∧
        (1 - lam) * deriv (fun y => y ^ α) (k / h) = R ∧
        externalityF (fun y => y ^ α) k h = externalityOutput α a R lam) ∧
      ∀ k h, 0 < k → 0 < h → externalityWorkerFOC (fun y => y ^ α) id lam a k h →
        (1 - lam) * deriv (fun y => y ^ α) (k / h) = R →
        externalityF (fun y => y ^ α) k h = externalityOutput α a R lam) ∧
    externalityOutput α a R 0 = 0 ∧ externalityOutput α a R 1 = 0 ∧
    ∃ lams ∈ Ioo (0 : ℝ) 1, ∀ lam ∈ Icc (0 : ℝ) 1,
      externalityOutput α a R lam ≤ externalityOutput α a R lams := by
  have hf : IntensiveTechnology (fun y : ℝ => y ^ α) := by
    obtain ⟨he, ht⟩ := example_2_1_intensive hα hα1 one_pos
    rw [he] at ht
    simp only [one_mul] at ht
    exact IntensiveTechnology.of_technology ht
  have h1α : 0 < 1 - α := by linarith
  have hp : 0 < 1 / (1 - α) := by positivity
  have hdu : ∀ u, 0 < u → deriv (fun y : ℝ => y ^ α) u = α * u ^ (α - 1) := fun u hu =>
    (Real.hasDerivAt_rpow_const (p := α) (Or.inl hu.ne')).deriv
  -- the firm's condition holds at `u(λ)`
  have hfirm : ∀ lam, lam < 1 → 0 < externalityRatio α R lam ∧
      (1 - lam) * deriv (fun y : ℝ => y ^ α) (externalityRatio α R lam) = R := by
    intro lam hl
    have hc : 0 < (1 - lam) * α / R := by
      have : 0 < 1 - lam := by linarith
      positivity
    have hu : 0 < externalityRatio α R lam := Real.rpow_pos_of_pos hc _
    refine ⟨hu, ?_⟩
    rw [hdu _ hu, externalityRatio, ← Real.rpow_mul hc.le,
      show 1 / (1 - α) * (α - 1) = -1 by field_simp; ring, Real.rpow_neg_one]
    have : 1 - lam ≠ 0 := by linarith
    field_simp
  have hr1 : externalityRatio α R 1 = 0 := by
    rw [externalityRatio, sub_self, zero_mul, zero_div, Real.zero_rpow hp.ne']
  have h1 : externalityOutput α a R 1 = 0 := by
    rw [externalityOutput, hr1, Real.zero_rpow hα.ne']
    ring
  refine ⟨fun lam ⟨hl0, hl1⟩ => ⟨?_, ?_⟩, ?_, h1, ?_⟩
  · obtain ⟨hu, hfoc⟩ := hfirm lam hl1
    set u := externalityRatio α R lam
    have huα := Real.rpow_pos_of_pos hu α
    set h := lam * a ^ 2 * (1 - α) * u ^ α with hhdef
    have hh : 0 < h := by positivity
    have hku : u * h / h = u := by field_simp
    refine ⟨u * h, h, mul_pos hu hh, hh, ?_, by rw [hku]; exact hfoc, ?_⟩
    · unfold externalityWorkerFOC
      rw [hku, externality_cobbDouglas_wage hu]
      simp only [id, hhdef]
      field_simp
    · unfold externalityF externalityOutput
      rw [hku, hhdef]
      ring
  · intro k h hk hh hw hfi
    obtain ⟨hu, hfoc⟩ := hfirm lam hl1
    have hl : 0 < 1 - lam := by linarith
    have hkh : k / h = externalityRatio α R lam := by
      refine (externality_deriv_strictAnti hf).injOn (show k / h ∈ Ioi 0 from div_pos hk hh)
        (show externalityRatio α R lam ∈ Ioi 0 from hu) ?_
      have := hfi.trans hfoc.symm
      exact mul_left_cancel₀ hl.ne' this
    unfold externalityWorkerFOC at hw
    rw [hkh, externality_cobbDouglas_wage hu] at hw
    simp only [id] at hw
    have hhv : h = lam * a ^ 2 * (1 - α) * externalityRatio α R lam ^ α := by
      field_simp at hw
      linarith
    unfold externalityF externalityOutput
    rw [hkh, hhv]
    ring
  · simp [externalityOutput]
  · have hcont : ContinuousOn (externalityOutput α a R) (Icc 0 1) := by
      have hb : ContinuousOn (fun lam : ℝ => (1 - lam) * α / R) (Icc 0 1) := by fun_prop
      have hu : ContinuousOn (externalityRatio α R) (Icc 0 1) :=
        hb.rpow_const fun _ _ => Or.inr hp.le
      have huα : ContinuousOn (fun lam => externalityRatio α R lam ^ α) (Icc 0 1) :=
        hu.rpow_const fun _ _ => Or.inr hα.le
      unfold externalityOutput
      have hl : ContinuousOn (fun lam : ℝ => lam * a ^ 2 * (1 - α)) (Icc 0 1) := by fun_prop
      exact (hl.mul (huα.mul huα)).congr fun x _ => rfl
    obtain ⟨lams, hlams, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
      hcont
    have hhalf : 0 < externalityOutput α a R (1 / 2) := by
      have hu := (hfirm (1 / 2) (by norm_num)).1
      have := Real.rpow_pos_of_pos hu α
      unfold externalityOutput
      positivity
    have hge : externalityOutput α a R (1 / 2) ≤ externalityOutput α a R lams :=
      hmax (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
    have h0 : externalityOutput α a R 0 = 0 := by simp [externalityOutput]
    refine ⟨lams, ⟨lt_of_le_of_ne hlams.1 ?_, lt_of_le_of_ne hlams.2 ?_⟩,
      fun lam hlam => hmax hlam⟩
    · rintro rfl
      linarith
    · rintro rfl
      linarith

/-- Acemoglu, Proposition 10.5, MS p. 404 (endpoints, any technology): with `γ' = id`, at
`λ = 0` no worker invests (`h > 0` violates (10.40)), and at `λ = 1` no firm invests (the firm's
condition `(1 − λ) F_k = R > 0` fails); only the no-activity equilibrium, with zero output,
remains. -/
theorem proposition_10_5_endpoints {f : ℝ → ℝ} {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    (∀ k h, 0 < h → ¬ externalityWorkerFOC f id 0 a k h) ∧
      ∀ k h, ¬ (1 - 1) * deriv f (k / h) = R := by
  refine ⟨fun k h hh e => ?_, fun k h e => ?_⟩
  · unfold externalityWorkerFOC at e
    simp only [zero_mul, id] at e
    have := div_pos hh ha
    linarith
  · simp only [sub_self, zero_mul] at e
    linarith

/-- Acemoglu, Exercise 10.19, MS p. 416: Proposition 10.5 (see `proposition_10_5`). -/
theorem exercise_10_19 {α a R : ℝ} (hα : 0 < α) (hα1 : α < 1) (ha : 0 < a) (hR : 0 < R) :
    externalityOutput α a R 0 = 0 ∧ externalityOutput α a R 1 = 0 ∧
    ∃ lams ∈ Ioo (0 : ℝ) 1, ∀ lam ∈ Icc (0 : ℝ) 1,
      externalityOutput α a R lam ≤ externalityOutput α a R lams :=
  (proposition_10_5 hα hα1 ha hR).2

/-- Acemoglu, (10.41), MS p. 406: with two types (fraction `χ` of ability `a₁`, `1 − χ` of
ability `a₂`) the left side of (10.39) is
`(1 − λ)[χ F_k(k̂, ĥ₁(k̂)) + (1 − χ) F_k(k̂, ĥ₂(k̂))]`. -/
theorem equation_10_41 (f : ℝ → ℝ) (c χ k : ℝ) (h₁ h₂ : ℝ → ℝ) :
    externalityRate f c ![χ, 1 - χ] ![h₁, h₂] k =
      c * (χ * deriv f (k / h₁ k) + (1 - χ) * deriv f (k / h₂ k)) := by
  simp [externalityRate, Fin.sum_univ_two]

/-- Acemoglu, Proposition 10.6 and (10.41)–(10.42), MS pp. 405–406: with two types
`a₂ < a₁`, (i) `ĥ₂(k) < ĥ₁(k)`; and if the fraction of high-ability workers rises from `χ` to
`χ'`, then (ii) `k̂` rises, and (iii) type-2 workers invest more and their earnings
`λ F(k̂, ĥ₂(k̂))` rise: a human capital externality through firms' capital choice. -/
theorem proposition_10_6 {f γ' : ℝ → ℝ} (hf : IntensiveTechnology f)
    (hγ' : StrictMonoOn γ' (Ioi 0)) {lam a₁ a₂ χ χ' R k k' : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hlam : 0 < lam) (hlam1 : lam < 1) (ha₂ : 0 < a₂) (ha : a₂ < a₁) (hχ : 0 < χ)
    (hχχ : χ < χ') (hχ' : χ' < 1) (hp₁ : ∀ k, 0 < k → 0 < h₁ k) (hp₂ : ∀ k, 0 < k → 0 < h₂ k)
    (hf₁ : ∀ k, 0 < k → externalityWorkerFOC f γ' lam a₁ k (h₁ k))
    (hf₂ : ∀ k, 0 < k → externalityWorkerFOC f γ' lam a₂ k (h₂ k)) (hk : 0 < k) (hk' : 0 < k')
    (e : externalityRate f (1 - lam) ![χ, 1 - χ] ![h₁, h₂] k = R)
    (e' : externalityRate f (1 - lam) ![χ', 1 - χ'] ![h₁, h₂] k' = R) :
    (∀ x, 0 < x → h₂ x < h₁ x) ∧ k < k' ∧ h₂ k < h₂ k' ∧
      lam * externalityF f k (h₂ k) < lam * externalityF f k' (h₂ k') := by
  have hlt : ∀ x, 0 < x → h₂ x < h₁ x := fun x hx =>
    externality_foc_mono_a hf hγ' hlam ha₂ ha hx (hp₁ x hx) (hp₂ x hx) (hf₁ x hx) (hf₂ x hx)
  have ha₁ : 0 < a₁ := ha₂.trans ha
  have hanti := equation_10_39 (ι := Fin 2) hf hγ' hlam (by linarith : (0 : ℝ) < 1 - lam)
    (π := ![χ', 1 - χ']) (a := ![a₁, a₂]) (hh := ![h₁, h₂])
    (fun j => by fin_cases j <;> simp <;> linarith)
    (fun j => by fin_cases j <;> simp <;> linarith)
    (fun j x hx => by fin_cases j <;> simp [hp₁ x hx, hp₂ x hx])
    (fun j x hx => by fin_cases j <;> simp [hf₁ x hx, hf₂ x hx])
  -- at `k`, the rate under `χ'` exceeds the rate under `χ`
  have hgt : externalityRate f (1 - lam) ![χ, 1 - χ] ![h₁, h₂] k <
      externalityRate f (1 - lam) ![χ', 1 - χ'] ![h₁, h₂] k := by
    rw [equation_10_41, equation_10_41]
    have hd := externality_deriv_strictAnti hf (show k / h₁ k ∈ Ioi 0 from div_pos hk (hp₁ k hk))
      (show k / h₂ k ∈ Ioi 0 from div_pos hk (hp₂ k hk))
      (div_lt_div_of_pos_left hk (hp₂ k hk) (hlt k hk))
    have h1l : 0 < 1 - lam := by linarith
    have := mul_pos (mul_pos h1l (sub_pos.mpr hχχ)) (sub_pos.mpr hd)
    nlinarith
  have hkk : k < k' := by
    by_contra hle
    rw [not_lt] at hle
    have := hanti.antitoneOn hk' hk hle
    linarith
  have hh₂ : h₂ k < h₂ k' := externality_foc_mono_k hf hγ' hlam ha₂ hk hkk (hp₂ k hk)
    (hp₂ k' hk') (hf₂ k hk) (hf₂ k' hk')
  refine ⟨hlt, hkk, hh₂, mul_lt_mul_of_pos_left ?_ hlam⟩
  calc externalityF f k (h₂ k) < externalityF f k' (h₂ k) :=
        externality_F_strictMono_k hf (hp₂ k hk) (show k ∈ Ici 0 from hk.le)
          (show k' ∈ Ici 0 from hk'.le) hkk
    _ < externalityF f k' (h₂ k') :=
        externality_F_strictMono_h hf hk' (hp₂ k hk) (hp₂ k' hk') hh₂

/-- `F(k, h) > 0` for `k, h > 0`. -/
theorem externality_F_pos {f : ℝ → ℝ} (hf : IntensiveTechnology f) {k h : ℝ} (hk : 0 < k)
    (hh : 0 < h) : 0 < externalityF f k h := by
  have := warmGlow_f_strictMono hf (show (0 : ℝ) ∈ Ici 0 from le_refl (0 : ℝ))
    (show k / h ∈ Ici 0 from (div_pos hk hh).le) (div_pos hk hh)
  exact mul_pos hh (lt_of_le_of_lt hf.zero_nonneg this)

/-- Acemoglu, Exercise 10.18, MS p. 416 (closed economy, two types): with this period's capital
`k̂ > 0` predetermined by bequests, a rise in the ability `a₁` of type 1 raises type-1 human
capital and current output `Y = χ F(k̂, h₁) + (1 − χ) F(k̂, h₂)`; next period's capital
`(1 − η) Y` (aggregate bequests) is then higher, and type-2 workers invest more next period: a
dynamic externality. (Only this claim of the exercise is formalised.) -/
theorem exercise_10_18 {f γ' : ℝ → ℝ} (hf : IntensiveTechnology f)
    (hγ' : StrictMonoOn γ' (Ioi 0)) {lam a₁ a₁' a₂ χ η k x x' : ℝ} {h₂ : ℝ → ℝ}
    (hlam : 0 < lam) (ha₁ : 0 < a₁) (ha : a₁ < a₁') (hχ : 0 < χ) (hχ1 : χ < 1) (hη1 : η < 1)
    (hk : 0 < k) (hx : 0 < x) (hx' : 0 < x') (ex : externalityWorkerFOC f γ' lam a₁ k x)
    (ex' : externalityWorkerFOC f γ' lam a₁' k x') (ha₂ : 0 < a₂)
    (hp₂ : ∀ k, 0 < k → 0 < h₂ k) (hf₂ : ∀ k, 0 < k → externalityWorkerFOC f γ' lam a₂ k (h₂ k)) :
    x < x' ∧
      χ * externalityF f k x + (1 - χ) * externalityF f k (h₂ k) <
        χ * externalityF f k x' + (1 - χ) * externalityF f k (h₂ k) ∧
      h₂ ((1 - η) * (χ * externalityF f k x + (1 - χ) * externalityF f k (h₂ k))) <
        h₂ ((1 - η) * (χ * externalityF f k x' + (1 - χ) * externalityF f k (h₂ k))) := by
  have hxx : x < x' := externality_foc_mono_a hf hγ' hlam ha₁ ha hk hx' hx ex' ex
  have hF : externalityF f k x < externalityF f k x' := externality_F_strictMono_h hf hk hx hx' hxx
  have hY : χ * externalityF f k x + (1 - χ) * externalityF f k (h₂ k) <
      χ * externalityF f k x' + (1 - χ) * externalityF f k (h₂ k) := by
    have := mul_lt_mul_of_pos_left hF hχ
    linarith
  have hY0 : 0 < χ * externalityF f k x + (1 - χ) * externalityF f k (h₂ k) := by
    have := externality_F_pos hf hk hx
    have := externality_F_pos hf hk (hp₂ k hk)
    have : 0 < 1 - χ := by linarith
    positivity
  have hs : 0 < 1 - η := by linarith
  refine ⟨hxx, hY, ?_⟩
  have hk1 := mul_pos hs hY0
  have hk2 := mul_pos hs (hY0.trans hY)
  exact externality_foc_mono_k hf hγ' hlam ha₂ hk1 (mul_lt_mul_of_pos_left hY hs)
    (hp₂ _ hk1) (hp₂ _ hk2) (hf₂ _ hk1) (hf₂ _ hk2)

end OutputAndBalance

end Acemoglu.HumanCapital
