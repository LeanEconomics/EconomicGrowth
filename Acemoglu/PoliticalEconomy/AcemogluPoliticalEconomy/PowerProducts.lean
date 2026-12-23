/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

/-!
# Power products `τ^a (1 − τ)^b` and the elite's commitment objective (tools for §§22.4–22.8)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 22. Every closed-form tax rate of
§§22.4–22.8 (the revenue-maximising `1 − α`, the competition tax `τ^COM = κ/(1+κ)`, the
technology-adoption tax, the output-, elite- and citizen-maximising strengths of the state
`τ̄*`, `τ̄^e`, `τ̄^c`) is the peak of a function of the form `τ^a (1 − τ)^b` or of the
competition objective `C − p (1−τ)^{1/(1−α)} + q τ (1−τ)^{α/(1−α)}`. This module proves the
unimodality facts once.

* `commitment_powProd`: `u(τ) = τ^a (1 − τ)^b`; `commitment_powProd_hasDerivAt` its derivative;
  `commitment_powProd_strictMonoOn`, `commitment_powProd_strictAntiOn`: strictly increasing on
  `[0, a/(a+b)]` and strictly decreasing on `[a/(a+b), 1]`; `commitment_powProd_lt_peak`: the
  peak `a/(a+b)` is the unique maximiser on `[0, 1]`.
* `commitment_Pi`: the elite's competition objective (the consistent-timing version of (22.24));
  `commitment_kappa`: `κ = (1−α)/α · (1 + p/((1−α) q))`; `commitment_Pi_strictMonoOn`,
  `commitment_Pi_strictAntiOn`, `commitment_Pi_lt_peak`: `Π` is strictly increasing up to
  `κ/(1+κ)` and strictly decreasing after it.
* `commitment_rpow_tangent_le`, `commitment_rpow_tangent_lt`, `commitment_rpow_tangent_ge`,
  `commitment_rpow_tangent_gt`: tangent-line (Bernoulli) bounds for `k^p`;
  `commitment_invest_max`: `max_{k≥0} c k^a − k` is attained only at `(c a)^{1/(1−a)}`;
  `commitment_linPow_max`: `max_{A≥0} c A − d A^φ` (`φ > 1`) only at `(c/(dφ))^{1/(φ−1)}`.
* `commitment_capped_max`: if a function is strictly increasing up to a peak `τ*` and strictly
  decreasing after it, its maximum over `[0, c]` is attained only at `min c τ*`.
-/

namespace Acemoglu.PoliticalEconomy

open Set Real

section PowerProducts

/-- The power product `τ^a (1 − τ)^b`. -/
noncomputable def commitment_powProd (a b τ : ℝ) : ℝ := τ ^ a * (1 - τ) ^ b

/-- The derivative of `τ^a (1−τ)^b` at an interior point:
`τ^{a−1} (1−τ)^{b−1} (a (1−τ) − b τ)`. -/
theorem commitment_powProd_hasDerivAt (a b : ℝ) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    HasDerivAt (commitment_powProd a b)
      (τ ^ (a - 1) * (1 - τ) ^ (b - 1) * (a * (1 - τ) - b * τ)) τ := by
  have h1' : 0 < 1 - τ := by linarith
  have hA : HasDerivAt (fun x : ℝ => x ^ a) (a * τ ^ (a - 1)) τ :=
    Real.hasDerivAt_rpow_const (Or.inl h0.ne')
  have hB : HasDerivAt (fun x : ℝ => (1 - x) ^ b) (b * (1 - τ) ^ (b - 1) * (-1)) τ := by
    have := ((hasDerivAt_id τ).const_sub 1).rpow_const (p := b) (Or.inl h1'.ne')
    simpa using this
  have hprod := hA.mul hB
  have e1 : τ ^ a = τ ^ (a - 1) * τ := by
    rw [← Real.rpow_add_one h0.ne']; ring_nf
  have e2 : (1 - τ) ^ b = (1 - τ) ^ (b - 1) * (1 - τ) := by
    rw [← Real.rpow_add_one h1'.ne']; ring_nf
  have hfun : commitment_powProd a b = (fun x : ℝ => x ^ a) * fun x : ℝ => (1 - x) ^ b := rfl
  rw [hfun]
  convert hprod using 1
  rw [e1, e2]; ring

theorem commitment_powProd_continuousOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (commitment_powProd a b) (Icc 0 1) := by
  intro x _
  apply ContinuousAt.continuousWithinAt
  unfold commitment_powProd
  exact (continuousAt_id.rpow_const (Or.inr ha.le)).mul
    ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hb.le))

theorem commitment_powProd_pos {a b τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    0 < commitment_powProd a b τ := by
  unfold commitment_powProd
  have : 0 < 1 - τ := by linarith
  positivity

theorem commitment_powProd_zero {a b : ℝ} (ha : 0 < a) : commitment_powProd a b 0 = 0 := by
  simp [commitment_powProd, Real.zero_rpow ha.ne']

theorem commitment_powProd_one {a b : ℝ} (hb : 0 < b) : commitment_powProd a b 1 = 0 := by
  simp [commitment_powProd, Real.zero_rpow hb.ne']

theorem commitment_peak_mem {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < a / (a + b) ∧ a / (a + b) < 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by linarith)]; linarith

/-- The sign of the bracket `a (1 − t) − b t` in the derivative of `t^a (1−t)^b`. -/
theorem commitment_lin_pos_iff {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < a * (1 - t) - b * t ↔ t < a / (a + b) := by
  rw [lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

theorem commitment_lin_neg_iff {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (1 - t) - b * t < 0 ↔ a / (a + b) < t := by
  rw [div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- `τ^a (1−τ)^b` is strictly increasing on `[0, a/(a+b)]`. -/
theorem commitment_powProd_strictMonoOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (commitment_powProd a b) (Icc 0 (a / (a + b))) := by
  have hp := commitment_peak_mem ha hb
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact (commitment_powProd_continuousOn ha hb).mono (Icc_subset_Icc le_rfl hp.2.le)
  · intro x hx
    rw [interior_Icc] at hx
    have hx1 : x < 1 := hx.2.trans hp.2
    rw [(commitment_powProd_hasDerivAt a b hx.1 hx1).deriv]
    have h1' : 0 < 1 - x := by linarith
    have hlin : 0 < a * (1 - x) - b * x := by
      have := hx.2
      rw [lt_div_iff₀ (by linarith)] at this
      nlinarith
    have hx0 := hx.1
    exact mul_pos (by positivity) hlin

/-- `τ^a (1−τ)^b` is strictly decreasing on `[a/(a+b), 1]`. -/
theorem commitment_powProd_strictAntiOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictAntiOn (commitment_powProd a b) (Icc (a / (a + b)) 1) := by
  have hp := commitment_peak_mem ha hb
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact (commitment_powProd_continuousOn ha hb).mono (Icc_subset_Icc hp.1.le le_rfl)
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := hp.1.trans hx.1
    rw [(commitment_powProd_hasDerivAt a b hx0 hx.2).deriv]
    have h1' : 0 < 1 - x := by linarith [hx.2]
    have hlin : a * (1 - x) - b * x < 0 := by
      have := hx.1
      rw [div_lt_iff₀ (by linarith)] at this
      nlinarith
    have hpos : 0 < x ^ (a - 1) * (1 - x) ^ (b - 1) := by positivity
    exact mul_neg_of_pos_of_neg hpos hlin

/-- The peak `a/(a+b)` is the unique maximiser of `τ^a (1−τ)^b` on `[0, 1]`. -/
theorem commitment_powProd_lt_peak {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hne : τ ≠ a / (a + b)) :
    commitment_powProd a b τ < commitment_powProd a b (a / (a + b)) := by
  have hp := commitment_peak_mem ha hb
  rcases lt_or_gt_of_ne hne with h | h
  · exact commitment_powProd_strictMonoOn ha hb ⟨hτ.1, h.le⟩ ⟨hp.1.le, le_rfl⟩ h
  · exact commitment_powProd_strictAntiOn ha hb ⟨le_rfl, hp.2.le⟩ ⟨h.le, hτ.2⟩ h

end PowerProducts

section CappedMaximum

/-- A function that rises strictly up to `τ*` and falls strictly after it: under a cap `c ≥ 0`
its maximum over `[0, c]` is attained exactly at `min c τ*`. This is the "elite set the tax at
the cap or at their unconstrained optimum, whichever is lower" step of §§22.3–22.4. -/
theorem commitment_capped_max {g : ℝ → ℝ} {τs c : ℝ} (hτs : 0 ≤ τs) (hτs1 : τs ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hinc : StrictMonoOn g (Icc 0 τs))
    (hdec : StrictAntiOn g (Icc τs 1)) {τ : ℝ} (hτ : τ ∈ Icc 0 c) (hne : τ ≠ min c τs) :
    g τ < g (min c τs) := by
  rcases le_total c τs with h | h
  · rw [min_eq_left h] at hne ⊢
    exact hinc ⟨hτ.1, hτ.2.trans h⟩ ⟨hc, h⟩ (lt_of_le_of_ne hτ.2 hne)
  · rw [min_eq_right h] at hne ⊢
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact hinc ⟨hτ.1, h'.le⟩ ⟨hτs, le_rfl⟩ h'
    · exact hdec ⟨le_rfl, hτs1⟩ ⟨h'.le, hτ.2.trans hc1⟩ h'

end CappedMaximum

section CompetitionObjective

/-- The elite's commitment objective in the competition regime of Proposition 22.6 (consistent
timing, see the corrections): own profits minus the wage effect plus transfers,
`Π(τ) = C − p (1−τ)^{1/(1−α)} + q τ (1−τ)^{α/(1−α)}` with `p ≥ 0` (factor price manipulation)
and `q > 0` (revenue extraction). -/
noncomputable def commitment_Pi (α p q C τ : ℝ) : ℝ :=
  C - p * (1 - τ) ^ (1 / (1 - α)) + q * τ * (1 - τ) ^ (α / (1 - α))

/-- (22.29) in reduced form: `κ = (1−α)/α · (1 + p/((1−α) q))`. -/
noncomputable def commitment_kappa (α p q : ℝ) : ℝ := (1 - α) / α * (1 + p / ((1 - α) * q))

theorem commitment_kappa_pos {α p q : ℝ} (hα : 0 < α) (hα1 : α < 1) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < commitment_kappa α p q := by
  unfold commitment_kappa
  have : 0 < 1 - α := by linarith
  positivity

theorem commitment_peak_lt_one {κ : ℝ} (hκ : 0 < κ) : 0 < κ / (1 + κ) ∧ κ / (1 + κ) < 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by linarith)]; linarith

theorem commitment_Pi_hasDerivAt (α p q C : ℝ) (hα1 : α < 1) {τ : ℝ} (h1 : τ < 1) :
    HasDerivAt (commitment_Pi α p q C)
      ((1 - τ) ^ (α / (1 - α) - 1) *
        ((p / (1 - α) + q) * (1 - τ) - q * (α / (1 - α)) * τ)) τ := by
  have h1' : 0 < 1 - τ := by linarith
  have hα' : 0 < 1 - α := by linarith
  have hB : ∀ r : ℝ, HasDerivAt (fun x : ℝ => (1 - x) ^ r) (r * (1 - τ) ^ (r - 1) * (-1)) τ := by
    intro r
    have := ((hasDerivAt_id τ).const_sub 1).rpow_const (p := r) (Or.inl h1'.ne')
    simpa using this
  have hsum := ((hasDerivAt_const τ C).sub ((hB (1 / (1 - α))).const_mul p)).add
    ((((hasDerivAt_id τ).const_mul q)).mul (hB (α / (1 - α))))
  have e1 : (1 - τ) ^ (1 / (1 - α) - 1) = (1 - τ) ^ (α / (1 - α)) := by
    congr 1; field_simp; ring
  have e2 : (1 - τ) ^ (α / (1 - α)) = (1 - τ) ^ (α / (1 - α) - 1) * (1 - τ) := by
    rw [← Real.rpow_add_one h1'.ne']; ring_nf
  convert hsum using 1
  · funext x; simp [commitment_Pi]
  · rw [e1, e2]; simp only [id]; ring

theorem commitment_Pi_continuousOn {α p q C : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ContinuousOn (commitment_Pi α p q C) (Icc 0 1) := by
  intro x _
  apply ContinuousAt.continuousWithinAt
  have hα' : 0 < 1 - α := by linarith
  unfold commitment_Pi
  exact (continuousAt_const.sub (continuousAt_const.mul
    ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by positivity))))).add
    ((continuousAt_const.mul continuousAt_id).mul
      ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by positivity))))

/-- The bracket in the derivative of `Π` is a positive multiple of `κ − τ (1 + κ)`. -/
theorem commitment_Pi_lin_eq {α p q τ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hq : 0 < q) :
    (p / (1 - α) + q) * (1 - τ) - q * (α / (1 - α)) * τ =
      (commitment_kappa α p q - τ * (1 + commitment_kappa α p q)) * (α * q / (1 - α)) := by
  have hα' : (1 - α) ≠ 0 := by linarith
  unfold commitment_kappa
  field_simp; ring

/-- `Π` is strictly increasing on `[0, κ/(1+κ)]`. -/
theorem commitment_Pi_strictMonoOn {α p q C : ℝ} (hα : 0 < α) (hα1 : α < 1) (hp : 0 ≤ p)
    (hq : 0 < q) :
    StrictMonoOn (commitment_Pi α p q C)
      (Icc 0 (commitment_kappa α p q / (1 + commitment_kappa α p q))) := by
  have hκ := commitment_kappa_pos hα hα1 hp hq
  have hpk := commitment_peak_lt_one hκ
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact (commitment_Pi_continuousOn hα hα1).mono (Icc_subset_Icc le_rfl hpk.2.le)
  · intro x hx
    rw [interior_Icc] at hx
    have hx1 : x < 1 := hx.2.trans hpk.2
    rw [(commitment_Pi_hasDerivAt α p q C hα1 hx1).deriv, commitment_Pi_lin_eq hα hα1 hq]
    have h1' : 0 < 1 - x := by linarith
    have hα' : 0 < 1 - α := by linarith
    have hlt : x * (1 + commitment_kappa α p q) < commitment_kappa α p q := by
      have := hx.2; rwa [lt_div_iff₀ (by linarith)] at this
    exact mul_pos (by positivity) (mul_pos (by linarith) (by positivity))

/-- `Π` is strictly decreasing on `[κ/(1+κ), 1]`. -/
theorem commitment_Pi_strictAntiOn {α p q C : ℝ} (hα : 0 < α) (hα1 : α < 1) (hp : 0 ≤ p)
    (hq : 0 < q) :
    StrictAntiOn (commitment_Pi α p q C)
      (Icc (commitment_kappa α p q / (1 + commitment_kappa α p q)) 1) := by
  have hκ := commitment_kappa_pos hα hα1 hp hq
  have hpk := commitment_peak_lt_one hκ
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact (commitment_Pi_continuousOn hα hα1).mono (Icc_subset_Icc hpk.1.le le_rfl)
  · intro x hx
    rw [interior_Icc] at hx
    rw [(commitment_Pi_hasDerivAt α p q C hα1 hx.2).deriv, commitment_Pi_lin_eq hα hα1 hq]
    have h1' : 0 < 1 - x := by linarith [hx.2]
    have hα' : 0 < 1 - α := by linarith
    have hlt : commitment_kappa α p q < x * (1 + commitment_kappa α p q) := by
      have := hx.1; rwa [div_lt_iff₀ (by linarith)] at this
    exact mul_neg_of_pos_of_neg (by positivity)
      (mul_neg_of_neg_of_pos (by linarith) (by positivity))

/-- `κ/(1+κ)` is the unique maximiser of `Π` on `[0, 1]`. -/
theorem commitment_Pi_lt_peak {α p q C : ℝ} (hα : 0 < α) (hα1 : α < 1) (hp : 0 ≤ p)
    (hq : 0 < q) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hne : τ ≠ commitment_kappa α p q / (1 + commitment_kappa α p q)) :
    commitment_Pi α p q C τ <
      commitment_Pi α p q C (commitment_kappa α p q / (1 + commitment_kappa α p q)) := by
  have hpk := commitment_peak_lt_one (commitment_kappa_pos hα hα1 hp hq)
  rcases lt_or_gt_of_ne hne with h | h
  · exact commitment_Pi_strictMonoOn hα hα1 hp hq ⟨hτ.1, h.le⟩ ⟨hpk.1.le, le_rfl⟩ h
  · exact commitment_Pi_strictAntiOn hα hα1 hp hq ⟨le_rfl, hpk.2.le⟩ ⟨h.le, hτ.2⟩ h

/-- With no factor price manipulation (`p = 0`) the peak is the revenue-maximising `1 − α`. -/
theorem commitment_kappa_peak_zero {α q : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    commitment_kappa α 0 q / (1 + commitment_kappa α 0 q) = 1 - α := by
  unfold commitment_kappa
  have : (1 - α) ≠ 0 := by linarith
  have : α ≠ 0 := hα.ne'
  simp only [zero_div, add_zero, mul_one]
  field_simp; ring

/-- With factor price manipulation (`p > 0`) the peak is strictly above `1 − α`. -/
theorem commitment_kappa_peak_gt {α p q : ℝ} (hα : 0 < α) (hα1 : α < 1) (hp : 0 < p)
    (hq : 0 < q) : 1 - α < commitment_kappa α p q / (1 + commitment_kappa α p q) := by
  have hκ := commitment_kappa_pos hα hα1 hp.le hq
  rw [lt_div_iff₀ (by linarith)]
  have hα' : (1 - α) ≠ 0 := by linarith
  have e : α * commitment_kappa α p q = (1 - α) + p / q := by
    unfold commitment_kappa; field_simp
  have h1 : 0 < p / q := by positivity
  nlinarith

end CompetitionObjective

section Tangents

/-- Tangent-line form of Bernoulli's inequality for a concave power: for `p ∈ [0, 1]`, `k₀ > 0`
and `k ≥ 0`, `k^p ≤ k₀^p + p k₀^{p−1} (k − k₀)`. -/
theorem commitment_rpow_tangent_le {p k0 k : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hk0 : 0 < k0)
    (hk : 0 ≤ k) : k ^ p ≤ k0 ^ p + p * k0 ^ (p - 1) * (k - k0) := by
  have hs : -1 ≤ k / k0 - 1 := by have : 0 ≤ k / k0 := by positivity
                                  linarith
  have hb := rpow_one_add_le_one_add_mul_self hs hp0 hp1
  have hk' : k = k0 * (1 + (k / k0 - 1)) := by field_simp; ring
  have e : k ^ p = k0 ^ p * (1 + (k / k0 - 1)) ^ p := by
    conv_lhs => rw [hk']
    exact Real.mul_rpow hk0.le (by linarith)
  have e2 : k0 ^ (p - 1) = k0 ^ p / k0 := Real.rpow_sub_one hk0.ne' p
  rw [e, e2]
  have hpos : 0 < k0 ^ p := Real.rpow_pos_of_pos hk0 p
  have := mul_le_mul_of_nonneg_left hb hpos.le
  have e3 : k0 ^ p * (1 + p * (k / k0 - 1)) = k0 ^ p + p * (k0 ^ p / k0) * (k - k0) := by
    field_simp
  linarith

/-- The strict version for `p ∈ (0, 1)` and `k ≠ k₀`. -/
theorem commitment_rpow_tangent_lt {p k0 k : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hk0 : 0 < k0)
    (hk : 0 ≤ k) (hne : k ≠ k0) : k ^ p < k0 ^ p + p * k0 ^ (p - 1) * (k - k0) := by
  have hs : -1 ≤ k / k0 - 1 := by have : 0 ≤ k / k0 := by positivity
                                  linarith
  have hs0 : k / k0 - 1 ≠ 0 := by
    intro h; apply hne; field_simp at h; linarith
  have hb := rpow_one_add_lt_one_add_mul_self hs hs0 hp0 hp1
  have hk' : k = k0 * (1 + (k / k0 - 1)) := by field_simp; ring
  have e : k ^ p = k0 ^ p * (1 + (k / k0 - 1)) ^ p := by
    conv_lhs => rw [hk']
    exact Real.mul_rpow hk0.le (by linarith)
  have e2 : k0 ^ (p - 1) = k0 ^ p / k0 := Real.rpow_sub_one hk0.ne' p
  rw [e, e2]
  have hpos : 0 < k0 ^ p := Real.rpow_pos_of_pos hk0 p
  have := mul_lt_mul_of_pos_left hb hpos
  have e3 : k0 ^ p * (1 + p * (k / k0 - 1)) = k0 ^ p + p * (k0 ^ p / k0) * (k - k0) := by
    field_simp
  linarith

/-- Tangent-line form of Bernoulli's inequality for a convex power: for `p ≥ 1`,
`k^p ≥ k₀^p + p k₀^{p−1} (k − k₀)`, strictly if `p > 1` and `k ≠ k₀`. -/
theorem commitment_rpow_tangent_ge {p k0 k : ℝ} (hp : 1 ≤ p) (hk0 : 0 < k0) (hk : 0 ≤ k) :
    k0 ^ p + p * k0 ^ (p - 1) * (k - k0) ≤ k ^ p := by
  have hs : -1 ≤ k / k0 - 1 := by have : 0 ≤ k / k0 := by positivity
                                  linarith
  have hb := one_add_mul_self_le_rpow_one_add hs hp
  have hk' : k = k0 * (1 + (k / k0 - 1)) := by field_simp; ring
  have e : k ^ p = k0 ^ p * (1 + (k / k0 - 1)) ^ p := by
    conv_lhs => rw [hk']
    exact Real.mul_rpow hk0.le (by linarith)
  have e2 : k0 ^ (p - 1) = k0 ^ p / k0 := Real.rpow_sub_one hk0.ne' p
  rw [e, e2]
  have hpos : 0 < k0 ^ p := Real.rpow_pos_of_pos hk0 p
  have := mul_le_mul_of_nonneg_left hb hpos.le
  have e3 : k0 ^ p * (1 + p * (k / k0 - 1)) = k0 ^ p + p * (k0 ^ p / k0) * (k - k0) := by
    field_simp
  linarith

theorem commitment_rpow_tangent_gt {p k0 k : ℝ} (hp : 1 < p) (hk0 : 0 < k0) (hk : 0 ≤ k)
    (hne : k ≠ k0) : k0 ^ p + p * k0 ^ (p - 1) * (k - k0) < k ^ p := by
  have hs : -1 ≤ k / k0 - 1 := by have : 0 ≤ k / k0 := by positivity
                                  linarith
  have hs0 : k / k0 - 1 ≠ 0 := by
    intro h; apply hne; field_simp at h; linarith
  have hb := one_add_mul_self_lt_rpow_one_add hs hs0 hp
  have hk' : k = k0 * (1 + (k / k0 - 1)) := by field_simp; ring
  have e : k ^ p = k0 ^ p * (1 + (k / k0 - 1)) ^ p := by
    conv_lhs => rw [hk']
    exact Real.mul_rpow hk0.le (by linarith)
  have e2 : k0 ^ (p - 1) = k0 ^ p / k0 := Real.rpow_sub_one hk0.ne' p
  rw [e, e2]
  have hpos : 0 < k0 ^ p := Real.rpow_pos_of_pos hk0 p
  have := mul_lt_mul_of_pos_left hb hpos
  have e3 : k0 ^ p * (1 + p * (k / k0 - 1)) = k0 ^ p + p * (k0 ^ p / k0) * (k - k0) := by
    field_simp
  linarith

/-- The investment problem `max_{k ≥ 0} c k^a − k` with `c > 0`, `a ∈ (0, 1)` has the unique
solution `k* = (c a)^{1/(1−a)}` (the first-order condition `c a k^{a−1} = 1`). -/
theorem commitment_invest_max {a c k : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hc : 0 < c)
    (hk : 0 ≤ k) (hne : k ≠ (c * a) ^ (1 / (1 - a))) :
    c * k ^ a - k < c * ((c * a) ^ (1 / (1 - a))) ^ a - (c * a) ^ (1 / (1 - a)) := by
  set ks := (c * a) ^ (1 / (1 - a)) with hks
  have hca : 0 < c * a := mul_pos hc ha0
  have hks0 : 0 < ks := Real.rpow_pos_of_pos hca _
  have hfoc : c * a * ks ^ (a - 1) = 1 := by
    rw [hks, ← Real.rpow_mul hca.le]
    have : 1 / (1 - a) * (a - 1) = -1 := by
      have : (1 - a) ≠ 0 := by linarith
      field_simp; ring
    rw [this, Real.rpow_neg_one]; field_simp
  have ht := commitment_rpow_tangent_lt ha0 ha1 hks0 hk hne
  have := mul_lt_mul_of_pos_left ht hc
  nlinarith

theorem commitment_invest_max_le {a c k : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hc : 0 < c)
    (hk : 0 ≤ k) :
    c * k ^ a - k ≤ c * ((c * a) ^ (1 / (1 - a))) ^ a - (c * a) ^ (1 / (1 - a)) := by
  by_cases h : k = (c * a) ^ (1 / (1 - a))
  · rw [h]
  · exact (commitment_invest_max ha0 ha1 hc hk h).le

/-- The public-good problem `max_{A ≥ 0} c A − d A^φ` with `c, d > 0`, `φ > 1` has the unique
solution `A* = (c/(d φ))^{1/(φ−1)}`. -/
theorem commitment_linPow_max {φ c d A : ℝ} (hφ : 1 < φ) (hc : 0 < c) (hd : 0 < d)
    (hA : 0 ≤ A) (hne : A ≠ (c / (d * φ)) ^ (1 / (φ - 1))) :
    c * A - d * A ^ φ < c * (c / (d * φ)) ^ (1 / (φ - 1)) - d * ((c / (d * φ)) ^ (1 / (φ - 1))) ^ φ
    := by
  set As := (c / (d * φ)) ^ (1 / (φ - 1)) with hAs
  have hcd : 0 < c / (d * φ) := by have : 0 < φ := by linarith
                                   positivity
  have hAs0 : 0 < As := Real.rpow_pos_of_pos hcd _
  have hfoc : d * φ * As ^ (φ - 1) = c := by
    rw [hAs, ← Real.rpow_mul hcd.le]
    have : 1 / (φ - 1) * (φ - 1) = 1 := by
      have : (φ - 1) ≠ 0 := by linarith
      field_simp
    rw [this, Real.rpow_one]; field_simp
  have ht := commitment_rpow_tangent_gt hφ hAs0 hA hne
  have := mul_lt_mul_of_pos_left ht hd
  nlinarith

theorem commitment_linPow_max_le {φ c d A : ℝ} (hφ : 1 < φ) (hc : 0 < c) (hd : 0 < d)
    (hA : 0 ≤ A) :
    c * A - d * A ^ φ ≤ c * (c / (d * φ)) ^ (1 / (φ - 1)) - d * ((c / (d * φ)) ^ (1 / (φ - 1))) ^ φ
    := by
  by_cases h : A = (c / (d * φ)) ^ (1 / (φ - 1))
  · rw [h]
  · exact (commitment_linPow_max hφ hc hd hA h).le

end Tangents

end Acemoglu.PoliticalEconomy
