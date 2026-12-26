/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluPoliticalInstitutions.PersistenceModel

/-!
# Captured democracy: Proposition 23.14 (Acemoglu, pp. 1082–1086)

Acemoglu, *Introduction to Modern Economic Growth*, Section 23.5.2, MS pp. 1082–1086. Political
institutions are durable: overturning the regime needs an extra margin `ξ > 0` of de facto power.

* The elite's objectives (23.64) and (23.67) (`capturedDemocracy_payoff`, with `σ = −ξ` in
  democracy and `σ = ξ` in nondemocracy) and their first-order conditions (23.65), (23.68):
  `equation_23_65`, `equation_23_68`.
* Proposition 23.14 (`proposition_23_14`): from the interior FOCs, with `f` strictly decreasing
  on the support, `ΔR > 0`, `ξ > 0` and `ΔV^E > 0`, we get the regime-switching structure
  `1 > p̂_N > p̂_D > 0` and captured democracy `0 < p_N < p_D < 1`. The book's proof uses
  `ΔV^E > 0` without establishing it; without it the FOC system can give `p_D < p_N`
  (`proposition_23_14_needs_deltaV_pos`, exponential density, `ΔV^E = −1`).
* `p̂_N > p_N` and `p̂_D < p_D` (`capturedDemocracy_hat_vs_plain`).
-/

namespace Acemoglu.PoliticalInstitutions

open Set

section Objectives

/-- Acemoglu, (23.64) and (23.67), MS p. 1084: the elite agent's one-period objective in the
durable-institutions model. With index `x`, the elite get `R^e` with probability `F[x]` and
keep or gain the political system with probability `F[x + σ]` (`σ = −ξ` in democracy, (23.63);
`σ = ξ` in nondemocracy, (23.66)). -/
def capturedDemocracy_payoff (F : ℝ → ℝ) (x σ t Re Rc β VN VD : ℝ) : ℝ :=
  -t + F x * Re + (1 - F x) * Rc + F (x + σ) * (β * VN) + (1 - F (x + σ)) * (β * VD)

theorem capturedDemocracy_hasDerivAt {F f : ℝ → ℝ} {a φ σ Re Rc β VN VD t : ℝ}
    (hF1 : HasDerivAt F (f (a + φ * t)) (a + φ * t))
    (hF2 : HasDerivAt F (f (a + φ * t + σ)) (a + φ * t + σ)) :
    HasDerivAt (fun s => capturedDemocracy_payoff F (a + φ * s) σ s Re Rc β VN VD)
      (-1 + φ * f (a + φ * t) * (Re - Rc) + β * φ * f (a + φ * t + σ) * (VN - VD)) t := by
  have hlin : HasDerivAt (fun s => a + φ * s) φ t := by
    simpa using ((hasDerivAt_id t).const_mul φ).const_add a
  have hlin2 : HasDerivAt (fun s => a + φ * s + σ) φ t := hlin.add_const σ
  have h1 : HasDerivAt (fun s => F (a + φ * s)) (f (a + φ * t) * φ) t := hF1.comp t hlin
  have h2 : HasDerivAt (fun s => F (a + φ * s + σ)) (f (a + φ * t + σ) * φ) t := hF2.comp t hlin2
  have h := ((((h1.mul_const (Re - Rc)).add (h2.mul_const (β * VN - β * VD))).const_add
    (Rc + β * VD)).sub (hasDerivAt_id t))
  have heq : (fun s => capturedDemocracy_payoff F (a + φ * s) σ s Re Rc β VN VD) =
      fun s => Rc + β * VD + (F (a + φ * s) * (Re - Rc) + F (a + φ * s + σ) * (β * VN - β * VD))
        - id s := by
    funext s; unfold capturedDemocracy_payoff; simp only [id]; ring
  rw [heq]
  convert h using 1
  ring

/-- Acemoglu, (23.65), MS p. 1084: the derivative of (23.64) in own investment is
`−1 + φ^E f[φ^E((M − 1)θ^E_D + θ_i) − η] ΔR + βφ^E f[φ^E((M − 1)θ^E_D + θ_i) − η − ξ] ΔV^E`;
at the symmetric point it vanishes iff (23.65) holds. -/
theorem equation_23_65 {F f : ℝ → ℝ} {φ M θD η ξ Re Rc β VN VD t : ℝ}
    (hF1 : HasDerivAt F (f (φ * ((M - 1) * θD + t) - η)) (φ * ((M - 1) * θD + t) - η))
    (hF2 : HasDerivAt F (f (φ * ((M - 1) * θD + t) - η - ξ)) (φ * ((M - 1) * θD + t) - η - ξ)) :
    HasDerivAt (fun s => capturedDemocracy_payoff F (φ * ((M - 1) * θD + s) - η) (-ξ) s Re Rc β
        VN VD)
      (-1 + φ * f (φ * ((M - 1) * θD + t) - η) * (Re - Rc) +
        β * φ * f (φ * ((M - 1) * θD + t) - η - ξ) * (VN - VD)) t := by
  have e : ∀ s, φ * ((M - 1) * θD + s) - η = (φ * ((M - 1) * θD) - η) + φ * s := fun s => by
    ring
  simp only [e] at hF1 hF2 ⊢
  exact capturedDemocracy_hasDerivAt hF1 hF2

/-- Acemoglu, (23.68), MS p. 1084: the derivative of (23.67) in own investment is
`−1 + φ^E f[φ^E((M − 1)θ^E_N + θ_i)] ΔR + βφ^E f[φ^E((M − 1)θ^E_N + θ_i) + ξ] ΔV^E`. -/
theorem equation_23_68 {F f : ℝ → ℝ} {φ M θN ξ Re Rc β VN VD t : ℝ}
    (hF1 : HasDerivAt F (f (φ * ((M - 1) * θN + t))) (φ * ((M - 1) * θN + t)))
    (hF2 : HasDerivAt F (f (φ * ((M - 1) * θN + t) + ξ)) (φ * ((M - 1) * θN + t) + ξ)) :
    HasDerivAt (fun s => capturedDemocracy_payoff F (φ * ((M - 1) * θN + s)) ξ s Re Rc β VN VD)
      (-1 + φ * f (φ * ((M - 1) * θN + t)) * (Re - Rc) +
        β * φ * f (φ * ((M - 1) * θN + t) + ξ) * (VN - VD)) t := by
  have e : ∀ s, φ * ((M - 1) * θN + s) = φ * ((M - 1) * θN) + φ * s := fun s => by ring
  simp only [e] at hF1 hF2 ⊢
  exact capturedDemocracy_hasDerivAt hF1 hF2

end Objectives

section Proposition14

/-- Acemoglu, Proposition 23.14, MS p. 1085, corrected: suppose the interior FOCs (23.65) at
`x_D = φMθ^E_D − η` and (23.68) at `x_N = φMθ^E_N` hold, `f` is strictly decreasing on the
support `(ωlo, ∞)` (the assumption `f' < 0` of Section 23.5.2), `F` is strictly increasing
with values in `(0, 1)` there, `x_N`, `x_D − ξ` lie in the support, `ξ > 0`, `ΔR > 0`, and
`ΔV^E > 0` (assumed, not derived, in the book). Then `1 > p̂_N > p̂_D > 0` and
`0 < p_N < p_D < 1`, where `p_s = F[x_s]`, `p̂_N = F[x_N + ξ]`, `p̂_D = F[x_D − ξ]`. -/
theorem proposition_23_14 {F f : ℝ → ℝ} {ωlo φ ξ β ΔR ΔV xN xD : ℝ}
    (hanti : StrictAntiOn f (Ioi ωlo)) (hF : StrictMonoOn F (Ioi ωlo))
    (hFb : ∀ x, ωlo < x → 0 < F x ∧ F x < 1)
    (hxN : ωlo < xN) (hxD : ωlo < xD - ξ) (hξ : 0 < ξ) (hφ : 0 < φ) (hβ : 0 < β)
    (hR : 0 < ΔR) (hΔV : 0 < ΔV)
    (h2365 : φ * f xD * ΔR + β * φ * f (xD - ξ) * ΔV = 1)
    (h2368 : φ * f xN * ΔR + β * φ * f (xN + ξ) * ΔV = 1) :
    F (xN + ξ) < 1 ∧ F (xD - ξ) < F (xN + ξ) ∧ 0 < F (xD - ξ) ∧
      0 < F xN ∧ F xN < F xD ∧ F xD < 1 := by
  have hxD' : ωlo < xD := by linarith
  have hxNξ : ωlo < xN + ξ := by linarith
  have hc : 0 < β * φ * ΔV := by positivity
  have hd : 0 < φ * ΔR := by positivity
  -- p_D > p_N
  have hlt : xN < xD := by
    by_contra hle
    have hle := not_lt.1 hle
    have h1 : f xN ≤ f xD := hanti.antitoneOn hxD' hxN hle
    have h2 : f (xD - ξ) ≤ f (xN + ξ) := by
      have : φ * ΔR * (f xN - f xD) = β * φ * ΔV * (f (xD - ξ) - f (xN + ξ)) := by linarith
      have h3 : φ * ΔR * (f xN - f xD) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd.le (by linarith)
      by_contra h4
      have : 0 < β * φ * ΔV * (f (xD - ξ) - f (xN + ξ)) := mul_pos hc (by linarith)
      linarith
    have h5 : xN + ξ ≤ xD - ξ := by
      by_contra h6
      have := hanti hxD hxNξ (not_le.1 h6)
      linarith
    linarith
  -- p̂_N > p̂_D
  have hlt2 : xD - ξ < xN + ξ := by
    have h1 : f xD < f xN := hanti hxN hxD' hlt
    have h2 : f (xN + ξ) < f (xD - ξ) := by
      have : φ * ΔR * (f xN - f xD) = β * φ * ΔV * (f (xD - ξ) - f (xN + ξ)) := by linarith
      have h3 : 0 < φ * ΔR * (f xN - f xD) := mul_pos hd (by linarith)
      by_contra h4
      have : β * φ * ΔV * (f (xD - ξ) - f (xN + ξ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith)
      linarith
    by_contra h6
    have := hanti.antitoneOn hxNξ hxD (not_lt.1 h6)
    linarith
  exact ⟨(hFb _ hxNξ).2, hF hxD hxNξ hlt2, (hFb _ hxD).1, (hFb _ hxN).1, hF hxN hxD' hlt,
    (hFb _ hxD').2⟩

/-- The probability of keeping the political system exceeds that of controlling economic
institutions in nondemocracy, and falls short of it in democracy: `p̂_N > p_N`, `p̂_D < p_D`. -/
theorem capturedDemocracy_hat_vs_plain {F : ℝ → ℝ} {ωlo ξ xN xD : ℝ}
    (hF : StrictMonoOn F (Ioi ωlo)) (hxN : ωlo < xN) (hxD : ωlo < xD - ξ) (hξ : 0 < ξ) :
    F xN < F (xN + ξ) ∧ F (xD - ξ) < F xD :=
  ⟨hF hxN (show ωlo < xN + ξ by linarith) (by linarith),
    hF hxD (show ωlo < xD by linarith) (by linarith)⟩

/-- The hypothesis `ΔV^E > 0` cannot be dropped from the proof of Proposition 23.14: with the
strictly decreasing density `f(x) = e^{−x}`, `φ = 1`, `β = 1/2`, `ΔR = 3`, `ξ = log 2` and
`ΔV^E = −1`, the FOCs (23.65), (23.68) hold at `x_D = log 2`, `x_N = log(11/4)`, and
`x_D < x_N` (so `p_D < p_N` for any strictly increasing `F`: no capture). -/
theorem proposition_23_14_needs_deltaV_pos :
    let f := fun x : ℝ => Real.exp (-x)
    1 * f (Real.log 2) * 3 + 1 / 2 * 1 * f (Real.log 2 - Real.log 2) * (-1) = 1 ∧
      1 * f (Real.log (11 / 4)) * 3 + 1 / 2 * 1 * f (Real.log (11 / 4) + Real.log 2) * (-1) = 1 ∧
      Real.log 2 < Real.log (11 / 4) := by
  intro f
  refine ⟨?_, ?_, Real.log_lt_log (by norm_num) (by norm_num)⟩
  · simp only [f, sub_self, Real.exp_zero, Real.exp_neg, Real.exp_log two_pos]
    norm_num
  · simp only [f]
    rw [← Real.log_mul (by norm_num) (by norm_num), Real.exp_neg, Real.exp_neg,
      Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    norm_num

end Proposition14

end Acemoglu.PoliticalInstitutions
