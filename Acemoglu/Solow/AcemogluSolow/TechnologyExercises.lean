/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluSolow.NeutralProgressUzawa
import AcemogluSolow.HarrodNeutralSolow

/-!
# Exercises 2.5, 2.12, 2.13 and 2.20 (Acemoglu Chapter 2)

Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript), MS pp. 81–85.
Continuous-time Solow dynamics, with EconomicGrowth's `Technology f` and `steadyCapital`.

* Exercise 2.5 (government spending). The exercise writes `C = (s - λσ)Y` and
  `I = (1 - s - (1-λ)σ + φσ)Y`, so its `s` is the private consumption share, not the saving
  rate (`exercise_2_5_notation_clash`); and with `G = σY` the printed `C + I + G` equals
  `(1 + φσ) Y`, not `Y` (`exercise_2_5_resource_printed_false`). With the investment rate
  `ι(σ) = 1 - s - (1-λ)σ + φσ` as printed: `exercise_2_5_2` (higher `σ` lowers `k*` if
  `λ < 1`, `φ = 0`), `exercise_2_5_2_full_crowding_out` (`λ = 1`: no effect),
  `exercise_2_5_3` (`φ > 1 - λ`: higher `σ` raises `k*`), `exercise_2_5_3_converse`.
* Exercise 2.12 (capital- and labour-augmenting progress, constant population):
  `exercise_2_12_1` (Cobb–Douglas: convergence of `K/(e^{gt} L)` with
  `g = α g_K/(1-α) + g_L`), `exercise_2_12_1_growth` (balanced growth at `g`),
  `exercise_2_12_2` (precise Uzawa-type form of "no steady state unless Cobb–Douglas": any path
  with exponentially growing capital forces `F(1, ·)` to be a power function, i.e. `F`
  Cobb–Douglas, on the half-line of input ratios the path visits).
* Exercise 2.13 (minimum wage; output sharing): `exercise_2_13_wage_strictMono`,
  `exercise_2_13_1` (binding minimum wage: `k̄ > k*`, capital and employment decay
  exponentially to zero, employment stays below `L`), `exercise_2_13_1_reach` (from full
  employment above `k̄` the Solow path reaches `k̄` in finite time), `exercise_2_13_2`.
* Exercise 2.20 (investment-specific progress; the printed `K(t+1)` is replaced by the
  continuous-time `K̇ = q s Y - δ K` the exercise announces): `exercise_2_20_1`,
  `exercise_2_20_2`, `exercise_2_20_3`.
-/

open Set Filter Topology
open Solow1956.Neoclassical

namespace Acemoglu.Solow

section TechnologyExercises

variable {f : ℝ → ℝ}

/-! ### Exercise 2.5 -/

/-- Exercise 2.5(3) investment rate `ι = 1 - s_c - (1-λ)σ + φσ` (printed notation, with the
exercise's `s` renamed `sc`: it is the private consumption share). -/
def govInvestmentRate (sc lam phi σ : ℝ) : ℝ := 1 - sc - (1 - lam) * σ + phi * σ

/-- Acemoglu, Exercise 2.5(2)–(3), MS p. 81, notation clash: if `s` is the saving rate of the
basic model (`C = (1 - s) Y`, `I = s Y`) and also `C = (s - λσ) Y` at `σ = 0`, then `s = 1/2`. -/
theorem exercise_2_5_notation_clash {s Y : ℝ} (hY : 0 < Y) (h : s * Y = (1 - s) * Y) :
    s = 1 / 2 := by
  have := mul_right_cancel₀ (ne_of_gt hY) h
  linarith

/-- Acemoglu, Exercise 2.5(3), MS p. 81: with the printed `C = (s - λσ)Y`,
`I = (1 - s - (1-λ)σ + φσ)Y` and `G = σY`, `C + I + G = (1 + φσ) Y`, so the resource
constraint `Y = C + I + G` fails whenever `φσY ≠ 0` (the invested part `φG` is counted twice;
`G` must be read as government consumption `(1-φ)σY`). -/
theorem exercise_2_5_resource_printed_false (sc lam phi σ Y : ℝ) :
    (sc - lam * σ) * Y + govInvestmentRate sc lam phi σ * Y + σ * Y = (1 + phi * σ) * Y := by
  unfold govInvestmentRate
  ring

/-- Acemoglu, Exercise 2.5(2), MS p. 81: if government spending is not invested (`φ = 0`) and
comes only partly out of consumption (`λ < 1`), higher `σ` strictly lowers `k*`. -/
theorem exercise_2_5_2 (h : Technology f) {sc lam m σ₁ σ₂ : ℝ} (hm : 0 < m) (hlam : lam < 1)
    (hσ : σ₁ < σ₂) (hpos : 0 < govInvestmentRate sc lam 0 σ₂) :
    steadyCapital h (govInvestmentRate sc lam 0 σ₂) m <
      steadyCapital h (govInvestmentRate sc lam 0 σ₁) m := by
  have hlt : govInvestmentRate sc lam 0 σ₂ < govInvestmentRate sc lam 0 σ₁ := by
    unfold govInvestmentRate; nlinarith
  exact steadyCapital_strictMono_saving h hm hpos (hpos.trans hlt) hlt

/-- Acemoglu, Exercise 2.5(2), MS p. 81: if government spending comes entirely out of private
consumption (`λ = 1`, `φ = 0`), `σ` does not affect `k*`. -/
theorem exercise_2_5_2_full_crowding_out (h : Technology f) (sc m σ₁ σ₂ : ℝ) :
    steadyCapital h (govInvestmentRate sc 1 0 σ₂) m =
      steadyCapital h (govInvestmentRate sc 1 0 σ₁) m := by
  unfold govInvestmentRate
  ring_nf

/-- Acemoglu, Exercise 2.5(3), MS p. 81: if the invested fraction is high enough, `φ > 1 - λ`,
higher government spending strictly raises `k*`. -/
theorem exercise_2_5_3 (h : Technology f) {sc lam phi m σ₁ σ₂ : ℝ} (hm : 0 < m)
    (hphi : 1 - lam < phi) (hσ : σ₁ < σ₂) (hpos : 0 < govInvestmentRate sc lam phi σ₁) :
    steadyCapital h (govInvestmentRate sc lam phi σ₁) m <
      steadyCapital h (govInvestmentRate sc lam phi σ₂) m := by
  have hlt : govInvestmentRate sc lam phi σ₁ < govInvestmentRate sc lam phi σ₂ := by
    unfold govInvestmentRate; nlinarith
  exact steadyCapital_strictMono_saving h hm hpos (hpos.trans hlt) hlt

/-- Acemoglu, Exercise 2.5(3), MS p. 81: `φ > 1 - λ` is also necessary; if `φ < 1 - λ`,
higher `σ` strictly lowers `k*`. -/
theorem exercise_2_5_3_converse (h : Technology f) {sc lam phi m σ₁ σ₂ : ℝ} (hm : 0 < m)
    (hphi : phi < 1 - lam) (hσ : σ₁ < σ₂) (hpos : 0 < govInvestmentRate sc lam phi σ₂) :
    steadyCapital h (govInvestmentRate sc lam phi σ₂) m <
      steadyCapital h (govInvestmentRate sc lam phi σ₁) m := by
  have hlt : govInvestmentRate sc lam phi σ₂ < govInvestmentRate sc lam phi σ₁ := by
    unfold govInvestmentRate; nlinarith
  exact steadyCapital_strictMono_saving h hm hpos (hpos.trans hlt) hlt

/-! ### Shared lemmas -/

/-- If `φ(x₀ e^{μt}) = c₀ e^{-ρt}` for all `t ≥ 0` with `c₀ ≠ 0`, `ρ ≠ 0`, then `μ ≠ 0` and
`φ` is the power function `x ↦ c₀ x₀^{ρ/μ} x^{-ρ/μ}` on the half-line visited. -/
theorem techEx_power_of_orbit {φ : ℝ → ℝ} {x0 μ c0 ρ : ℝ} (hx0 : 0 < x0) (hc0 : c0 ≠ 0)
    (hρ : ρ ≠ 0) (h : ∀ t, 0 ≤ t → φ (x0 * Real.exp (μ * t)) = c0 * Real.exp (-(ρ * t))) :
    μ ≠ 0 ∧ ∀ t, 0 ≤ t → φ (x0 * Real.exp (μ * t)) =
      c0 * x0 ^ (ρ / μ) * (x0 * Real.exp (μ * t)) ^ (-(ρ / μ)) := by
  have hμ : μ ≠ 0 := by
    intro hμ
    subst hμ
    have h0 := h 0 le_rfl
    have h1 := h 1 zero_le_one
    simp only [Real.exp_zero, mul_one, mul_zero, neg_zero] at h0 h1
    have he : Real.exp (-ρ) = 1 :=
      mul_left_cancel₀ hc0 (by rw [mul_one]; exact (h0.symm.trans h1).symm)
    exact hρ (by have := (Real.exp_eq_one_iff _).mp he; linarith)
  refine ⟨hμ, fun t ht => ?_⟩
  have e1 : x0 ^ (ρ / μ) * x0 ^ (-(ρ / μ)) = 1 := by
    rw [← Real.rpow_add hx0]; simp
  have e2 : μ * t * -(ρ / μ) = -(ρ * t) := by field_simp
  rw [h t ht, Real.mul_rpow hx0.le (Real.exp_pos _).le, ← Real.exp_mul, e2]
  linear_combination (-(c0 * Real.exp (-(ρ * t)))) * e1

/-- Cobb–Douglas in intensive form: `K^α E^{1-α} = E (K/E)^α`. -/
theorem techEx_cobbDouglas_intensive {α K E : ℝ} (hK : 0 ≤ K) (hE : 0 < E) :
    K ^ α * E ^ (1 - α) = E * (K / E) ^ α := by
  rw [Real.div_rpow hK hE.le, Real.rpow_sub hE, Real.rpow_one]
  field_simp

/-- With exponential capital `K = K₀ e^{γt}` and `K̇ = s q Y - δ K`, `s q Y = (γ + δ) K`. -/
theorem techEx_saving_eq {K Y q : ℝ → ℝ} {s δ K0 γ t : ℝ}
    (hKexp : ∀ u, K u = K0 * Real.exp (γ * u))
    (hacc : HasDerivAt K (q t * s * Y t - δ * K t) t) : q t * s * Y t = (γ + δ) * K t := by
  have hd : HasDerivAt K (γ * K t) t := by
    rw [funext hKexp]
    exact (((hasDerivAt_id t).const_mul γ).exp.const_mul K0).congr_deriv
      (by simp only [id_eq, mul_one]; ring)
  have := hd.unique hacc
  linarith

/-! ### Exercise 2.12 -/

/-- Acemoglu, Exercise 2.12(1), MS p. 82: with Cobb–Douglas `Y = (A_K K)^α (A_L L)^{1-α}`,
`A_K = e^{g_K t}`, `A_L = e^{g_L t}`, constant `L`, the economy is a Solow model with
Harrod-neutral progress at `g = α g_K/(1-α) + g_L`, and `K/(e^{gt} L)` converges to the
steady state of `k̇ = s k^α - (δ + g) k`. -/
theorem exercise_2_12_1 {α s δ gK gL L : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s)
    (hm : 0 < δ + (α / (1 - α) * gK + gL)) (hL : 0 < L) {K Y : ℝ → ℝ}
    (hK : ∀ t, 0 ≤ t → 0 < K t) (hKd : ∀ t, 0 ≤ t → HasDerivAt K (s * Y t - δ * K t) t)
    (hY : ∀ t, 0 ≤ t →
      Y t = (Real.exp (gK * t) * K t) ^ α * (Real.exp (gL * t) * L) ^ (1 - α)) :
    Tendsto (fun t => K t / (Real.exp ((α / (1 - α) * gK + gL) * t) * L)) atTop
      (𝓝 (steadyCapital (technology_rpow hα0 hα1) s (δ + (α / (1 - α) * gK + gL)))) := by
  set g := α / (1 - α) * gK + gL
  have hm' : 0 < δ + g + 0 := by linarith
  have hAd : ∀ t, HasDerivAt (fun t => Real.exp (g * t)) (g * Real.exp (g * t)) t := fun t =>
    ((hasDerivAt_id t).const_mul g).exp.congr_deriv (by simp only [id_eq, mul_one]; ring)
  have := proposition_2_13 (technology_rpow hα0 hα1) (A := fun t => Real.exp (g * t))
    (L := fun _ => L) (n := 0) hs hm' (hK 0 le_rfl) (fun t ht => (hK t ht).le)
    (fun t _ => Real.exp_pos _) (fun _ _ => hL) hKd
    (fun t _ => hAd t) (fun t _ => by simpa using hasDerivAt_const t L) ?_
  · simpa only [add_zero] using this
  · intro t ht
    rw [hY t ht, neutral_cobbDouglas_harrod_representation hα1 (Real.exp_pos _) (Real.exp_pos _)
      (hK t ht) hL, neutral_cobbDouglas_technology_growth]
    exact techEx_cobbDouglas_intensive (hK t ht).le (mul_pos (Real.exp_pos _) hL)

/-- Acemoglu, Exercise 2.12(1), MS p. 82: the balanced growth path of the Cobb–Douglas economy
(effective capital at `k*`) has output per worker growing at `g = α g_K/(1-α) + g_L`. -/
theorem exercise_2_12_1_growth {α s δ gK gL L : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s)
    (hm : 0 < δ + (α / (1 - α) * gK + gL) + 0) (hL : 0 < L) :
    let g := α / (1 - α) * gK + gL
    let ks := steadyCapital (technology_rpow hα0 hα1) s (δ + g + 0)
    let K := fun t => ks * (Real.exp (g * t) * L)
    let Y := fun t => Real.exp (g * t) * L * (K t / (Real.exp (g * t) * L)) ^ α
    (∀ t, HasDerivAt K (s * Y t - δ * K t) t) ∧
    ∀ t, HasDerivAt (fun u => Y u / L) (g * (Y t / L)) t := by
  intro g ks K Y
  have hAd : ∀ t, HasDerivAt (fun t => Real.exp (g * t)) (g * Real.exp (g * t)) t := fun t =>
    ((hasDerivAt_id t).const_mul g).exp.congr_deriv (by simp only [id_eq, mul_one]; ring)
  obtain ⟨-, h2, h3, -⟩ := proposition_2_11_balanced_growth (technology_rpow hα0 hα1) hs hm
    (A := fun t => Real.exp (g * t)) (L := fun _ => L)
    hAd (fun t => by simpa using hasDerivAt_const t L) (fun _ => Real.exp_pos _) (fun _ => hL)
  exact ⟨h2, h3⟩

/-- Acemoglu, Exercise 2.12(2), MS p. 82, in a precise Uzawa-type form. Let
`Y = F(A_K K, A_L L)` with constant returns, `A_K = A_{K0} e^{g_K t}` (`g_K > 0`),
`A_L = A_{L0} e^{g_L t}`, constant `L`, `K̇ = s Y - δ K`. If capital grows exponentially,
`K = K₀ e^{γt}` (a steady state), then `F(1, ·)` is a power function on the half-line of
effective-labour/effective-capital ratios `x₀ e^{μt}` (`μ ≠ 0`) visited by the path: `F` is
Cobb–Douglas there. So for an `F` that is not Cobb–Douglas on any such half-line, no steady state
exists. -/
theorem exercise_2_12_2 {F : ℝ → ℝ → ℝ}
    (hF : ∀ a k e, 0 < a → 0 < k → 0 < e → F (a * k) (a * e) = a * F k e)
    {K Y : ℝ → ℝ} {s δ gK gL L AK0 AL0 K0 γ : ℝ} (hs : 0 < s) (hgK : 0 < gK) (hL : 0 < L)
    (hAK0 : 0 < AK0) (hAL0 : 0 < AL0) (hK0 : 0 < K0)
    (hKexp : ∀ t, K t = K0 * Real.exp (γ * t))
    (hacc : ∀ t, 0 ≤ t → HasDerivAt K (s * Y t - δ * K t) t)
    (hY : ∀ t, 0 ≤ t → Y t = F (AK0 * Real.exp (gK * t) * K t) (AL0 * Real.exp (gL * t) * L))
    (hY0 : 0 < Y 0) :
    ∃ c β μ : ℝ, μ ≠ 0 ∧ ∀ t, 0 ≤ t →
      F 1 (AL0 * L / (AK0 * K0) * Real.exp (μ * t)) =
        c * (AL0 * L / (AK0 * K0) * Real.exp (μ * t)) ^ β := by
  have hsav : ∀ t, 0 ≤ t → s * Y t = (γ + δ) * K t := fun t ht => by
    simpa using techEx_saving_eq (q := fun _ => 1) hKexp
      (by simpa only [one_mul] using hacc t ht)
  have hgd : 0 < γ + δ := by
    have := hsav 0 le_rfl
    rw [hKexp 0, mul_zero, Real.exp_zero, mul_one] at this
    by_contra hc
    replace hc := not_lt.mp hc
    nlinarith [mul_pos hs hY0]
  set x0 := AL0 * L / (AK0 * K0) with hx0def
  have hx0 : 0 < x0 := div_pos (mul_pos hAL0 hL) (mul_pos hAK0 hK0)
  have horb : ∀ t, 0 ≤ t → F 1 (x0 * Real.exp ((gL - gK - γ) * t)) =
      (γ + δ) / (s * AK0) * Real.exp (-(gK * t)) := by
    intro t ht
    have hKt : 0 < K t := by rw [hKexp]; positivity
    have ha : 0 < AK0 * Real.exp (gK * t) * K t := by positivity
    have hx : x0 * Real.exp ((gL - gK - γ) * t) =
        AL0 * Real.exp (gL * t) * L / (AK0 * Real.exp (gK * t) * K t) := by
      rw [hx0def, hKexp, show (gL - gK - γ) * t = gL * t - (gK * t + γ * t) by ring,
        Real.exp_sub, Real.exp_add]
      field_simp
    have hdec := hF (AK0 * Real.exp (gK * t) * K t) 1
      (AL0 * Real.exp (gL * t) * L / (AK0 * Real.exp (gK * t) * K t)) ha one_pos
      (div_pos (by positivity) ha)
    rw [mul_one, mul_div_cancel₀ _ (ne_of_gt ha), ← hY t ht] at hdec
    have hΦ : F 1 (AL0 * Real.exp (gL * t) * L / (AK0 * Real.exp (gK * t) * K t)) =
        Y t / (AK0 * Real.exp (gK * t) * K t) := by
      rw [hdec]; field_simp
    have hYt : Y t = (γ + δ) * K t / s := by
      rw [eq_div_iff (ne_of_gt hs)]; linear_combination hsav t ht
    rw [hx, hΦ, hYt, Real.exp_neg]
    field_simp
  obtain ⟨hμ, hpow⟩ := techEx_power_of_orbit hx0
    (ne_of_gt (div_pos hgd (mul_pos hs hAK0))) (ne_of_gt hgK) horb
  exact ⟨_, _, gL - gK - γ, hμ, hpow⟩

/-! ### Exercise 2.13 -/

/-- The competitive wage `w(k) = f(k) - k f'(k)` is strictly increasing in capital per
worker (strict concavity). -/
theorem exercise_2_13_wage_strictMono (h : Technology f) :
    StrictMonoOn (fun k => f k - k * deriv f k) (Ioi 0) := by
  intro a ha b hb hab
  have ha' : 0 < a := ha
  have hb' : 0 < b := hb
  have hsl := h.concave.deriv_lt_slope (show a ∈ Ici (0 : ℝ) from ha'.le)
    (show b ∈ Ici (0 : ℝ) from hb'.le) hab (h.differentiable b hb')
  rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hab)] at hsl
  have hmono := h.marginal_strictAnti ha hb hab
  simp only
  nlinarith

/-- Acemoglu, Exercise 2.13(1), MS p. 82: a minimum wage `w̄` above the steady-state wage of
the basic model (`n = 0`, `f(k*)/k* = δ/s`). Firms hire up to `L_d = K/k̄`, where
`w(k̄) = f(k̄) - k̄ f'(k̄) = w̄`. Then `k̄ > k*`, capital follows `K̇ = (s f(k̄)/k̄ - δ) K` with
a negative rate, so capital and employment decay exponentially to zero, and employment stays
below `L` once the minimum wage binds. -/
theorem exercise_2_13_1 (h : Technology f) {s δ wbar kbar L : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hkbar : 0 < kbar) (hw : f kbar - kbar * deriv f kbar = wbar)
    (hwbar : f (steadyCapital h s δ) - steadyCapital h s δ * deriv f (steadyCapital h s δ) <
      wbar)
    {K : ℝ → ℝ} (hKd : ∀ t, 0 ≤ t → HasDerivAt K (s * (K t / kbar * f kbar) - δ * K t) t)
    (hK0 : 0 ≤ K 0) (hbind : K 0 / kbar ≤ L) :
    steadyCapital h s δ < kbar ∧ s * f kbar / kbar - δ < 0 ∧
    (∀ t, 0 ≤ t → K t = K 0 * Real.exp ((s * f kbar / kbar - δ) * t)) ∧
    (∀ t, 0 ≤ t → K t / kbar ≤ L) ∧
    Tendsto K atTop (𝓝 0) ∧ Tendsto (fun t => K t / kbar) atTop (𝓝 0) := by
  obtain ⟨hks, hke⟩ := steadyCapital_spec h hs hδ
  have hlt : steadyCapital h s δ < kbar := by
    by_contra hc
    replace hc := not_lt.mp hc
    rcases hc.eq_or_lt with he | he
    · rw [← he] at hwbar; linarith
    · have := exercise_2_13_wage_strictMono h hkbar hks he
      simp only at this
      linarith
  have hr : s * f kbar / kbar - δ < 0 := by
    have hav := h.average_strictAnti hks hkbar hlt
    have hksr : f (steadyCapital h s δ) / steadyCapital h s δ = δ / s := by
      rw [div_eq_div_iff (ne_of_gt hks) (ne_of_gt hs)]
      unfold rate at hke
      linear_combination hke
    simp only at hav
    rw [hksr] at hav
    have h1 : s * (f kbar / kbar) < s * (δ / s) := mul_lt_mul_of_pos_left hav hs
    have h2 : s * (δ / s) = δ := mul_div_cancel₀ δ (ne_of_gt hs)
    rw [mul_div_assoc]
    linarith
  set r := s * f kbar / kbar - δ with hr_def
  have hexp : ∀ t, 0 ≤ t → K t = K 0 * Real.exp (r * t) := by
    have := uzawa_exp_of_growth (X := K) (g := r) (τ := 0) (fun t ht =>
      (hKd t ht).congr_deriv (by rw [hr_def]; ring))
    intro t ht
    simpa using this t ht
  have hlim : Tendsto K atTop (𝓝 0) := by
    have he : Tendsto (fun t => Real.exp (r * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hr tendsto_id)
    have := he.const_mul (K 0)
    rw [mul_zero] at this
    apply this.congr'
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hexp t ht).symm
  refine ⟨hlt, hr, hexp, fun t ht => ?_, hlim, by simpa using hlim.div_const kbar⟩
  rw [hexp t ht, mul_div_right_comm]
  calc K 0 / kbar * Real.exp (r * t) ≤ K 0 / kbar * 1 := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hK0 hkbar.le)
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hr.le ht)
    _ ≤ L := by rwa [mul_one]

/-- Acemoglu, Exercise 2.13(1), MS p. 82: starting with full employment and capital per worker
`k(0) > k̄ > k*`, the minimum wage does not bind at first; the basic Solow path falls strictly and
reaches `k̄` at a finite date `T`, staying above `k̄` before `T`. -/
theorem exercise_2_13_1_reach (h : Technology f) {s δ kbar : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hkbar : steadyCapital h s δ < kbar) {k : ℝ → ℝ} (hk0 : kbar < k 0)
    (hk : ∀ t, 0 ≤ t → 0 ≤ k t) (hd : ∀ t, 0 ≤ t → HasDerivAt k (rate f s δ (k t)) t) :
    ∃ T, 0 < T ∧ k T = kbar ∧ ∀ t, 0 ≤ t → t < T → kbar < k t := by
  have hks := (steadyCapital_spec h hs hδ).1
  have hk0p : 0 < k 0 := hks.trans (hkbar.trans hk0)
  obtain ⟨ks, hksp, he, _, l, hl0, hl, _, hhigh, _, _, hlim, _⟩ := general_solow h hs hδ hk0p
  have heq := steadyCapital_eq h hs hδ hksp he
  rw [heq] at hkbar
  have hkl := path_unique h hs.le hk0p hl0.symm hk (fun t ht => (hl t ht).1.le) hd
    (fun t ht => (hl t ht).2)
  have hanti := (hhigh (hkbar.trans hk0)).1
  obtain ⟨T1, hT1⟩ := ((hlim.eventually (gt_mem_nhds hkbar)).and
    (eventually_ge_atTop 0)).exists
  have hc : ContinuousOn l (Icc 0 T1) :=
    HasDerivAt.continuousOn (fun t ht => (hl t ht.1).2)
  obtain ⟨T, hT, hTe⟩ := intermediate_value_Icc' hT1.2 hc
    ⟨hT1.1.le, by rw [hl0]; exact hk0.le⟩
  have hT0 : 0 < T := by
    rcases hT.1.eq_or_lt with h0 | h0
    · rw [← h0, hl0] at hTe; linarith
    · exact h0
  refine ⟨T, hT0, by rw [hkl hT.1]; exact hTe, fun t ht htT => ?_⟩
  rw [hkl ht, ← hTe]
  exact hanti ht hT.1 htT

/-- Acemoglu, Exercise 2.13(2), MS p. 83: if workers receive a share `β` of output and
everybody saves at rate `s`, aggregate saving is still `s Y`, so the equilibrium is that of the
basic Solow model: `K/L → k*`. -/
theorem exercise_2_13_2 (h : Technology f) {s δ β L : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hL : 0 < L) {K Y : ℝ → ℝ} (hK0 : 0 < K 0) (hK : ∀ t, 0 ≤ t → 0 ≤ K t)
    (hKd : ∀ t, 0 ≤ t → HasDerivAt K (s * (β * Y t + (1 - β) * Y t) - δ * K t) t)
    (hY : ∀ t, 0 ≤ t → Y t = L * f (K t / L)) :
    Tendsto (fun t => K t / L) atTop (𝓝 (steadyCapital h s δ)) := by
  have := effective_labour_convergence h (E := fun _ => L) (Y := Y) (δ := δ) (n := 0) (g := 0) hs
    (by linarith) hK0 hK (fun _ _ => hL)
    (fun t ht => (hKd t ht).congr_deriv (by ring))
    (fun t _ => by simpa using hasDerivAt_const t L) hY
  simpa only [zero_add] using this

/-! ### Exercise 2.20 -/

/-- Acemoglu, Exercise 2.20(1), MS p. 85 (continuous time, `K̇ = q s Y - δ K`,
`q = e^{γ_q t}`, `γ_q > 0`, `L = L₀ e^{nt}`, `Y = F(K, L)` with constant returns). If capital
grows exponentially (a steady state), `F(1, ·)` is a power function on the half-line of
labour/capital ratios visited: for an `F` that is not Cobb–Douglas there, no steady state
exists. -/
theorem exercise_2_20_1 {F : ℝ → ℝ → ℝ}
    (hF : ∀ a k e, 0 < a → 0 < k → 0 < e → F (a * k) (a * e) = a * F k e)
    {K Y : ℝ → ℝ} {s δ γq n L0 K0 gK : ℝ} (hs : 0 < s) (hγ : 0 < γq) (hL0 : 0 < L0)
    (hK0 : 0 < K0) (hKexp : ∀ t, K t = K0 * Real.exp (gK * t))
    (hacc : ∀ t, 0 ≤ t → HasDerivAt K (Real.exp (γq * t) * s * Y t - δ * K t) t)
    (hY : ∀ t, 0 ≤ t → Y t = F (K t) (L0 * Real.exp (n * t))) (hY0 : 0 < Y 0) :
    ∃ c β μ : ℝ, μ ≠ 0 ∧ ∀ t, 0 ≤ t →
      F 1 (L0 / K0 * Real.exp (μ * t)) = c * (L0 / K0 * Real.exp (μ * t)) ^ β := by
  have hsav : ∀ t, 0 ≤ t → Real.exp (γq * t) * s * Y t = (gK + δ) * K t := fun t ht =>
    techEx_saving_eq (q := fun u => Real.exp (γq * u)) hKexp (hacc t ht)
  have hgd : 0 < gK + δ := by
    have := hsav 0 le_rfl
    simp only [hKexp 0, mul_zero, Real.exp_zero, mul_one, one_mul] at this
    by_contra hc
    replace hc := not_lt.mp hc
    nlinarith [mul_pos hs hY0]
  have horb : ∀ t, 0 ≤ t → F 1 (L0 / K0 * Real.exp ((n - gK) * t)) =
      (gK + δ) / s * Real.exp (-(γq * t)) := by
    intro t ht
    have ha : 0 < K t := by rw [hKexp]; positivity
    have hx : L0 / K0 * Real.exp ((n - gK) * t) = L0 * Real.exp (n * t) / K t := by
      rw [hKexp, show (n - gK) * t = n * t - gK * t by ring, Real.exp_sub]
      field_simp
    have hdec := hF (K t) 1 (L0 * Real.exp (n * t) / K t) ha one_pos (by positivity)
    rw [mul_one, mul_div_cancel₀ _ (ne_of_gt ha), ← hY t ht] at hdec
    have hΦ : F 1 (L0 * Real.exp (n * t) / K t) = Y t / K t := by
      rw [hdec]; field_simp
    have hYt : Y t = (gK + δ) * K t / (Real.exp (γq * t) * s) := by
      rw [eq_div_iff (by positivity)]; linear_combination hsav t ht
    rw [hx, hΦ, hYt, Real.exp_neg]
    field_simp
  obtain ⟨hμ, hpow⟩ := techEx_power_of_orbit (div_pos hL0 hK0)
    (ne_of_gt (div_pos hgd hs)) (ne_of_gt hγ) horb
  exact ⟨_, _, n - gK, hμ, hpow⟩

/-- Effective labour for Exercise 2.20: `E = L₀ e^{(n + γ_q/(1-α)) t} = q^{1/(1-α)} L`. -/
noncomputable def investSpecificLabour (L0 n γq α t : ℝ) : ℝ :=
  L0 * Real.exp ((n + γq / (1 - α)) * t)

theorem techEx_investSpecific_labour_rpow {α L0 n γq t : ℝ} (hα1 : α < 1) (hL0 : 0 < L0) :
    investSpecificLabour L0 n γq α t ^ (1 - α) =
      Real.exp (γq * t) * (L0 * Real.exp (n * t)) ^ (1 - α) := by
  unfold investSpecificLabour
  rw [Real.mul_rpow hL0.le (Real.exp_pos _).le, Real.mul_rpow hL0.le (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul]
  have h1 : γq / (1 - α) * (1 - α) = γq := div_mul_cancel₀ γq (ne_of_gt (sub_pos.mpr hα1))
  have he : (n + γq / (1 - α)) * t * (1 - α) = γq * t + n * t * (1 - α) := by
    linear_combination t * h1
  rw [he, Real.exp_add]
  ring

theorem techEx_investSpecific_output {α L0 n γq t K : ℝ} (hα1 : α < 1) (hL0 : 0 < L0)
    (hK : 0 ≤ K) :
    Real.exp (γq * t) * (K ^ α * (L0 * Real.exp (n * t)) ^ (1 - α)) =
      investSpecificLabour L0 n γq α t * (K / investSpecificLabour L0 n γq α t) ^ α := by
  have hE : 0 < investSpecificLabour L0 n γq α t := by
    unfold investSpecificLabour; positivity
  rw [← techEx_cobbDouglas_intensive hK hE, techEx_investSpecific_labour_rpow hα1 hL0]
  ring

/-- Acemoglu, Exercise 2.20(2), MS p. 85: with Cobb–Douglas `Y = K^α L^{1-α}`, the normalised
capital `K/(q^{1/(1-α)} L)` obeys the Solow equation with `f(k) = k^α` and dilution
`δ + n + γ_q/(1-α)`; it has a unique positive steady state and every path converges to it. -/
theorem exercise_2_20_2 {α s δ γq n L0 : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s)
    (hL0 : 0 < L0) (hm : 0 < δ + n + γq / (1 - α)) {K Y : ℝ → ℝ} (hK0 : 0 < K 0)
    (hK : ∀ t, 0 ≤ t → 0 ≤ K t)
    (hacc : ∀ t, 0 ≤ t → HasDerivAt K (Real.exp (γq * t) * s * Y t - δ * K t) t)
    (hY : ∀ t, 0 ≤ t → Y t = K t ^ α * (L0 * Real.exp (n * t)) ^ (1 - α)) :
    (∃! k : ℝ, 0 < k ∧ rate (fun k => k ^ α) s (δ + n + γq / (1 - α)) k = 0) ∧
    Tendsto (fun t => K t / investSpecificLabour L0 n γq α t) atTop
      (𝓝 (steadyCapital (technology_rpow hα0 hα1) s (δ + n + γq / (1 - α)))) := by
  refine ⟨existsUnique_steadyState (technology_rpow hα0 hα1) hs hm, ?_⟩
  have := effective_labour_convergence (technology_rpow hα0 hα1)
    (E := investSpecificLabour L0 n γq α) (Y := fun t => Real.exp (γq * t) * Y t)
    (n := n) (g := γq / (1 - α)) (δ := δ) hs (by linarith) hK0 hK
    (fun t _ => by unfold investSpecificLabour; positivity)
    (fun t ht => (hacc t ht).congr_deriv (by ring))
    (fun t _ => by
      unfold investSpecificLabour
      exact (((hasDerivAt_id t).const_mul _).exp.const_mul L0).congr_deriv
        (by simp only [id_eq, mul_one]; ring))
    (fun t ht => by
      rw [hY t ht]
      exact techEx_investSpecific_output hα1 hL0 (hK t ht))
  rwa [show n + γq / (1 - α) + δ = δ + n + γq / (1 - α) by ring] at this

/-- Acemoglu, Exercise 2.20(3), MS p. 85: on the balanced growth path (`K = κ E` with `κ > 0`)
the capital-output ratio is `K/Y = κ^{1-α} e^{γ_q t}`, which grows at rate `γ_q > 0`: the
Kaldor fact of a constant `K/Y` fails (as `K` is measured in the model). -/
theorem exercise_2_20_3 {α γq n L0 κ : ℝ} (hα1 : α < 1) (hγ : 0 < γq) (hL0 : 0 < L0)
    (hκ : 0 < κ) {K Y : ℝ → ℝ} (hKbgp : ∀ t, K t = κ * investSpecificLabour L0 n γq α t)
    (hY : ∀ t, Y t = K t ^ α * (L0 * Real.exp (n * t)) ^ (1 - α)) :
    (∀ t, K t / Y t = κ ^ (1 - α) * Real.exp (γq * t)) ∧ K 0 / Y 0 < K 1 / Y 1 := by
  have hform : ∀ t, K t / Y t = κ ^ (1 - α) * Real.exp (γq * t) := by
    intro t
    have hEpos : 0 < investSpecificLabour L0 n γq α t := by
      unfold investSpecificLabour; positivity
    have hKp : 0 < K t := by rw [hKbgp]; positivity
    have hYp : 0 < Y t := by rw [hY]; positivity
    have hKa : K t = K t ^ α * K t ^ (1 - α) := by
      rw [← Real.rpow_add hKp]; simp
    have hKE : K t ^ (1 - α) =
        κ ^ (1 - α) * (Real.exp (γq * t) * (L0 * Real.exp (n * t)) ^ (1 - α)) := by
      rw [hKbgp t, Real.mul_rpow hκ.le hEpos.le, techEx_investSpecific_labour_rpow hα1 hL0]
    rw [div_eq_iff (ne_of_gt hYp), hY t]
    calc K t = K t ^ α * K t ^ (1 - α) := hKa
      _ = _ := by rw [hKE]; ring
  refine ⟨hform, ?_⟩
  rw [hform, hform]
  apply mul_lt_mul_of_pos_left _ (Real.rpow_pos_of_pos hκ _)
  exact Real.exp_lt_exp.mpr (by linarith)

end TechnologyExercises

end Acemoglu.Solow
