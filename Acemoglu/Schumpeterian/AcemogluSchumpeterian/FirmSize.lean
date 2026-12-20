/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Equilibrium firm-size distribution (Acemoglu, §14.3.5)

Acemoglu, *Introduction to Modern Economic Growth*, §14.3.5, MS pp. 535–539.

The normalised size `x̃` of the leading firm of an industry drifts down at the rate `g` of average
size and jumps by the factor `lam` (incumbent innovation, Poisson rate `a = φz*`) or `kap` (entry,
rate `b = ẑ*η(ẑ*)`), with `g = a(lam − 1) + b(kap − 1)` (14.55). Writing `G(y) = Pr[x̃ > y]` and
`f = −G'`, stationarity of the law of motion (14.67)–(14.68) is the flux balance

  `g·y·f(y) = a·(G(y/lam) − G(y)) + b·(G(y/kap) − G(y))`   for all `y > 0`

(downward drift flux across `y` = upward jump flux across `y`), the continuous-time form of (14.68).
This module works with this balance equation (programme decision 6 (i)).

* (14.67): `firmSize_nextSize`, `firmSize_lawOfMotion_probs`.
* (14.70): `equation_14_70` (the `Δt`-derivative of (14.69) at `0` is the exponent function
  `firmSize_chiFn`), `firmSize_chiFn_zero`, `firmSize_chiFn_one`, `firmSize_chiFn_deriv_zero_neg`
  (the slope at `0` is negative), `firmSize_chiFn_roots` (the only roots are `0` and `1`).
* Proposition 14.8: `proposition_14_8_power` (a power law `Γy^{-χ}` balances iff `χ ∈ {0,1}`;
  a power-law ccdf has `χ = 1`), `proposition_14_8` (as printed: true, but vacuously, by
  Corollary 14.1), `proposition_14_8_uniqueness_printed_false` (the balance equation has
  solutions that are not power laws, e.g. `1 + 1/y`).
* Corollary 14.1: `corollary_14_1` — no `C¹` ccdf on `(0, ∞)` satisfies the balance equation.
  Proof: integrate the balance divided by `y` over `[δ, M]`; the jump terms contribute at most
  `a log lam + b log kap` and the drift term `g(G(δ) − G(M)) → g`, but
  `a log lam + b log kap < g` (`log x < x − 1`).
* Proposition 14.9 (barrier at `ε`, firms at `ε` jump to `lam ε`): `firmSize_IsBarrierStationary`,
  `proposition_14_9_printed_false` (the exact Pareto ccdf `min 1 (ε/y)` is NOT stationary),
  `firmSize_pareto_tail_balance` (it balances for `y ≥ kap ε`), `firmSize_pareto_gap_imbalance`
  (it fails on `(lam ε, kap ε)`), `proposition_14_9` (corrected: a stationary solution whose tail
  is a power law has Pareto exponent exactly `1`), `firmSize_BarrierStationaryExists` (existence,
  deferred, with an instance `firmSize_barrierStationary_instance`).
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set

section FirmSize

/-! ### The law of motion (14.67) -/

/-- Acemoglu (14.67), MS p. 535: normalised size after an interval `Δt`, in the three cases
(incumbent innovation `lam`, entry `kap`, no innovation `1`), divided by the growth `1 + gΔt` of
average size. -/
noncomputable def firmSize_nextSize (g Δt jump x : ℝ) : ℝ := jump / (1 + g * Δt) * x

/-- Acemoglu (14.67), MS p. 535: the three probabilities (up to `o(Δt)`) sum to one. -/
theorem firmSize_lawOfMotion_probs (a b Δt : ℝ) :
    a * Δt + b * Δt + (1 - a * Δt - b * Δt) = 1 := by ring

/-! ### The exponent equation (14.70) -/

/-- The left side of Acemoglu (14.70), MS p. 537, with `a = φz*`, `b = ẑ*η(ẑ*)`:
`F(χ) = a(lam^χ − 1) + b(kap^χ − 1) − χg`. -/
noncomputable def firmSize_chiFn (a b lam kap g χ : ℝ) : ℝ :=
  a * (lam ^ χ - 1) + b * (kap ^ χ - 1) - χ * g

/-- Acemoglu, MS p. 537: `χ = 0` solves (14.70). -/
theorem firmSize_chiFn_zero (a b lam kap g : ℝ) : firmSize_chiFn a b lam kap g 0 = 0 := by
  simp [firmSize_chiFn]

/-- Acemoglu, MS p. 537: `χ = 1` solves (14.70) because `g = a(lam − 1) + b(kap − 1)`. -/
theorem firmSize_chiFn_one (a b lam kap : ℝ) :
    firmSize_chiFn a b lam kap (a * (lam - 1) + b * (kap - 1)) 1 = 0 := by
  simp [firmSize_chiFn]

/-- Strict midpoint-type convexity of `χ ↦ exp(χL)` for `L ≠ 0`. -/
theorem firmSize_exp_strict {L x y t : ℝ} (hL : L ≠ 0) (hxy : x ≠ y) (ht0 : 0 < t)
    (ht1 : t < 1) :
    exp ((t * x + (1 - t) * y) * L) < t * exp (x * L) + (1 - t) * exp (y * L) := by
  have hne : x * L ≠ y * L := fun h => hxy (mul_right_cancel₀ hL h)
  have := strictConvexOn_exp.2 (mem_univ (x * L)) (mem_univ (y * L)) hne ht0 (by linarith)
    (by ring : t + (1 - t) = 1)
  simp only [smul_eq_mul] at this
  convert this using 2; ring

/-- Weak version for any `L`. -/
theorem firmSize_exp_weak (L x y t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    exp ((t * x + (1 - t) * y) * L) ≤ t * exp (x * L) + (1 - t) * exp (y * L) := by
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  rcases eq_or_ne x y with rfl | hxy
  · have : (t * x + (1 - t) * x) = x := by ring
    rw [this]; linarith
  exact (firmSize_exp_strict hL hxy ht0 ht1).le

/-- The exponent function `F` of (14.70) is strictly convex when one jump type is active. -/
theorem firmSize_chiFn_strict {a b lam kap g x y t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlam : 1 < lam) (hkap : 1 < kap) (hab : 0 < a ∨ 0 < b) (hxy : x ≠ y) (ht0 : 0 < t)
    (ht1 : t < 1) :
    firmSize_chiFn a b lam kap g (t * x + (1 - t) * y) <
      t * firmSize_chiFn a b lam kap g x + (1 - t) * firmSize_chiFn a b lam kap g y := by
  unfold firmSize_chiFn
  rw [rpow_def_of_pos (by linarith), rpow_def_of_pos (by linarith),
    rpow_def_of_pos (by linarith), rpow_def_of_pos (by linarith),
    rpow_def_of_pos (by linarith), rpow_def_of_pos (by linarith)]
  have hLl : log lam ≠ 0 := (log_pos hlam).ne'
  have hLk : log kap ≠ 0 := (log_pos hkap).ne'
  have e1 : ∀ z, log lam * z = z * log lam := fun z => mul_comm _ _
  have e2 : ∀ z, log kap * z = z * log kap := fun z => mul_comm _ _
  rw [e1, e1, e1, e2, e2, e2]
  have sl := firmSize_exp_strict hLl hxy ht0 ht1
  have sk := firmSize_exp_strict hLk hxy ht0 ht1
  have wl := firmSize_exp_weak (log lam) x y t ht0 ht1
  have wk := firmSize_exp_weak (log kap) x y t ht0 ht1
  rcases hab with ha' | hb'
  · nlinarith [mul_lt_mul_of_pos_left sl ha', mul_le_mul_of_nonneg_left wk hb]
  · nlinarith [mul_le_mul_of_nonneg_left wl ha, mul_lt_mul_of_pos_left sk hb']

/-- Acemoglu, MS p. 537: (14.70) has exactly the two roots `χ = 0` and `χ = 1` (strict convexity of
`F` with `F(0) = F(1) = 0`). -/
theorem firmSize_chiFn_roots {a b lam kap χ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hlam : 1 < lam)
    (hkap : 1 < kap) (hab : 0 < a ∨ 0 < b) :
    firmSize_chiFn a b lam kap (a * (lam - 1) + b * (kap - 1)) χ = 0 ↔ χ = 0 ∨ χ = 1 := by
  set g := a * (lam - 1) + b * (kap - 1)
  have h0 := firmSize_chiFn_zero a b lam kap g
  have h1 : firmSize_chiFn a b lam kap g 1 = 0 := firmSize_chiFn_one a b lam kap
  constructor
  · intro hχ
    by_contra hne
    push Not at hne
    rcases lt_or_gt_of_ne hne.1 with hneg | hpos
    · -- `0` lies between `χ` and `1`
      have ht0 : 0 < 1 / (1 - χ) := by apply div_pos one_pos; linarith
      have ht1 : 1 / (1 - χ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      have := firmSize_chiFn_strict (g := g) ha hb hlam hkap hab (show χ ≠ 1 by linarith)
        ht0 ht1
      have hne1 : (1 : ℝ) - χ ≠ 0 := ne_of_gt (by linarith)
      have hmid : 1 / (1 - χ) * χ + (1 - 1 / (1 - χ)) * 1 = 0 := by
        field_simp; ring
      rw [hmid, hχ, h1, h0] at this; linarith
    · rcases lt_or_gt_of_ne hne.2 with hlt | hgt
      · have := firmSize_chiFn_strict (g := g) ha hb hlam hkap hab
          (show (0 : ℝ) ≠ 1 by norm_num) (t := 1 - χ) (by linarith) (by linarith)
        have hmid : (1 - χ) * 0 + (1 - (1 - χ)) * 1 = χ := by ring
        rw [hmid, hχ, h1, h0] at this; linarith
      · have ht0 : 0 < 1 / χ := by positivity
        have ht1 : 1 / χ < 1 := by rw [div_lt_one (by linarith)]; linarith
        have := firmSize_chiFn_strict (g := g) ha hb hlam hkap hab
          (show χ ≠ 0 by linarith) ht0 ht1
        have hmid : 1 / χ * χ + (1 - 1 / χ) * 0 = 1 := by field_simp; ring
        rw [hmid, hχ, h1, h0] at this; linarith
  · rintro (rfl | rfl)
    · exact h0
    · exact h1

/-- Acemoglu, MS p. 537: the derivative of `F` at `0` is `a log lam + b log kap − g`. -/
theorem firmSize_chiFn_hasDerivAt_zero (a b lam kap g : ℝ) (hlam : 0 < lam) (hkap : 0 < kap) :
    HasDerivAt (firmSize_chiFn a b lam kap g) (a * log lam + b * log kap - g) 0 := by
  have hl : HasDerivAt (fun χ : ℝ => lam ^ χ) (lam ^ (0 : ℝ) * log lam) 0 :=
    (hasStrictDerivAt_const_rpow hlam (0 : ℝ)).hasDerivAt.congr_deriv (by ring)
  have hk : HasDerivAt (fun χ : ℝ => kap ^ χ) (kap ^ (0 : ℝ) * log kap) 0 :=
    (hasStrictDerivAt_const_rpow hkap (0 : ℝ)).hasDerivAt.congr_deriv (by ring)
  have := (((hl.sub_const 1).const_mul a).add ((hk.sub_const 1).const_mul b)).sub
    ((hasDerivAt_id (0 : ℝ)).mul_const g)
  convert this using 1
  · funext y; simp [firmSize_chiFn]
  · simp

/-- Acemoglu, MS p. 537 ("`g′(0) < 0`"): the slope of `F` at `0` is negative, because
`log x < x − 1` for `x > 0`, `x ≠ 1`. -/
theorem firmSize_chiFn_deriv_zero_neg {a b lam kap : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlam : 1 < lam) (hkap : 1 < kap) (hab : 0 < a ∨ 0 < b) :
    a * log lam + b * log kap - (a * (lam - 1) + b * (kap - 1)) < 0 := by
  have hl := log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < lam) hlam.ne'
  have hk := log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < kap) hkap.ne'
  rcases hab with ha' | hb'
  · nlinarith [mul_lt_mul_of_pos_left hl ha', mul_le_mul_of_nonneg_left hk.le hb]
  · nlinarith [mul_le_mul_of_nonneg_left hl.le ha, mul_lt_mul_of_pos_left hk hb']

/-- Acemoglu (14.69)–(14.70), MS p. 537: with the conjecture `G = Γy^{-χ}`, the bracket of (14.69)
(as a function of `Δt`, without the `o(Δt)` term) equals `1` at `Δt = 0` and its derivative at
`Δt = 0` is `F(χ)`; so "subtract 1, divide by `Δt`, let `Δt → 0`" yields (14.70). -/
theorem equation_14_70 (a b lam kap g χ : ℝ) (hlam : 0 < lam) (hkap : 0 < kap) :
    HasDerivAt (fun Δt : ℝ => a * Δt * ((1 + g * Δt) / lam) ^ (-χ) +
        b * Δt * ((1 + g * Δt) / kap) ^ (-χ) + (1 - a * Δt - b * Δt) * (1 + g * Δt) ^ (-χ))
      (a * (lam ^ χ - 1) + b * (kap ^ χ - 1) - χ * g) 0 := by
  have hb0 : HasDerivAt (fun Δt : ℝ => 1 + g * Δt) g 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul g).const_add 1
  have hp : HasDerivAt (fun Δt : ℝ => (1 + g * Δt) ^ (-χ)) (g * (-χ) * (1 + g * 0) ^ (-χ - 1)) 0 :=
    hb0.rpow_const (by left; simp)
  have hl : HasDerivAt (fun Δt : ℝ => ((1 + g * Δt) / lam) ^ (-χ))
      (g / lam * (-χ) * ((1 + g * 0) / lam) ^ (-χ - 1)) 0 :=
    (hb0.div_const lam).rpow_const (by left; simp [hlam.ne'])
  have hk : HasDerivAt (fun Δt : ℝ => ((1 + g * Δt) / kap) ^ (-χ))
      (g / kap * (-χ) * ((1 + g * 0) / kap) ^ (-χ - 1)) 0 :=
    (hb0.div_const kap).rpow_const (by left; simp [hkap.ne'])
  have hal : HasDerivAt (fun Δt : ℝ => a * Δt) a 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
  have hbl : HasDerivAt (fun Δt : ℝ => b * Δt) b 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul b
  have hc : HasDerivAt (fun Δt : ℝ => 1 - a * Δt - b * Δt) (-a - b) 0 :=
    ((hal.const_sub 1).sub hbl).congr_deriv (by ring)
  have := ((hal.mul hl).add (hbl.mul hk)).add (hc.mul hp)
  convert this using 1
  have e1 : (1 / lam) ^ (-χ) = lam ^ χ := by
    rw [one_div, inv_rpow hlam.le, rpow_neg hlam.le, inv_inv]
  have e2 : (1 / kap) ^ (-χ) = kap ^ χ := by
    rw [one_div, inv_rpow hkap.le, rpow_neg hkap.le, inv_inv]
  simp only [mul_zero, add_zero, one_rpow, e1, e2]
  ring

/-! ### Stationary balance equation and Proposition 14.8 -/

/-- Acemoglu (14.68) in continuous time, MS p. 536: `G` (the complementary cdf of normalised size,
with density `f = −G'`) is a stationary distribution of the law of motion (14.67): `G` is `C¹` on
`(0, ∞)`, takes values in `[0,1]`, `G(0+) = 1`, `G(∞) = 0`, and drift flux equals jump flux at
every `y > 0`. -/
def firmSize_IsStationary (a b lam kap g : ℝ) (G f : ℝ → ℝ) : Prop :=
  (∀ y, 0 < y → HasDerivAt G (-f y) y) ∧ ContinuousOn f (Ioi 0) ∧
  (∀ y, 0 < y → 0 ≤ G y ∧ G y ≤ 1) ∧ Tendsto G (𝓝[>] 0) (𝓝 1) ∧ Tendsto G atTop (𝓝 0) ∧
  ∀ y, 0 < y → g * y * f y = a * (G (y / lam) - G y) + b * (G (y / kap) - G y)

/-- The balance residual of a power law: if `G(u) = Γu^{-χ}` near `y` (and at `y/lam`, `y/kap`),
then the balance at `y` reduces to `Γy^{-χ}F(χ) = 0`. -/
theorem firmSize_power_residual (a b lam kap g Γ χ y : ℝ) (hlam : 0 < lam) (hkap : 0 < kap)
    (hy : 0 < y) :
    a * (Γ * (y / lam) ^ (-χ) - Γ * y ^ (-χ)) + b * (Γ * (y / kap) ^ (-χ) - Γ * y ^ (-χ)) -
        g * y * (χ * Γ * y ^ (-χ - 1)) =
      Γ * y ^ (-χ) * firmSize_chiFn a b lam kap g χ := by
  have e1 : (y / lam) ^ (-χ) = lam ^ χ * y ^ (-χ) := by
    rw [div_rpow hy.le hlam.le, rpow_neg hlam.le]; field_simp
  have e2 : (y / kap) ^ (-χ) = kap ^ χ * y ^ (-χ) := by
    rw [div_rpow hy.le hkap.le, rpow_neg hkap.le]; field_simp
  have e3 : y * y ^ (-χ - 1) = y ^ (-χ) := by
    rw [rpow_sub_one hy.ne']; field_simp
  rw [e1, e2, firmSize_chiFn]
  have : g * y * (χ * Γ * y ^ (-χ - 1)) = g * χ * Γ * (y * y ^ (-χ - 1)) := by ring
  rw [this, e3]; ring

/-- The density of a power-law ccdf: `−(d/dy)(Γy^{-χ}) = χΓy^{-χ-1}`. -/
theorem firmSize_power_hasDerivAt (Γ χ y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun u : ℝ => Γ * u ^ (-χ)) (-(χ * Γ * y ^ (-χ - 1))) y := by
  have := (hasDerivAt_rpow_const (p := -χ) (Or.inl hy.ne')).const_mul Γ
  convert this using 1; ring

/-- Acemoglu, Proposition 14.8, MS p. 536, the power-law analysis: `G(y) = Γy^{-χ}` (`Γ ≠ 0`)
satisfies the stationary balance at some `y > 0` iff `χ ∈ {0, 1}`; and if moreover `G` is a ccdf
(`Γ > 0`, `G(∞) = 0`) then `χ = 1`: Pareto with exponent one. -/
theorem proposition_14_8_power {a b lam kap Γ χ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hlam : 1 < lam)
    (hkap : 1 < kap) (hab : 0 < a ∨ 0 < b) (hΓ : Γ ≠ 0) :
    ((∃ y, 0 < y ∧ (a * (lam - 1) + b * (kap - 1)) * y * (χ * Γ * y ^ (-χ - 1)) =
        a * (Γ * (y / lam) ^ (-χ) - Γ * y ^ (-χ)) + b * (Γ * (y / kap) ^ (-χ) - Γ * y ^ (-χ)))
      ↔ χ = 0 ∨ χ = 1) ∧
    (0 < Γ → Tendsto (fun y : ℝ => Γ * y ^ (-χ)) atTop (𝓝 0) → (χ = 0 ∨ χ = 1) → χ = 1) := by
  refine ⟨⟨fun ⟨y, hy, h⟩ => ?_, fun h => ⟨1, one_pos, ?_⟩⟩, fun hΓp hlim h => ?_⟩
  · rw [← firmSize_chiFn_roots ha hb hlam hkap hab]
    have := firmSize_power_residual a b lam kap (a * (lam - 1) + b * (kap - 1)) Γ χ y
      (by linarith) (by linarith) hy
    have hpos : Γ * y ^ (-χ) ≠ 0 := mul_ne_zero hΓ (rpow_pos_of_pos hy _).ne'
    have h0 : Γ * y ^ (-χ) * firmSize_chiFn a b lam kap (a * (lam - 1) + b * (kap - 1)) χ = 0 := by
      rw [← this]; linarith
    exact (mul_eq_zero.1 h0).resolve_left hpos
  · have hF := (firmSize_chiFn_roots (χ := χ) ha hb hlam hkap hab).2 h
    have := firmSize_power_residual a b lam kap (a * (lam - 1) + b * (kap - 1)) Γ χ 1
      (by linarith) (by linarith) one_pos
    rw [hF, mul_zero] at this; linarith
  · rcases h with rfl | h
    · exfalso
      simp only [neg_zero, rpow_zero, mul_one] at hlim
      exact hΓp.ne' (tendsto_nhds_unique tendsto_const_nhds hlim)
    · exact h

/-- Acemoglu, MS p. 537: the balance equation has solutions that are not power laws: for every
`c`, `G(y) = c + 1/y` (density `1/y²`) balances at every `y > 0`. -/
theorem firmSize_affine_pareto_balance (a b lam kap c y : ℝ) (hy : 0 < y) :
    (a * (lam - 1) + b * (kap - 1)) * y * (1 / y ^ 2) =
      a * ((c + 1 / (y / lam)) - (c + 1 / y)) + b * ((c + 1 / (y / kap)) - (c + 1 / y)) := by
  field_simp; ring

/-- Acemoglu, Proposition 14.8, proof, MS p. 537: "no other function than `Γy^{-χ}` can satisfy
this functional equation" is false: `G(y) = 1 + 1/y` satisfies the stationary balance at every
`y > 0` (with `f = −G' = 1/y²`) and is not of the form `Γy^{-χ}`. -/
theorem proposition_14_8_uniqueness_printed_false (a b lam kap : ℝ) :
    ¬ (∀ G f : ℝ → ℝ, (∀ y, 0 < y → HasDerivAt G (-f y) y) →
        (∀ y, 0 < y → (a * (lam - 1) + b * (kap - 1)) * y * f y =
          a * (G (y / lam) - G y) + b * (G (y / kap) - G y)) →
        ∃ Γ χ : ℝ, ∀ y, 0 < y → G y = Γ * y ^ (-χ)) := by
  intro h
  obtain ⟨Γ, χ, hG⟩ := h (fun y => 1 + 1 / y) (fun y => 1 / y ^ 2)
    (fun y hy => by
      have := ((hasDerivAt_inv hy.ne').const_add 1)
      simp only [one_div]
      convert this using 1)
    (fun y hy => firmSize_affine_pareto_balance a b lam kap 1 y hy)
  have h1 := hG 1 one_pos
  have h2 := hG 2 two_pos
  have h3 := hG (1 / 2) (by norm_num)
  have hm : (2 : ℝ) ^ (-χ) * (1 / 2) ^ (-χ) = 1 := by
    rw [← mul_rpow (by norm_num) (by norm_num)]; norm_num
  simp only [one_rpow, mul_one] at h1
  norm_num at h1 h2 h3
  have : (3 / 2 : ℝ) * 3 = Γ * Γ := by
    rw [h2, h3]
    calc Γ * 2 ^ (-χ) * (Γ * (1 / 2) ^ (-χ)) = Γ * Γ * (2 ^ (-χ) * (1 / 2) ^ (-χ)) := by
          ring
      _ = Γ * Γ := by rw [hm, mul_one]
  rw [← h1] at this; norm_num at this

/-! ### Corollary 14.1: no stationary distribution -/

/-- Positive intervals lie in `(0, ∞)`. -/
theorem firmSize_uIcc_subset {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : uIcc p q ⊆ Ioi 0 :=
  fun _ hx => lt_of_lt_of_le (lt_inf_iff.2 ⟨hp, hq⟩) hx.1

/-- The jump-flux integral: if `0 ≤ G ≤ 1` is continuous on `(0, ∞)`, `c > 1` and `0 < δ ≤ M`,
then `∫_δ^M (G(y/c) − G(y))/y dy ≤ log c` (change of variables `u = y/c`). -/
theorem firmSize_jump_integral_le {G : ℝ → ℝ} (hG : ContinuousOn G (Ioi 0))
    (hG01 : ∀ y, 0 < y → 0 ≤ G y ∧ G y ≤ 1) {c δ M : ℝ} (hc : 1 < c) (hδ : 0 < δ)
    (hδM : δ ≤ M) :
    ∫ y in δ..M, (G (y / c) - G y) / y ≤ log c := by
  have hc0 : 0 < c := by linarith
  have hM : 0 < M := by linarith
  set F : ℝ → ℝ := fun u => G u / u with hFdef
  have hFc : ContinuousOn F (Ioi 0) :=
    hG.div continuousOn_id (fun y hy => ne_of_gt (mem_Ioi.1 hy))
  have hFi : ∀ p q, 0 < p → 0 < q → IntervalIntegrable F MeasureTheory.volume p q :=
    fun p q hp hq => (hFc.mono (firmSize_uIcc_subset hp hq)).intervalIntegrable
  have hGc : ContinuousOn (fun y => G (y / c) / y) (Ioi 0) :=
    (hG.comp (continuousOn_id.div_const c) (fun y hy => div_pos (mem_Ioi.1 hy) hc0)).div
      continuousOn_id (fun y hy => ne_of_gt (mem_Ioi.1 hy))
  have hGi : IntervalIntegrable (fun y => G (y / c) / y) MeasureTheory.volume δ M :=
    (hGc.mono (firmSize_uIcc_subset hδ hM)).intervalIntegrable
  have hsplit : ∫ y in δ..M, (G (y / c) - G y) / y =
      (∫ y in δ..M, G (y / c) / y) - ∫ y in δ..M, F y := by
    rw [← intervalIntegral.integral_sub hGi (hFi δ M hδ hM)]
    congr 1; funext y; simp only [hFdef]; ring
  have hsub : ∫ y in δ..M, G (y / c) / y = ∫ u in δ / c..M / c, F u := by
    have h1 : ∫ y in δ..M, G (y / c) / y = ∫ y in δ..M, (1 / c) * F (y / c) := by
      apply intervalIntegral.integral_congr
      intro y hy
      have hy0 : 0 < y := firmSize_uIcc_subset hδ hM hy
      simp only [hFdef]; field_simp
    rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div _ hc0.ne',
      smul_eq_mul]
    field_simp
  have hδc : 0 < δ / c := div_pos hδ hc0
  have hMc : 0 < M / c := div_pos hM hc0
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals (hFi _ _ hδc hδ) (hFi _ _ hδ hM)
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals (hFi _ _ hδc hMc)
    (hFi _ _ hMc hM)
  have hlow : ∫ u in δ / c..δ, F u ≤ log c := by
    have hle : δ / c ≤ δ := div_le_self hδ.le hc.le
    have h1 : ∫ u in δ / c..δ, F u ≤ ∫ u in δ / c..δ, 1 / u := by
      apply intervalIntegral.integral_mono_on hle (hFi _ _ hδc hδ)
      · exact (ContinuousOn.div continuousOn_const continuousOn_id
          (fun y hy => ne_of_gt (mem_Ioi.1 hy))).mono (firmSize_uIcc_subset hδc hδ)
          |>.intervalIntegrable
      · intro u hu
        have hu0 : 0 < u := lt_of_lt_of_le hδc hu.1
        exact div_le_div_of_nonneg_right (hG01 u hu0).2 hu0.le
    rw [integral_one_div_of_pos hδc hδ] at h1
    have : δ / (δ / c) = c := by field_simp
    rwa [this] at h1
  have hhigh : 0 ≤ ∫ u in M / c..M, F u := by
    apply intervalIntegral.integral_nonneg (div_le_self hM.le hc.le)
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hMc hu.1
    exact div_nonneg (hG01 u hu0).1 hu0.le
  rw [hsplit, hsub]
  linarith

/-- Acemoglu, Corollary 14.1, MS p. 538: with common incumbent R&D `z*` there is no stationary
firm-size distribution: no `C¹` ccdf on `(0, ∞)` satisfies the stationary balance. (Proof:
integrating the balance divided by `y` over `[δ, M]` gives `g(G(δ) − G(M)) ≤ a log lam + b log kap`;
letting `δ → 0`, `M → ∞` gives `g ≤ a log lam + b log kap < g`.) -/
theorem corollary_14_1 {a b lam kap : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hlam : 1 < lam)
    (hkap : 1 < kap) (hab : 0 < a ∨ 0 < b) :
    ¬ ∃ G f : ℝ → ℝ, firmSize_IsStationary a b lam kap (a * (lam - 1) + b * (kap - 1)) G f := by
  rintro ⟨G, f, hder, hfc, hG01, hlim0, hlimT, hbal⟩
  set g := a * (lam - 1) + b * (kap - 1) with hgdef
  have hg : 0 < g := by
    rcases hab with h | h
    · nlinarith [mul_nonneg hb (by linarith : (0 : ℝ) ≤ kap - 1)]
    · nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ lam - 1)]
  have hD := firmSize_chiFn_deriv_zero_neg ha hb hlam hkap hab
  set D := g - (a * log lam + b * log kap) with hDdef
  have hDpos : 0 < D := by rw [hDdef]; linarith
  set ε := D / (4 * g) with hεdef
  have hε : 0 < ε := by positivity
  have hGc : ContinuousOn G (Ioi 0) :=
    fun y hy => (hder y (mem_Ioi.1 hy)).continuousAt.continuousWithinAt
  obtain ⟨δ, hδG, hδ⟩ :=
    ((hlim0.eventually (lt_mem_nhds (by linarith : 1 - ε < 1))).and self_mem_nhdsWithin).exists
  have hδ0 : 0 < δ := hδ
  obtain ⟨M, hMG, hMδ⟩ :=
    ((hlimT.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop δ)).exists
  have hM0 : 0 < M := by linarith
  have hsub := firmSize_uIcc_subset hδ0 hM0
  have hfi : IntervalIntegrable f MeasureTheory.volume δ M :=
    (hfc.mono hsub).intervalIntegrable
  have hftc : ∫ y in δ..M, -f y = G M - G δ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => hder y (hsub hy)) hfi.neg
  rw [intervalIntegral.integral_neg] at hftc
  have hcont : ∀ c, 0 < c → ContinuousOn (fun y => (G (y / c) - G y) / y) (Ioi 0) := by
    intro c hc
    exact ((hGc.comp (continuousOn_id.div_const c)
      (fun y hy => div_pos (mem_Ioi.1 hy) hc)).sub hGc).div continuousOn_id
      (fun y hy => ne_of_gt (mem_Ioi.1 hy))
  have hil := ((hcont lam (by linarith)).mono hsub).intervalIntegrable (μ := MeasureTheory.volume)
  have hik := ((hcont kap (by linarith)).mono hsub).intervalIntegrable (μ := MeasureTheory.volume)
  have hint : ∫ y in δ..M, g * f y =
      ∫ y in δ..M, (a * ((G (y / lam) - G y) / y) + b * ((G (y / kap) - G y) / y)) := by
    apply intervalIntegral.integral_congr
    intro y hy
    have hy0 : 0 < y := hsub hy
    have := hbal y hy0
    simp only
    field_simp
    linarith
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hil.const_mul a)
    (hik.const_mul b), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hint
  have hjl := firmSize_jump_integral_le hGc hG01 hlam hδ0 hMδ.le
  have hjk := firmSize_jump_integral_le hGc hG01 hkap hδ0 hMδ.le
  have hint' : g * (G δ - G M) ≤ a * log lam + b * log kap := by
    have h1 : g * (G δ - G M) = g * ∫ y in δ..M, f y := by rw [← neg_sub, ← hftc]; ring
    rw [h1, hint]
    nlinarith [mul_le_mul_of_nonneg_left hjl ha, mul_le_mul_of_nonneg_left hjk hb]
  have hge : g * (1 - 2 * ε) < g * (G δ - G M) := by
    apply mul_lt_mul_of_pos_left _ hg; linarith
  have : g * (2 * ε) = D / 2 := by rw [hεdef]; field_simp; ring
  nlinarith

/-- Acemoglu, Proposition 14.8, MS p. 536, as printed: "if a stationary distribution exists, it is
Pareto with exponent one". True, but only vacuously: by `corollary_14_1` no stationary distribution
exists (the substantive content is `proposition_14_8_power`). -/
theorem proposition_14_8 {a b lam kap : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hlam : 1 < lam)
    (hkap : 1 < kap) (hab : 0 < a ∨ 0 < b) (G f : ℝ → ℝ)
    (hG : firmSize_IsStationary a b lam kap (a * (lam - 1) + b * (kap - 1)) G f) :
    ∃ Γ, 0 < Γ ∧ ∀ y, Γ ≤ y → G y = Γ / y :=
  absurd ⟨G, f, hG⟩ (corollary_14_1 ha hb hlam hkap hab)

/-! ### Proposition 14.9: a reflecting barrier at relative size `ε` -/

/-- Acemoglu, Proposition 14.9, MS p. 539: the stationary balance with the barrier of (14.71) in
the limit `z̄⁺ → ∞`: sizes never fall below `ε` (`G = 1` on `(−∞, ε]`), and firms reaching `ε`
jump at once to `lam ε`, adding a constant re-injection flux `J` across every level
`y ∈ (ε, lam ε)`. -/
def firmSize_IsBarrierStationary (a b lam kap g ε : ℝ) (G f : ℝ → ℝ) : Prop :=
  (∀ y, y ≤ ε → G y = 1) ∧ (∀ y, ε < y → HasDerivAt G (-f y) y) ∧
  (∀ y, 0 ≤ G y ∧ G y ≤ 1) ∧ Tendsto G atTop (𝓝 0) ∧
  ∃ J, ∀ y, ε < y → g * y * f y =
    a * (G (y / lam) - G y) + b * (G (y / kap) - G y) + (if y < lam * ε then J else 0)

/-- The Pareto ccdf with exponent one and minimum `ε`: `Pr[x̃ > y] = min(1, ε/y)`. -/
noncomputable def firmSize_paretoCCDF (ε y : ℝ) : ℝ := if y ≤ ε then 1 else ε / y

theorem firmSize_paretoCCDF_of_ge {ε u : ℝ} (hε : 0 < ε) (h : ε ≤ u) :
    firmSize_paretoCCDF ε u = ε / u := by
  unfold firmSize_paretoCCDF
  split_ifs with h'
  · rw [le_antisymm h' h, div_self hε.ne']
  · rfl

theorem firmSize_paretoCCDF_hasDerivAt {ε y : ℝ} (hε : 0 < ε) (hy : ε < y) :
    HasDerivAt (firmSize_paretoCCDF ε) (-(ε / y ^ 2)) y := by
  have hy0 : y ≠ 0 := by linarith
  have h := (hasDerivAt_inv hy0).const_mul ε
  refine (h.congr_deriv (by field_simp)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hy] with u hu
  rw [firmSize_paretoCCDF_of_ge hε hu.le, div_eq_mul_inv]

/-- Acemoglu, Proposition 14.9, MS p. 539: the exact Pareto ccdf satisfies the barrier balance on
the tail `y ≥ kap ε` (there no re-injection term is present, since `y ≥ lam ε`). -/
theorem firmSize_pareto_tail_balance {a b lam kap ε y : ℝ} (hε : 0 < ε) (hlam : 1 < lam)
    (hkl : lam ≤ kap) (hy : kap * ε ≤ y) :
    ¬ y < lam * ε ∧
    (a * (lam - 1) + b * (kap - 1)) * y * (ε / y ^ 2) =
      a * (firmSize_paretoCCDF ε (y / lam) - firmSize_paretoCCDF ε y) +
        b * (firmSize_paretoCCDF ε (y / kap) - firmSize_paretoCCDF ε y) := by
  have hk0 : 0 < kap := by linarith
  have hl0 : 0 < lam := by linarith
  have hy0 : 0 < y := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  have h1 : ε ≤ y / lam := by rw [le_div_iff₀ hl0]; nlinarith
  have h2 : ε ≤ y / kap := by rw [le_div_iff₀ hk0]; linarith
  have h3 : ε ≤ y := by nlinarith
  rw [firmSize_paretoCCDF_of_ge hε h1, firmSize_paretoCCDF_of_ge hε h2,
    firmSize_paretoCCDF_of_ge hε h3]
  field_simp

/-- Acemoglu, Proposition 14.9, MS p. 539: with entry (`b > 0`) the exact Pareto ccdf violates the
barrier balance at every `y ∈ [lam ε, kap ε)`: the jump flux falls short of the drift flux by
`b(kap ε/y − 1) > 0` (entry jumps across `y` can only come from `(ε, y]`). -/
theorem firmSize_pareto_gap_imbalance {a b lam kap ε y : ℝ} (hε : 0 < ε) (hlam : 1 < lam)
    (hb : 0 < b) (hy1 : lam * ε ≤ y) (hy2 : y < kap * ε) :
    a * (firmSize_paretoCCDF ε (y / lam) - firmSize_paretoCCDF ε y) +
        b * (firmSize_paretoCCDF ε (y / kap) - firmSize_paretoCCDF ε y) <
      (a * (lam - 1) + b * (kap - 1)) * y * (ε / y ^ 2) := by
  have hl0 : 0 < lam := by linarith
  have hy0 : 0 < y := by nlinarith
  have hk0 : 0 < kap := by
    by_contra h; push Not at h; nlinarith
  have h1 : ε ≤ y / lam := by rw [le_div_iff₀ hl0]; linarith
  have h2 : y / kap ≤ ε := by rw [div_le_iff₀ hk0]; linarith [mul_comm ε kap]
  have h3 : ε ≤ y := by nlinarith
  have hG2 : firmSize_paretoCCDF ε (y / kap) = 1 := by simp [firmSize_paretoCCDF, h2]
  rw [firmSize_paretoCCDF_of_ge hε h1, hG2, firmSize_paretoCCDF_of_ge hε h3]
  have key : 1 < ε / y * kap := by
    rw [div_mul_eq_mul_div, one_lt_div hy0]; linarith [mul_comm ε kap]
  have e : (a * (lam - 1) + b * (kap - 1)) * y * (ε / y ^ 2) =
      a * (ε / (y / lam) - ε / y) + b * (1 - ε / y) - b * (1 - ε / y * kap) := by
    field_simp; ring
  rw [e]
  nlinarith

/-- Acemoglu, Proposition 14.9, MS p. 539: "there exists a unique stationary firm-size
distribution given by the Pareto distribution with an exponent of one" is false: the Pareto ccdf
`min(1, ε/y)` is not a stationary solution of the barrier balance for any density and any
re-injection flux (on `(ε, lam ε)` the flux `J` would have to equal `(g + a + b)ε/y − (a + b)`,
which is not constant in `y`). -/
theorem proposition_14_9_printed_false {a b lam kap g ε : ℝ} (hε : 0 < ε) (hlam : 1 < lam)
    (hkl : lam ≤ kap) (hpos : 0 < g + a + b) (f : ℝ → ℝ) :
    ¬ firmSize_IsBarrierStationary a b lam kap g ε (firmSize_paretoCCDF ε) f := by
  rintro ⟨_, hder, _, _, J, hJ⟩
  have hl0 : 0 < lam := by linarith
  have hk0 : 0 < kap := by linarith
  have key : ∀ y, ε < y → y < lam * ε → J = (g + a + b) * ε / y - (a + b) := by
    intro y hy1 hy2
    have hy0 : 0 < y := by linarith
    have hf : f y = ε / y ^ 2 := by
      have := (hder y hy1).unique (firmSize_paretoCCDF_hasDerivAt hε hy1)
      linarith
    have h1 : y / lam ≤ ε := by rw [div_le_iff₀ hl0]; linarith
    have h2 : y / kap ≤ ε := by rw [div_le_iff₀ hk0]; nlinarith
    have e := hJ y hy1
    rw [show (if y < lam * ε then J else 0) = J by simp [hy2], hf,
      firmSize_paretoCCDF_of_ge hε hy1.le] at e
    rw [show firmSize_paretoCCDF ε (y / lam) = 1 by simp [firmSize_paretoCCDF, h1],
      show firmSize_paretoCCDF ε (y / kap) = 1 by simp [firmSize_paretoCCDF, h2]] at e
    field_simp at e ⊢
    linarith
  set d := lam - 1 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have hy1 := key (ε * (1 + d / 3)) (by nlinarith) (by nlinarith)
  have hy2 := key (ε * (1 + 2 * d / 3)) (by nlinarith) (by nlinarith)
  have hne : (g + a + b) * ε / (ε * (1 + d / 3)) ≠ (g + a + b) * ε / (ε * (1 + 2 * d / 3)) := by
    intro h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    nlinarith [mul_pos (mul_pos hpos (mul_pos hε hε)) hd0]
  exact hne (by linarith)

/-- Acemoglu, Proposition 14.9, MS p. 539, corrected (the tail statement): in any stationary
solution of the barrier balance whose tail is a power law, `G(y) = Γy^{-χ}` (`Γ > 0`) for all large
`y`, the exponent is exactly one: the distribution has a Pareto-one tail. -/
theorem proposition_14_9 {a b lam kap ε Γ χ y₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hlam : 1 < lam)
    (hkl : lam ≤ kap) (hab : 0 < a ∨ 0 < b) (hε : 0 < ε) (hΓ : 0 < Γ) {G f : ℝ → ℝ}
    (hG : firmSize_IsBarrierStationary a b lam kap (a * (lam - 1) + b * (kap - 1)) ε G f)
    (htail : ∀ y, y₀ ≤ y → G y = Γ * y ^ (-χ)) : χ = 1 := by
  obtain ⟨_, hder, _, hlim, J, hJ⟩ := hG
  have hkap : 1 < kap := by linarith
  have hl0 : 0 < lam := by linarith
  have hk0 : 0 < kap := by linarith
  set y₁ := max y₀ ε + 1 with hy₁
  have hy₁0 : y₀ < y₁ := by rw [hy₁]; linarith [le_max_left y₀ ε]
  have hy₁ε : ε < y₁ := by rw [hy₁]; linarith [le_max_right y₀ ε]
  set y := kap * y₁ with hydef
  have hy₁pos : 0 < y₁ := by linarith
  have hyy₁ : y₁ < y := by rw [hydef]; nlinarith
  have hy0 : 0 < y := by linarith
  have hεy : ε < y := by linarith
  have hlamy : ¬ y < lam * ε := by rw [hydef]; push Not; nlinarith
  have hyk : y / kap = y₁ := by rw [hydef]; field_simp
  have hyl : y₀ ≤ y / lam := by
    rw [le_div_iff₀ hl0, hydef]; nlinarith
  have hf : f y = χ * Γ * y ^ (-χ - 1) := by
    have h1 : HasDerivAt G (-(χ * Γ * y ^ (-χ - 1))) y := by
      refine (firmSize_power_hasDerivAt Γ χ y hy0).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds (by linarith : y₀ < y)] with u hu
      exact htail u hu.le
    have := (hder y hεy).unique h1
    linarith
  have e := hJ y hεy
  rw [show (if y < lam * ε then J else 0) = 0 by simp [hlamy], add_zero, hf, htail _ hyl,
    htail y (by linarith),
    htail (y / kap) (by rw [hyk]; exact hy₁0.le)] at e
  have hres := firmSize_power_residual a b lam kap (a * (lam - 1) + b * (kap - 1)) Γ χ y hl0 hk0
    hy0
  have hpos : Γ * y ^ (-χ) ≠ 0 := mul_ne_zero hΓ.ne' (rpow_pos_of_pos hy0 _).ne'
  have h0 : Γ * y ^ (-χ) * firmSize_chiFn a b lam kap (a * (lam - 1) + b * (kap - 1)) χ = 0 := by
    rw [← hres]; linarith
  have hroot := (firmSize_chiFn_roots ha hb hlam hkap hab).1
    ((mul_eq_zero.1 h0).resolve_left hpos)
  rcases hroot with rfl | h
  · exfalso
    have hc : Tendsto G atTop (𝓝 Γ) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop y₀] with u hu
      rw [htail u hu]; simp
    exact hΓ.ne' (tendsto_nhds_unique hc hlim)
  · exact h

/-- Acemoglu, Proposition 14.9, MS p. 539, the existence part: a stationary solution of the
barrier balance exists. Its proof (positive recurrence of the barrier process) is deferred
(programme decision 6 (i)); it enters only as this hypothesis. -/
def firmSize_BarrierStationaryExists (a b lam kap ε : ℝ) : Prop :=
  ∃ G f : ℝ → ℝ, firmSize_IsBarrierStationary a b lam kap (a * (lam - 1) + b * (kap - 1)) ε G f

/-- Non-vacuity of `firmSize_BarrierStationaryExists`: with no innovation (`a = b = 0`, so
`g = 0`) the Pareto ccdf with density `ε/y²` is stationary. -/
theorem firmSize_barrierStationary_instance (lam kap ε : ℝ) (hε : 0 < ε) :
    firmSize_BarrierStationaryExists 0 0 lam kap ε := by
  refine ⟨firmSize_paretoCCDF ε, fun y => ε / y ^ 2, fun y hy => by simp [firmSize_paretoCCDF, hy],
    fun y hy => firmSize_paretoCCDF_hasDerivAt hε hy, fun y => ?_, ?_, 0, fun y _ => ?_⟩
  · unfold firmSize_paretoCCDF
    split_ifs with h
    · norm_num
    · push Not at h
      have hy : 0 < y := by linarith
      exact ⟨by positivity, by rw [div_le_one hy]; exact h.le⟩
  · refine ((tendsto_const_nhds (x := ε)).div_atTop tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop ε] with u hu
    rw [firmSize_paretoCCDF_of_ge hε hu]; rfl
  · simp

end FirmSize

end Acemoglu.Schumpeterian
