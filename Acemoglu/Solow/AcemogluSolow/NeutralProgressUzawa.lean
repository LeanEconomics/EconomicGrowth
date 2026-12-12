/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import UzawaModern.Growth.Uzawa
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Neutral technical change and Uzawa's theorem (Acemoglu §2.6.2–2.6.3)

Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript), Chapter 2, MS pp. 68–73.

* (2.40) and the Hicks-, Solow- and Harrod-neutral forms: `IsGeneralNeutral`, `IsHicksNeutral`,
  `IsSolowNeutral`, `IsHarrodNeutral`, `equation_2_40_nests_hicks`,
  `equation_2_40_nests_solow`, `equation_2_40_nests_harrod`.
* Theorem 2.7 (Uzawa; numbered 2.6 in the printed 2009 book and in EconomicGrowth's Uzawa
  project): `theorem_2_7`, proved from EconomicGrowth's on-path theorem
  `UzawaModern.Uzawa.BalancedGrowthData.labor_augmenting_representation`. The hypotheses are
  bundled in `UzawaPath`, which includes the positivity `K(τ) > 0`, `C(τ) > 0` that the printed
  proof uses silently. Without it the printed statement is false: `theorem_2_7_printed_false`
  (zero capital) and `theorem_2_7_consumption_rate_printed_false` (zero consumption).
* Corollary 2.3: `corollary_2_3`.
* The Cobb–Douglas exception `[A_K K]^α [A_L L]^{1-α} = K^α [A L]^{1-α}`:
  `neutral_cobbDouglas_harrod_representation`, `neutral_cobbDouglas_technology_growth`.
* Corollary 2.4 (constant factor shares). The printed proof differentiates the representation
  `F̃(K, A L)` in `K`, which Theorem 2.7 supplies only along the path. Corrected version, with the
  representation assumed on a neighbourhood of the path inputs: `corollary_2_4`,
  `corollary_2_4_tendsto`. The on-path representation does not suffice:
  `corollary_2_4_printed_false` (an economy satisfying every hypothesis of Theorem 2.7 whose
  capital share does not converge). `uzawaPath_shareExample` is also the non-vacuity witness for
  `UzawaPath`.
-/

open Set Filter Topology

namespace Acemoglu.Solow

section NeutralForms

/-- Acemoglu (2.40), MS p. 69: `F[K, L, A(t)] = A_H(t) F̃[A_K(t) K, A_L(t) L]`. -/
def IsGeneralNeutral (F : ℝ → ℝ → ℝ → ℝ) (Ftil : ℝ → ℝ → ℝ) (AH AK AL : ℝ → ℝ) : Prop :=
  ∀ K L t, F K L t = AH t * Ftil (AK t * K) (AL t * L)

/-- Acemoglu §2.6.2, MS p. 68: Hicks-neutral progress `F = A(t) F̃(K, L)`. -/
def IsHicksNeutral (F : ℝ → ℝ → ℝ → ℝ) (Ftil : ℝ → ℝ → ℝ) (A : ℝ → ℝ) : Prop :=
  ∀ K L t, F K L t = A t * Ftil K L

/-- Acemoglu §2.6.2, MS p. 68: Solow-neutral (capital-augmenting) progress `F̃(A(t) K, L)`. -/
def IsSolowNeutral (F : ℝ → ℝ → ℝ → ℝ) (Ftil : ℝ → ℝ → ℝ) (A : ℝ → ℝ) : Prop :=
  ∀ K L t, F K L t = Ftil (A t * K) L

/-- Acemoglu §2.6.2, MS p. 68: Harrod-neutral (labour-augmenting) progress `F̃(K, A(t) L)`. -/
def IsHarrodNeutral (F : ℝ → ℝ → ℝ → ℝ) (Ftil : ℝ → ℝ → ℝ) (A : ℝ → ℝ) : Prop :=
  ∀ K L t, F K L t = Ftil K (A t * L)

/-- Acemoglu (2.40), MS p. 69: Hicks-neutral progress is the case `A_K = A_L = 1`. -/
theorem equation_2_40_nests_hicks {F : ℝ → ℝ → ℝ → ℝ} {Ftil : ℝ → ℝ → ℝ} {A : ℝ → ℝ}
    (h : IsHicksNeutral F Ftil A) : IsGeneralNeutral F Ftil A (fun _ => 1) (fun _ => 1) := by
  intro K L t
  simp only [one_mul]
  exact h K L t

/-- Acemoglu (2.40), MS p. 69: Solow-neutral progress is the case `A_H = A_L = 1`. -/
theorem equation_2_40_nests_solow {F : ℝ → ℝ → ℝ → ℝ} {Ftil : ℝ → ℝ → ℝ} {A : ℝ → ℝ}
    (h : IsSolowNeutral F Ftil A) : IsGeneralNeutral F Ftil (fun _ => 1) A (fun _ => 1) := by
  intro K L t
  simp only [one_mul]
  exact h K L t

/-- Acemoglu (2.40), MS p. 69: Harrod-neutral progress is the case `A_H = A_K = 1`. -/
theorem equation_2_40_nests_harrod {F : ℝ → ℝ → ℝ → ℝ} {Ftil : ℝ → ℝ → ℝ} {A : ℝ → ℝ}
    (h : IsHarrodNeutral F Ftil A) : IsGeneralNeutral F Ftil (fun _ => 1) (fun _ => 1) A := by
  intro K L t
  simp only [one_mul]
  exact h K L t

end NeutralForms

section UzawaTheorem

/-- The labour-augmenting index of Theorem 2.7, `A(t) = exp((g_Y - n)(t - τ))`. -/
noncomputable def uzawaTechnology (gY n τ t : ℝ) : ℝ := Real.exp ((gY - n) * (t - τ))

theorem uzawa_technology_pos (gY n τ t : ℝ) : 0 < uzawaTechnology gY n τ t := Real.exp_pos _

theorem uzawa_technology_hasDerivAt (gY n τ t : ℝ) :
    HasDerivAt (uzawaTechnology gY n τ) ((gY - n) * uzawaTechnology gY n τ t) t := by
  have h := (((hasDerivAt_id t).sub_const τ).const_mul (gY - n)).exp
  exact h.congr_deriv (by simp only [uzawaTechnology, id_eq, mul_one]; ring)

/-- A function with constant proportional growth `ẋ = g x` on `[τ, ∞)` is an exact exponential
there. This is how the book passes from `Ẏ/Y = g_Y` to `Y(t) = exp(g_Y (t - τ)) Y(τ)`. -/
theorem uzawa_exp_of_growth {X : ℝ → ℝ} {g τ : ℝ}
    (hX : ∀ t, τ ≤ t → HasDerivAt X (g * X t) t) :
    ∀ t, τ ≤ t → X t = X τ * Real.exp (g * (t - τ)) := by
  have hZ : ∀ t, τ ≤ t →
      HasDerivAt (fun u => X u * Real.exp (-(g * (u - τ)))) 0 t := by
    intro t ht
    have he : HasDerivAt (fun u => Real.exp (-(g * (u - τ))))
        (Real.exp (-(g * (t - τ))) * (-(g * 1))) t :=
      (((hasDerivAt_id t).sub_const τ).const_mul g).neg.exp
    exact ((hX t ht).mul he).congr_deriv (by ring)
  intro t ht
  have hc := constant_of_has_deriv_right_zero
    (f := fun u => X u * Real.exp (-(g * (u - τ)))) (a := τ) (b := t)
    (HasDerivAt.continuousOn fun u hu => hZ u hu.1)
    (fun u hu => (hZ u hu.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at hc
  have hpos := Real.exp_pos (g * (t - τ))
  rw [← hc, Real.exp_neg, mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), mul_one]

/-- The hypotheses of Acemoglu's Theorem 2.7 (MS p. 69), in the book's notation:
constant returns in `(K, L)` at every technology level, `Y = F(K, L, Ã(t))` after `τ`,
`L(t) = exp(n t) L(0)`, constant growth rates of `Y`, `K`, `C` after `τ`, the resource
constraint `K̇ = Y - C - δ K`, and `g_K + δ > 0`. The last two conjuncts `K(τ) > 0` and
`C(τ) > 0` are not printed: the proof divides by them (`theorem_2_7_printed_false`). -/
def UzawaPath {T : Type*} (F : ℝ → ℝ → T → ℝ) (Atil : ℝ → T) (Y K C L : ℝ → ℝ)
    (gY gK gC n δ τ L0 : ℝ) : Prop :=
  (∀ x a k l, 0 < a → 0 < k → 0 < l → F (a * k) (a * l) x = a * F k l x) ∧
  (∀ t, τ ≤ t → Y t = F (K t) (L t) (Atil t)) ∧
  (∀ t, L t = Real.exp (n * t) * L0) ∧ 0 < L0 ∧
  (∀ t, τ ≤ t → HasDerivAt Y (gY * Y t) t) ∧
  (∀ t, τ ≤ t → HasDerivAt K (gK * K t) t) ∧
  (∀ t, τ ≤ t → HasDerivAt C (gC * C t) t) ∧
  (∀ t, τ ≤ t → HasDerivAt K (Y t - C t - δ * K t) t) ∧
  0 < gK + δ ∧ 0 < K τ ∧ 0 < C τ

/-- Along an Uzawa path, `(g_K + δ) K = Y - C` after `τ` (derivative uniqueness). -/
theorem uzawa_investment_eq {T : Type*} {F : ℝ → ℝ → T → ℝ} {Atil : ℝ → T}
    {Y K C L : ℝ → ℝ} {gY gK gC n δ τ L0 : ℝ}
    (h : UzawaPath F Atil Y K C L gY gK gC n δ τ L0) :
    ∀ t, τ ≤ t → Y t - C t = (gK + δ) * K t := by
  obtain ⟨-, -, -, -, -, hK, -, hacc, -⟩ := h
  intro t ht
  have := (hK t ht).unique (hacc t ht)
  linarith

/-- Acemoglu, Theorem 2.7 (Uzawa), MS pp. 69–70. Along an asymptotic path with exact constant
growth rates after `τ` and positive capital and consumption at `τ`: (1) `g_Y = g_K = g_C`;
(2) `Y(t) = F̃[K(t), A(t) L(t)]` after `τ`, with `F̃ = F(·, ·, Ã(τ))` and `Ȧ/A = g_Y - n`.
Part (2) and `g_Y = g_K` come from EconomicGrowth's on-path theorem
`labor_augmenting_representation` (Jones–Scrimgeour/Schlicht). -/
theorem theorem_2_7 {T : Type*} {F : ℝ → ℝ → T → ℝ} {Atil : ℝ → T}
    {Y K C L : ℝ → ℝ} {gY gK gC n δ τ L0 : ℝ}
    (h : UzawaPath F Atil Y K C L gY gK gC n δ τ L0) :
    (gY = gK ∧ gK = gC) ∧
    ∀ t, τ ≤ t → Y t = F (K t) (uzawaTechnology gY n τ t * L t) (Atil τ) ∧
      HasDerivAt (uzawaTechnology gY n τ) ((gY - n) * uzawaTechnology gY n τ t) t := by
  have hinv := uzawa_investment_eq h
  obtain ⟨hCRS, hprod, hL, hL0, hY, hK, hC, -, hgK, hKpos, hCpos⟩ := h
  have eY := uzawa_exp_of_growth hY
  have eK := uzawa_exp_of_growth hK
  have eC := uzawa_exp_of_growth hC
  let p : UzawaModern.Uzawa.BalancedGrowthData :=
    { start := τ, outputInitial := Y τ, consumptionInitial := C τ,
      investmentInitial := (gK + δ) * K τ, capitalInitial := K τ, laborInitial := L τ,
      outputGrowth := gY, consumptionGrowth := gC, investmentGrowth := gK,
      capitalGrowth := gK, laborGrowth := n, depreciation := δ }
  have hLτ : 0 < L τ := by rw [hL]; exact mul_pos (Real.exp_pos _) hL0
  have hLt : ∀ t, p.labor t = L t := by
    intro t
    change L τ * Real.exp (n * (t - τ)) = L t
    rw [hL, hL, mul_comm (Real.exp (n * τ)) L0, mul_assoc, ← Real.exp_add]
    ring_nf
  have hYt : ∀ t, τ ≤ t → p.output t = Y t := fun t ht => (eY t ht).symm
  have hKt : ∀ t, τ ≤ t → p.capital t = K t := fun t ht => (eK t ht).symm
  have hres : ∀ t, τ ≤ t → p.output t = p.consumption t + p.investment t := by
    intro t ht
    change Y τ * Real.exp (gY * (t - τ)) = C τ * Real.exp (gC * (t - τ)) +
      (gK + δ) * K τ * Real.exp (gK * (t - τ))
    rw [← eY t ht, ← eC t ht, mul_assoc, ← eK t ht]
    linarith [hinv t ht]
  have hacc : ∀ t, τ ≤ t → HasDerivAt p.capital
      (p.investment t - p.depreciation * p.capital t) t := by
    intro t _
    refine (UzawaModern.Uzawa.hasDerivAt_trajectory (K τ) gK τ t).congr_deriv ?_
    change gK * (K τ * Real.exp (gK * (t - τ))) =
      (gK + δ) * K τ * Real.exp (gK * (t - τ)) - δ * (K τ * Real.exp (gK * (t - τ)))
    ring
  have hpr : ∀ t, τ ≤ t →
      p.output t = (fun k l u => F k l (Atil u)) (p.capital t) (p.labor t) t := by
    intro t ht
    simp only
    rw [hYt t ht, hKt t ht, hLt t]
    exact hprod t ht
  have hrate : gY = gK := p.outputGrowth_eq_capitalGrowth hCpos.le
    (mul_pos hgK hKpos) hres hacc
  have hrep := p.labor_augmenting_representation (F := fun k l u => F k l (Atil u))
    hKpos hLτ hCpos.le (mul_pos hgK hKpos) hres hacc hpr
    (fun k l a hk hl ha => hCRS (Atil τ) a k l ha hk hl)
  refine ⟨⟨hrate, ?_⟩, fun t ht => ⟨?_, uzawa_technology_hasDerivAt gY n τ t⟩⟩
  · -- consumption: `C = Y - (g_K + δ) K` grows at `g_Y`, and `C(τ) > 0` identifies the rate
    have h1 := hinv (τ + 1) (by linarith)
    have h0 := hinv τ le_rfl
    rw [eY (τ + 1) (by linarith), eC (τ + 1) (by linarith), eK (τ + 1) (by linarith)] at h1
    simp only [add_sub_cancel_left, mul_one] at h1
    rw [← hrate] at h1 h0
    have hCe : C τ * Real.exp gC = C τ * Real.exp gY := by
      linear_combination Real.exp gY * h0 - h1
    exact hrate.symm.trans (Real.exp_injective (mul_left_cancel₀ (ne_of_gt hCpos) hCe)).symm
  · have := hrep t ht
    rw [hYt t ht, hKt t ht, hLt t] at this
    exact this

/-- The printed Theorem 2.7, part (1), with only the printed hypotheses (no positivity of
capital or consumption). Technology levels are real numbers here. -/
def theorem_2_7_printed_part1 : Prop :=
  ∀ (F : ℝ → ℝ → ℝ → ℝ) (Atil Y K C L : ℝ → ℝ) (gY gK gC n δ τ L0 : ℝ),
    (∀ x a k l, 0 < a → 0 < k → 0 < l → F (a * k) (a * l) x = a * F k l x) →
    (∀ t, τ ≤ t → Y t = F (K t) (L t) (Atil t)) →
    (∀ t, L t = Real.exp (n * t) * L0) → 0 < L0 →
    (∀ t, τ ≤ t → HasDerivAt Y (gY * Y t) t) →
    (∀ t, τ ≤ t → HasDerivAt K (gK * K t) t) →
    (∀ t, τ ≤ t → HasDerivAt C (gC * C t) t) →
    (∀ t, τ ≤ t → HasDerivAt K (Y t - C t - δ * K t) t) →
    0 < gK + δ → gY = gK ∧ gK = gC

/-- Acemoglu, Theorem 2.7 (MS p. 69) is false without `K(τ) > 0`: with `K ≡ 0`,
`Y = C = e^{2t}`, `F(K, L, a) = a L`, `Ã(t) = e^{2t}`, `g_K = 1`, `δ = 0`, every printed
hypothesis holds but `g_Y = 2 ≠ 1 = g_K`. -/
theorem theorem_2_7_printed_false : ¬ theorem_2_7_printed_part1 := by
  intro h
  have := h (fun _ l a => a * l) (fun t => Real.exp (2 * t)) (fun t => Real.exp (2 * t))
    (fun _ => 0) (fun t => Real.exp (2 * t)) (fun _ => 1) 2 1 2 0 0 0 1
    (fun x a k l _ _ _ => by ring) (fun t _ => by ring) (fun t => by simp)
    one_pos
    (fun t _ => by
      have := ((hasDerivAt_id t).const_mul 2).exp
      simpa [mul_comm] using this)
    (fun t _ => by simpa using hasDerivAt_const t (0 : ℝ))
    (fun t _ => by
      have := ((hasDerivAt_id t).const_mul 2).exp
      simpa [mul_comm] using this)
    (fun t _ => by simpa using hasDerivAt_const t (0 : ℝ))
    (by norm_num)
  norm_num at this

/-- Acemoglu, Theorem 2.7 (MS p. 69): `g_K = g_C` also needs `C(τ) > 0`. With `C ≡ 0` (so
`Ċ = g_C C` for every `g_C`), `Y = K = e^t`, `F(K, L, a) = K`, `δ = 0`, the printed
hypotheses and `K(τ) > 0` hold, yet `g_C = 5 ≠ 1 = g_K`. -/
theorem theorem_2_7_consumption_rate_printed_false :
    ∃ (F : ℝ → ℝ → ℝ → ℝ) (Atil Y K C L : ℝ → ℝ) (gY gK gC n δ τ L0 : ℝ),
      (∀ x a k l, 0 < a → 0 < k → 0 < l → F (a * k) (a * l) x = a * F k l x) ∧
      (∀ t, τ ≤ t → Y t = F (K t) (L t) (Atil t)) ∧
      (∀ t, L t = Real.exp (n * t) * L0) ∧ 0 < L0 ∧
      (∀ t, τ ≤ t → HasDerivAt Y (gY * Y t) t) ∧
      (∀ t, τ ≤ t → HasDerivAt K (gK * K t) t) ∧
      (∀ t, τ ≤ t → HasDerivAt C (gC * C t) t) ∧
      (∀ t, τ ≤ t → HasDerivAt K (Y t - C t - δ * K t) t) ∧
      0 < gK + δ ∧ 0 < K τ ∧ gK ≠ gC := by
  have hexp : ∀ t : ℝ, HasDerivAt Real.exp (1 * Real.exp t) t := fun t => by
    simpa using Real.hasDerivAt_exp t
  refine ⟨fun k _ _ => k, id, Real.exp, Real.exp, fun _ => 0, fun _ => 1, 1, 1, 5, 0, 0, 0, 1,
    fun x a k l _ _ _ => rfl, fun t _ => rfl, fun t => by simp, one_pos,
    fun t _ => hexp t, fun t _ => hexp t,
    fun t _ => by simpa using hasDerivAt_const t (0 : ℝ),
    fun t _ => by simpa using Real.hasDerivAt_exp t, by norm_num, Real.exp_pos 0,
    by norm_num⟩

/-- Acemoglu, Corollary 2.3, MS p. 71: technological progress along the asymptotic path can be
represented as purely labour-augmenting (Harrod-neutral), with a constant-returns `F̃` and an
index growing at `g = g_Y - n`. -/
theorem corollary_2_3 {T : Type*} {F : ℝ → ℝ → T → ℝ} {Atil : ℝ → T}
    {Y K C L : ℝ → ℝ} {gY gK gC n δ τ L0 : ℝ}
    (h : UzawaPath F Atil Y K C L gY gK gC n δ τ L0) :
    ∃ (G : ℝ → ℝ → ℝ) (A : ℝ → ℝ),
      (∀ a k e, 0 < a → 0 < k → 0 < e → G (a * k) (a * e) = a * G k e) ∧
      (∀ t, 0 < A t ∧ HasDerivAt A ((gY - n) * A t) t) ∧
      ∀ t, τ ≤ t → Y t = G (K t) (A t * L t) := by
  have hCRS := h.1
  refine ⟨fun k e => F k e (Atil τ), uzawaTechnology gY n τ,
    fun a k e ha hk he => hCRS (Atil τ) a k e ha hk he,
    fun t => ⟨uzawa_technology_pos gY n τ t, uzawa_technology_hasDerivAt gY n τ t⟩,
    fun t ht => ((theorem_2_7 h).2 t ht).1⟩

end UzawaTheorem

section CobbDouglasException

/-- Acemoglu §2.6.3, MS p. 72 (the Cobb–Douglas exception): with `A = A_K^{α/(1-α)} A_L`,
`[A_K K]^α [A_L L]^{1-α} = K^α [A L]^{1-α}`. -/
theorem neutral_cobbDouglas_harrod_representation {α AK AL K L : ℝ} (hα1 : α < 1)
    (hAK : 0 < AK) (hAL : 0 < AL) (hK : 0 < K) (hL : 0 < L) :
    (AK * K) ^ α * (AL * L) ^ (1 - α) = K ^ α * (AK ^ (α / (1 - α)) * AL * L) ^ (1 - α) := by
  have h1 : (1 - α) ≠ 0 := ne_of_gt (sub_pos.mpr hα1)
  rw [Real.mul_rpow hAK.le hK.le, mul_assoc (AK ^ (α / (1 - α))),
    Real.mul_rpow (Real.rpow_pos_of_pos hAK _).le (mul_pos hAL hL).le,
    ← Real.rpow_mul hAK.le, div_mul_cancel₀ α h1]
  ring

/-- Acemoglu §2.6.3, MS p. 72: if `A_K = e^{g_K t}` and `A_L = e^{g_L t}`, the Harrod index
`A = A_K^{α/(1-α)} A_L` grows exponentially at `α g_K / (1 - α) + g_L`. -/
theorem neutral_cobbDouglas_technology_growth (α gK gL t : ℝ) :
    Real.exp (gK * t) ^ (α / (1 - α)) * Real.exp (gL * t) =
      Real.exp ((α / (1 - α) * gK + gL) * t) := by
  rw [← Real.exp_mul, ← Real.exp_add]
  ring_nf

end CobbDouglasException

section FactorShares

/-- Competitive capital share `α_K(t) = R(t) K(t) / Y(t)` with `R = ∂F/∂K` (MS p. 69). -/
noncomputable def uzawaCapitalShare {T : Type*} (F : ℝ → ℝ → T → ℝ) (Atil : ℝ → T)
    (Y K L : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun x => F x (L t) (Atil t)) (K t) * K t / Y t

/-- Competitive labour share `α_L(t) = w(t) L(t) / Y(t)` with `w = ∂F/∂L` (MS p. 69). -/
noncomputable def uzawaLabourShare {T : Type*} (F : ℝ → ℝ → T → ℝ) (Atil : ℝ → T)
    (Y K L : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun x => F (K t) x (Atil t)) (L t) * L t / Y t

/-- The marginal product of the first input of a constant-returns function is homogeneous of
degree zero. No differentiability is needed (both sides are `0` if it fails). -/
theorem uzawa_deriv_fst_homogeneous {G : ℝ → ℝ → ℝ}
    (hG : ∀ a k e, 0 < a → 0 < k → 0 < e → G (a * k) (a * e) = a * G k e)
    {a k e : ℝ} (ha : 0 < a) (hk : 0 < k) (he : 0 < e) :
    deriv (fun x => G x (a * e)) (a * k) = deriv (fun x => G x e) k := by
  have hev : (fun x => G x (a * e)) =ᶠ[𝓝 (a * k)] fun x => a * G (a⁻¹ * x) e := by
    filter_upwards [lt_mem_nhds (mul_pos ha hk)] with x hx
    have := hG a (a⁻¹ * x) e ha (mul_pos (inv_pos.mpr ha) hx) he
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ha), one_mul] at this
  rw [hev.deriv_eq, deriv_const_mul_field, deriv_comp_mul_left (f := fun x => G x e),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt ha), one_mul, ← mul_assoc,
    inv_mul_cancel₀ (ne_of_gt ha), one_mul]

/-- The marginal product of the second input of a constant-returns function is homogeneous of
degree zero. -/
theorem uzawa_deriv_snd_homogeneous {G : ℝ → ℝ → ℝ}
    (hG : ∀ a k e, 0 < a → 0 < k → 0 < e → G (a * k) (a * e) = a * G k e)
    {a k e : ℝ} (ha : 0 < a) (hk : 0 < k) (he : 0 < e) :
    deriv (fun x => G (a * k) x) (a * e) = deriv (fun x => G k x) e := by
  have hev : (fun x => G (a * k) x) =ᶠ[𝓝 (a * e)] fun x => a * G k (a⁻¹ * x) := by
    filter_upwards [lt_mem_nhds (mul_pos ha he)] with x hx
    have := hG a k (a⁻¹ * x) ha hk (mul_pos (inv_pos.mpr ha) hx)
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ha), one_mul] at this
  rw [hev.deriv_eq, deriv_const_mul_field, deriv_comp_mul_left (f := fun x => G k x),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt ha), one_mul, ← mul_assoc,
    inv_mul_cancel₀ (ne_of_gt ha), one_mul]

/-- Acemoglu, Corollary 2.4, MS p. 72, corrected. Under the hypotheses of Theorem 2.7, suppose
the Harrod representation `F(·, ·, Ã(t)) = G(·, A(t) ·)` holds on a neighbourhood of the path
inputs (in `K` at `(K(t), L(t))` and in `L` at `(K(t), L(t))`), with `G` of constant returns.
Then the competitive capital and labour shares are constant after `τ`. The printed proof needs
this off-path hypothesis (it differentiates `F̃`); see `corollary_2_4_printed_false`. -/
theorem corollary_2_4 {T : Type*} {F : ℝ → ℝ → T → ℝ} {Atil : ℝ → T}
    {Y K C L : ℝ → ℝ} {gY gK gC n δ τ L0 : ℝ}
    (h : UzawaPath F Atil Y K C L gY gK gC n δ τ L0) {G : ℝ → ℝ → ℝ}
    (hG : ∀ a k e, 0 < a → 0 < k → 0 < e → G (a * k) (a * e) = a * G k e)
    (hrepK : ∀ t, τ ≤ t → (fun x => F x (L t) (Atil t)) =ᶠ[𝓝 (K t)]
      fun x => G x (uzawaTechnology gY n τ t * L t))
    (hrepL : ∀ t, τ ≤ t → (fun x => F (K t) x (Atil t)) =ᶠ[𝓝 (L t)]
      fun x => G (K t) (uzawaTechnology gY n τ t * x)) :
    ∀ t, τ ≤ t → uzawaCapitalShare F Atil Y K L t = uzawaCapitalShare F Atil Y K L τ ∧
      uzawaLabourShare F Atil Y K L t = uzawaLabourShare F Atil Y K L τ := by
  have hrate := (theorem_2_7 h).1.1
  obtain ⟨-, -, hL, hL0, hY, hK, -, -, -, hKpos, -⟩ := h
  have eY := uzawa_exp_of_growth hY
  have eK := uzawa_exp_of_growth hK
  rw [← hrate] at eK
  have hLτ : 0 < L τ := by rw [hL]; exact mul_pos (Real.exp_pos _) hL0
  have hAL : ∀ t, uzawaTechnology gY n τ t * L t = L τ * Real.exp (gY * (t - τ)) := by
    intro t
    simp only [uzawaTechnology, hL]
    have : Real.exp ((gY - n) * (t - τ)) * Real.exp (n * t) =
        Real.exp (n * τ) * Real.exp (gY * (t - τ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    linear_combination L0 * this
  have hτA : uzawaTechnology gY n τ τ = 1 := by simp [uzawaTechnology]
  intro t ht
  set c := Real.exp (gY * (t - τ)) with hc
  have hcpos : 0 < c := Real.exp_pos _
  have hAt := hAL t
  have hAτ := hAL τ
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hAτ
  have hKt : K t = c * K τ := by rw [eK t ht, mul_comm]
  have dK : deriv (fun x => F x (L t) (Atil t)) (K t) = deriv (fun x => G x (L τ)) (K τ) := by
    rw [(hrepK t ht).deriv_eq, hAt, hKt, mul_comm (L τ) c]
    exact uzawa_deriv_fst_homogeneous hG hcpos hKpos hLτ
  have dKτ : deriv (fun x => F x (L τ) (Atil τ)) (K τ) = deriv (fun x => G x (L τ)) (K τ) := by
    rw [(hrepK τ le_rfl).deriv_eq, hAτ]
  have dL : deriv (fun x => F (K t) x (Atil t)) (L t) =
      uzawaTechnology gY n τ t * deriv (fun x => G (K τ) x) (L τ) := by
    rw [(hrepL t ht).deriv_eq, deriv_comp_mul_left (f := fun x => G (K t) x), smul_eq_mul,
      hAt, hKt, mul_comm (L τ) c, uzawa_deriv_snd_homogeneous hG hcpos hKpos hLτ]
  have dLτ : deriv (fun x => F (K τ) x (Atil τ)) (L τ) = deriv (fun x => G (K τ) x) (L τ) := by
    rw [(hrepL τ le_rfl).deriv_eq, deriv_comp_mul_left (f := fun x => G (K τ) x), smul_eq_mul,
      hτA, one_mul, one_mul]
  have hYt : Y t = Y τ * c := eY t ht
  constructor
  · unfold uzawaCapitalShare
    rw [dK, dKτ, hYt, hKt]
    field_simp
  · unfold uzawaLabourShare
    rw [dL, dLτ, hYt, mul_assoc, mul_left_comm, hAt, ← hc]
    field_simp

/-- Acemoglu, Corollary 2.4, MS p. 72, in the printed limit form (corrected hypotheses):
`α_K(t) → α_K^*` and `α_L(t) → α_L^*`. -/
theorem corollary_2_4_tendsto {T : Type*} {F : ℝ → ℝ → T → ℝ} {Atil : ℝ → T}
    {Y K C L : ℝ → ℝ} {gY gK gC n δ τ L0 : ℝ}
    (h : UzawaPath F Atil Y K C L gY gK gC n δ τ L0) {G : ℝ → ℝ → ℝ}
    (hG : ∀ a k e, 0 < a → 0 < k → 0 < e → G (a * k) (a * e) = a * G k e)
    (hrepK : ∀ t, τ ≤ t → (fun x => F x (L t) (Atil t)) =ᶠ[𝓝 (K t)]
      fun x => G x (uzawaTechnology gY n τ t * L t))
    (hrepL : ∀ t, τ ≤ t → (fun x => F (K t) x (Atil t)) =ᶠ[𝓝 (L t)]
      fun x => G (K t) (uzawaTechnology gY n τ t * x)) :
    Tendsto (uzawaCapitalShare F Atil Y K L) atTop (𝓝 (uzawaCapitalShare F Atil Y K L τ)) ∧
      Tendsto (uzawaLabourShare F Atil Y K L) atTop (𝓝 (uzawaLabourShare F Atil Y K L τ)) := by
  have hc := corollary_2_4 h hG hrepK hrepL
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop τ] with t ht
    exact (hc t ht).1.symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop τ] with t ht
    exact (hc t ht).2.symm

/-- The technology of the share counterexample: `F(K, L, a) = (a K + L)/(1 + a)`. -/
noncomputable def uzawaShareExampleF (k l a : ℝ) : ℝ := (a * k + l) / (1 + a)

/-- Its technology path `Ã(t) = 1 + fract(t)`. -/
noncomputable def uzawaShareExampleTech (t : ℝ) : ℝ := 1 + Int.fract t

theorem uzawa_shareExample_capitalShare (t : ℝ) :
    uzawaCapitalShare (fun k l a => uzawaShareExampleF k l a) uzawaShareExampleTech
      (fun _ => 1) (fun _ => 1) (fun _ => 1) t =
      uzawaShareExampleTech t / (1 + uzawaShareExampleTech t) := by
  have hpos : 0 < 1 + uzawaShareExampleTech t := by
    unfold uzawaShareExampleTech; linarith [Int.fract_nonneg t]
  have hd : HasDerivAt (fun x => uzawaShareExampleF x 1 (uzawaShareExampleTech t))
      (uzawaShareExampleTech t / (1 + uzawaShareExampleTech t)) 1 := by
    have := (((hasDerivAt_id (1 : ℝ)).const_mul (uzawaShareExampleTech t)).add_const 1).div_const
      (1 + uzawaShareExampleTech t)
    simpa [uzawaShareExampleF] using this
  unfold uzawaCapitalShare
  rw [hd.deriv]
  ring

/-- The share counterexample satisfies every hypothesis of Theorem 2.7 (`K = L = Y = 1`,
`C = 1/2`, `δ = 1/2`, all growth rates `0`). It is also the non-vacuity witness for
`UzawaPath`. -/
theorem uzawaPath_shareExample :
    UzawaPath (fun k l a => uzawaShareExampleF k l a) uzawaShareExampleTech (fun _ => 1)
      (fun _ => 1) (fun _ => 1 / 2) (fun _ => 1) 0 0 0 0 (1 / 2) 0 1 := by
  refine ⟨fun x a k l ha _ _ => ?_, fun t _ => ?_, fun t => by simp, one_pos,
    fun t _ => by simpa using hasDerivAt_const t (1 : ℝ),
    fun t _ => by simpa using hasDerivAt_const t (1 : ℝ),
    fun t _ => by simpa using hasDerivAt_const t (1 / 2 : ℝ),
    fun t _ => by norm_num; exact hasDerivAt_const t (1 : ℝ), by norm_num, one_pos,
    by norm_num⟩
  · unfold uzawaShareExampleF
    ring
  · have hpos : 0 < 1 + uzawaShareExampleTech t := by
      unfold uzawaShareExampleTech; linarith [Int.fract_nonneg t]
    unfold uzawaShareExampleF
    field_simp
    ring

/-- Acemoglu, Corollary 2.4, MS p. 72, is false as printed (on-path representation only). The
economy of `uzawaPath_shareExample` satisfies all hypotheses of Theorem 2.7, so it has the
on-path Harrod representation, and factor markets are competitive; yet its capital share
`Ã(t)/(1 + Ã(t))` equals `1/2` at every integer date and `3/5` at every half-integer date, so it
has no limit. -/
theorem corollary_2_4_printed_false :
    UzawaPath (fun k l a => uzawaShareExampleF k l a) uzawaShareExampleTech (fun _ => 1)
      (fun _ => 1) (fun _ => 1 / 2) (fun _ => 1) 0 0 0 0 (1 / 2) 0 1 ∧
    ¬ ∃ αstar, Tendsto (uzawaCapitalShare (fun k l a => uzawaShareExampleF k l a)
      uzawaShareExampleTech (fun _ => 1) (fun _ => 1) (fun _ => 1)) atTop (𝓝 αstar) := by
  refine ⟨uzawaPath_shareExample, ?_⟩
  rintro ⟨αstar, hα⟩
  have hnat : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hhalf : Tendsto (fun m : ℕ => (m : ℝ) + 1 / 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hnat
  have h1 := hα.comp hnat
  have h2 := hα.comp hhalf
  have e1 : ∀ m : ℕ, (uzawaCapitalShare (fun k l a => uzawaShareExampleF k l a)
      uzawaShareExampleTech (fun _ => 1) (fun _ => 1) (fun _ => 1) ∘ fun m : ℕ => (m : ℝ)) m =
      1 / 2 := by
    intro m
    simp only [Function.comp_apply, uzawa_shareExample_capitalShare, uzawaShareExampleTech,
      Int.fract_natCast]
    norm_num
  have e2 : ∀ m : ℕ, (uzawaCapitalShare (fun k l a => uzawaShareExampleF k l a)
      uzawaShareExampleTech (fun _ => 1) (fun _ => 1) (fun _ => 1) ∘
      fun m : ℕ => (m : ℝ) + 1 / 2) m = 3 / 5 := by
    intro m
    have hf : Int.fract ((m : ℝ) + 1 / 2) = 1 / 2 := by
      rw [add_comm, Int.fract_add_natCast, Int.fract_eq_self]
      norm_num
    simp only [Function.comp_apply, uzawa_shareExample_capitalShare, uzawaShareExampleTech, hf]
    norm_num
  have u1 := tendsto_nhds_unique tendsto_const_nhds (h1.congr e1)
  have u2 := tendsto_nhds_unique tendsto_const_nhds (h2.congr e2)
  norm_num [← u1] at u2

end FactorShares

end Acemoglu.Solow
