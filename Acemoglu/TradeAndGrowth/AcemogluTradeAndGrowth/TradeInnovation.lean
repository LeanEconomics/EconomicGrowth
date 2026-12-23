/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluExpandingVariety.LabEquipmentBGP
import AcemogluExpandingVariety.KnowledgeSpillovers

/-! # Trade and endogenous technological change

Acemoglu, *Introduction to Modern Economic Growth*, §19.6 (MS pp. 789–792), (19.54)–(19.55),
Propositions 19.13–19.14 and Exercises 19.27–19.30 (MS pp. 805–806). The model is Chapter 13's
lab-equipment model (`AcemogluExpandingVariety`), used, not copied.

* (19.54) is (13.21) for `L = 1` and `L = 2` (`tradeInnovation_condition`), and is equivalent to
  positive autarky growth plus the world TVC (`tradeInnovation_condition_iff`,
  `proposition_19_14_tvc`).
* Trade doubles each machine producer's market (`tradeInnovation_world_demand`,
  `tradeInnovation_world_output`), so the integrated world is the lab-equipment economy with
  `L = 2`.
* Proposition 19.13 (`proposition_19_13`, from `proposition_13_2` at `L = 1`): `g^A = (ηβ−ρ)/θ`.
* Proposition 19.14 (`proposition_19_14`, at `L = 2`): `g^T = (2ηβ−ρ)/θ > g^A`.
* Exercise 19.29: with world spillovers trade has no growth effect (`exercise_19_29_1`,
  `exercise_19_29_1_growth`); with national spillovers before trade it raises growth
  (`exercise_19_29_2`).
* Exercise 19.30: semi-endogenous growth `n/φ` in both regimes (`exercise_19_30_growth`) and a
  doubling of `N^φ` on the balanced path (`exercise_19_30_level`).
-/

namespace Acemoglu.TradeAndGrowth

open Filter Topology
open Acemoglu.ExpandingVariety

section TradeInnovation

/-- Acemoglu, (19.54), MS p. 790: condition (19.54), `ηβ > ρ` and `2(1−θ)ηβ < ρ`, gives
Chapter 13's condition (13.21) both for one economy (`L = 1`) and for the integrated world
(`L = 2`): `ρ < ηβL` and `(1−θ)ηβL < ρ`. (No sign of `θ` is needed for the `L = 1` TVC.) -/
theorem tradeInnovation_condition {β η ρ θ : ℝ} (hβ : 0 < β) (hη : 0 < η) (hρ : 0 < ρ)
    (h : η * β > ρ ∧ 2 * (1 - θ) * η * β < ρ) :
    ρ < η * β * 1 ∧ (1 - θ) * (η * β * 1) < ρ ∧ ρ < η * β * 2 ∧ (1 - θ) * (η * β * 2) < ρ := by
  obtain ⟨h1, h2⟩ := h
  have hb : 0 < η * β := by positivity
  refine ⟨by linarith, ?_, by linarith, by linarith⟩
  rcases le_or_gt θ 1 with hθ1 | hθ1
  · nlinarith
  · nlinarith

/-- Acemoglu, (19.54), MS p. 790: (19.54) is exactly "positive autarky growth" `ρ < ηβ·1` and
"world TVC" `(1−θ)ηβ·2 < ρ`. -/
theorem tradeInnovation_condition_iff {β η ρ θ : ℝ} :
    (η * β > ρ ∧ 2 * (1 - θ) * η * β < ρ) ↔
      (ρ < η * β * 1 ∧ (1 - θ) * (η * β * 2) < ρ) := by
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Acemoglu, §19.6, MS p. 791: **trade doubles the market of every machine producer**. Under
free trade a monopolist sells to the final-good sectors of both countries, with demands
`p^{−1/β}L₁` and `p^{−1/β}L₂` (13.6); total demand is `p^{−1/β}(L₁+L₂)`, and the monopoly price
`ψ/(1−β)` (Chapter 13's `exercise_13_2` at `L = L₁+L₂`) maximises total profit. -/
theorem tradeInnovation_world_demand {β L1 L2 ψ p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hL1 : 0 < L1) (hL2 : 0 < L2) (hψ : 0 < ψ) (hp : 0 < p) :
    p ^ (-(1 / β)) * L1 + p ^ (-(1 / β)) * L2 = p ^ (-(1 / β)) * (L1 + L2) ∧
    (p - ψ) * (p ^ (-(1 / β)) * L1 + p ^ (-(1 / β)) * L2) ≤
      (ψ / (1 - β) - ψ) * ((ψ / (1 - β)) ^ (-(1 / β)) * (L1 + L2)) := by
  have e : p ^ (-(1 / β)) * L1 + p ^ (-(1 / β)) * L2 = p ^ (-(1 / β)) * (L1 + L2) := by ring
  refine ⟨e, ?_⟩
  rw [e]
  exact exercise_13_2 hβ0 hβ1 (by positivity) hψ hp

/-- Acemoglu, §19.6, MS p. 791: with the same varieties in both countries' production after
trade, world output is `N(L₁+L₂)/(1−β)` (13.12) and the profit flow per variety at `p = 1` is
`β(L₁+L₂)` (13.11): the integrated world is the lab-equipment economy with `L = L₁+L₂ = 2`. -/
theorem tradeInnovation_world_output {β N L1 L2 : ℝ} :
    N * L1 / (1 - β) + N * L2 / (1 - β) = N * (L1 + L2) / (1 - β) ∧
      (1 - (1 - β)) * ((1 : ℝ) ^ (-(1 / β)) * (L1 + L2)) = β * (L1 + L2) := by
  constructor
  · ring
  · simp

/-- Acemoglu, Proposition 19.13 and Exercise 19.27, MS pp. 790–791, 805: **autarky**. Under
(19.54), each country (labour `1`) from any `N(0) > 0` has a unique equilibrium (Chapter 13's
`proposition_13_2` at `L = 1`), with `r ≡ ηβ`, and technology and consumption grow from `t = 0`
at `g^A = (ηβ − ρ)/θ > 0` (19.55). -/
theorem proposition_19_13 {β η ρ θ N0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hN0 : 0 < N0) (h : η * β > ρ ∧ 2 * (1 - θ) * η * β < ρ) :
    labEquip_gstar β η 1 ρ θ = (η * β - ρ) / θ ∧ 0 < labEquip_gstar β η 1 ρ θ ∧
    (∃ N C Z r V : ℝ → ℝ, labEquipmentEquilibrium β η 1 ρ θ N0 N C Z r V) ∧
    ∀ N C Z r V : ℝ → ℝ, labEquipmentEquilibrium β η 1 ρ θ N0 N C Z r V →
      ∀ t, 0 ≤ t → r t = η * β ∧
        N t = N0 * Real.exp (labEquip_gstar β η 1 ρ θ * t) ∧
        C t = C 0 * Real.exp (labEquip_gstar β η 1 ρ θ * t) := by
  obtain ⟨c1, c2, -, -⟩ := tradeInnovation_condition hβ0 hη hρ h
  obtain ⟨hex, huniq⟩ := proposition_13_2 hβ0 hβ1 hη one_pos hρ hθ hN0 c1 c2
  refine ⟨by unfold labEquip_gstar; ring_nf, (equation_13_21 hθ c1 c2).1, hex, ?_⟩
  intro N C Z r V hE t ht
  obtain ⟨-, hp⟩ := huniq N C Z r V hE
  obtain ⟨h1, -, h3, h4, -⟩ := hp t ht
  exact ⟨by rw [h1]; ring, h3, h4⟩

/-- Acemoglu, Proposition 19.14 and Exercise 19.28, MS p. 791, 805: **trade opening**. Under
(19.54), the integrated world (`L = 2`, see `tradeInnovation_world_output`) from any
`N(0) > 0` has a unique equilibrium, with `r ≡ 2ηβ`, growing at `g^T = (2ηβ − ρ)/θ > g^A`;
each country's consumption, obeying the Euler equation at the world interest rate, grows at
`g^T` too. -/
theorem proposition_19_14 {β η ρ θ N0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hN0 : 0 < N0) (h : η * β > ρ ∧ 2 * (1 - θ) * η * β < ρ) :
    labEquip_gstar β η 2 ρ θ = (2 * η * β - ρ) / θ ∧
    labEquip_gstar β η 1 ρ θ < labEquip_gstar β η 2 ρ θ ∧
    (∃ N C Z r V : ℝ → ℝ, labEquipmentEquilibrium β η 2 ρ θ N0 N C Z r V) ∧
    (∀ N C Z r V : ℝ → ℝ, labEquipmentEquilibrium β η 2 ρ θ N0 N C Z r V →
      ∀ t, 0 ≤ t → r t = 2 * η * β ∧
        N t = N0 * Real.exp (labEquip_gstar β η 2 ρ θ * t) ∧
        C t = C 0 * Real.exp (labEquip_gstar β η 2 ρ θ * t)) ∧
    ∀ Cj : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt Cj (Cj t * ((2 * η * β - ρ) / θ)) t) →
      ∀ t, 0 ≤ t → Cj t = Cj 0 * Real.exp (labEquip_gstar β η 2 ρ θ * t) := by
  obtain ⟨-, -, c1, c2⟩ := tradeInnovation_condition hβ0 hη hρ h
  obtain ⟨hex, huniq⟩ := proposition_13_2 hβ0 hβ1 hη two_pos hρ hθ hN0 c1 c2
  have hg : labEquip_gstar β η 2 ρ θ = (2 * η * β - ρ) / θ := by unfold labEquip_gstar; ring_nf
  refine ⟨hg, ?_, hex, ?_, ?_⟩
  · unfold labEquip_gstar
    apply div_lt_div_of_pos_right _ hθ
    nlinarith [mul_pos hη hβ0]
  · intro N C Z r V hE t ht
    obtain ⟨-, hp⟩ := huniq N C Z r V hE
    obtain ⟨h1, -, h3, h4, -⟩ := hp t ht
    exact ⟨by rw [h1]; ring, h3, h4⟩
  · intro Cj hCj t ht
    have := equation_13_19 (ρ := ρ) (θ := θ) (rs := 2 * η * β) hCj ht
    rw [this, hg]

/-- Acemoglu, (19.54), MS p. 790: (19.54) holds iff autarky growth is positive and the
transversality condition holds on the world balanced path `N(0)e^{g^T t}` with `V = 1/η`,
`r = 2ηβ` (Chapter 13's `exercise_13_7` at `L = 2`). -/
theorem proposition_19_14_tvc {β η ρ θ N0 : ℝ} (hθ : 0 < θ) (hη : 0 < η) (hN0 : 0 < N0) :
    ((η * β > ρ ∧ 2 * (1 - θ) * η * β < ρ) ↔
      (0 < labEquip_gstar β η 1 ρ θ ∧
        Tendsto (fun t => Real.exp (-(η * β * 2) * t) *
          (N0 * Real.exp (labEquip_gstar β η 2 ρ θ * t) * (1 / η))) atTop (𝓝 0))) := by
  rw [exercise_13_7 hθ hη hN0]
  have : 0 < labEquip_gstar β η 1 ρ θ ↔ ρ < η * β := by
    unfold labEquip_gstar
    rw [div_pos_iff_of_pos_right hθ]
    constructor <;> intro h <;> linarith
  rw [this]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- The balanced growth path of the §13.2 knowledge-spillover model with labour `L` and
final-good employment `L_E` (`r = (1−β)ηL_E`, Euler `g = (r−ρ)/θ`, `g = η(L−L_E)`) has
`g = spilloverG β η θ ρ L`. -/
theorem tradeInnovation_spillover_bgp {β η θ ρ L LE r g : ℝ} (hβ1 : β < 1) (hη : 0 < η)
    (hθ : 0 < θ) (hr : r = (1 - β) * η * LE) (hg : g = (r - ρ) / θ) (hgL : g = η * (L - LE)) :
    g = spilloverG β η θ ρ L := by
  rw [(spillover_g_star hβ1 hη hθ).1, eq_div_iff (by linarith)]
  have hLE : LE = L - g / η := by field_simp; linarith
  rw [hLE] at hr
  rw [hr] at hg
  field_simp at hg
  nlinarith

/-- Free entry in the §13.2 model: with `V = βX/r` (profit `βX`, no growth in `V`), the
condition `ηNV = βM/(1−β)` (research output `ηN` per worker, wage `βM/(1−β)` from `M` varieties
used in production) holds iff `r = (1−β)ηXN/M`. -/
theorem tradeInnovation_entry_iff {β η N M X r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M)
    (hr : 0 < r) :
    η * N * (β * X / r) = β * M / (1 - β) ↔ r = (1 - β) * η * X * N / M := by
  have h1β : 0 < 1 - β := by linarith
  rw [show η * N * (β * X / r) = (η * N * β * X) / r by ring, div_eq_div_iff hr.ne' h1β.ne',
    eq_div_iff hM.ne']
  have : η * N * β * X * (1 - β) = β * M * r ↔ β * (r * M) = β * ((1 - β) * η * X * N) := by
    constructor <;> intro h <;> linarith
  rw [this, mul_right_inj' hβ0.ne']

/-- Acemoglu, Exercise 19.29 (1), MS pp. 805–806: with world spillovers `Ṅ^j = ηN L^j_R`,
symmetric countries (`N^j = N/2`), final-good employment `L_E` per country, free entry gives
the same interest rate `r = (1−β)η(2L_E)` before trade (`V = βL_E/r`, wage from `N/2`
varieties) and after trade (`V = 2βL_E/r`, wage from `N` varieties). -/
theorem exercise_19_29_1 {β η N r LE : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hN : 0 < N)
    (hr : 0 < r) :
    (η * N * (β * LE / r) = β * (N / 2) / (1 - β) ↔ r = (1 - β) * η * (2 * LE)) ∧
    (η * N * (β * (2 * LE) / r) = β * N / (1 - β) ↔ r = (1 - β) * η * (2 * LE)) := by
  rw [tradeInnovation_entry_iff hβ0 hβ1 (by positivity) hr,
    tradeInnovation_entry_iff hβ0 hβ1 hN hr]
  constructor
  · rw [show (1 - β) * η * LE * N / (N / 2) = (1 - β) * η * (2 * LE) by field_simp]
  · rw [show (1 - β) * η * (2 * LE) * N / N = (1 - β) * η * (2 * LE) by field_simp]

/-- Acemoglu, Exercise 19.29 (1), MS p. 806: hence, in both regimes, the BGP with
`g = Ṅ/N = η(L¹_R + L²_R)` and the Euler equation is the §13.2 BGP with `L = 2`:
**trade opening has no effect on growth**. -/
theorem exercise_19_29_1_growth {β η θ ρ LE r g : ℝ} (hβ1 : β < 1) (hη : 0 < η) (hθ : 0 < θ)
    (hr : r = (1 - β) * η * (2 * LE)) (hg : g = (r - ρ) / θ)
    (hgL : g = η * ((1 - LE) + (1 - LE))) :
    g = spilloverG β η θ ρ 2 :=
  tradeInnovation_spillover_bgp hβ1 hη hθ hr hg (by rw [hgL]; ring)

/-- Acemoglu, Exercise 19.29 (2), MS p. 806: with own-country spillovers `Ṅ^j = ηN^jL^j_R`
before trade, the autarky BGP is the §13.2 BGP with `L = 1`; after trade, with world spillovers,
it is the `L = 2` BGP of `exercise_19_29_1_growth`, which grows faster (Chapter 13's
`spillover_scale_effect`). -/
theorem exercise_19_29_2 {β η θ ρ Nj V r LE g : ℝ} (hβ1 : β < 1) (hη : 0 < η) (hθ : 0 < θ)
    (hβ : 0 < β) (hN : 0 < Nj) (hr : 0 < r) (hV : V = β * LE / r)
    (hfe : η * Nj * V = β * Nj / (1 - β)) (hg : g = (r - ρ) / θ) (hgL : g = η * (1 - LE))
    (hρ : ρ < (1 - β) * η * 1) :
    g = spilloverG β η θ ρ 1 ∧ spilloverG β η θ ρ 1 < spilloverG β η θ ρ 2 := by
  have h1β : 0 < 1 - β := by linarith
  have hr' : r = (1 - β) * η * LE := by
    subst hV
    rw [tradeInnovation_entry_iff hβ hβ1 hN hr] at hfe
    rw [hfe]; field_simp
  refine ⟨tradeInnovation_spillover_bgp hβ1 hη hθ hr' hg (by rw [hgL]), ?_⟩
  rw [(spillover_g_star hβ1 hη hθ).1, (spillover_g_star hβ1 hη hθ).1]
  exact (spillover_scale_effect hβ1 hη hθ hρ).1 one_lt_two

/-- Acemoglu, Exercise 19.30, MS p. 806: **no long-run growth effect**. With
`Ṅ = ηN^{−φ}Z` (`Z` world R&D spending), any balanced path with `N` growing at `g` and `Z` at
`g + n` (`N(0), Z(0) > 0`, `φ > 0`) has `g = n/φ`; market size does not enter, so the rate is
the same in autarky and after trade. -/
theorem exercise_19_30_growth {η φ n g N0 Z0 : ℝ} {N Z : ℝ → ℝ} (hη : 0 < η) (hφ : 0 < φ)
    (hN0 : 0 < N0) (hZ0 : 0 < Z0) (hN : ∀ t, N t = N0 * Real.exp (g * t))
    (hZ : ∀ t, Z t = Z0 * Real.exp ((g + n) * t))
    (hipf : ∀ t, HasDerivAt N (η * N t ^ (-φ) * Z t) t) :
    g = n / φ := by
  have hd : ∀ t, HasDerivAt N (g * N t) t := by
    intro t
    have := ((hasDerivAt_id' t).const_mul g).exp.const_mul N0
    have e : N = fun s => N0 * Real.exp (g * s) := funext hN
    rw [e]
    convert this using 1
    ring
  have hval : ∀ t, g * N t = η * N t ^ (-φ) * Z t := fun t => (hd t).unique (hipf t)
  have hpow : ∀ t, N t ^ (-φ) = N0 ^ (-φ) * Real.exp (-φ * g * t) := by
    intro t
    rw [hN t, Real.mul_rpow hN0.le (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
  have h0 := hval 0
  have h1 := hval 1
  rw [hpow, hZ, hN] at h0 h1
  simp only [mul_zero, Real.exp_zero, mul_one, mul_one] at h0
  have hA : 0 < η * N0 ^ (-φ) * Z0 := by positivity
  have hg0 : g * N0 ≠ 0 := by rw [h0]; exact hA.ne'
  have he : Real.exp g = Real.exp (-φ * g + (g + n)) := by
    have : g * N0 * Real.exp g = g * N0 * Real.exp (-φ * g + (g + n)) := by
      rw [Real.exp_add]
      calc g * N0 * Real.exp g = g * (N0 * Real.exp (g * 1)) := by ring_nf
        _ = η * (N0 ^ (-φ) * Real.exp (-φ * g * 1)) * (Z0 * Real.exp ((g + n) * 1)) := h1
        _ = g * N0 * (Real.exp (-φ * g) * Real.exp (g + n)) := by rw [h0]; ring_nf
    exact mul_left_cancel₀ hg0 this
  have := Real.exp_injective he
  field_simp
  linarith

/-- Acemoglu, Exercise 19.30, MS p. 806: **a level effect**. On a balanced path the free-entry
value `N^φ/η` equals the value `βL_m/(r−n)` of a profit flow growing at `n`, where `L_m` is the
labour of the market served; doubling the market (trade) doubles `N^φ` at a given date, so
technology must grow faster than `n/φ` for a while after opening. -/
theorem exercise_19_30_level {β η φ r n L NA NT : ℝ} (hη : 0 < η)
    (hA : NA ^ φ / η = β * L / (r - n))
    (hT : NT ^ φ / η = β * (2 * L) / (r - n)) :
    NT ^ φ = 2 * NA ^ φ := by
  have h1 : NA ^ φ = η * (β * L / (r - n)) := by field_simp at hA ⊢; linarith
  have h2 : NT ^ φ = η * (β * (2 * L) / (r - n)) := by field_simp at hT ⊢; linarith
  rw [h1, h2]
  ring

end TradeInnovation

end Acemoglu.TradeAndGrowth
