/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.MatsuyamaClosed

/-! # Services and manufacturing: Stone–Geary demand with different capital intensities

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 20.17 (MS p. 847). Consumption
aggregator `c = (c^S + γ^S)^{η^S}(c^M)^{η^M}`; both sectors Cobb–Douglas,
`Y^j = A K_j^{α_j} L_j^{1−α_j}` with the same Hicks-neutral technology `A`, manufacturing more
capital-intensive (`α^S < α^M`); closed economy, so services output is services consumption.

* Factor markets (`ServicesManufFOC`): with common `r`, `w`, `k_j = (α_j/(1−α_j))(w/r)`
  (`servicesManuf_k_eq`), and the relative price of services depends on `w/r` only (the common
  `A` cancels): `p^S/p^M = Π(w/r)` (`servicesManuf_relative_price`), with
  `Π(ω) = C ω^{α^M−α^S}` (`servicesManuf_relPrice_eq`) strictly increasing
  (`servicesManuf_relPrice_strictMono`). The factor-market conditions are consistent
  (`servicesManuf_foc_exists`).
* Exercise 20.17, relative price: whenever `p^M A/r` rises over time (e.g. a constant interest
  rate, as on a constant growth path, with `A` growing; manufacturing the numeraire), `w/r` and
  the relative price of services rise strictly (`exercise_20_17_relative_price`; instance
  `exercise_20_17_instance`).
* Demand: the household's choice is characterised by `c^S + γ^S = (η^S/η^M)(p^M/p^S)c^M` with the
  budget binding (`servicesManuf_demand`, reduced to (20.77) of the Matsuyama module).
* Employment: `L^S/L^M = ((1−α^S)/(1−α^M))((η^S/η^M)c^M/Y^M − (p^S/p^M)γ^S/Y^M)`
  (`exercise_20_17_employment_ratio`). With `γ^S > 0`, a non-decreasing consumption share of
  manufacturing output and `(p^S/p^M)/Y^M` falling, the employment share of services rises
  strictly (`exercise_20_17_employment`); with `γ^S = 0` the ratio is a constant multiple of the
  consumption share (`servicesManuf_employment_gammaS_zero`), so the Stone–Geary term drives the
  reallocation.
* The last question: `c^M` grows faster than `c^S + γ^S` whenever the relative price of services
  rises, and with `γ^S = 0` faster than `c^S` (`exercise_20_17_consumption`): yes, it is possible.
* Not formalised: existence of the full dynamic equilibrium path (capital accumulation from
  manufacturing output, Euler equation).
-/

namespace Acemoglu.StructuralChange

open Set

section ServicesManufStatic

/-- Acemoglu, Exercise 20.17, MS p. 847: competitive factor markets with Cobb–Douglas sectors
`Y^j = A K_j^{α_j}L_j^{1−α_j}` (capital–labour ratios `k_j`, prices `p_j`, common rental rate `r`
and wage `w`): `r = p_jAα_jk_j^{α_j−1}` and `w = p_jA(1−α_j)k_j^{α_j}` for `j = S, M`. -/
structure ServicesManufFOC (αS αM A r w pS pM kS kM : ℝ) : Prop where
  A_pos : 0 < A
  r_pos : 0 < r
  w_pos : 0 < w
  pS_pos : 0 < pS
  pM_pos : 0 < pM
  kS_pos : 0 < kS
  kM_pos : 0 < kM
  rS : r = pS * A * αS * kS ^ (αS - 1)
  wS : w = pS * A * (1 - αS) * kS ^ αS
  rM : r = pM * A * αM * kM ^ (αM - 1)
  wM : w = pM * A * (1 - αM) * kM ^ αM

/-- `k^α = k^{α−1}k` for `k > 0`. -/
theorem servicesManuf_rpow_split {k : ℝ} (hk : 0 < k) (α : ℝ) : k ^ α = k ^ (α - 1) * k := by
  rw [Real.rpow_sub_one hk.ne']; field_simp

/-- One sector's factor-market conditions give `k = (α/(1−α))(w/r)`. -/
theorem servicesManuf_k_eq {α p A k r w : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hk : 0 < k)
    (hr0 : 0 < r) (hr : r = p * A * α * k ^ (α - 1)) (hw : w = p * A * (1 - α) * k ^ α) :
    k = α / (1 - α) * (w / r) := by
  have h1α : (1 - α) ≠ 0 := by linarith
  have hX : p * A * k ^ (α - 1) ≠ 0 := by
    intro h
    rw [show p * A * α * k ^ (α - 1) = (p * A * k ^ (α - 1)) * α by ring, h, zero_mul] at hr
    linarith
  have hpA : p * A ≠ 0 := left_ne_zero_of_mul hX
  rw [hw, hr, servicesManuf_rpow_split hk α]
  field_simp
  exact (div_self hpA).symm

/-- One sector's rental condition gives `pA = rk^{1−α}/α`. -/
theorem servicesManuf_pA_eq {α p A k r : ℝ} (hα0 : 0 < α) (hk : 0 < k)
    (hr : r = p * A * α * k ^ (α - 1)) : p * A = r * k ^ (1 - α) / α := by
  have h1 : k ^ (α - 1) * k ^ (1 - α) = 1 := by
    rw [← Real.rpow_add hk, show α - 1 + (1 - α) = 0 by ring, Real.rpow_zero]
  have h2 : p * A * α * k ^ (α - 1) * k ^ (1 - α) = p * A * α := by rw [mul_assoc, h1, mul_one]
  rw [hr, h2]
  field_simp

/-- Acemoglu, Exercise 20.17: the relative price of services as a function of the factor-price
ratio `ω = w/r`: `Π(ω) = (α^M/α^S)(α^Sω/(1−α^S))^{1−α^S}/(α^Mω/(1−α^M))^{1−α^M}`. -/
noncomputable def servicesManufRelPrice (αS αM ω : ℝ) : ℝ :=
  αM / αS * (αS / (1 - αS) * ω) ^ (1 - αS) / (αM / (1 - αM) * ω) ^ (1 - αM)

/-- The constant `C` of `Π(ω) = Cω^{α^M−α^S}`. -/
noncomputable def servicesManufRelPriceConst (αS αM : ℝ) : ℝ :=
  αM / αS * (αS / (1 - αS)) ^ (1 - αS) / (αM / (1 - αM)) ^ (1 - αM)

/-- Acemoglu, Exercise 20.17: **the relative price of services depends only on `w/r`**. Under the
factor-market conditions (common Hicks-neutral `A`, `0 < α^S, α^M < 1`),
`p^S/p^M = Π(w/r)`. -/
theorem servicesManuf_relative_price {αS αM A r w pS pM kS kM : ℝ} (hαS0 : 0 < αS)
    (hαS1 : αS < 1) (hαM0 : 0 < αM) (hαM1 : αM < 1)
    (h : ServicesManufFOC αS αM A r w pS pM kS kM) :
    pS / pM = servicesManufRelPrice αS αM (w / r) := by
  have hk1 := servicesManuf_k_eq hαS0 hαS1 h.kS_pos h.r_pos h.rS h.wS
  have hk2 := servicesManuf_k_eq hαM0 hαM1 h.kM_pos h.r_pos h.rM h.wM
  have e1 := servicesManuf_pA_eq hαS0 h.kS_pos h.rS
  have e2 := servicesManuf_pA_eq hαM0 h.kM_pos h.rM
  have hA := h.A_pos
  have hpM := h.pM_pos
  have hr := h.r_pos
  have hkS := Real.rpow_pos_of_pos h.kS_pos (1 - αS)
  have hkM := Real.rpow_pos_of_pos h.kM_pos (1 - αM)
  unfold servicesManufRelPrice
  rw [← hk1, ← hk2]
  calc pS / pM = (pS * A) / (pM * A) := by field_simp
    _ = (r * kS ^ (1 - αS) / αS) / (r * kM ^ (1 - αM) / αM) := by rw [e1, e2]
    _ = αM / αS * kS ^ (1 - αS) / kM ^ (1 - αM) := by field_simp

/-- `Π(ω) = Cω^{α^M−α^S}` for `ω > 0`. -/
theorem servicesManuf_relPrice_eq {αS αM ω : ℝ} (hαS0 : 0 < αS) (hαS1 : αS < 1) (hαM0 : 0 < αM)
    (hαM1 : αM < 1) (hω : 0 < ω) :
    servicesManufRelPrice αS αM ω = servicesManufRelPriceConst αS αM * ω ^ (αM - αS) := by
  have h1 : 0 < αS / (1 - αS) := div_pos hαS0 (by linarith)
  have h2 : 0 < αM / (1 - αM) := div_pos hαM0 (by linarith)
  have p1 := Real.rpow_pos_of_pos h2 (1 - αM)
  have p2 := Real.rpow_pos_of_pos hω (1 - αM)
  unfold servicesManufRelPrice servicesManufRelPriceConst
  rw [Real.mul_rpow h1.le hω.le, Real.mul_rpow h2.le hω.le,
    show αM - αS = (1 - αS) - (1 - αM) by ring, Real.rpow_sub hω (1 - αS) (1 - αM)]
  set u := (αS / (1 - αS)) ^ (1 - αS)
  set v := (αM / (1 - αM)) ^ (1 - αM)
  set x := ω ^ (1 - αS)
  set y := ω ^ (1 - αM)
  clear_value u v x y
  field_simp

theorem servicesManuf_relPriceConst_pos {αS αM : ℝ} (hαS0 : 0 < αS) (hαS1 : αS < 1)
    (hαM0 : 0 < αM) (hαM1 : αM < 1) : 0 < servicesManufRelPriceConst αS αM := by
  have h1 : 0 < αS / (1 - αS) := div_pos hαS0 (by linarith)
  have h2 : 0 < αM / (1 - αM) := div_pos hαM0 (by linarith)
  unfold servicesManufRelPriceConst
  have := Real.rpow_pos_of_pos h1 (1 - αS)
  have := Real.rpow_pos_of_pos h2 (1 - αM)
  positivity

/-- Acemoglu, Exercise 20.17: **`Π` is strictly increasing** when manufacturing is more
capital-intensive, `α^S < α^M`: a higher wage–rental ratio raises the cost of the labour-intensive
good. -/
theorem servicesManuf_relPrice_strictMono {αS αM : ℝ} (hαS0 : 0 < αS) (hlt : αS < αM)
    (hαM1 : αM < 1) : StrictMonoOn (servicesManufRelPrice αS αM) (Ioi 0) := by
  have hαS1 : αS < 1 := by linarith
  have hαM0 : 0 < αM := by linarith
  intro a ha b hb hab
  rw [servicesManuf_relPrice_eq hαS0 hαS1 hαM0 hαM1 ha,
    servicesManuf_relPrice_eq hαS0 hαS1 hαM0 hαM1 hb]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (le_of_lt ha) hab (by linarith))
    (servicesManuf_relPriceConst_pos hαS0 hαS1 hαM0 hαM1)

/-- One sector's factor-market conditions can always be met: given `A, r, w > 0`, take
`k = (α/(1−α))(w/r)` and `p = rk^{1−α}/(Aα)`. -/
theorem servicesManuf_sector_exists {α A r w : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hr : 0 < r) (hw : 0 < w) :
    0 < α / (1 - α) * (w / r) ∧
      0 < r * (α / (1 - α) * (w / r)) ^ (1 - α) / (A * α) ∧
      r = r * (α / (1 - α) * (w / r)) ^ (1 - α) / (A * α) * A * α *
        (α / (1 - α) * (w / r)) ^ (α - 1) ∧
      w = r * (α / (1 - α) * (w / r)) ^ (1 - α) / (A * α) * A * (1 - α) *
        (α / (1 - α) * (w / r)) ^ α := by
  have h1α : 0 < 1 - α := by linarith
  set k := α / (1 - α) * (w / r) with hkd
  have hk : 0 < k := by positivity
  have hk1 : k ^ (1 - α) * k ^ (α - 1) = 1 := by
    rw [← Real.rpow_add hk, show 1 - α + (α - 1) = 0 by ring, Real.rpow_zero]
  have hk2 : k ^ (1 - α) * k ^ α = k := by
    rw [← Real.rpow_add hk, show 1 - α + α = 1 by ring, Real.rpow_one]
  have hkp := Real.rpow_pos_of_pos hk (1 - α)
  refine ⟨hk, by positivity, ?_, ?_⟩
  · calc r = r * (k ^ (1 - α) * k ^ (α - 1)) := by rw [hk1, mul_one]
      _ = _ := by field_simp
  · calc w = r * (1 - α) / α * k := by rw [hkd]; field_simp
      _ = r * (1 - α) / α * (k ^ (1 - α) * k ^ α) := by rw [hk2]
      _ = _ := by field_simp

/-- Non-vacuity of `ServicesManufFOC`: for any `A, r, w > 0` and `0 < α^S, α^M < 1` the
factor-market conditions have a solution. -/
theorem servicesManuf_foc_exists {αS αM A r w : ℝ} (hαS0 : 0 < αS) (hαS1 : αS < 1)
    (hαM0 : 0 < αM) (hαM1 : αM < 1) (hA : 0 < A) (hr : 0 < r) (hw : 0 < w) :
    ∃ pS pM kS kM, ServicesManufFOC αS αM A r w pS pM kS kM := by
  obtain ⟨a1, a2, a3, a4⟩ := servicesManuf_sector_exists hαS0 hαS1 hA hr hw
  obtain ⟨b1, b2, b3, b4⟩ := servicesManuf_sector_exists hαM0 hαM1 hA hr hw
  exact ⟨_, _, _, _, ⟨hA, hr, hw, a2, b2, a1, b1, a3, a4, b3, b4⟩⟩

end ServicesManufStatic

section ServicesManufDynamics

/-- Acemoglu, Exercise 20.17, MS p. 847: **the relative price of services rises**. Along any path
satisfying the factor-market conditions at each date of `S`, if `p^M A/r` is strictly increasing
on `S` (for instance a constant interest rate with growing `A`, the manufactured good being the
numeraire), then the capital–labour ratio in manufacturing, the wage–rental ratio `w/r` and the
relative price of services `p^S/p^M` are all strictly increasing on `S` (`α^S < α^M`). -/
theorem exercise_20_17_relative_price {αS αM : ℝ} (hαS0 : 0 < αS) (hlt : αS < αM)
    (hαM1 : αM < 1) {S : Set ℝ} {A r w pS pM kS kM : ℝ → ℝ}
    (hF : ∀ t ∈ S, ServicesManufFOC αS αM (A t) (r t) (w t) (pS t) (pM t) (kS t) (kM t))
    (hq : StrictMonoOn (fun t => pM t * A t / r t) S) :
    StrictMonoOn kM S ∧ StrictMonoOn (fun t => w t / r t) S ∧
      StrictMonoOn (fun t => pS t / pM t) S := by
  have hαS1 : αS < 1 := by linarith
  have hαM0 : 0 < αM := by linarith
  -- `k_M^{α^M−1} = 1/(α^M q)` with `q = p^M A/r`
  have hkq : ∀ t ∈ S, kM t ^ (αM - 1) = 1 / (αM * (pM t * A t / r t)) := by
    intro t ht
    have h := hF t ht
    have hp := h.pM_pos
    have hA := h.A_pos
    have hkz := Real.rpow_pos_of_pos h.kM_pos (αM - 1)
    rw [h.rM]
    set z := kM t ^ (αM - 1)
    field_simp
  have hkM : StrictMonoOn kM S := by
    intro t₁ h1 t₂ h2 hlt12
    have hq12 := hq h1 h2 hlt12
    simp only at hq12
    have hq1 : 0 < pM t₁ * A t₁ / r t₁ := by
      have := hF t₁ h1; have := this.pM_pos; have := (hF t₁ h1).A_pos
      have := (hF t₁ h1).r_pos; positivity
    have hpow : kM t₂ ^ (αM - 1) < kM t₁ ^ (αM - 1) := by
      rw [hkq t₁ h1, hkq t₂ h2]
      exact one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul_of_pos_left hq12 hαM0)
    by_contra hle
    push Not at hle
    have := Real.rpow_le_rpow_of_nonpos (hF t₂ h2).kM_pos hle (by linarith : αM - 1 ≤ 0)
    linarith
  have hω : StrictMonoOn (fun t => w t / r t) S := by
    intro t₁ h1 t₂ h2 hlt12
    have e1 := servicesManuf_k_eq hαM0 hαM1 (hF t₁ h1).kM_pos (hF t₁ h1).r_pos (hF t₁ h1).rM
      (hF t₁ h1).wM
    have e2 := servicesManuf_k_eq hαM0 hαM1 (hF t₂ h2).kM_pos (hF t₂ h2).r_pos (hF t₂ h2).rM
      (hF t₂ h2).wM
    have hk := hkM h1 h2 hlt12
    rw [e1, e2] at hk
    have hc : 0 < αM / (1 - αM) := div_pos hαM0 (by linarith)
    exact lt_of_mul_lt_mul_left hk hc.le
  refine ⟨hkM, hω, fun t₁ h1 t₂ h2 hlt12 => ?_⟩
  simp only
  rw [servicesManuf_relative_price hαS0 hαS1 hαM0 hαM1 (hF t₁ h1),
    servicesManuf_relative_price hαS0 hαS1 hαM0 hαM1 (hF t₂ h2)]
  have p1 : 0 < w t₁ / r t₁ := div_pos (hF t₁ h1).w_pos (hF t₁ h1).r_pos
  have p2 : 0 < w t₂ / r t₂ := div_pos (hF t₂ h2).w_pos (hF t₂ h2).r_pos
  exact servicesManuf_relPrice_strictMono hαS0 hlt hαM1 p1 p2 (hω h1 h2 hlt12)

/-- Non-vacuity of `exercise_20_17_relative_price`: with `α^S = 1/3`, `α^M = 1/2`, `A = r = 1` and
`w(t) = e^t`, the factor-market conditions hold at every date (prices from
`servicesManuf_sector_exists`) and `p^M A/r` is strictly increasing. -/
theorem exercise_20_17_instance :
    ∃ A r w pS pM kS kM : ℝ → ℝ,
      (∀ t, ServicesManufFOC (1 / 3) (1 / 2) (A t) (r t) (w t) (pS t) (pM t) (kS t) (kM t)) ∧
      StrictMonoOn (fun t => pM t * A t / r t) univ := by
  have hS := fun t : ℝ => servicesManuf_sector_exists (α := 1 / 3) (A := 1) (r := 1)
    (w := Real.exp t) (by norm_num) (by norm_num) one_pos one_pos (Real.exp_pos t)
  have hM := fun t : ℝ => servicesManuf_sector_exists (α := 1 / 2) (A := 1) (r := 1)
    (w := Real.exp t) (by norm_num) (by norm_num) one_pos one_pos (Real.exp_pos t)
  refine ⟨fun _ => 1, fun _ => 1, fun t => Real.exp t, _, _, _, _, fun t =>
    ⟨one_pos, one_pos, Real.exp_pos t, (hS t).2.1, (hM t).2.1, (hS t).1, (hM t).1, (hS t).2.2.1,
      (hS t).2.2.2, (hM t).2.2.1, (hM t).2.2.2⟩, ?_⟩
  intro a _ b _ hab
  simp only [mul_one, div_one, one_mul]
  have hk : (1 / 2 : ℝ) / (1 - 1 / 2) * Real.exp a < 1 / 2 / (1 - 1 / 2) * Real.exp b := by
    norm_num; exact hab
  have ha : 0 < (1 / 2 : ℝ) / (1 - 1 / 2) * Real.exp a := by positivity
  have := Real.rpow_lt_rpow ha.le hk (by norm_num : (0 : ℝ) < 1 - 1 / 2)
  exact div_lt_div_of_pos_right this (by norm_num)

end ServicesManufDynamics

section ServicesManufDemand

/-- Acemoglu, Exercise 20.17, MS p. 847: the household's choice of `(c^S, c^M)` at one date:
feasible (`c^S > −γ^S`, `c^M > 0`, `p^Sc^S + p^Mc^M ≤ I`) and maximising
`(c^S + γ^S)^{η^S}(c^M)^{η^M}` over the feasible set. -/
def ServicesManufChoice (ηS ηM γS pS pM I cS cM : ℝ) : Prop :=
  -γS < cS ∧ 0 < cM ∧ pS * cS + pM * cM ≤ I ∧
    ∀ s m, -γS < s → 0 < m → pS * s + pM * m ≤ I →
      (s + γS) ^ ηS * m ^ ηM ≤ (cS + γS) ^ ηS * cM ^ ηM

/-- `x^{η^S}y^{η^M} = (x^{η^S/η^M}y)^{η^M}` for `x, y > 0`. -/
theorem servicesManuf_util_pow {ηS ηM x y : ℝ} (hηM : 0 < ηM) (hx : 0 < x) (hy : 0 < y) :
    x ^ ηS * y ^ ηM = (x ^ (ηS / ηM) * y) ^ ηM := by
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hx _).le hy.le, ← Real.rpow_mul hx.le,
    div_mul_cancel₀ _ hηM.ne']

/-- Acemoglu, Exercise 20.17, MS p. 847: **the Stone–Geary demand**. With `η^S, η^M, p^S, p^M > 0`
and `I > −p^Sγ^S`, the bundle is the household's choice iff
`c^S + γ^S = (η^S/η^M)(p^M/p^S)c^M` and the budget binds. (Proof: an increasing transform turns
the problem into (20.77) with subsistence `−γ^S`, weight `η^S/η^M`, price `p^M/p^S`.) -/
theorem servicesManuf_demand {ηS ηM γS pS pM I cS cM : ℝ} (hηS : 0 < ηS) (hηM : 0 < ηM)
    (hpS : 0 < pS) (hpM : 0 < pM) (hI : -(pS * γS) < I) :
    ServicesManufChoice ηS ηM γS pS pM I cS cM ↔
      cS + γS = ηS / ηM * (pM / pS) * cM ∧ pS * cS + pM * cM = I := by
  have hbud : ∀ s m, pS * s + pM * m ≤ I ↔ s + pM / pS * m ≤ I / pS := by
    intro s m
    rw [le_div_iff₀ hpS]
    constructor <;> intro h
    · have : (s + pM / pS * m) * pS = pS * s + pM * m := by field_simp
      linarith
    · have : (s + pM / pS * m) * pS = pS * s + pM * m := by field_simp
      linarith
  have hequiv : ServicesManufChoice ηS ηM γS pS pM I cS cM ↔
      MatsuyamaHouseholdChoice (ηS / ηM) (-γS) (pM / pS) (I / pS) cS cM := by
    unfold ServicesManufChoice MatsuyamaHouseholdChoice
    simp only [sub_neg_eq_add]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, (hbud cS cM).mp h3, fun s m hs hm hb => ?_⟩
      have := h4 s m hs hm ((hbud s m).mpr hb)
      have hs' : 0 < s + γS := by linarith
      have hc' : 0 < cS + γS := by linarith
      have q1 := Real.rpow_pos_of_pos hs' (ηS / ηM)
      have q2 := Real.rpow_pos_of_pos hc' (ηS / ηM)
      rw [servicesManuf_util_pow hηM hs' hm, servicesManuf_util_pow hηM hc' h2] at this
      exact (Real.rpow_le_rpow_iff (by positivity) (by positivity) hηM).mp this
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, (hbud cS cM).mpr h3, fun s m hs hm hb => ?_⟩
      have := h4 s m hs hm ((hbud s m).mp hb)
      have hs' : 0 < s + γS := by linarith
      have hc' : 0 < cS + γS := by linarith
      have q1 := Real.rpow_pos_of_pos hs' (ηS / ηM)
      rw [servicesManuf_util_pow hηM hs' hm, servicesManuf_util_pow hηM hc' h2]
      exact Real.rpow_le_rpow (by positivity) this hηM.le
  rw [hequiv, equation_20_77 (div_pos hηS hηM) (div_pos hpM hpS)
    (by rw [lt_div_iff₀ hpS]; linarith)]
  have key : (cS + pM / pS * cM) * pS = pS * cS + pM * cM := by field_simp
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [h1]; ring, ?_⟩
    rw [eq_div_iff hpS.ne'] at h2
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, ?_⟩
    rw [eq_div_iff hpS.ne']
    linarith

end ServicesManufDemand

section ServicesManufEmployment

/-- Cobb–Douglas labour share: `w = pA(1−α)k^α` and `Y = Ak^αL` give `wL = (1−α)pY`. -/
theorem servicesManuf_labour_share {α p A k L w Y : ℝ} (hw : w = p * A * (1 - α) * k ^ α)
    (hY : Y = A * k ^ α * L) : w * L = (1 - α) * p * Y := by
  rw [hw, hY]; ring

/-- Acemoglu, Exercise 20.17: **relative employment**. With labour shares `wL^j = (1−α_j)p_jY^j`,
services output equal to services consumption, and the demand
`c^S + γ^S = (η^S/η^M)(p^M/p^S)c^M`,
`L^S/L^M = ((1−α^S)/(1−α^M))((η^S/η^M)(c^M/Y^M) − (p^S/p^M)γ^S/Y^M)`. -/
theorem exercise_20_17_employment_ratio {αS αM ηS ηM γS w pS pM LS LM YS YM cS cM : ℝ}
    (hαM1 : αM < 1) (hw : 0 < w) (hpS : 0 < pS) (hpM : 0 < pM) (hYM : 0 < YM)
    (hS : w * LS = (1 - αS) * pS * YS) (hM : w * LM = (1 - αM) * pM * YM) (hYS : YS = cS)
    (hdem : cS + γS = ηS / ηM * (pM / pS) * cM) :
    LS / LM = (1 - αS) / (1 - αM) * (ηS / ηM * (cM / YM) - pS / pM * γS / YM) := by
  have h1α : (1 - αM) ≠ 0 := by linarith
  have hcS : cS = ηS / ηM * (pM / pS) * cM - γS := by linarith
  have hLS : LS = (1 - αS) * pS * YS / w := by rw [eq_div_iff hw.ne']; linarith
  have hLM' : LM = (1 - αM) * pM * YM / w := by rw [eq_div_iff hw.ne']; linarith
  rw [hLS, hLM', hYS, hcS]
  field_simp

/-- With `γ^S = 0` the employment ratio is `((1−α^S)/(1−α^M))(η^S/η^M)(c^M/Y^M)`: it moves only
with the consumption share of manufacturing output (no reallocation from the relative price
alone in this Cobb–Douglas economy). -/
theorem servicesManuf_employment_gammaS_zero {αS αM ηS ηM w pS pM LS LM YS YM cS cM : ℝ}
    (hαM1 : αM < 1) (hw : 0 < w) (hpS : 0 < pS) (hpM : 0 < pM) (hYM : 0 < YM)
    (hS : w * LS = (1 - αS) * pS * YS) (hM : w * LM = (1 - αM) * pM * YM) (hYS : YS = cS)
    (hdem : cS + 0 = ηS / ηM * (pM / pS) * cM) :
    LS / LM = (1 - αS) / (1 - αM) * (ηS / ηM) * (cM / YM) := by
  rw [exercise_20_17_employment_ratio hαM1 hw hpS hpM hYM hS hM hYS hdem]
  ring

/-- Acemoglu, Exercise 20.17, MS p. 847: **the employment share of services rises**. Suppose at
every date of `S` relative employment is given by `exercise_20_17_employment_ratio`'s formula,
`L^S, L^M > 0`, `γ^S > 0`, `α^S < α^M < 1`, `η^S, η^M > 0`; the consumption share of
manufacturing output `c^M/Y^M` is non-decreasing and `(p^S/p^M)/Y^M` is strictly decreasing on `S`
(manufacturing output outgrows the relative price of services). Then `L^S/L^M` and the employment
share `L^S/(L^S + L^M)` of services are strictly increasing on `S`. -/
theorem exercise_20_17_employment {αS αM ηS ηM γS : ℝ} (hαS : αS < αM) (hαM1 : αM < 1)
    (hηS : 0 < ηS) (hηM : 0 < ηM) (hγS : 0 < γS) {S : Set ℝ} {pS pM LS LM YM cM : ℝ → ℝ}
    (hpos : ∀ t ∈ S, 0 < LS t ∧ 0 < LM t)
    (hratio : ∀ t ∈ S, LS t / LM t = (1 - αS) / (1 - αM) *
      (ηS / ηM * (cM t / YM t) - pS t / pM t * γS / YM t))
    (hcons : MonotoneOn (fun t => cM t / YM t) S)
    (hprice : StrictAntiOn (fun t => pS t / pM t / YM t) S) :
    StrictMonoOn (fun t => LS t / LM t) S ∧ StrictMonoOn (fun t => LS t / (LS t + LM t)) S := by
  have hc : 0 < (1 - αS) / (1 - αM) := div_pos (by linarith) (by linarith)
  have hmono : StrictMonoOn (fun t => LS t / LM t) S := by
    intro t₁ h1 t₂ h2 hlt
    simp only
    rw [hratio t₁ h1, hratio t₂ h2]
    have a := hcons h1 h2 hlt.le
    have b := hprice h1 h2 hlt
    simp only at a b
    have e : ∀ t, pS t / pM t * γS / YM t = γS * (pS t / pM t / YM t) := fun t => by ring
    rw [e, e]
    have a' := mul_le_mul_of_nonneg_left a (div_pos hηS hηM).le
    have b' := mul_lt_mul_of_pos_left b hγS
    exact mul_lt_mul_of_pos_left (by linarith) hc
  refine ⟨hmono, fun t₁ h1 t₂ h2 hlt => ?_⟩
  have m := hmono h1 h2 hlt
  simp only at m ⊢
  obtain ⟨a1, b1⟩ := hpos t₁ h1
  obtain ⟨a2, b2⟩ := hpos t₂ h2
  have e : ∀ x y : ℝ, 0 < x → 0 < y → x / (x + y) = (x / y) / (x / y + 1) := by
    intro x y hx hy; field_simp
  rw [e _ _ a1 b1, e _ _ a2 b2]
  have q1 : 0 < LS t₁ / LM t₁ := div_pos a1 b1
  have q2 : 0 < LS t₂ / LM t₂ := div_pos a2 b2
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Acemoglu, Exercise 20.17, MS p. 847, last question: **manufacturing consumption can grow
faster than services**. Along a path satisfying the demand condition, if the relative price of
services is strictly increasing on `S`, then `(c^S + γ^S)/c^M` is strictly decreasing on `S`; with
`γ^S = 0`, `c^S/c^M` itself is strictly decreasing, so `c^M` grows faster than `c^S`. -/
theorem exercise_20_17_consumption {ηS ηM γS : ℝ} (hηS : 0 < ηS) (hηM : 0 < ηM) {S : Set ℝ}
    {pS pM cS cM : ℝ → ℝ} (hpos : ∀ t ∈ S, 0 < pS t ∧ 0 < pM t ∧ 0 < cM t)
    (hdem : ∀ t ∈ S, cS t + γS = ηS / ηM * (pM t / pS t) * cM t)
    (hprice : StrictMonoOn (fun t => pS t / pM t) S) :
    StrictAntiOn (fun t => (cS t + γS) / cM t) S ∧
      (γS = 0 → StrictAntiOn (fun t => cS t / cM t) S) := by
  have hanti : StrictAntiOn (fun t => (cS t + γS) / cM t) S := by
    intro t₁ h1 t₂ h2 hlt
    obtain ⟨a1, b1, c1⟩ := hpos t₁ h1
    obtain ⟨a2, b2, c2⟩ := hpos t₂ h2
    have hp := hprice h1 h2 hlt
    simp only at hp ⊢
    rw [hdem t₁ h1, hdem t₂ h2]
    have e2 : ηS / ηM * (pM t₂ / pS t₂) * cM t₂ / cM t₂ = ηS / ηM * (pM t₂ / pS t₂) := by
      field_simp
    have e1 : ηS / ηM * (pM t₁ / pS t₁) * cM t₁ / cM t₁ = ηS / ηM * (pM t₁ / pS t₁) := by
      field_simp
    rw [e1, e2]
    have hq : pM t₂ / pS t₂ < pM t₁ / pS t₁ := by
      rw [div_lt_div_iff₀ a2 a1]
      rw [div_lt_div_iff₀ b1 b2] at hp
      linarith
    exact mul_lt_mul_of_pos_left hq (div_pos hηS hηM)
  refine ⟨hanti, fun h0 => ?_⟩
  intro t₁ h1 t₂ h2 hlt
  have := hanti h1 h2 hlt
  simp only [h0, add_zero] at this
  exact this

end ServicesManufEmployment

end Acemoglu.StructuralChange
