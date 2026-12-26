/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluNeoclassicalGrowth.Household
import AcemogluExpandingVariety.LabEquipment
import AKMMGrowth.QualityLadders

/-! # The product cycle (Krugman 1979)

Acemoglu, *Introduction to Modern Economic Growth*, §19.5 (MS pp. 784–789), equations
(19.47)–(19.53), Figure 19.1, and Exercises 19.23 (1), 19.24, 19.25 (1), (3), 19.26
(MS pp. 804–805).

* (19.49): the CES first-order condition gives relative demand (`equation_19_49`).
* Static equilibrium (`ProductCycleEqm`): every equilibrium has `w^n/w^s = max{ω, 1}` with
  `ω = (N^nL^s/(N^oL^n))^{1/ε}` (19.51) and is of specialisation type iff `ω ≥ 1`
  (`productCycle_static`, `equation_19_51`); it exists (`productCycle_exists`). Figure 19.1:
  `productCycle_figure_19_1`.
* Dynamics: with the **corrected** imitation equation `Ṅ^o = ιN^n` (the book prints
  `Ṅ^n = ιN^n`), `N^n/N^o → η/ι` (`equation_19_52`); the printed equation fails
  (`productCycle_imitation_ode_printed_false`). The relative wage converges to (19.53)
  (`equation_19_53`).
* Exercise 19.23 (1), 19.25 (1): monopoly markup `ε/(ε−1)` (`productCycle_monopoly_price`, from
  Chapter 13's `exercise_13_2`); Exercise 19.25 (3): value with imitation hazard.
* Exercise 19.24: the gap falls with `ι` (`exercise_19_24_gap`) and rises with `η`
  (`productCycle_gap_mono_eta`); Northern real income and the
  exact condition under which a higher `ι` lowers it (`exercise_19_24_north_income`,
  `exercise_19_24_north_deriv`, `exercise_19_24_north_worse_off`).
* Exercise 19.26: autarky wages `N^{1/(ε−1)}`, when trade widens the gap, and both regions'
  real wages are at least their autarky levels under trade.
-/

namespace Acemoglu.TradeAndGrowth

open Filter Topology

section ProductCycle

/-- Inverting an isoelastic relation: for `x, y > 0` and `ε ≠ 0`,
`x^{−ε} = y ↔ x = (1/y)^{1/ε}`. -/
theorem productCycle_rpow_neg_eq_iff {ε x y : ℝ} (hε : ε ≠ 0) (hx : 0 < x) (hy : 0 < y) :
    x ^ (-ε) = y ↔ x = (1 / y) ^ (1 / ε) := by
  constructor
  · intro h
    have h1 : (x ^ (-ε)) ^ (-ε)⁻¹ = x := Real.rpow_rpow_inv hx.le (neg_ne_zero.mpr hε)
    rw [h] at h1
    rw [← h1, one_div, Real.inv_rpow hy.le, ← Real.rpow_neg hy.le, inv_neg, one_div]
  · intro h
    rw [h, ← Real.rpow_mul (by positivity), show 1 / ε * -ε = -1 by field_simp,
      Real.rpow_neg_one]
    field_simp

/-- Acemoglu, (19.47), MS p. 784: the CES consumption index `(∫₀^N c(z)^{(ε−1)/ε}dz)^{ε/(ε−1)}`
evaluated at an allocation that gives `c_n` to each of the `N^n` new goods and `c_o` to each of
the `N^o` old goods. -/
noncomputable def productCycle_ces (ε Nn No cn co : ℝ) : ℝ :=
  (Nn * cn ^ ((ε - 1) / ε) + No * co ^ ((ε - 1) / ε)) ^ (ε / (ε - 1))

/-- Acemoglu, (19.49), MS p. 786: **relative demand**. The partial derivatives of the CES index
(19.47) in `c_n` and `c_o` are `N^n d_n` and `N^o d_o`, where the marginal utilities per good
satisfy `d_n/d_o = (c_n/c_o)^{−1/ε}`; so the optimality condition `d_n/d_o = p^n/p^o` is
equivalent to `c_n/c_o = (p^n/p^o)^{−ε}`. -/
theorem equation_19_49 {ε Nn No cn co pn po : ℝ} (hε : 1 < ε) (hNn : 0 < Nn) (hNo : 0 < No)
    (hcn : 0 < cn) (hco : 0 < co) (hpn : 0 < pn) (hpo : 0 < po) :
    ∃ dn dO : ℝ, HasDerivAt (fun x => productCycle_ces ε Nn No x co) (Nn * dn) cn ∧
      HasDerivAt (fun x => productCycle_ces ε Nn No cn x) (No * dO) co ∧
      dn / dO = (cn / co) ^ (-(1 / ε)) ∧
      (dn / dO = pn / po ↔ cn / co = (pn / po) ^ (-ε)) := by
  have hε0 : 0 < ε := by linarith
  set q := (ε - 1) / ε with hq
  set S := Nn * cn ^ q + No * co ^ q with hS
  have hSpos : 0 < S := by positivity
  set A := ε / (ε - 1) * S ^ (ε / (ε - 1) - 1) * q with hA
  have hApos : 0 < A := by
    have : 0 < q := by rw [hq]; apply div_pos <;> linarith
    have : 0 < ε / (ε - 1) := div_pos hε0 (by linarith)
    positivity
  refine ⟨A * cn ^ (q - 1), A * co ^ (q - 1), ?_, ?_, ?_, ?_⟩
  · have h1 := ((Real.hasDerivAt_rpow_const (p := q) (Or.inl hcn.ne')).const_mul Nn).add_const
      (No * co ^ q)
    have h2 := h1.rpow_const (p := ε / (ε - 1)) (Or.inl hSpos.ne')
    have e : (fun x => productCycle_ces ε Nn No x co) =
        fun y => (Nn * y ^ q + No * co ^ q) ^ (ε / (ε - 1)) := rfl
    rw [e]
    convert h2 using 1
    rw [hA]; ring
  · have h1 := ((Real.hasDerivAt_rpow_const (p := q) (Or.inl hco.ne')).const_mul No).const_add
      (Nn * cn ^ q)
    have h2 := h1.rpow_const (p := ε / (ε - 1)) (Or.inl hSpos.ne')
    have e : (fun x => productCycle_ces ε Nn No cn x) =
        fun y => (Nn * cn ^ q + No * y ^ q) ^ (ε / (ε - 1)) := rfl
    rw [e]
    convert h2 using 1
    rw [hA]; ring
  · have hq1 : q - 1 = -(1 / ε) := by rw [hq]; field_simp; ring
    rw [mul_div_mul_left _ _ hApos.ne', ← Real.div_rpow hcn.le hco.le, hq1]
  · have hq1 : q - 1 = -(1 / ε) := by rw [hq]; field_simp; ring
    rw [mul_div_mul_left _ _ hApos.ne', ← Real.div_rpow hcn.le hco.le, hq1,
      productCycle_rpow_neg_eq_iff (by positivity) (by positivity) (by positivity),
      one_div_one_div, one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]

/-- Acemoglu, (19.51), MS p. 786: the relative wage of a specialisation equilibrium,
`ω = (N^n L^s/(N^o L^n))^{1/ε}`. -/
noncomputable def productCycle_omega (ε Nn No Ln Ls : ℝ) : ℝ := (Nn * Ls / (No * Ln)) ^ (1 / ε)

/-- The share of Northern workers in new goods that equates consumption of new and old goods,
`φ = N^n(L^n+L^s)/(L^n N)` (solving `φL^n/N^n = (L^s+(1−φ)L^n)/N^o`), MS p. 786. -/
noncomputable def productCycle_phi (Nn No Ln Ls : ℝ) : ℝ := Nn * (Ln + Ls) / (Ln * (Nn + No))

/-- Acemoglu, §19.5.1, MS pp. 785–786: **a static equilibrium of the product-cycle model**
for given `N^n, N^o` (one worker makes one unit of any accessible good). The North puts the share
`φ ∈ (0, 1]` of its workers in new goods and the rest in old goods; the South makes old goods only.
Prices are `p^n = w^n`, `p^o = w^s` (19.48); Northern workers can make old goods, so `w^n ≥ w^s`,
and if some do (`φ < 1`) then `w^n = w^s`; consumption per good is `c^n = φL^n/N^n`,
`c^o = (L^s+(1−φ)L^n)/N^o` (19.50 at `φ = 1`), and relative demand is (19.49). -/
structure ProductCycleEqm (ε Nn No Ln Ls wn ws φ : ℝ) : Prop where
  ws_pos : 0 < ws
  wage_order : ws ≤ wn
  share_pos : 0 < φ
  share_le : φ ≤ 1
  equalize : φ < 1 → wn = ws
  demand : (φ * Ln / Nn) / ((Ls + (1 - φ) * Ln) / No) = (wn / ws) ^ (-ε)

/-- `ω < 1` iff `N^n L^s < N^o L^n` (for `ε > 0`). -/
theorem productCycle_omega_lt_one_iff {ε Nn No Ln Ls : ℝ} (hε : 0 < ε) (hNn : 0 < Nn)
    (hNo : 0 < No) (hLn : 0 < Ln) (hLs : 0 < Ls) :
    productCycle_omega ε Nn No Ln Ls < 1 ↔ Nn * Ls < No * Ln := by
  unfold productCycle_omega
  have hb : 0 < Nn * Ls / (No * Ln) := by positivity
  have he : 0 < 1 / ε := by positivity
  have hd : Nn * Ls / (No * Ln) < 1 ↔ Nn * Ls < No * Ln := div_lt_one (by positivity)
  rw [Real.rpow_lt_one_iff_of_pos hb]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · linarith
    · exact hd.1 h
  · intro h
    exact Or.inr ⟨hd.2 h, he⟩

/-- The equalisation condition `c^n = c^o` holds iff `φ` is `productCycle_phi`. -/
theorem productCycle_phi_spec {Nn No Ln Ls φ : ℝ} (hNn : 0 < Nn) (hNo : 0 < No) (hLn : 0 < Ln) :
    φ * Ln / Nn = (Ls + (1 - φ) * Ln) / No ↔ φ = productCycle_phi Nn No Ln Ls := by
  unfold productCycle_phi
  rw [div_eq_div_iff hNn.ne' hNo.ne', eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- The equalising share is below one iff `N^n L^s < N^o L^n`, i.e. iff `ω < 1`. -/
theorem productCycle_phi_lt_one_iff {Nn No Ln Ls : ℝ} (hNn : 0 < Nn) (hNo : 0 < No)
    (hLn : 0 < Ln) :
    productCycle_phi Nn No Ln Ls < 1 ↔ Nn * Ls < No * Ln := by
  unfold productCycle_phi
  rw [div_lt_one (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- Acemoglu, §19.5.1, MS pp. 785–787: **specialisation versus equalisation**. In every static
equilibrium the relative wage is `w^n/w^s = max{ω, 1}` and the Northern share in new goods is
`φ = min{1, N^n(L^n+L^s)/(L^n N)}`; the equilibrium is a specialisation equilibrium (`φ = 1`)
iff `ω ≥ 1`. So when `ω < 1` the equilibrium is unique and of equalisation type with
`φ ∈ (0, 1)`. -/
theorem productCycle_static {ε Nn No Ln Ls wn ws φ : ℝ} (hε : 0 < ε) (hNn : 0 < Nn)
    (hNo : 0 < No) (hLn : 0 < Ln) (hLs : 0 < Ls) (hE : ProductCycleEqm ε Nn No Ln Ls wn ws φ) :
    wn / ws = max (productCycle_omega ε Nn No Ln Ls) 1 ∧
      φ = min 1 (productCycle_phi Nn No Ln Ls) ∧
      (φ = 1 ↔ 1 ≤ productCycle_omega ε Nn No Ln Ls) := by
  have hws := hE.ws_pos
  have hwn : 0 < wn := lt_of_lt_of_le hws hE.wage_order
  have hrat : 1 ≤ wn / ws := by rw [le_div_iff₀ hws]; linarith [hE.wage_order]
  have hlt := productCycle_omega_lt_one_iff hε hNn hNo hLn hLs
  have hplt := productCycle_phi_lt_one_iff (Ls := Ls) hNn hNo hLn
  rcases lt_or_eq_of_le hE.share_le with h | h
  · have hw := hE.equalize h
    have hd := hE.demand
    rw [hw, div_self hws.ne', Real.one_rpow] at hd
    have hd' : φ * Ln / Nn = (Ls + (1 - φ) * Ln) / No := by
      have hden : 0 < (Ls + (1 - φ) * Ln) / No := by
        have : 0 < 1 - φ := by linarith
        positivity
      field_simp at hd
      rw [div_eq_div_iff hNn.ne' hNo.ne']; linarith
    have hφ := (productCycle_phi_spec hNn hNo hLn).1 hd'
    have hp1 : productCycle_phi Nn No Ln Ls < 1 := hφ ▸ h
    have hom : productCycle_omega ε Nn No Ln Ls < 1 := hlt.2 (hplt.1 hp1)
    refine ⟨?_, ?_, ?_⟩
    · rw [hw, div_self hws.ne', max_eq_right hom.le]
    · rw [min_eq_right hp1.le, hφ]
    · constructor
      · intro h1; linarith
      · intro h1; linarith
  · subst h
    have hd := hE.demand
    have hratio : wn / ws = (Nn * Ls / (No * Ln)) ^ (1 / ε) := by
      have h2 := (productCycle_rpow_neg_eq_iff hε.ne' (by positivity : 0 < wn / ws)
        (by positivity : 0 < (1 * Ln / Nn) / ((Ls + (1 - 1) * Ln) / No))).1 hd.symm
      rw [h2]
      congr 1
      field_simp
      ring
    have hom : 1 ≤ productCycle_omega ε Nn No Ln Ls := by
      unfold productCycle_omega; rw [← hratio]; exact hrat
    have hp : 1 ≤ productCycle_phi Nn No Ln Ls := by
      by_contra hc; rw [not_le] at hc; linarith [hlt.2 (hplt.1 hc)]
    refine ⟨by rw [hratio, max_eq_left hom]; rfl, by rw [min_eq_left hp], ?_⟩
    simp [hom]

/-- Acemoglu, (19.51), MS p. 786: in a specialisation equilibrium `w^n/w^s = ω`, and
specialisation requires `ω ≥ 1`. -/
theorem equation_19_51 {ε Nn No Ln Ls wn ws : ℝ} (hε : 0 < ε) (hNn : 0 < Nn)
    (hNo : 0 < No) (hLn : 0 < Ln) (hLs : 0 < Ls) (hE : ProductCycleEqm ε Nn No Ln Ls wn ws 1) :
    wn / ws = productCycle_omega ε Nn No Ln Ls ∧ 1 ≤ productCycle_omega ε Nn No Ln Ls := by
  obtain ⟨h1, -, h3⟩ := productCycle_static hε hNn hNo hLn hLs hE
  have h := h3.1 rfl
  rw [h1, max_eq_left h]
  exact ⟨rfl, h⟩

/-- Acemoglu, §19.5.1, MS pp. 786–787: **existence**. With `w^s = 1`, `w^n = max{ω, 1}` and
`φ = min{1, N^n(L^n+L^s)/(L^n N)}` is an equilibrium (so, with `productCycle_static`, the
equilibrium exists and is unique). -/
theorem productCycle_exists {ε Nn No Ln Ls : ℝ} (hε : 0 < ε) (hNn : 0 < Nn)
    (hNo : 0 < No) (hLn : 0 < Ln) (hLs : 0 < Ls) :
    ProductCycleEqm ε Nn No Ln Ls (max (productCycle_omega ε Nn No Ln Ls) 1) 1
      (min 1 (productCycle_phi Nn No Ln Ls)) := by
  have hlt := productCycle_omega_lt_one_iff hε hNn hNo hLn hLs
  have hplt := productCycle_phi_lt_one_iff (Ls := Ls) hNn hNo hLn
  have hp0 : 0 < productCycle_phi Nn No Ln Ls := by unfold productCycle_phi; positivity
  rcases le_or_gt 1 (productCycle_omega ε Nn No Ln Ls) with h | h
  · have hp : 1 ≤ productCycle_phi Nn No Ln Ls := by
      by_contra hc; rw [not_le] at hc; linarith [hlt.2 (hplt.1 hc)]
    rw [max_eq_left h, min_eq_left hp]
    refine ⟨one_pos, h, one_pos, le_rfl, fun h' => absurd h' (lt_irrefl 1), ?_⟩
    rw [div_one, eq_comm, productCycle_rpow_neg_eq_iff hε.ne' (by linarith) (by positivity)]
    unfold productCycle_omega
    congr 1
    field_simp
    ring
  · have hp : productCycle_phi Nn No Ln Ls < 1 := hplt.2 (hlt.1 h)
    rw [max_eq_right h.le, min_eq_right hp.le]
    refine ⟨one_pos, le_rfl, hp0, hp.le, fun _ => rfl, ?_⟩
    rw [div_one, Real.one_rpow, (productCycle_phi_spec hNn hNo hLn).2 rfl]
    have : 0 < (Ls + (1 - productCycle_phi Nn No Ln Ls) * Ln) / No := by
      have : 0 < 1 - productCycle_phi Nn No Ln Ls := by linarith
      positivity
    exact div_self this.ne'


/-- Acemoglu, Figure 19.1, MS pp. 786–787: the specialisation relative wage
`ω = (N^n/(N^o·(L^n/L^s)))^{1/ε}` is strictly decreasing in the relative Northern labour supply
`L^n/L^s`, and the equilibrium relative wage `max{ω, 1}` is flat at `1` exactly when
`L^n/L^s ≥ N^n/N^o`. -/
theorem productCycle_figure_19_1 {ε Nn No : ℝ} (hε : 0 < ε) (hNn : 0 < Nn) (hNo : 0 < No) :
    StrictAntiOn (fun ℓ => (Nn / (No * ℓ)) ^ (1 / ε)) (Set.Ioi 0) ∧
      ∀ Ln Ls : ℝ, 0 < Ln → 0 < Ls →
        (max (productCycle_omega ε Nn No Ln Ls) 1 = 1 ↔ Nn / No ≤ Ln / Ls) ∧
        productCycle_omega ε Nn No Ln Ls = (Nn / (No * (Ln / Ls))) ^ (1 / ε) := by
  refine ⟨fun a ha b hb hab => ?_, fun Ln Ls hLn hLs => ⟨?_, ?_⟩⟩
  · simp only
    have ha' : (0 : ℝ) < a := ha
    have hb' : (0 : ℝ) < b := hb
    apply Real.rpow_lt_rpow (by positivity) _ (by positivity)
    apply div_lt_div_of_pos_left hNn (by positivity)
    nlinarith
  · rw [max_eq_right_iff, div_le_div_iff₀ hNo hLs]
    unfold productCycle_omega
    have hb : 0 < Nn * Ls / (No * Ln) := by positivity
    have hd : Nn * Ls / (No * Ln) ≤ 1 ↔ Nn * Ls ≤ No * Ln := div_le_one (by positivity)
    rw [Real.rpow_le_one_iff_of_pos hb]
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · have : 0 < 1 / ε := by positivity
        linarith
      · linarith [hd.1 h]
    · intro h
      exact Or.inr ⟨hd.2 (by linarith), by positivity⟩
  · unfold productCycle_omega
    congr 1
    field_simp

/-- `ẏ = ky` on `[0, ∞)` gives `y(t) = y(0)e^{kt}` (Chapter 8's `household_linear_ode`). -/
theorem productCycle_const_ode {k : ℝ} {y : ℝ → ℝ} (hy : ∀ t, 0 ≤ t → HasDerivAt y (k * y t) t)
    {t : ℝ} (ht : 0 ≤ t) : y t = y 0 * Real.exp (k * t) := by
  have h := Acemoglu.NeoclassicalGrowth.household_linear_ode (b := fun _ => k) continuous_const
    hy ht
  rw [h, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t]

/-- Acemoglu, §19.5.2, MS p. 788 (with the corrected imitation equation): under `Ṅ = ηN` and
`Ṅ^o = ιN^n = ι(N − N^o)`, `N(t) = N(0)e^{ηt}` and the old-good share `x = N^o/N` solves
`ẋ = ι − (ι+η)x`, so `x(t) = ι/(ι+η) + (x(0) − ι/(ι+η))e^{−(ι+η)t}`. -/
theorem productCycle_share_path {η ι : ℝ} {N No : ℝ → ℝ} (hη : 0 < η) (hι : 0 < ι)
    (hN : ∀ t, 0 ≤ t → HasDerivAt N (η * N t) t)
    (hNo : ∀ t, 0 ≤ t → HasDerivAt No (ι * (N t - No t)) t) (hN0 : 0 < N 0) {t : ℝ}
    (ht : 0 ≤ t) :
    N t = N 0 * Real.exp (η * t) ∧
      No t / N t = ι / (ι + η) + (No 0 / N 0 - ι / (ι + η)) * Real.exp (-(ι + η) * t) := by
  have hNt : ∀ s, 0 ≤ s → N s = N 0 * Real.exp (η * s) := fun s hs => productCycle_const_ode hN hs
  have hNpos : ∀ s, 0 ≤ s → 0 < N s := fun s hs => by rw [hNt s hs]; positivity
  refine ⟨hNt t ht, ?_⟩
  set u : ℝ → ℝ := fun s => No s / N s - ι / (ι + η) with hu
  have hu' : ∀ s, 0 ≤ s → HasDerivAt u (-(ι + η) * u s) s := by
    intro s hs
    have hd := ((hNo s hs).div (hN s hs) (hNpos s hs).ne').sub_const (ι / (ι + η))
    convert hd using 1
    simp only [hu]
    have := (hNpos s hs).ne'
    field_simp
    ring
  have h := productCycle_const_ode hu' ht
  simp only [hu] at h
  linarith

/-- Acemoglu, (19.52), MS p. 788, **corrected**: with innovation `Ṅ = ηN` and imitation
`Ṅ^o = ιN^n` (the book prints `Ṅ^n = ιN^n`) and `0 < N^o(0) < N(0)`, both sets of goods stay
nonempty and `N^n/N^o → η/ι`. -/
theorem equation_19_52 {η ι : ℝ} {N No : ℝ → ℝ} (hη : 0 < η) (hι : 0 < ι)
    (hN : ∀ t, 0 ≤ t → HasDerivAt N (η * N t) t)
    (hNo : ∀ t, 0 ≤ t → HasDerivAt No (ι * (N t - No t)) t) (hNo0 : 0 < No 0)
    (hlt0 : No 0 < N 0) :
    (∀ t, 0 ≤ t → 0 < No t ∧ No t < N t) ∧
      Tendsto (fun t => (N t - No t) / No t) atTop (𝓝 (η / ι)) := by
  have hN0 : 0 < N 0 := hNo0.trans hlt0
  set xs := ι / (ι + η) with hxs
  set x0 := No 0 / N 0 with hx0
  have hxs0 : 0 < xs := by positivity
  have hxs1 : xs < 1 := by rw [hxs, div_lt_one (by positivity)]; linarith
  have hx00 : 0 < x0 := by positivity
  have hx01 : x0 < 1 := by rw [hx0, div_lt_one hN0]; exact hlt0
  have hpath := fun t (ht : 0 ≤ t) => productCycle_share_path hη hι hN hNo hN0 ht
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨hNt, hx⟩ := hpath t ht
    have hNp : 0 < N t := by rw [hNt]; positivity
    have he0 : 0 < Real.exp (-(ι + η) * t) := Real.exp_pos _
    have he1 : Real.exp (-(ι + η) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hxt0 : 0 < No t / N t := by rw [hx]; nlinarith
    have hxt1 : No t / N t < 1 := by rw [hx]; nlinarith
    exact ⟨(div_pos_iff_of_pos_right hNp).1 hxt0, (div_lt_one hNp).1 hxt1⟩
  · have hex : Tendsto (fun t => Real.exp (-(ι + η) * t)) atTop (𝓝 0) := by
      have : Tendsto (fun t => -(ι + η) * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      exact Real.tendsto_exp_atBot.comp this
    have hx : Tendsto (fun t => xs + (x0 - xs) * Real.exp (-(ι + η) * t)) atTop (𝓝 xs) := by
      simpa using (hex.const_mul (x0 - xs)).const_add xs
    have hlim : Tendsto (fun t => (1 - (xs + (x0 - xs) * Real.exp (-(ι + η) * t))) /
        (xs + (x0 - xs) * Real.exp (-(ι + η) * t))) atTop (𝓝 ((1 - xs) / xs)) :=
      (tendsto_const_nhds.sub hx).div hx hxs0.ne'
    have hval : (1 - xs) / xs = η / ι := by
      rw [hxs]; field_simp; ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    obtain ⟨hNt, hxt⟩ := hpath t ht
    have hNp : 0 < N t := by rw [hNt]; positivity
    rw [← hxt]
    field_simp

/-- Acemoglu, MS p. 788, **the imitation equation as printed is wrong**: with `Ṅ = ηN` and the
printed `Ṅ^n = ιN^n`, `N^n/N^o` need not converge to `η/ι`. Counterexample `η = ι = 1`,
`N = e^t`, `N^n = e^t/4`: the ratio is `1/3` for ever. -/
theorem productCycle_imitation_ode_printed_false :
    ¬ ∀ η ι : ℝ, 0 < η → 0 < ι → ∀ N Nn : ℝ → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt N (η * N t) t) → (∀ t, 0 ≤ t → HasDerivAt Nn (ι * Nn t) t) →
      0 < Nn 0 → Nn 0 < N 0 →
      Tendsto (fun t => Nn t / (N t - Nn t)) atTop (𝓝 (η / ι)) := by
  intro h
  have hd : ∀ c : ℝ, ∀ t, 0 ≤ t → HasDerivAt (fun s => c * Real.exp s) (1 * (c * Real.exp t)) t :=
    fun c t _ => by simpa using (Real.hasDerivAt_exp t).const_mul c
  have h1 := h 1 1 one_pos one_pos (fun s => Real.exp s) (fun s => 1 / 4 * Real.exp s)
    (fun t ht => by simpa using hd 1 t ht) (hd (1 / 4)) (by simp) (by simp; norm_num)
  have e : (fun t => 1 / 4 * Real.exp t / (Real.exp t - 1 / 4 * Real.exp t)) = fun _ => 1 / 3 := by
    funext t
    have := Real.exp_pos t
    field_simp
    ring
  rw [e] at h1
  have := tendsto_nhds_unique h1 tendsto_const_nhds
  norm_num at this

/-- Acemoglu, (19.53), MS p. 788: along the corrected product cycle (`equation_19_52`) with
the static equilibrium at each date, the relative wage converges to
`max{(ηL^s/(ιL^n))^{1/ε}, 1}`. -/
theorem equation_19_53 {ε η ι Ln Ls : ℝ} {N No wn ws φ : ℝ → ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hι : 0 < ι) (hLn : 0 < Ln) (hLs : 0 < Ls)
    (hN : ∀ t, 0 ≤ t → HasDerivAt N (η * N t) t)
    (hNo : ∀ t, 0 ≤ t → HasDerivAt No (ι * (N t - No t)) t) (hNo0 : 0 < No 0)
    (hlt0 : No 0 < N 0)
    (hE : ∀ t, 0 ≤ t → ProductCycleEqm ε (N t - No t) (No t) Ln Ls (wn t) (ws t) (φ t)) :
    Tendsto (fun t => wn t / ws t) atTop
      (𝓝 (max ((η * Ls / (ι * Ln)) ^ (1 / ε)) 1)) := by
  obtain ⟨hpos, hlim⟩ := equation_19_52 hη hι hN hNo hNo0 hlt0
  have hω : Tendsto (fun t => ((N t - No t) / No t * (Ls / Ln)) ^ (1 / ε)) atTop
      (𝓝 ((η / ι * (Ls / Ln)) ^ (1 / ε))) :=
    (hlim.mul_const (Ls / Ln)).rpow_const (Or.inr (by positivity))
  have hm := hω.max (tendsto_const_nhds (x := (1 : ℝ)))
  rw [show η / ι * (Ls / Ln) = η * Ls / (ι * Ln) by field_simp] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  obtain ⟨h0, h1⟩ := hpos t ht
  rw [(productCycle_static hε (by linarith) h0 hLn hLs (hE t ht)).1]
  unfold productCycle_omega
  congr 2
  field_simp

/-- Monopoly pricing against isoelastic demand `p^{−ε}D` (`ε > 1`) with constant marginal cost
`c`: the price `εc/(ε−1)` maximises `(p − c)p^{−ε}D` over `p > 0`. From Chapter 13's
`exercise_13_2` at `β = 1/ε`. -/
theorem productCycle_monopoly_price {ε c D p : ℝ} (hε : 1 < ε) (hc : 0 < c) (hD : 0 < D)
    (hp : 0 < p) :
    (p - c) * (p ^ (-ε) * D) ≤ (ε * c / (ε - 1) - c) * ((ε * c / (ε - 1)) ^ (-ε) * D) := by
  have hε0 : 0 < ε := by linarith
  have h := Acemoglu.ExpandingVariety.exercise_13_2 (β := 1 / ε) (by positivity)
    (by rw [div_lt_one hε0]; exact hε) hD hc hp
  have e : c / (1 - 1 / ε) = ε * c / (ε - 1) := by
    have : ε - 1 ≠ 0 := by linarith
    field_simp
  rw [one_div_one_div, e] at h
  exact h

/-- Acemoglu, Exercise 19.23 (1), MS p. 804: a firm in country `j` that sells a new variety to
the whole world, with marginal cost the rental rate `r_j` and CES demand of elasticity `ε`,
charges `p_j = εr_j/(ε−1)`. -/
theorem exercise_19_23_1 {ε r D p : ℝ} (hε : 1 < ε) (hr : 0 < r) (hD : 0 < D) (hp : 0 < p) :
    (p - r) * (p ^ (-ε) * D) ≤ (ε * r / (ε - 1) - r) * ((ε * r / (ε - 1)) ^ (-ε) * D) :=
  productCycle_monopoly_price hε hr hD hp

/-- Acemoglu, Exercise 19.24, MS p. 804 (first part): the long-run relative income
`max{(ηL^s/(ιL^n))^{1/ε}, 1}` of (19.53) is weakly decreasing in the imitation rate `ι`. -/
theorem exercise_19_24_gap {ε η Ln Ls : ℝ} (hε : 0 < ε) (hη : 0 < η) (hLn : 0 < Ln)
    (hLs : 0 < Ls) :
    AntitoneOn (fun ι => max ((η * Ls / (ι * Ln)) ^ (1 / ε)) 1) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) < a := ha
  have hb' : (0 : ℝ) < b := hb
  simp only
  apply max_le_max _ le_rfl
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith

/-- Acemoglu, §19.5.2, MS pp. 788–789: the long-run relative income (19.53) is weakly increasing
in the innovation rate `η`: faster Northern innovation makes the South relatively poorer. -/
theorem productCycle_gap_mono_eta {ε ι Ln Ls : ℝ} (hε : 0 < ε) (hι : 0 < ι) (hLn : 0 < Ln)
    (hLs : 0 < Ls) :
    MonotoneOn (fun η => max ((η * Ls / (ι * Ln)) ^ (1 / ε)) 1) (Set.Ioi 0) := by
  intro a ha b _ hab
  have ha' : (0 : ℝ) < a := ha
  simp only
  apply max_le_max _ le_rfl
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

/-- The CES price index `P = (N^n (p^n)^{1−ε} + N^o (p^o)^{1−ε})^{1/(1−ε)}` dual to (19.47). -/
noncomputable def productCycle_priceIndex (ε Nn No pn po : ℝ) : ℝ :=
  (Nn * pn ^ (1 - ε) + No * po ^ (1 - ε)) ^ (1 / (1 - ε))

/-- With `p^n = ωw^s` and `p^o = w^s`, `P = w^s (N^n ω^{1−ε} + N^o)^{1/(1−ε)}`. -/
theorem productCycle_priceIndex_eq {ε Nn No ws ω : ℝ} (hε : 1 < ε) (hNn : 0 < Nn) (hNo : 0 < No)
    (hws : 0 < ws) (hω : 0 < ω) :
    productCycle_priceIndex ε Nn No (ω * ws) ws =
      ws * (Nn * ω ^ (1 - ε) + No) ^ (1 / (1 - ε)) := by
  unfold productCycle_priceIndex
  have h1 : (1 - ε) ≠ 0 := by linarith
  rw [Real.mul_rpow hω.le hws.le,
    show Nn * (ω ^ (1 - ε) * ws ^ (1 - ε)) + No * ws ^ (1 - ε) =
      ws ^ (1 - ε) * (Nn * ω ^ (1 - ε) + No) by ring,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hws.le,
    mul_one_div_cancel h1, Real.rpow_one]

/-- Real wages under trade: with `w^n = ωw^s`, `w^n/P = (N^n + N^o ω^{ε−1})^{1/(ε−1)}` and
`w^s/P = (N^n ω^{1−ε} + N^o)^{1/(ε−1)}` (`ε > 1`). -/
theorem productCycle_real_wages {ε Nn No ws ω : ℝ} (hε : 1 < ε) (hNn : 0 < Nn) (hNo : 0 < No)
    (hws : 0 < ws) (hω : 0 < ω) :
    ω * ws / productCycle_priceIndex ε Nn No (ω * ws) ws =
        (Nn + No * ω ^ (ε - 1)) ^ (1 / (ε - 1)) ∧
      ws / productCycle_priceIndex ε Nn No (ω * ws) ws =
        (Nn * ω ^ (1 - ε) + No) ^ (1 / (ε - 1)) := by
  rw [productCycle_priceIndex_eq hε hNn hNo hws hω]
  have hS : 0 < Nn * ω ^ (1 - ε) + No := by positivity
  have hε1 : ε - 1 ≠ 0 := by linarith
  have hinv : 1 / (Nn * ω ^ (1 - ε) + No) ^ (1 / (1 - ε)) =
      (Nn * ω ^ (1 - ε) + No) ^ (1 / (ε - 1)) := by
    rw [one_div ((Nn * ω ^ (1 - ε) + No) ^ (1 / (1 - ε))), ← Real.rpow_neg hS.le]
    congr 1
    rw [show (1 : ℝ) - ε = -(ε - 1) by ring, div_neg, neg_neg]
  have hws' : ws / (ws * (Nn * ω ^ (1 - ε) + No) ^ (1 / (1 - ε))) =
      (Nn * ω ^ (1 - ε) + No) ^ (1 / (ε - 1)) := by
    rw [← hinv]; field_simp
  refine ⟨?_, hws'⟩
  rw [mul_div_assoc, hws']
  have hω' : ω = (ω ^ (ε - 1)) ^ (1 / (ε - 1)) := by
    rw [← Real.rpow_mul hω.le, mul_one_div_cancel hε1, Real.rpow_one]
  rw [show ω * (Nn * ω ^ (1 - ε) + No) ^ (1 / (ε - 1)) =
      (ω ^ (ε - 1)) ^ (1 / (ε - 1)) * (Nn * ω ^ (1 - ε) + No) ^ (1 / (ε - 1)) by rw [← hω'],
    ← Real.mul_rpow (by positivity) hS.le]
  congr 1
  rw [mul_add, ← mul_assoc, mul_comm (ω ^ (ε - 1)) Nn, mul_assoc, ← Real.rpow_add hω,
    show ε - 1 + (1 - ε) = 0 by ring, Real.rpow_zero]
  ring

/-- Acemoglu, Exercise 19.24, MS p. 804 (Northern real income): at the steady-state shares
`N^n = Nη/(η+ι)`, `N^o = Nι/(η+ι)` the term `N^n + N^o ω^{ε−1}` of the Northern real wage is
`N(η + Kι^{1/ε})/(η+ι)` with `K = (ηL^s/L^n)^{(ε−1)/ε}` in the specialisation regime, and `N`
(independent of `ι`) in the equalisation regime `ω = 1`. -/
theorem exercise_19_24_north_income {ε η ι N Ln Ls : ℝ} (hε : 1 < ε) (hη : 0 < η) (hι : 0 < ι)
    (hLn : 0 < Ln) (hLs : 0 < Ls) :
    N * η / (η + ι) + N * ι / (η + ι) * ((η * Ls / (ι * Ln)) ^ (1 / ε)) ^ (ε - 1) =
      N * ((η + (η * Ls / Ln) ^ ((ε - 1) / ε) * ι ^ (1 / ε)) / (η + ι)) ∧
    N * η / (η + ι) + N * ι / (η + ι) * (1 : ℝ) ^ (ε - 1) = N := by
  have hε0 : 0 < ε := by linarith
  have hc : 0 < η * Ls / Ln := by positivity
  constructor
  · have hkey : ι * ((η * Ls / (ι * Ln)) ^ (1 / ε)) ^ (ε - 1) =
        (η * Ls / Ln) ^ ((ε - 1) / ε) * ι ^ (1 / ε) := by
      rw [← Real.rpow_mul (by positivity), show η * Ls / (ι * Ln) = (η * Ls / Ln) / ι by
        field_simp, Real.div_rpow hc.le hι.le, show 1 / ε * (ε - 1) = (ε - 1) / ε by ring]
      have : ι ^ (1 / ε) = ι / ι ^ ((ε - 1) / ε) := by
        rw [eq_div_iff (by positivity), ← Real.rpow_add hι,
          show 1 / ε + (ε - 1) / ε = 1 by field_simp; ring, Real.rpow_one]
      rw [this]
      field_simp
    have : N * ι / (η + ι) * ((η * Ls / (ι * Ln)) ^ (1 / ε)) ^ (ε - 1) =
        N / (η + ι) * (ι * ((η * Ls / (ι * Ln)) ^ (1 / ε)) ^ (ε - 1)) := by ring
    rw [this, hkey]
    field_simp
  · rw [Real.one_rpow]
    field_simp

/-- Acemoglu, Exercise 19.24, MS p. 804: **when stronger imitation hurts the North**. The
derivative of `f(ι) = (η + Kι^{1/ε})/(η+ι)` (Northern real income relative to `N^{1/(ε−1)}`,
raised to `ε−1`) is negative iff `Kι^{1/ε}(η + (1−ε)ι) < εηι`. -/
theorem exercise_19_24_north_deriv {ε η ι K : ℝ} (hε : 1 < ε) (hη : 0 < η) (hι : 0 < ι) :
    HasDerivAt (fun x => (η + K * x ^ (1 / ε)) / (η + x))
      ((K * (1 / ε * ι ^ (1 / ε - 1)) * (η + ι) - (η + K * ι ^ (1 / ε)) * 1) / (η + ι) ^ 2) ι ∧
    ((K * (1 / ε * ι ^ (1 / ε - 1)) * (η + ι) - (η + K * ι ^ (1 / ε)) * 1) / (η + ι) ^ 2 < 0 ↔
      K * ι ^ (1 / ε) * (η + (1 - ε) * ι) < ε * η * ι) := by
  have hε0 : 0 < ε := by linarith
  constructor
  · have h1 : HasDerivAt (fun x => x ^ (1 / ε)) (1 / ε * ι ^ (1 / ε - 1)) ι :=
      Real.hasDerivAt_rpow_const (Or.inl hι.ne')
    have h2 := ((h1.const_mul K).const_add η).div ((hasDerivAt_id ι).const_add η)
      (by simp; linarith)
    exact h2
  · rw [div_neg_iff, Real.rpow_sub_one hι.ne']
    have hsq : 0 < (η + ι) ^ 2 := by positivity
    simp only [hsq, not_lt_of_gt hsq, and_true, and_false, false_or]
    have hp : 0 < ι ^ (1 / ε) := by positivity
    constructor <;> intro h
    · have h' : (K * (1 / ε * (ι ^ (1 / ε) / ι)) * (η + ι) - (η + K * ι ^ (1 / ε)) * 1) *
          (ε * ι) < 0 := mul_neg_of_neg_of_pos h (by positivity)
      have e : (K * (1 / ε * (ι ^ (1 / ε) / ι)) * (η + ι) - (η + K * ι ^ (1 / ε)) * 1) *
          (ε * ι) = K * ι ^ (1 / ε) * (η + (1 - ε) * ι) - ε * η * ι := by
        field_simp; ring
      linarith
    · have e : (K * (1 / ε * (ι ^ (1 / ε) / ι)) * (η + ι) - (η + K * ι ^ (1 / ε)) * 1) =
          (K * ι ^ (1 / ε) * (η + (1 - ε) * ι) - ε * η * ι) / (ε * ι) := by
        field_simp; ring
      rw [e]
      have hn : K * ι ^ (1 / ε) * (η + (1 - ε) * ι) - ε * η * ι < 0 := by linarith
      exact div_neg_of_neg_of_pos hn (by positivity)

/-- Acemoglu, Exercise 19.24, MS p. 804: a sufficient condition: if `(ε−1)ι ≥ η`, a rise in `ι`
lowers Northern real income in the specialisation regime. -/
theorem exercise_19_24_north_worse_off {ε η ι K : ℝ} (hε : 1 < ε) (hη : 0 < η) (hι : 0 < ι)
    (hK : 0 < K) (hbig : η ≤ (ε - 1) * ι) :
    (K * (1 / ε * ι ^ (1 / ε - 1)) * (η + ι) - (η + K * ι ^ (1 / ε)) * 1) / (η + ι) ^ 2 < 0 := by
  rw [(exercise_19_24_north_deriv hε hη hι (K := K)).2]
  have h1 : η + (1 - ε) * ι ≤ 0 := by linarith
  have h2 : K * ι ^ (1 / ε) * (η + (1 - ε) * ι) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
  have hε0 : 0 < ε := by linarith
  have h3 : 0 < ε * η * ι := by positivity
  linarith

/-- Acemoglu, Exercise 19.25 (1), MS p. 805: an uncopied new good, made with Northern labour at
wage `w^n`, is priced at `ε w^n/(ε−1)`. -/
theorem exercise_19_25_1 {ε wn D p : ℝ} (hε : 1 < ε) (hw : 0 < wn) (hD : 0 < D) (hp : 0 < p) :
    (p - wn) * (p ^ (-ε) * D) ≤
      (ε / (ε - 1) * wn - wn) * ((ε / (ε - 1) * wn) ^ (-ε) * D) := by
  have h := productCycle_monopoly_price hε hw hD hp
  rwa [mul_div_right_comm] at h

/-- Acemoglu, Exercise 19.25 (3), MS p. 805: the value of a new product facing imitation at rate
`ι` solves `(r+ι)V − V̇ = π`; with constant `r` and profit `π` and no bubble, `V = π/(r+ι)`
(AKMM `quality_value`). The imitation hazard `ι` is what distinguishes it from §13.4. -/
theorem exercise_19_25_3 {r ι π : ℝ} {V : ℝ → ℝ} (hr : 0 < r + ι)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V ((r + ι) * V t - π) t)
    (hnb : Tendsto (fun T => Real.exp (-(r + ι) * T) * V T) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → V t = π / (r + ι) :=
  AKMM.Growth.quality_value hr hV hnb

/-- Acemoglu, Exercise 19.26 (1), MS p. 805: **autarky wages**. In autarky with `N` goods each
priced at the wage `w`, the price-index normalisation `(N w^{1−ε})^{1/(1−ε)} = 1` holds iff
`w = N^{1/(ε−1)}` (North: `N`; South: `N^o`). -/
theorem exercise_19_26_1 {ε N w : ℝ} (hε : 1 < ε) (hN : 0 < N) (hw : 0 < w) :
    (N * w ^ (1 - ε)) ^ (1 / (1 - ε)) = 1 ↔ w = N ^ (1 / (ε - 1)) := by
  have h1 : (1 - ε) ≠ 0 := by linarith
  rw [Real.mul_rpow hN.le (by positivity), ← Real.rpow_mul hw.le, mul_one_div_cancel h1,
    Real.rpow_one]
  have hNp : 0 < N ^ (1 / (1 - ε)) := by positivity
  rw [show N ^ (1 / (ε - 1)) = 1 / N ^ (1 / (1 - ε)) by
    rw [one_div (N ^ (1 / (1 - ε))), ← Real.rpow_neg hN.le]
    congr 1
    rw [show (1 : ℝ) - ε = -(ε - 1) by ring, div_neg, neg_neg]]
  rw [eq_div_iff hNp.ne']
  constructor <;> intro h <;> linarith

/-- Acemoglu, Exercise 19.26 (2), MS p. 805: the autarky relative wage is
`(N/N^o)^{1/(ε−1)} > 1`, and trade gives a larger gap than autarky iff the specialisation ratio
`ω` exceeds it. -/
theorem exercise_19_26_2 {ε Nn No ω : ℝ} (hε : 1 < ε) (hNn : 0 < Nn) (hNo : 0 < No) :
    (Nn + No) ^ (1 / (ε - 1)) / No ^ (1 / (ε - 1)) = ((Nn + No) / No) ^ (1 / (ε - 1)) ∧
      1 < ((Nn + No) / No) ^ (1 / (ε - 1)) ∧
      (((Nn + No) / No) ^ (1 / (ε - 1)) < max ω 1 ↔ ((Nn + No) / No) ^ (1 / (ε - 1)) < ω) := by
  have hq : 0 < 1 / (ε - 1) := by apply div_pos one_pos; linarith
  have h1 : 1 < ((Nn + No) / No) ^ (1 / (ε - 1)) :=
    Real.one_lt_rpow (by rw [one_lt_div hNo]; linarith) hq
  refine ⟨(Real.div_rpow (by positivity) hNo.le _).symm, h1, ?_⟩
  rw [lt_max_iff]
  constructor
  · rintro (h | h)
    · exact h
    · linarith
  · exact Or.inl

/-- Acemoglu, Exercise 19.26 (3), MS p. 805: **trade does not hurt either region**. At any trade
equilibrium the Southern real wage exceeds its autarky level `(N^o)^{1/(ε−1)}` and the Northern
real wage is at least its autarky level `N^{1/(ε−1)}`, even when trade widens the relative gap. -/
theorem exercise_19_26_3 {ε Nn No Ln Ls wn ws φ : ℝ} (hε : 1 < ε) (hNn : 0 < Nn)
    (hNo : 0 < No) (hE : ProductCycleEqm ε Nn No Ln Ls wn ws φ) :
    No ^ (1 / (ε - 1)) < ws / productCycle_priceIndex ε Nn No wn ws ∧
      (Nn + No) ^ (1 / (ε - 1)) ≤ wn / productCycle_priceIndex ε Nn No wn ws := by
  have hws := hE.ws_pos
  have hω1 : 1 ≤ wn / ws := by rw [le_div_iff₀ hws]; linarith [hE.wage_order]
  have hω : 0 < wn / ws := by linarith
  have hwn : wn = wn / ws * ws := by field_simp
  obtain ⟨hN, hS⟩ := productCycle_real_wages hε hNn hNo hws hω
  rw [← hwn] at hN hS
  have hq : 0 < 1 / (ε - 1) := by apply div_pos one_pos; linarith
  refine ⟨?_, ?_⟩
  · rw [hS]
    apply Real.rpow_lt_rpow hNo.le _ hq
    have : 0 < Nn * (wn / ws) ^ (1 - ε) := by positivity
    linarith
  · rw [hN]
    apply Real.rpow_le_rpow (by positivity) _ hq.le
    have : 1 ≤ (wn / ws) ^ (ε - 1) := Real.one_le_rpow hω1 (by linarith)
    nlinarith

end ProductCycle

end Acemoglu.TradeAndGrowth
