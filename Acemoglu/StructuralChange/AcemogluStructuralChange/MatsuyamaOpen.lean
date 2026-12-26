/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.MatsuyamaClosed

/-! # Matsuyama's open economy: comparative advantage and deindustrialisation

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 20.20 (MS p. 848). Two countries,
home (`B^A`, `X`) and foreign (`B^F` — printed `A^F` in the statement and `B^F` in part (2) —,
`X^F`), each with population `1`, the technology of §20.3 and identical preferences; they trade
at a common relative price `p`, with separate learning by doing.

* (1): at any common allocation `n`, home's opportunity cost of manufactures
  `B^AG'(1−n)/(XF'(n))` exceeds the foreign one iff `X/B^A < X^F/B^F` (`exercise_20_20_1`).
* World market clearing reduces to `B^Aφ(n) + B^Fφ(n^F) = 2γ^A` (`matsuyama_world_clearing`);
  the printed equation of part (2) (`exercise_20_20_2_equation`); home is less industrialised
  than the foreign country, `n < n^F` (`matsuyama_world_n_lt_nF`).
* (2), corrected: if home's **autarky** relative price of manufactures exceeds the foreign one,
  then `n*(0) < n*` (home's closed-economy share) (`exercise_20_20_2`); this holds in particular
  when `X/B^A < X^F/B^F` and `B^F ≤ B^A` (`exercise_20_20_2_of_le`). As printed (only
  `X(0)/B^A < X^F(0)/B^F`) the claim is false: autarky prices also depend on `n*`, which depends on
  `B`; an explicit two-country instance has the autarky allocations as the free-trade equilibrium,
  so `n*(0) = n*` (`exercise_20_20_2_printed_false`).
* (3): along any interior world equilibrium path with `X(0)/B^A < X^F(0)/B^F`, home's relative
  productivity `(X/B^A)/(X^F/B^F)` falls strictly, home's manufacturing share `n(t)` falls
  strictly (deindustrialisation) and the foreign share rises strictly (`exercise_20_20_3`); with
  `B^F ≤ B^A`, `n(t)` stays below the closed-economy `n*` (`exercise_20_20_3_below_closed`).
* (4)–(5) are interpretive (see the notes): not formalised.
-/

namespace Acemoglu.StructuralChange

open Set

section MatsuyamaOpenStatic

variable {F G : ℝ → ℝ}

/-- The factor `R(n) = G'(1−n)/F'(n)` of the opportunity cost of manufactures. -/
noncomputable def matsuyamaR (F G : ℝ → ℝ) (n : ℝ) : ℝ := deriv G (1 - n) / deriv F n

/-- Acemoglu, Exercise 20.20 (1), MS p. 848: a country's opportunity cost (marginal rate of
transformation) of manufactures in units of food at the allocation `n`:
`BG'(1−n)/(XF'(n)) = (B/X)R(n)`. -/
noncomputable def matsuyamaMRT (F G : ℝ → ℝ) (B X n : ℝ) : ℝ := B / X * matsuyamaR F G n

theorem matsuyama_R_pos (hT : MatsuyamaTechnology F G) {n : ℝ} (hn : n ∈ Icc (0 : ℝ) 1) :
    0 < matsuyamaR F G n :=
  div_pos (hT.G_deriv_pos _ (matsuyama_one_sub_mem hn)) (hT.F_deriv_pos n hn)

/-- `R(n) = G'(1−n)/F'(n)` is strictly increasing on `[0,1]`. -/
theorem matsuyama_R_strictMono (hT : MatsuyamaTechnology F G) :
    StrictMonoOn (matsuyamaR F G) (Icc 0 1) := by
  intro a ha b hb hab
  have hG : deriv G (1 - a) < deriv G (1 - b) :=
    matsuyama_G_deriv_anti hT (matsuyama_one_sub_mem hb) (matsuyama_one_sub_mem ha)
      (by linarith)
  have hF : deriv F b < deriv F a := matsuyama_F_deriv_anti hT ha hb hab
  have hGa := hT.G_deriv_pos _ (matsuyama_one_sub_mem ha)
  have hFb := hT.F_deriv_pos b hb
  unfold matsuyamaR
  rw [div_lt_div_iff₀ (hT.F_deriv_pos a ha) hFb]
  calc deriv G (1 - a) * deriv F b < deriv G (1 - b) * deriv F b := by nlinarith
    _ < deriv G (1 - b) * deriv F a := by nlinarith

/-- Acemoglu, Exercise 20.20 (1), MS p. 848: **comparative advantage at equal allocations**.
For `B^A, B^F, X, X^F > 0`, home's opportunity cost of manufactures exceeds the foreign one at
every common allocation `n ∈ [0,1]` iff `X/B^A < X^F/B^F` (home has the comparative advantage in
agriculture). -/
theorem exercise_20_20_1 (hT : MatsuyamaTechnology F G) {BA BF X XF : ℝ} (hBA : 0 < BA)
    (hBF : 0 < BF) (hX : 0 < X) (hXF : 0 < XF) :
    (∀ n ∈ Icc (0 : ℝ) 1, matsuyamaMRT F G BF XF n < matsuyamaMRT F G BA X n) ↔
      X / BA < XF / BF := by
  have key : BF / XF < BA / X ↔ X / BA < XF / BF := by
    rw [div_lt_div_iff₀ hXF hX, div_lt_div_iff₀ hBA hBF]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    have h0 := h 0 ⟨le_rfl, zero_le_one⟩
    have hR := matsuyama_R_pos hT (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    unfold matsuyamaMRT at h0
    exact key.mp (lt_of_mul_lt_mul_right h0 hR.le)
  · intro h n hn
    unfold matsuyamaMRT
    exact mul_lt_mul_of_pos_right (key.mpr h) (matsuyama_R_pos hT hn)

/-- Acemoglu, Exercise 20.20, MS p. 848: **an interior free-trade equilibrium at one date**.
Both countries produce both goods (`n, n^F ∈ (0,1)`) at the common price `p > 0`; labour demand
(20.75) in each country; each household maximises its per-period utility given national income
(trade is balanced date by date); world goods markets clear. -/
structure MatsuyamaWorldStatic (F G : ℝ → ℝ) (η γA BA BF X XF p n nF cA cM cAF cMF : ℝ) :
    Prop where
  interior : n ∈ Ioo (0 : ℝ) 1
  interiorF : nF ∈ Ioo (0 : ℝ) 1
  price_pos : 0 < p
  wage : BA * deriv G (1 - n) = p * X * deriv F n
  wageF : BF * deriv G (1 - nF) = p * XF * deriv F nF
  household : MatsuyamaHouseholdChoice η γA p (BA * G (1 - n) + p * (X * F n)) cA cM
  householdF : MatsuyamaHouseholdChoice η γA p (BF * G (1 - nF) + p * (XF * F nF)) cAF cMF
  clearA : cA + cAF = BA * G (1 - n) + BF * G (1 - nF)
  clearM : cM + cMF = X * F n + XF * F nF

variable {η γA BA BF X XF p n nF cA cM cAF cMF : ℝ}

/-- In a world equilibrium the price equals each country's opportunity cost:
`p = (B^A/X)R(n) = (B^F/X^F)R(n^F)`, and `X, X^F > 0`. -/
theorem matsuyama_world_price (hT : MatsuyamaTechnology F G)
    (hW : MatsuyamaWorldStatic F G η γA BA BF X XF p n nF cA cM cAF cMF) (hBA : 0 < BA)
    (hBF : 0 < BF) :
    0 < X ∧ 0 < XF ∧ p = matsuyamaMRT F G BA X n ∧ p = matsuyamaMRT F G BF XF nF := by
  have hn := Ioo_subset_Icc_self hW.interior
  have hnF := Ioo_subset_Icc_self hW.interiorF
  have hd := hT.F_deriv_pos n hn
  have hdF := hT.F_deriv_pos nF hnF
  have hg := hT.G_deriv_pos _ (matsuyama_one_sub_mem hn)
  have hgF := hT.G_deriv_pos _ (matsuyama_one_sub_mem hnF)
  have hp := hW.price_pos
  have hX : 0 < X := by
    have h1 : 0 < p * X * deriv F n := by rw [← hW.wage]; positivity
    have h2 : 0 < p * X := pos_of_mul_pos_left h1 hd.le
    exact pos_of_mul_pos_right h2 hp.le
  have hXF : 0 < XF := by
    have h1 : 0 < p * XF * deriv F nF := by rw [← hW.wageF]; positivity
    have h2 : 0 < p * XF := pos_of_mul_pos_left h1 hdF.le
    exact pos_of_mul_pos_right h2 hp.le
  refine ⟨hX, hXF, ?_, ?_⟩
  · unfold matsuyamaMRT matsuyamaR
    rw [div_mul_div_comm, hW.wage]; field_simp
  · unfold matsuyamaMRT matsuyamaR
    rw [div_mul_div_comm, hW.wageF]; field_simp

/-- Acemoglu, Exercise 20.20 (2), MS p. 848: **the printed equilibrium condition**
`X F'(n)/(B^AG'(1−n)) = X^F F'(n^F)/(B^FG'(1−n^F))` (both equal `1/p`). -/
theorem exercise_20_20_2_equation (hT : MatsuyamaTechnology F G)
    (hW : MatsuyamaWorldStatic F G η γA BA BF X XF p n nF cA cM cAF cMF) (hBA : 0 < BA)
    (hBF : 0 < BF) :
    X * deriv F n / (BA * deriv G (1 - n)) = XF * deriv F nF / (BF * deriv G (1 - nF)) := by
  have hg := hT.G_deriv_pos _ (matsuyama_one_sub_mem (Ioo_subset_Icc_self hW.interior))
  have hgF := hT.G_deriv_pos _ (matsuyama_one_sub_mem (Ioo_subset_Icc_self hW.interiorF))
  have hp := hW.price_pos
  rw [hW.wage, hW.wageF]
  have hd := hT.F_deriv_pos n (Ioo_subset_Icc_self hW.interior)
  have hdF := hT.F_deriv_pos nF (Ioo_subset_Icc_self hW.interiorF)
  obtain ⟨hX, hXF, _, _⟩ := matsuyama_world_price hT hW hBA hBF
  field_simp

/-- Acemoglu, Exercise 20.20, MS p. 848: **world market clearing** reduces to
`B^Aφ(n) + B^Fφ(n^F) = 2γ^A` (Gorman aggregation of the Stone–Geary demands (20.77)). -/
theorem matsuyama_world_clearing (hT : MatsuyamaTechnology F G)
    (hW : MatsuyamaWorldStatic F G η γA BA BF X XF p n nF cA cM cAF cMF) (hη : 0 < η) :
    BA * matsuyamaPhi F G η n + BF * matsuyamaPhi F G η nF = 2 * γA := by
  have hp := hW.price_pos
  have hfoc : cA = γA + η * p * cM := by
    obtain ⟨ha, hm, hb, _⟩ := hW.household
    exact ((equation_20_77 hη hp (by nlinarith)).mp hW.household).1
  have hfocF : cAF = γA + η * p * cMF := by
    obtain ⟨ha, hm, hb, _⟩ := hW.householdF
    exact ((equation_20_77 hη hp (by nlinarith)).mp hW.householdF).1
  have hd := (hT.F_deriv_pos n (Ioo_subset_Icc_self hW.interior)).ne'
  have hdF := (hT.F_deriv_pos nF (Ioo_subset_Icc_self hW.interiorF)).ne'
  have k1 : BA * (η * deriv G (1 - n) * F n / deriv F n) = η * p * (X * F n) := by
    rw [show BA * (η * deriv G (1 - n) * F n / deriv F n) =
      η * (BA * deriv G (1 - n)) * F n / deriv F n by ring, hW.wage]
    field_simp
  have k2 : BF * (η * deriv G (1 - nF) * F nF / deriv F nF) = η * p * (XF * F nF) := by
    rw [show BF * (η * deriv G (1 - nF) * F nF / deriv F nF) =
      η * (BF * deriv G (1 - nF)) * F nF / deriv F nF by ring, hW.wageF]
    field_simp
  unfold matsuyamaPhi
  have hcl := hW.clearA
  have hcm := hW.clearM
  rw [hfoc, hfocF] at hcl
  have : η * p * cM + η * p * cMF = η * p * (X * F n) + η * p * (XF * F nF) := by
    rw [← mul_add, ← mul_add, hcm]
  nlinarith

/-- Acemoglu, Exercise 20.20 (2), MS p. 848: if `X/B^A < X^F/B^F`, home's manufacturing share is
below the foreign one, `n < n^F`. -/
theorem matsuyama_world_n_lt_nF (hT : MatsuyamaTechnology F G)
    (hW : MatsuyamaWorldStatic F G η γA BA BF X XF p n nF cA cM cAF cMF) (hBA : 0 < BA)
    (hBF : 0 < BF) (hca : X / BA < XF / BF) : n < nF := by
  obtain ⟨hX, hXF, hp1, hp2⟩ := matsuyama_world_price hT hW hBA hBF
  by_contra hle
  push Not at hle
  have hn := Ioo_subset_Icc_self hW.interior
  have hnF := Ioo_subset_Icc_self hW.interiorF
  have hR := (matsuyama_R_strictMono hT).monotoneOn hnF hn hle
  have hRF := matsuyama_R_pos hT hnF
  have hlt := (exercise_20_20_1 hT hBA hBF hX hXF).mpr hca nF hnF
  unfold matsuyamaMRT at hp1 hp2 hlt
  have : BA / X * matsuyamaR F G nF ≤ BA / X * matsuyamaR F G n :=
    mul_le_mul_of_nonneg_left hR (by positivity)
  linarith

/-- Two world equilibria (same `B^A, B^F, γ^A, η`) move the two shares in opposite directions: if
`n₁ ≤ n₂` then `n^F₂ ≤ n^F₁` (from `B^Aφ(n) + B^Fφ(n^F) = 2γ^A`). -/
theorem matsuyama_world_opposite (hT : MatsuyamaTechnology F G) (hη : 0 < η) (hBA : 0 < BA)
    (hBF : 0 < BF) {X₁ XF₁ p₁ n₁ nF₁ cA₁ cM₁ cAF₁ cMF₁ X₂ XF₂ p₂ n₂ nF₂ cA₂ cM₂ cAF₂ cMF₂ : ℝ}
    (hW₁ : MatsuyamaWorldStatic F G η γA BA BF X₁ XF₁ p₁ n₁ nF₁ cA₁ cM₁ cAF₁ cMF₁)
    (hW₂ : MatsuyamaWorldStatic F G η γA BA BF X₂ XF₂ p₂ n₂ nF₂ cA₂ cM₂ cAF₂ cMF₂) :
    (n₁ ≤ n₂ → nF₂ ≤ nF₁) ∧ (nF₂ ≤ nF₁ → n₁ ≤ n₂) := by
  have c1 := matsuyama_world_clearing hT hW₁ hη
  have c2 := matsuyama_world_clearing hT hW₂ hη
  have hphi := matsuyama_phi_strictAnti hT hη
  have m1 := Ioo_subset_Icc_self hW₁.interior
  have m2 := Ioo_subset_Icc_self hW₂.interior
  have mF1 := Ioo_subset_Icc_self hW₁.interiorF
  have mF2 := Ioo_subset_Icc_self hW₂.interiorF
  constructor
  · intro hle
    by_contra hlt
    push Not at hlt
    have a1 := hphi.antitoneOn m1 m2 hle
    have a2 := hphi mF1 mF2 hlt
    have := mul_le_mul_of_nonneg_left a1 hBA.le
    have := mul_lt_mul_of_pos_left a2 hBF
    linarith
  · intro hle
    by_contra hlt
    push Not at hlt
    have a1 := hphi.antitoneOn mF2 mF1 hle
    have a2 := hphi m2 m1 hlt
    have := mul_le_mul_of_nonneg_left a1 hBF.le
    have := mul_lt_mul_of_pos_left a2 hBA
    linarith

/-- Acemoglu, Exercise 20.20 (2), MS p. 848, **corrected**: suppose (20.76) holds in both
countries and home's autarky relative price of manufactures, `(B^A/X)R(n*)` with
`n* = φ⁻¹(γ^A/B^A)`, exceeds the foreign autarky price `(B^F/X^F)R(n^{F*})`. Then in a
free-trade equilibrium home's manufacturing share is strictly below its closed-economy value,
`n < n*`, and the foreign share is strictly above its own, `n^F > n^{F*}`. -/
theorem exercise_20_20_2 (hT : MatsuyamaTechnology F G) (hη : 0 < η) (hγ : 0 < γA)
    (hA : γA < BA * G 1) (hF : γA < BF * G 1)
    (hW : MatsuyamaWorldStatic F G η γA BA BF X XF p n nF cA cM cAF cMF)
    (haut : matsuyamaMRT F G BF XF (matsuyamaNstar F G η γA BF) <
      matsuyamaMRT F G BA X (matsuyamaNstar F G η γA BA)) :
    n < matsuyamaNstar F G η γA BA ∧ matsuyamaNstar F G η γA BF < nF := by
  obtain ⟨hBA, _, _⟩ := matsuyama_ratio_bounds hT hγ hA
  obtain ⟨hBF, _, _⟩ := matsuyama_ratio_bounds hT hγ hF
  obtain ⟨hX, hXF, hp1, hp2⟩ := matsuyama_world_price hT hW hBA hBF
  obtain ⟨hsA, hφA⟩ := matsuyama_nstar_spec hT hη hγ hA
  obtain ⟨hsF, hφF⟩ := matsuyama_nstar_spec hT hη hγ hF
  set nA := matsuyamaNstar F G η γA BA
  set nB := matsuyamaNstar F G η γA BF
  have hcl := matsuyama_world_clearing hT hW hη
  have hsum : BA * matsuyamaPhi F G η nA + BF * matsuyamaPhi F G η nB = 2 * γA := by
    rw [hφA, hφF]; field_simp; ring
  have hphi := matsuyama_phi_strictAnti hT hη
  have hn := Ioo_subset_Icc_self hW.interior
  have hnF := Ioo_subset_Icc_self hW.interiorF
  have mA := Ioo_subset_Icc_self hsA
  have mB := Ioo_subset_Icc_self hsF
  have hR := matsuyama_R_strictMono hT
  -- the key implication: `n ≥ n*` forces `n^F ≤ n^{F*}`, and then the prices cannot be equal
  have himp : nA ≤ n → nF ≤ nB → False := by
    intro h1 h2
    have e1 : matsuyamaMRT F G BA X nA ≤ matsuyamaMRT F G BA X n := by
      unfold matsuyamaMRT
      exact mul_le_mul_of_nonneg_left (hR.monotoneOn mA hn h1) (by positivity)
    have e2 : matsuyamaMRT F G BF XF nF ≤ matsuyamaMRT F G BF XF nB := by
      unfold matsuyamaMRT
      exact mul_le_mul_of_nonneg_left (hR.monotoneOn hnF mB h2) (by positivity)
    linarith
  constructor
  · by_contra hle
    push Not at hle
    refine himp hle ?_
    by_contra hlt
    push Not at hlt
    have a1 := hphi.antitoneOn mA hn hle
    have a2 := hphi mB hnF hlt
    have := mul_le_mul_of_nonneg_left a1 hBA.le
    have := mul_lt_mul_of_pos_left a2 hBF
    linarith
  · by_contra hle
    push Not at hle
    refine himp ?_ hle
    by_contra hlt
    push Not at hlt
    have a1 := hphi.antitoneOn hnF mB hle
    have a2 := hphi hn mA hlt
    have := mul_le_mul_of_nonneg_left a1 hBF.le
    have := mul_lt_mul_of_pos_left a2 hBA
    linarith

/-- Acemoglu, Exercise 20.20 (2), MS p. 848: a sufficient condition in the book's terms. If
`X/B^A < X^F/B^F` and moreover `B^F ≤ B^A`, home's autarky price of manufactures exceeds the
foreign one, so `n < n*` and `n^F > n^{F*}`. -/
theorem exercise_20_20_2_of_le (hT : MatsuyamaTechnology F G) (hη : 0 < η) (hγ : 0 < γA)
    (hA : γA < BA * G 1) (hF : γA < BF * G 1)
    (hW : MatsuyamaWorldStatic F G η γA BA BF X XF p n nF cA cM cAF cMF)
    (hca : X / BA < XF / BF) (hle : BF ≤ BA) :
    n < matsuyamaNstar F G η γA BA ∧ matsuyamaNstar F G η γA BF < nF := by
  obtain ⟨hBA, _, _⟩ := matsuyama_ratio_bounds hT hγ hA
  obtain ⟨hBF, _, _⟩ := matsuyama_ratio_bounds hT hγ hF
  obtain ⟨hX, hXF, _, _⟩ := matsuyama_world_price hT hW hBA hBF
  have mA := Ioo_subset_Icc_self (matsuyama_nstar_spec hT hη hγ hA).1
  have mB := Ioo_subset_Icc_self (matsuyama_nstar_spec hT hη hγ hF).1
  have hns : matsuyamaNstar F G η γA BF ≤ matsuyamaNstar F G η γA BA :=
    (matsuyama_nstar_strictMono hT hη hγ).monotoneOn hF hA hle
  refine exercise_20_20_2 hT hη hγ hA hF hW ?_
  have h1 : matsuyamaMRT F G BF XF (matsuyamaNstar F G η γA BF) ≤
      matsuyamaMRT F G BF XF (matsuyamaNstar F G η γA BA) := by
    unfold matsuyamaMRT
    exact mul_le_mul_of_nonneg_left ((matsuyama_R_strictMono hT).monotoneOn mB mA hns)
      (by positivity)
  exact lt_of_le_of_lt h1 ((exercise_20_20_1 hT hBA hBF hX hXF).mpr hca _ mA)

/-- The concrete technology of `matsuyama_example_technology`, as a function. -/
noncomputable def matsuyamaExampleF : ℝ → ℝ := fun y => y - y ^ 2 / 4

/-- The two-country instance of `exercise_20_20_2_printed_false`: `F = G = x − x²/4`, `η = 1`,
`γ^A = 99/224`, `B^A = X = 1`, `B^F = 4455/3136`, `X^F = 891/560`, `p = 5/7`, `n = 1/4`,
`n^F = 1/3`, consumptions equal to the autarky outputs. -/
theorem matsuyama_example_world_static :
    MatsuyamaWorldStatic matsuyamaExampleF matsuyamaExampleF 1 (99 / 224) 1
      (4455 / 3136) 1 (891 / 560) (5 / 7) (1 / 4) (1 / 3) (39 / 64) (15 / 64)
      (4455 / 3136 * (5 / 9)) (891 / 560 * (11 / 36)) := by
  have hd : deriv matsuyamaExampleF = fun x => 1 - x / 2 := matsuyama_example_deriv
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hd]; norm_num
  · rw [hd]; norm_num
  · refine (equation_20_77 one_pos (by norm_num) ?_).mpr ⟨?_, ?_⟩ <;>
      norm_num [matsuyamaExampleF]
  · refine (equation_20_77 one_pos (by norm_num) ?_).mpr ⟨?_, ?_⟩ <;>
      norm_num [matsuyamaExampleF]
  · simp only [matsuyamaExampleF]; norm_num
  · simp only [matsuyamaExampleF]; norm_num

/-- Acemoglu, Exercise 20.20 (2), MS p. 848: **the printed claim is false**. It asserts that
whenever (20.76) holds in both countries and `X(0)/B^A < X^F(0)/B^F`, every interior free-trade
equilibrium has `n*(0) < n*`. Counterexample: `F = G = x − x²/4`, `η = 1`, `γ^A = 99/224`,
`B^A = X = 1`, `B^F = 4455/3136`, `X^F = (28/25)B^F = 891/560` (so `X/B^A = 1 < 28/25`). The
autarky allocations `n* = 1/4`, `n^{F*} = 1/3` have the same autarky price `p = 5/7`, so they are a
free-trade equilibrium, with `n*(0) = n*`. -/
theorem exercise_20_20_2_printed_false :
    ¬ ∀ (F G : ℝ → ℝ) (η γA BA BF X XF p n nF cA cM cAF cMF : ℝ), MatsuyamaTechnology F G →
      0 < η → 0 < γA → γA < BA * G 1 → γA < BF * G 1 → 0 < X → 0 < XF → X / BA < XF / BF →
      MatsuyamaWorldStatic F G η γA BA BF X XF p n nF cA cM cAF cMF →
      n < matsuyamaNstar F G η γA BA := by
  intro h
  have hT : MatsuyamaTechnology matsuyamaExampleF matsuyamaExampleF :=
    matsuyama_example_technology
  have hd : deriv matsuyamaExampleF = fun x => 1 - x / 2 := matsuyama_example_deriv
  have hW := matsuyama_example_world_static
  have hlt := h matsuyamaExampleF matsuyamaExampleF 1 (99 / 224) 1 (4455 / 3136) 1 (891 / 560)
    (5 / 7) (1 / 4) (1 / 3) (39 / 64) (15 / 64) (4455 / 3136 * (5 / 9)) (891 / 560 * (11 / 36))
    hT one_pos (by norm_num) (by simp only [matsuyamaExampleF]; norm_num)
    (by simp only [matsuyamaExampleF]; norm_num) one_pos (by norm_num) (by norm_num) hW
  have hφ : matsuyamaPhi matsuyamaExampleF matsuyamaExampleF 1 (1 / 4) = 99 / 224 / 1 := by
    unfold matsuyamaPhi; rw [hd]; simp only [matsuyamaExampleF]; norm_num
  have heq := matsuyama_nstar_unique hT one_pos (by norm_num)
    (by simp only [matsuyamaExampleF]; norm_num) ⟨by norm_num, by norm_num⟩ hφ
  rw [← heq] at hlt
  exact lt_irrefl _ hlt

end MatsuyamaOpenStatic

section MatsuyamaOpenDynamics

variable {F G : ℝ → ℝ}

/-- A barrier lemma: if `f(0) < 1` and `f' < 0` wherever `f < 1` (on `[0, ∞)`), then `f < 1` on
`[0, ∞)` and `f` is strictly decreasing there. -/
theorem matsuyama_barrier {f f' : ℝ → ℝ} (h0 : f 0 < 1)
    (hd : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t) (hneg : ∀ t, 0 ≤ t → f t < 1 → f' t < 0) :
    (∀ t, 0 ≤ t → f t < 1) ∧ StrictAntiOn f (Ici 0) := by
  have hcont : ContinuousOn f (Ici 0) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hlt : ∀ t, 0 ≤ t → f t < 1 := by
    intro t0 ht0
    by_contra hge
    push Not at hge
    set T := Icc 0 t0 ∩ f ⁻¹' Ici 1 with hTd
    have hTc : IsClosed T :=
      (hcont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hTne : T.Nonempty := ⟨t0, ⟨ht0, le_rfl⟩, hge⟩
    have hTb : BddBelow T := ⟨0, fun x hx => hx.1.1⟩
    have hs : sInf T ∈ T := hTc.csInf_mem hTne hTb
    set s := sInf T
    have hfs : 1 ≤ f s := hs.2
    have hs0 : 0 < s := by
      refine lt_of_le_of_ne hs.1.1 fun h => ?_
      rw [← h] at hfs
      linarith
    have hbelow : ∀ u, 0 ≤ u → u < s → f u < 1 := by
      intro u hu hus
      by_contra h
      push Not at h
      have : s ≤ u := csInf_le hTb ⟨⟨hu, by linarith [hs.1.2]⟩, h⟩
      linarith
    have hanti : StrictAntiOn f (Icc 0 s) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 s) (hcont.mono Icc_subset_Ici_self) ?_
      intro x hx
      rw [interior_Icc] at hx
      rw [(hd x hx.1.le).deriv]
      exact hneg x hx.1.le (hbelow x hx.1.le hx.2)
    have := hanti ⟨le_rfl, hs0.le⟩ ⟨hs0.le, le_rfl⟩ hs0
    linarith
  refine ⟨hlt, strictAntiOn_of_deriv_neg (convex_Ici 0) hcont ?_⟩
  intro x hx
  rw [interior_Ici] at hx
  rw [(hd x (le_of_lt hx)).deriv]
  exact hneg x (le_of_lt hx) (hlt x (le_of_lt hx))

/-- Acemoglu, Exercise 20.20 (3), MS p. 848: **an interior world equilibrium path**. Learning by
doing in each country without international spillovers, `Ẋ = δXF(n)`, `Ẋ^F = δX^FF(n^F)`, and an
interior free-trade equilibrium at every date `t ≥ 0`. -/
structure MatsuyamaWorldPath (F G : ℝ → ℝ) (η γA BA BF δ X0 XF0 : ℝ)
    (X XF p n nF cA cM cAF cMF : ℝ → ℝ) : Prop where
  init : X 0 = X0
  initF : XF 0 = XF0
  learning : ∀ t, 0 ≤ t → HasDerivAt X (δ * (X t * F (n t))) t
  learningF : ∀ t, 0 ≤ t → HasDerivAt XF (δ * (XF t * F (nF t))) t
  static : ∀ t, 0 ≤ t → MatsuyamaWorldStatic F G η γA BA BF (X t) (XF t) (p t) (n t) (nF t)
    (cA t) (cM t) (cAF t) (cMF t)

variable {η γA BA BF δ X0 XF0 : ℝ} {X XF p n nF cA cM cAF cMF : ℝ → ℝ}

/-- Acemoglu, Exercise 20.20 (3), MS p. 848: **deindustrialisation**. If home starts with the
comparative advantage in agriculture, `X(0)/B^A < X^F(0)/B^F`, then along any interior world
equilibrium path (with `η, δ, B^A, B^F > 0`): home stays less industrialised (`n < n^F`), home's
relative productivity `(X/B^A)/(X^F/B^F)` falls strictly (the foreign country, with more
manufacturing, learns faster), home's manufacturing share `n(t)` falls strictly and the foreign
share `n^F(t)` rises strictly. -/
theorem exercise_20_20_3 (hT : MatsuyamaTechnology F G) (hη : 0 < η) (hδ : 0 < δ)
    (hBA : 0 < BA) (hBF : 0 < BF)
    (hP : MatsuyamaWorldPath F G η γA BA BF δ X0 XF0 X XF p n nF cA cM cAF cMF)
    (hca : X0 / BA < XF0 / BF) :
    (∀ t, 0 ≤ t → X t / BA < XF t / BF ∧ n t < nF t) ∧
      StrictAntiOn (fun t => X t * BF / (XF t * BA)) (Ici 0) ∧
      StrictAntiOn n (Ici 0) ∧ StrictMonoOn nF (Ici 0) := by
  have hpos : ∀ t, 0 ≤ t → 0 < X t ∧ 0 < XF t := fun t ht =>
    ⟨(matsuyama_world_price hT (hP.static t ht) hBA hBF).1,
      (matsuyama_world_price hT (hP.static t ht) hBA hBF).2.1⟩
  have hiff : ∀ t, 0 ≤ t → (X t * BF / (XF t * BA) < 1 ↔ X t / BA < XF t / BF) := by
    intro t ht
    obtain ⟨hX, hXF⟩ := hpos t ht
    rw [div_lt_one (by positivity), div_lt_div_iff₀ hBA hBF]
  set f : ℝ → ℝ := fun t => X t * BF / (XF t * BA) with hfd
  have hderiv : ∀ t, 0 ≤ t → HasDerivAt f (f t * (δ * (F (n t) - F (nF t)))) t := by
    intro t ht
    obtain ⟨hX, hXF⟩ := hpos t ht
    have h := ((hP.learning t ht).mul_const BF).div ((hP.learningF t ht).mul_const BA)
      (by positivity)
    convert h using 1
    simp only [hfd]
    field_simp
  have h0 : f 0 < 1 := by
    simp only [hfd]
    rw [hiff 0 le_rfl, hP.init, hP.initF]; exact hca
  have hneg : ∀ t, 0 ≤ t → f t < 1 → f t * (δ * (F (n t) - F (nF t))) < 0 := by
    intro t ht hft
    obtain ⟨hX, hXF⟩ := hpos t ht
    have hlt := matsuyama_world_n_lt_nF hT (hP.static t ht) hBA hBF ((hiff t ht).mp hft)
    have hF := matsuyama_F_strictMono hT (Ioo_subset_Icc_self (hP.static t ht).interior)
      (Ioo_subset_Icc_self (hP.static t ht).interiorF) hlt
    have hfpos : 0 < f t := by simp only [hfd]; positivity
    have : δ * (F (n t) - F (nF t)) < 0 := mul_neg_of_pos_of_neg hδ (by linarith)
    exact mul_neg_of_pos_of_neg hfpos this
  obtain ⟨hlt1, hanti⟩ := matsuyama_barrier h0 hderiv hneg
  have hca_t : ∀ t, 0 ≤ t → X t / BA < XF t / BF := fun t ht => (hiff t ht).mp (hlt1 t ht)
  -- `f = R(n)/R(n^F)` at every date
  have hfR : ∀ t, 0 ≤ t → f t = matsuyamaR F G (n t) / matsuyamaR F G (nF t) := by
    intro t ht
    obtain ⟨hX, hXF, hp1, hp2⟩ := matsuyama_world_price hT (hP.static t ht) hBA hBF
    have hR := matsuyama_R_pos hT (Ioo_subset_Icc_self (hP.static t ht).interior)
    have hRF := matsuyama_R_pos hT (Ioo_subset_Icc_self (hP.static t ht).interiorF)
    unfold matsuyamaMRT at hp1 hp2
    simp only [hfd]
    rw [div_eq_div_iff (by positivity) hRF.ne']
    have h12 := hp1.symm.trans hp2
    field_simp at h12
    linarith
  -- if `n` weakly rises and `n^F` weakly falls between two dates, `f` weakly rises
  have hfmono : ∀ t₁ t₂, 0 ≤ t₁ → 0 ≤ t₂ → n t₁ ≤ n t₂ → nF t₂ ≤ nF t₁ → f t₁ ≤ f t₂ := by
    intro t₁ t₂ h1 h2 hn hnF
    have m1 := Ioo_subset_Icc_self (hP.static t₁ h1).interior
    have m2 := Ioo_subset_Icc_self (hP.static t₂ h2).interior
    have mF1 := Ioo_subset_Icc_self (hP.static t₁ h1).interiorF
    have mF2 := Ioo_subset_Icc_self (hP.static t₂ h2).interiorF
    have hR := matsuyama_R_strictMono hT
    rw [hfR t₁ h1, hfR t₂ h2]
    exact div_le_div₀ (matsuyama_R_pos hT m2).le (hR.monotoneOn m1 m2 hn)
      (matsuyama_R_pos hT mF2) (hR.monotoneOn mF2 mF1 hnF)
  refine ⟨fun t ht => ⟨hca_t t ht, matsuyama_world_n_lt_nF hT (hP.static t ht) hBA hBF
    (hca_t t ht)⟩, hanti, ?_, ?_⟩
  · intro t₁ h1 t₂ h2 hlt
    by_contra hle
    push Not at hle
    have hop := (matsuyama_world_opposite hT hη hBA hBF (hP.static t₁ h1)
      (hP.static t₂ h2)).1 hle
    have := hfmono t₁ t₂ h1 h2 hle hop
    have := hanti h1 h2 hlt
    linarith
  · intro t₁ h1 t₂ h2 hlt
    by_contra hle
    push Not at hle
    have hop := (matsuyama_world_opposite hT hη hBA hBF (hP.static t₁ h1)
      (hP.static t₂ h2)).2 hle
    have := hfmono t₁ t₂ h1 h2 hop hle
    have := hanti h1 h2 hlt
    linarith

/-- Acemoglu, Exercise 20.20 (2)–(3), MS p. 848: with `X(0)/B^A < X^F(0)/B^F`, `B^F ≤ B^A` and
(20.76) in both countries, home's manufacturing share stays strictly below its closed-economy
value `n*` at every date of an interior world equilibrium path. -/
theorem exercise_20_20_3_below_closed (hT : MatsuyamaTechnology F G) (hη : 0 < η) (hδ : 0 < δ)
    (hγ : 0 < γA) (hA : γA < BA * G 1) (hF : γA < BF * G 1)
    (hP : MatsuyamaWorldPath F G η γA BA BF δ X0 XF0 X XF p n nF cA cM cAF cMF)
    (hca : X0 / BA < XF0 / BF) (hle : BF ≤ BA) {t : ℝ} (ht : 0 ≤ t) :
    n t < matsuyamaNstar F G η γA BA := by
  obtain ⟨hBA, _, _⟩ := matsuyama_ratio_bounds hT hγ hA
  obtain ⟨hBF, _, _⟩ := matsuyama_ratio_bounds hT hγ hF
  have h0 := (exercise_20_20_2_of_le hT hη hγ hA hF (hP.static 0 le_rfl)
    (by rw [hP.init, hP.initF]; exact hca) hle).1
  obtain ⟨_, _, hanti, _⟩ := exercise_20_20_3 hT hη hδ hBA hBF hP hca
  have := hanti.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  linarith

/-- Non-vacuity of `MatsuyamaWorldPath` together with the comparative-advantage hypothesis
`X(0)/B^A < X^F(0)/B^F`: without learning (`δ = 0`) the constant free-trade equilibrium of
`matsuyama_example_world_static` is a world equilibrium path. This instance only shows the
bundle is consistent; it does not exercise the conclusion of `exercise_20_20_3`, since with
`δ = 0` that theorem's hypothesis `0 < δ` fails. For `δ > 0` no path is constructed: along an
interior path the shares solve a nonlinear autonomous ODE (`n` and `n^F` move in opposite
directions, so `F(n) − F(n^F)` is never constant), strict concavity of `F, G` on `[0,1]` rules
out linear technologies, and a closed form would need `F, G` solving further functional
equations; see the notes. -/
theorem exercise_20_20_3_instance :
    MatsuyamaWorldPath matsuyamaExampleF matsuyamaExampleF 1 (99 / 224) 1 (4455 / 3136) 0 1
      (891 / 560) (fun _ => 1) (fun _ => 891 / 560) (fun _ => 5 / 7) (fun _ => 1 / 4)
      (fun _ => 1 / 3) (fun _ => 39 / 64) (fun _ => 15 / 64) (fun _ => 4455 / 3136 * (5 / 9))
      (fun _ => 891 / 560 * (11 / 36)) ∧ (1 : ℝ) / 1 < 891 / 560 / (4455 / 3136) := by
  refine ⟨⟨rfl, rfl, fun t _ => ?_, fun t _ => ?_, fun _ _ => matsuyama_example_world_static⟩,
    by norm_num⟩
  · simpa using hasDerivAt_const t (1 : ℝ)
  · simpa using hasDerivAt_const t (891 / 560 : ℝ)

end MatsuyamaOpenDynamics

end Acemoglu.StructuralChange
