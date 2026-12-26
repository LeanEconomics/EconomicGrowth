/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import AcemogluNeoclassicalGrowth.Household

/-! # Agricultural productivity and industrialisation: Matsuyama's closed economy

Acemoglu, *Introduction to Modern Economic Growth*, §20.3 (MS pp. 835–841), (20.71)–(20.79),
Proposition 20.12 and Exercise 20.18 (MS p. 847).

* The technology assumptions on `F` and `G` (`MatsuyamaTechnology`): continuously
  differentiable, strictly concave on `[0,1]`, `F(0) = G(0) = 0`, positive derivatives; a
  concrete instance `matsuyama_example_technology` (`F = G = x − x²/4`).
* (20.77), the static household problem: for the printed per-period utility
  `(c^A − γ^A)^η c^M` the choice `c^A = γ^A + ηpc^M` with the budget binding is **the** maximiser
  (`equation_20_77`, both directions); Engel's law (income elasticity of food below one, of
  manufactures above one) (`matsuyama_income_elasticities`). As printed, (20.71) is linear in the
  Cobb–Douglas aggregate, so indirect utility is `C(p)(I − γ^A)^{1+η}`, strictly convex in
  spending (`matsuyama_printed_indirect_utility`, `matsuyama_printed_indirect_convex`).
* The function `φ(n) = G(1−n) − ηG'(1−n)F(n)/F'(n)` (`matsuyamaPhi`) is strictly decreasing
  (`matsuyama_phi_strictAnti`), `φ(0) = G(1)`, `φ(1) < 0` (`matsuyama_phi_zero`,
  `matsuyama_phi_one_neg`); under (20.76) the equation `φ(n) = γ^A/B^A` has a unique root
  `n* ∈ (0,1)` (`matsuyama_phi_eq_unique`, `matsuyamaNstar`, `equation_20_79`).
* (20.75), (20.78): in any equilibrium `B^AG'(1−n) = pXF'(n)` and `φ(n(t)) = γ^A/B^A`
  (`equation_20_75`, `equation_20_78`).
* Proposition 20.12 (`proposition_20_12`): the equilibrium exists and is unique, `n(t) ≡ n*`,
  `X`, `Y^M = c^M` grow at `δF(n*)`, and `n*` and `δF(n*)` are strictly increasing in `B^A`.
* Exercise 20.18: constant food output and its closed form (`exercise_20_18_1`), strictly
  increasing in `B^A` (`exercise_20_18_2`); `p` falls at rate `δF(n*)`, and in units of the
  manufactured good agricultural expenditure and aggregate output both grow at `δF(n*)`
  (`exercise_20_18_3`). In the text's numeraire (the agricultural good) agricultural expenditure
  is constant, so the text's remark that it increases (p. 841) holds only in manufacturing units
  (`matsuyama_agri_expenditure_printed_false`).
-/

namespace Acemoglu.StructuralChange

open Set

section MatsuyamaTechnologySection

/-- Acemoglu, (20.72)–(20.73), MS p. 837: the assumptions on the sectoral production functions
`Y^M = XF(L^M)` and `Y^A = B^AG(L^A)`: `F` and `G` are continuously differentiable and strictly
concave (on the relevant range `[0,1]` of labour inputs), `F(0) = G(0) = 0`, `F' > 0`,
`G' > 0`. -/
structure MatsuyamaTechnology (F G : ℝ → ℝ) : Prop where
  F_contDiff : ContDiff ℝ 1 F
  G_contDiff : ContDiff ℝ 1 G
  F_concave : StrictConcaveOn ℝ (Icc 0 1) F
  G_concave : StrictConcaveOn ℝ (Icc 0 1) G
  F_zero : F 0 = 0
  G_zero : G 0 = 0
  F_deriv_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv F x
  G_deriv_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv G x

variable {F G : ℝ → ℝ}

theorem matsuyama_F_differentiable (hT : MatsuyamaTechnology F G) : Differentiable ℝ F :=
  hT.F_contDiff.differentiable one_ne_zero

theorem matsuyama_G_differentiable (hT : MatsuyamaTechnology F G) : Differentiable ℝ G :=
  hT.G_contDiff.differentiable one_ne_zero

theorem matsuyama_F_deriv_anti (hT : MatsuyamaTechnology F G) :
    StrictAntiOn (deriv F) (Icc 0 1) :=
  hT.F_concave.strictAntiOn_deriv fun x _ => (matsuyama_F_differentiable hT) x

theorem matsuyama_G_deriv_anti (hT : MatsuyamaTechnology F G) :
    StrictAntiOn (deriv G) (Icc 0 1) :=
  hT.G_concave.strictAntiOn_deriv fun x _ => (matsuyama_G_differentiable hT) x

theorem matsuyama_F_strictMono (hT : MatsuyamaTechnology F G) : StrictMonoOn F (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) (matsuyama_F_differentiable hT).continuous.continuousOn
    fun x hx => hT.F_deriv_pos x (interior_subset hx)

theorem matsuyama_G_strictMono (hT : MatsuyamaTechnology F G) : StrictMonoOn G (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) (matsuyama_G_differentiable hT).continuous.continuousOn
    fun x hx => hT.G_deriv_pos x (interior_subset hx)

theorem matsuyama_F_pos (hT : MatsuyamaTechnology F G) {x : ℝ} (hx : x ∈ Ioc 0 1) : 0 < F x := by
  have h := matsuyama_F_strictMono hT ⟨le_rfl, zero_le_one⟩ ⟨hx.1.le, hx.2⟩ hx.1
  rwa [hT.F_zero] at h

theorem matsuyama_F_nonneg (hT : MatsuyamaTechnology F G) {x : ℝ} (hx : x ∈ Icc 0 1) :
    0 ≤ F x := by
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, hT.F_zero]
  · exact (matsuyama_F_pos hT ⟨h, hx.2⟩).le

theorem matsuyama_G_pos (hT : MatsuyamaTechnology F G) {x : ℝ} (hx : x ∈ Ioc 0 1) : 0 < G x := by
  have h := matsuyama_G_strictMono hT ⟨le_rfl, zero_le_one⟩ ⟨hx.1.le, hx.2⟩ hx.1
  rwa [hT.G_zero] at h

theorem matsuyama_one_sub_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 1 - x ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- The concrete technology `F(x) = G(x) = x − x²/4` has derivative `1 − x/2`. -/
theorem matsuyama_example_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ => y - y ^ 2 / 4) (1 - x / 2) x := by
  have h := (hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 4)
  convert h using 1
  push_cast
  ring

theorem matsuyama_example_deriv :
    deriv (fun y : ℝ => y - y ^ 2 / 4) = fun x => 1 - x / 2 :=
  funext fun x => (matsuyama_example_hasDerivAt x).deriv

/-- Non-vacuity: `F(x) = G(x) = x − x²/4` satisfies `MatsuyamaTechnology`. -/
theorem matsuyama_example_technology :
    MatsuyamaTechnology (fun y : ℝ => y - y ^ 2 / 4) (fun y : ℝ => y - y ^ 2 / 4) := by
  have hc : ContDiff ℝ 1 (fun y : ℝ => y - y ^ 2 / 4) := by fun_prop
  have hconc : StrictConcaveOn ℝ (Icc 0 1) (fun y : ℝ => y - y ^ 2 / 4) := by
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 1)
      (hc.continuous.continuousOn) ?_
    rw [matsuyama_example_deriv]
    intro a _ b _ hab
    simp only
    linarith
  have hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv (fun y : ℝ => y - y ^ 2 / 4) x := by
    intro x hx
    rw [matsuyama_example_deriv]
    linarith [hx.2]
  exact ⟨hc, hc, hconc, hconc, by norm_num, by norm_num, hpos, hpos⟩

end MatsuyamaTechnologySection

section MatsuyamaHousehold

/-- Acemoglu, (20.71), MS p. 837 (per-period part): the household's choice at one date. Given
the relative price `p` of the manufactured good and income `I` (in units of the agricultural
good), `(a, m) = (c^A, c^M)` is feasible, `a > γ^A`, `m > 0`, `a + pm ≤ I`, and maximises the
printed per-period utility `(c^A − γ^A)^η c^M` over the feasible set. -/
def MatsuyamaHouseholdChoice (η γA p I a m : ℝ) : Prop :=
  γA < a ∧ 0 < m ∧ a + p * m ≤ I ∧
    ∀ a' m', γA < a' → 0 < m' → a' + p * m' ≤ I → (a' - γA) ^ η * m' ≤ (a - γA) ^ η * m

/-- The log of the printed utility: `x^η y = exp(η log x + log y)` for `x, y > 0`. -/
theorem matsuyama_utility_exp {η x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x ^ η * y = Real.exp (η * Real.log x + Real.log y) := by
  rw [Real.rpow_def_of_pos hx, Real.exp_add, Real.exp_log hy, mul_comm (Real.log x)]

/-- The Cobb–Douglas log inequality behind (20.77): with spending `s > 0` above subsistence and
`x + py ≤ s`, `η log x + log y` is at most its value at `x* = ηs/(1+η)`, `y* = s/((1+η)p)`,
strictly so unless `(x, y) = (x*, y*)`. -/
theorem matsuyama_log_le {η p s x y : ℝ} (hη : 0 < η) (hp : 0 < p) (hs : 0 < s) (hx : 0 < x)
    (hy : 0 < y) (hb : x + p * y ≤ s) :
    η * Real.log x + Real.log y ≤
        η * Real.log (η * s / (1 + η)) + Real.log (s / ((1 + η) * p)) ∧
      ((x ≠ η * s / (1 + η) ∨ y ≠ s / ((1 + η) * p)) →
        η * Real.log x + Real.log y <
          η * Real.log (η * s / (1 + η)) + Real.log (s / ((1 + η) * p))) := by
  set x0 := η * s / (1 + η) with hx0d
  set y0 := s / ((1 + η) * p) with hy0d
  have hx0 : 0 < x0 := by positivity
  have hy0 : 0 < y0 := by positivity
  have k1 : Real.log x - Real.log x0 ≤ x / x0 - 1 := by
    rw [← Real.log_div hx.ne' hx0.ne']; exact Real.log_le_sub_one_of_pos (div_pos hx hx0)
  have k2 : Real.log y - Real.log y0 ≤ y / y0 - 1 := by
    rw [← Real.log_div hy.ne' hy0.ne']; exact Real.log_le_sub_one_of_pos (div_pos hy hy0)
  have key : η * (x / x0 - 1) + (y / y0 - 1) ≤ 0 := by
    have e : η * (x / x0 - 1) + (y / y0 - 1) = (1 + η) * ((x + p * y) - s) / s := by
      rw [hx0d, hy0d]; field_simp; ring
    rw [e]
    apply div_nonpos_of_nonpos_of_nonneg _ hs.le
    nlinarith
  have k1' := mul_le_mul_of_nonneg_left k1 hη.le
  refine ⟨by nlinarith, fun hne => ?_⟩
  rcases hne with hne | hne
  · have k1s : Real.log x - Real.log x0 < x / x0 - 1 := by
      rw [← Real.log_div hx.ne' hx0.ne']
      refine Real.log_lt_sub_one_of_pos (div_pos hx hx0) fun h => hne ?_
      rwa [div_eq_one_iff_eq hx0.ne'] at h
    have := mul_lt_mul_of_pos_left k1s hη
    nlinarith
  · have k2s : Real.log y - Real.log y0 < y / y0 - 1 := by
      rw [← Real.log_div hy.ne' hy0.ne']
      refine Real.log_lt_sub_one_of_pos (div_pos hy hy0) fun h => hne ?_
      rwa [div_eq_one_iff_eq hy0.ne'] at h
    nlinarith

/-- Acemoglu, (20.77), MS p. 839: **the intratemporal condition**. With `η > 0`, `p > 0` and
income above subsistence, `I > γ^A`, the bundle `(c^A, c^M)` maximises the printed per-period
utility `(c^A − γ^A)^η c^M` on the budget set if and only if `c^A = γ^A + ηpc^M` and the budget
binds, `c^A + pc^M = I`. (The maximiser is unique; any increasing transform of the utility,
e.g. `η log(c^A − γ^A) + log c^M`, has the same maximiser.) -/
theorem equation_20_77 {η γA p I a m : ℝ} (hη : 0 < η) (hp : 0 < p) (hI : γA < I) :
    MatsuyamaHouseholdChoice η γA p I a m ↔ a = γA + η * p * m ∧ a + p * m = I := by
  set s := I - γA with hsd
  have hs : 0 < s := by rw [hsd]; linarith
  set x0 := η * s / (1 + η) with hx0d
  set y0 := s / ((1 + η) * p) with hy0d
  have hx0 : 0 < x0 := by positivity
  have hy0 : 0 < y0 := by positivity
  have hb0 : x0 + p * y0 = s := by rw [hx0d, hy0d]; field_simp; ring
  -- every feasible bundle is weakly worse than `(γ^A + x0, y0)`, strictly unless equal
  have hbest : ∀ a' m', γA < a' → 0 < m' → a' + p * m' ≤ I →
      (a' - γA) ^ η * m' ≤ x0 ^ η * y0 ∧
        ((a' - γA ≠ x0 ∨ m' ≠ y0) → (a' - γA) ^ η * m' < x0 ^ η * y0) := by
    intro a' m' ha' hm' hb'
    have hx' : 0 < a' - γA := by linarith
    obtain ⟨h1, h2⟩ := matsuyama_log_le hη hp hs hx' hm' (by rw [hsd]; linarith)
    rw [matsuyama_utility_exp hx' hm', matsuyama_utility_exp hx0 hy0]
    exact ⟨Real.exp_le_exp.mpr h1, fun h => Real.exp_lt_exp.mpr (h2 h)⟩
  constructor
  · rintro ⟨ha, hm, hb, hmax⟩
    have hge := hmax (γA + x0) y0 (by linarith) hy0 (by linarith)
    simp only [add_sub_cancel_left] at hge
    have heq : a - γA = x0 ∧ m = y0 := by
      by_contra hne
      rw [not_and_or] at hne
      have := (hbest a m ha hm hb).2 hne
      linarith
    obtain ⟨h1, h2⟩ := heq
    refine ⟨?_, ?_⟩
    · have : x0 = η * p * y0 := by rw [hx0d, hy0d]; field_simp
      rw [h2]; linarith
    · rw [h2]; linarith
  · rintro ⟨hfoc, hbud⟩
    have hm : 0 < m := by
      by_contra h
      push Not at h
      have h1 := mul_nonpos_of_nonneg_of_nonpos (mul_pos hη hp).le h
      have h2 := mul_nonpos_of_nonneg_of_nonpos hp.le h
      linarith
    have hm0 : m = y0 := by
      rw [hy0d, eq_div_iff (by positivity)]
      have : s = (1 + η) * p * m := by rw [hsd]; linarith
      rw [this]; ring
    have ha0 : a - γA = x0 := by
      rw [hfoc, hm0, hx0d, hy0d]; field_simp; ring
    refine ⟨by nlinarith [mul_pos (mul_pos hη hp) hm], hm, hbud.le, fun a' m' ha' hm' hb' => ?_⟩
    rw [ha0, hm0]
    exact (hbest a' m' ha' hm' hb').1

/-- Acemoglu, (20.71), MS p. 837, as printed: the per-period utility is the Cobb–Douglas
aggregate `(c^A − γ^A)^η c^M` itself (no logarithm). At the optimal choice its value is
`C(p)(I − γ^A)^{1+η}` with `C(p) = (η/(1+η))^η/((1+η)p)`: indirect utility is a power `1 + η > 1`
of spending above subsistence (`matsuyama_printed_indirect_convex`). This is harmless in the
static closed economy of §20.3 but makes an intertemporal problem (Exercise 20.19) convex in
spending; there the log form `η log(c^A − γ^A) + log c^M` is used. -/
theorem matsuyama_printed_indirect_utility {η γA p I a m : ℝ} (hη : 0 < η) (hp : 0 < p)
    (hI : γA < I) (h : MatsuyamaHouseholdChoice η γA p I a m) :
    (a - γA) ^ η * m = (η / (1 + η)) ^ η / ((1 + η) * p) * (I - γA) ^ (1 + η) := by
  obtain ⟨hfoc, hbud⟩ := (equation_20_77 hη hp hI).mp h
  have hs : 0 < I - γA := by linarith
  have hm : m = (I - γA) / ((1 + η) * p) := by
    rw [eq_div_iff (by positivity)]; linarith
  have ha : a - γA = η / (1 + η) * (I - γA) := by
    rw [hfoc, hm]; field_simp; ring
  rw [ha, hm, Real.mul_rpow (by positivity) hs.le, add_comm 1 η, Real.rpow_add_one hs.ne']
  field_simp

/-- The printed indirect utility is strictly convex in spending above subsistence:
`s ↦ s^{1+η}` on `[0, ∞)` (for `η > 0`; `C(p) > 0` is a constant factor). -/
theorem matsuyama_printed_indirect_convex {η : ℝ} (hη : 0 < η) :
    StrictConvexOn ℝ (Ici 0) fun s : ℝ => s ^ (1 + η) :=
  strictConvexOn_rpow (by linarith)

/-- Acemoglu, MS p. 839: **Engel's law in the Matsuyama demand system**. With `γ^A > 0`, `η > 0`,
`p > 0` and income `I > γ^A`, the demands of (20.77) are `c^A = γ^A + η(I − γ^A)/(1+η)` and
`c^M = (I − γ^A)/((1+η)p)`; the income elasticity of food demand, `(dc^A/dI)(I/c^A)`, is below one
and that of manufactures, `(dc^M/dI)(I/c^M)`, is above one. -/
theorem matsuyama_income_elasticities {η γA p I : ℝ} (hη : 0 < η) (hp : 0 < p) (hγ : 0 < γA)
    (hI : γA < I) :
    η / (1 + η) * I / (γA + η * (I - γA) / (1 + η)) < 1 ∧
      1 < 1 / ((1 + η) * p) * I / ((I - γA) / ((1 + η) * p)) := by
  have hs : 0 < I - γA := by linarith
  constructor
  · rw [div_lt_one (by positivity)]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have : (γA + η * (I - γA) / (1 + η)) * (1 + η) = γA + η * I := by field_simp; ring
    rw [this]; linarith
  · rw [one_lt_div (by positivity)]
    rw [div_lt_iff₀ (by positivity)]
    field_simp
    linarith

end MatsuyamaHousehold

section MatsuyamaPhiSection

variable {F G : ℝ → ℝ}

/-- Acemoglu, (20.78), MS p. 839: the "excess demand" function
`φ(n) = G(1−n) − ηG'(1−n)F(n)/F'(n)`. -/
noncomputable def matsuyamaPhi (F G : ℝ → ℝ) (η n : ℝ) : ℝ :=
  G (1 - n) - η * deriv G (1 - n) * F n / deriv F n

theorem matsuyama_phi_rewrite (F G : ℝ → ℝ) (η n : ℝ) :
    matsuyamaPhi F G η n = G (1 - n) - η * (deriv G (1 - n) * (F n / deriv F n)) := by
  unfold matsuyamaPhi; ring

/-- `F/F'` is strictly increasing on `[0,1]`. -/
theorem matsuyama_F_div_deriv_strictMono (hT : MatsuyamaTechnology F G) :
    StrictMonoOn (fun n => F n / deriv F n) (Icc 0 1) := by
  intro a ha b hb hab
  have hFa := matsuyama_F_nonneg hT ha
  have hFb := matsuyama_F_pos hT ⟨lt_of_le_of_lt ha.1 hab, hb.2⟩
  have hFab := matsuyama_F_strictMono hT ha hb hab
  have hda := hT.F_deriv_pos a ha
  have hdb := hT.F_deriv_pos b hb
  have hdab := matsuyama_F_deriv_anti hT ha hb hab
  simp only
  rw [div_lt_div_iff₀ hda hdb]
  calc F a * deriv F b ≤ F b * deriv F b := by nlinarith
    _ < F b * deriv F a := by nlinarith

/-- Acemoglu, MS p. 840: **`φ` is strictly decreasing** on `[0,1]` (for `η > 0`): `G(1−n)` falls,
while `G'(1−n)` (by strict concavity of `G`) and `F(n)/F'(n)` rise. -/
theorem matsuyama_phi_strictAnti (hT : MatsuyamaTechnology F G) {η : ℝ} (hη : 0 < η) :
    StrictAntiOn (matsuyamaPhi F G η) (Icc 0 1) := by
  intro a ha b hb hab
  rw [matsuyama_phi_rewrite, matsuyama_phi_rewrite]
  have h1 : G (1 - b) < G (1 - a) :=
    matsuyama_G_strictMono hT (matsuyama_one_sub_mem hb) (matsuyama_one_sub_mem ha)
      (by linarith)
  have h2 : deriv G (1 - a) < deriv G (1 - b) :=
    matsuyama_G_deriv_anti hT (matsuyama_one_sub_mem hb) (matsuyama_one_sub_mem ha)
      (by linarith)
  have h3 := matsuyama_F_div_deriv_strictMono hT ha hb hab
  simp only at h3
  have h4 : deriv G (1 - a) * (F a / deriv F a) ≤ deriv G (1 - b) * (F b / deriv F b) :=
    mul_le_mul h2.le h3.le (div_nonneg (matsuyama_F_nonneg hT ha) (hT.F_deriv_pos a ha).le)
      (hT.G_deriv_pos _ (matsuyama_one_sub_mem hb)).le
  have := mul_le_mul_of_nonneg_left h4 hη.le
  linarith

/-- Acemoglu, MS p. 840: `φ(0) = G(1)` (since `F(0) = 0`). -/
theorem matsuyama_phi_zero (hT : MatsuyamaTechnology F G) (η : ℝ) :
    matsuyamaPhi F G η 0 = G 1 := by
  simp [matsuyamaPhi, hT.F_zero]

/-- Acemoglu, MS p. 840: `φ(1) < 0` (for `η > 0`, since `G(0) = 0` and `G'(0), F(1), F'(1) > 0`). -/
theorem matsuyama_phi_one_neg (hT : MatsuyamaTechnology F G) {η : ℝ} (hη : 0 < η) :
    matsuyamaPhi F G η 1 < 0 := by
  have hG0 := hT.G_deriv_pos 0 ⟨le_rfl, zero_le_one⟩
  have hF1 := matsuyama_F_pos hT ⟨zero_lt_one, le_rfl⟩
  have hd1 := hT.F_deriv_pos 1 ⟨zero_le_one, le_rfl⟩
  simp only [matsuyamaPhi, sub_self, hT.G_zero, zero_sub, neg_lt_zero]
  positivity

theorem matsuyama_phi_continuousOn (hT : MatsuyamaTechnology F G) (η : ℝ) :
    ContinuousOn (matsuyamaPhi F G η) (Icc 0 1) := by
  have hF := (matsuyama_F_differentiable hT).continuous
  have hG := (matsuyama_G_differentiable hT).continuous
  have hF' := hT.F_contDiff.continuous_deriv le_rfl
  have hG' := hT.G_contDiff.continuous_deriv le_rfl
  have h1 : Continuous fun n : ℝ => 1 - n := continuous_const.sub continuous_id
  refine ContinuousOn.sub (hG.comp h1).continuousOn ?_
  refine ContinuousOn.div ?_ hF'.continuousOn fun x hx => (hT.F_deriv_pos x hx).ne'
  exact ((continuous_const.mul (hG'.comp h1)).mul hF).continuousOn

/-- Acemoglu, (20.76)–(20.78), MS pp. 839–840: for `0 < y < G(1)` the equation `φ(n) = y` has a
unique solution in `(0,1)` (intermediate value theorem and strict monotonicity). -/
theorem matsuyama_phi_eq_unique (hT : MatsuyamaTechnology F G) {η y : ℝ} (hη : 0 < η)
    (hy0 : 0 < y) (hy1 : y < G 1) : ∃! n, n ∈ Ioo (0 : ℝ) 1 ∧ matsuyamaPhi F G η n = y := by
  have hivt := intermediate_value_Icc' zero_le_one (matsuyama_phi_continuousOn hT η)
  have hy : y ∈ Icc (matsuyamaPhi F G η 1) (matsuyamaPhi F G η 0) := by
    rw [matsuyama_phi_zero hT]
    exact ⟨by linarith [matsuyama_phi_one_neg hT hη], hy1.le⟩
  obtain ⟨n, hn, hφ⟩ := hivt hy
  have hn0 : n ≠ 0 := by
    rintro rfl; rw [matsuyama_phi_zero hT] at hφ; linarith
  have hn1 : n ≠ 1 := by
    rintro rfl; linarith [matsuyama_phi_one_neg hT hη]
  refine ⟨n, ⟨⟨lt_of_le_of_ne hn.1 (Ne.symm hn0), lt_of_le_of_ne hn.2 hn1⟩, hφ⟩, ?_⟩
  rintro m ⟨hm, hφm⟩
  exact (matsuyama_phi_strictAnti hT hη).injOn (Ioo_subset_Icc_self hm) hn (hφm.trans hφ.symm)

open Classical in
/-- Acemoglu, (20.79), MS p. 840: `n* = φ⁻¹(γ^A/B^A)`, the unique root in `(0,1)` (defined as
`0` when no root exists). -/
noncomputable def matsuyamaNstar (F G : ℝ → ℝ) (η γA BA : ℝ) : ℝ :=
  if h : ∃ n, n ∈ Ioo (0 : ℝ) 1 ∧ matsuyamaPhi F G η n = γA / BA then h.choose else 0

theorem matsuyama_ratio_bounds (hT : MatsuyamaTechnology F G) {γA BA : ℝ} (hγ : 0 < γA)
    (h2076 : γA < BA * G 1) : 0 < BA ∧ 0 < γA / BA ∧ γA / BA < G 1 := by
  have hG1 := matsuyama_G_pos hT ⟨zero_lt_one, le_rfl⟩
  have hB : 0 < BA := by
    by_contra h; push Not at h; nlinarith
  exact ⟨hB, div_pos hγ hB, by rw [div_lt_iff₀ hB]; linarith⟩

/-- Acemoglu, (20.79), MS p. 840: under (20.76), `n* ∈ (0,1)` and `φ(n*) = γ^A/B^A`. -/
theorem matsuyama_nstar_spec (hT : MatsuyamaTechnology F G) {η γA BA : ℝ} (hη : 0 < η)
    (hγ : 0 < γA) (h2076 : γA < BA * G 1) :
    matsuyamaNstar F G η γA BA ∈ Ioo (0 : ℝ) 1 ∧
      matsuyamaPhi F G η (matsuyamaNstar F G η γA BA) = γA / BA := by
  obtain ⟨_, hy0, hy1⟩ := matsuyama_ratio_bounds hT hγ h2076
  have hex : ∃ n, n ∈ Ioo (0 : ℝ) 1 ∧ matsuyamaPhi F G η n = γA / BA :=
    (matsuyama_phi_eq_unique hT hη hy0 hy1).exists
  unfold matsuyamaNstar
  split_ifs
  exact hex.choose_spec

/-- Acemoglu, (20.79), MS p. 840: under (20.76) every `n ∈ (0,1)` with `φ(n) = γ^A/B^A` is `n*`. -/
theorem matsuyama_nstar_unique (hT : MatsuyamaTechnology F G) {η γA BA n : ℝ} (hη : 0 < η)
    (hγ : 0 < γA) (h2076 : γA < BA * G 1) (hn : n ∈ Ioo (0 : ℝ) 1)
    (hφ : matsuyamaPhi F G η n = γA / BA) : n = matsuyamaNstar F G η γA BA := by
  have hs := matsuyama_nstar_spec hT hη hγ h2076
  exact (matsuyama_phi_strictAnti hT hη).injOn (Ioo_subset_Icc_self hn)
    (Ioo_subset_Icc_self hs.1) (hφ.trans hs.2.symm)

/-- Acemoglu, (20.79), MS p. 840: **`n* = φ⁻¹(γ^A/B^A)`** is the unique `n ∈ (0,1)` solving
(20.78), under (20.76) `B^AG(1) > γ^A > 0`. -/
theorem equation_20_79 (hT : MatsuyamaTechnology F G) {η γA BA : ℝ} (hη : 0 < η)
    (hγ : 0 < γA) (h2076 : γA < BA * G 1) :
    matsuyamaNstar F G η γA BA ∈ Ioo (0 : ℝ) 1 ∧
      matsuyamaPhi F G η (matsuyamaNstar F G η γA BA) = γA / BA ∧
      ∀ n ∈ Ioo (0 : ℝ) 1, matsuyamaPhi F G η n = γA / BA → n = matsuyamaNstar F G η γA BA :=
  ⟨(matsuyama_nstar_spec hT hη hγ h2076).1, (matsuyama_nstar_spec hT hη hγ h2076).2,
    fun _ hn hφ => matsuyama_nstar_unique hT hη hγ h2076 hn hφ⟩

/-- Acemoglu, MS p. 840: **`n*` is strictly increasing in agricultural productivity `B^A`** (on
the set of `B^A` satisfying (20.76)). -/
theorem matsuyama_nstar_strictMono (hT : MatsuyamaTechnology F G) {η γA : ℝ} (hη : 0 < η)
    (hγ : 0 < γA) :
    StrictMonoOn (fun B => matsuyamaNstar F G η γA B) {B | γA < B * G 1} := by
  intro B1 hB1 B2 hB2 hlt
  simp only [mem_ofPred_eq] at hB1 hB2 ⊢
  obtain ⟨hn1, hφ1⟩ := matsuyama_nstar_spec hT hη hγ hB1
  obtain ⟨hn2, hφ2⟩ := matsuyama_nstar_spec hT hη hγ hB2
  obtain ⟨hpos1, _, _⟩ := matsuyama_ratio_bounds hT hγ hB1
  by_contra hle
  push Not at hle
  have hanti := (matsuyama_phi_strictAnti hT hη).antitoneOn (Ioo_subset_Icc_self hn2)
    (Ioo_subset_Icc_self hn1) hle
  rw [hφ1, hφ2] at hanti
  have : γA / B2 < γA / B1 := div_lt_div_of_pos_left hγ hpos1 hlt
  linarith

end MatsuyamaPhiSection

section MatsuyamaEquilibriumSection

variable {F G : ℝ → ℝ}

/-- Acemoglu, MS pp. 837–839: **an (interior) equilibrium** of Matsuyama's closed economy,
population `1`, agricultural good the numeraire. On `[0, ∞)`: learning by doing (20.74),
`Ẋ = δY^M = δXF(n)`, from `X(0) = X₀`; an interior labour allocation `n ∈ (0,1)`; positive price
`p` of the manufactured good; competitive labour demand in both sectors (the wage equals the value
of the marginal product); the household maximises its per-period utility given income
`w + π = B^AG(1−n) + pXF(n)` (the economy's value of output: wages plus profits); goods markets
clear. -/
structure MatsuyamaEquilibrium (F G : ℝ → ℝ) (η γA BA δ X0 : ℝ) (X n p w cA cM : ℝ → ℝ) :
    Prop where
  init : X 0 = X0
  learning : ∀ t, 0 ≤ t → HasDerivAt X (δ * (X t * F (n t))) t
  interior : ∀ t, 0 ≤ t → n t ∈ Ioo (0 : ℝ) 1
  price_pos : ∀ t, 0 ≤ t → 0 < p t
  wageA : ∀ t, 0 ≤ t → w t = BA * deriv G (1 - n t)
  wageM : ∀ t, 0 ≤ t → w t = p t * X t * deriv F (n t)
  household : ∀ t, 0 ≤ t →
    MatsuyamaHouseholdChoice η γA (p t) (BA * G (1 - n t) + p t * (X t * F (n t))) (cA t) (cM t)
  clearA : ∀ t, 0 ≤ t → cA t = BA * G (1 - n t)
  clearM : ∀ t, 0 ≤ t → cM t = X t * F (n t)

variable {η γA BA δ X0 : ℝ} {X n p w cA cM : ℝ → ℝ}

/-- Acemoglu, (20.75), MS p. 839: labour-market clearing `B^AG'(1−n) = pXF'(n)`. -/
theorem equation_20_75 (hE : MatsuyamaEquilibrium F G η γA BA δ X0 X n p w cA cM) {t : ℝ}
    (ht : 0 ≤ t) : BA * deriv G (1 - n t) = p t * X t * deriv F (n t) :=
  (hE.wageA t ht).symm.trans (hE.wageM t ht)

/-- In an equilibrium the household's FOC (20.77) holds at every date. -/
theorem matsuyama_eqm_foc (hE : MatsuyamaEquilibrium F G η γA BA δ X0 X n p w cA cM)
    (hη : 0 < η) {t : ℝ} (ht : 0 ≤ t) : cA t = γA + η * p t * cM t := by
  obtain ⟨ha, hm, hb, _⟩ := hE.household t ht
  have hp := hE.price_pos t ht
  exact ((equation_20_77 hη hp (by nlinarith)).mp (hE.household t ht)).1

/-- Acemoglu, (20.78), MS p. 839: in any equilibrium `φ(n(t)) = γ^A/B^A` at every date
(`B^A > 0`). -/
theorem equation_20_78 (hT : MatsuyamaTechnology F G)
    (hE : MatsuyamaEquilibrium F G η γA BA δ X0 X n p w cA cM) (hη : 0 < η) (hB : 0 < BA)
    {t : ℝ} (ht : 0 ≤ t) : matsuyamaPhi F G η (n t) = γA / BA := by
  have hfoc := matsuyama_eqm_foc hE hη ht
  rw [hE.clearA t ht, hE.clearM t ht] at hfoc
  have hw := equation_20_75 hE ht
  have hd := hT.F_deriv_pos (n t) (Ioo_subset_Icc_self (hE.interior t ht))
  have hpX : p t * X t = BA * deriv G (1 - n t) / deriv F (n t) := by
    rw [eq_div_iff hd.ne']; exact hw.symm
  have hfoc' : BA * G (1 - n t) = γA + η * (p t * X t) * F (n t) := by rw [hfoc]; ring
  rw [hpX] at hfoc'
  unfold matsuyamaPhi
  rw [eq_div_iff hB.ne']
  have : η * (BA * deriv G (1 - n t) / deriv F (n t)) * F (n t) =
      η * deriv G (1 - n t) * F (n t) / deriv F (n t) * BA := by
    field_simp
  rw [this] at hfoc'
  linarith

/-- The growth rate `δF(n*)` of manufacturing. -/
noncomputable def matsuyamaGrowth (F G : ℝ → ℝ) (η γA BA δ : ℝ) : ℝ :=
  δ * F (matsuyamaNstar F G η γA BA)

/-- The equilibrium price at date `0`, `p(0) = B^AG'(1−n*)/(X₀F'(n*))`. -/
noncomputable def matsuyamaPrice0 (F G : ℝ → ℝ) (η γA BA X0 : ℝ) : ℝ :=
  BA * deriv G (1 - matsuyamaNstar F G η γA BA) / (X0 * deriv F (matsuyamaNstar F G η γA BA))

/-- Acemoglu, MS pp. 839–840: **every equilibrium path**. Under (20.76), `n(t) ≡ n*`,
`X(t) = X₀e^{δF(n*)t}`, manufacturing output and consumption `c^M = Y^M = X₀F(n*)e^{δF(n*)t}`,
agricultural consumption and output constant at `B^AG(1−n*)`, and the price of manufactures falls
at rate `δF(n*)`: `p(t) = p(0)e^{−δF(n*)t}`. -/
theorem matsuyama_equilibrium_path (hT : MatsuyamaTechnology F G) (hη : 0 < η) (hγ : 0 < γA)
    (h2076 : γA < BA * G 1) (hE : MatsuyamaEquilibrium F G η γA BA δ X0 X n p w cA cM)
    {t : ℝ} (ht : 0 ≤ t) :
    n t = matsuyamaNstar F G η γA BA ∧
      X t = X0 * Real.exp (matsuyamaGrowth F G η γA BA δ * t) ∧
      cM t = X0 * F (matsuyamaNstar F G η γA BA) *
        Real.exp (matsuyamaGrowth F G η γA BA δ * t) ∧
      cA t = BA * G (1 - matsuyamaNstar F G η γA BA) ∧
      p t = matsuyamaPrice0 F G η γA BA X0 * Real.exp (-(matsuyamaGrowth F G η γA BA δ * t)) := by
  obtain ⟨hB, _, _⟩ := matsuyama_ratio_bounds hT hγ h2076
  have hn : ∀ s, 0 ≤ s → n s = matsuyamaNstar F G η γA BA := fun s hs =>
    matsuyama_nstar_unique hT hη hγ h2076 (hE.interior s hs) (equation_20_78 hT hE hη hB hs)
  set ns := matsuyamaNstar F G η γA BA
  set g := matsuyamaGrowth F G η γA BA δ with hgd
  have hX : ∀ s, 0 ≤ s → X s = X0 * Real.exp (g * s) := by
    intro s hs
    have h := Acemoglu.NeoclassicalGrowth.household_linear_ode (b := fun _ => g)
      continuous_const (y := X) (fun u hu => by
        have := hE.learning u hu
        rw [hn u hu] at this
        convert this using 1
        rw [hgd, matsuyamaGrowth]; ring) hs
    rw [h, hE.init, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm s]
  refine ⟨hn t ht, hX t ht, ?_, ?_, ?_⟩
  · rw [hE.clearM t ht, hX t ht, hn t ht]; ring
  · rw [hE.clearA t ht, hn t ht]
  · have hw := equation_20_75 hE ht
    rw [hn t ht, hX t ht] at hw
    have hd := hT.F_deriv_pos ns (Ioo_subset_Icc_self (hn t ht ▸ hE.interior t ht))
    have hX0 : X0 ≠ 0 := by
      intro h0
      rw [h0] at hw
      have := hT.G_deriv_pos (1 - ns)
        (matsuyama_one_sub_mem (Ioo_subset_Icc_self (hn t ht ▸ hE.interior t ht)))
      simp only [zero_mul, mul_zero] at hw
      have := mul_pos hB this
      linarith
    change p t = BA * deriv G (1 - ns) / (X0 * deriv F ns) * Real.exp (-(g * t))
    rw [hw, Real.exp_neg]
    field_simp

/-- Acemoglu, MS pp. 839–840: **the equilibrium exists** (`n ≡ n*`, `X = X₀e^{δF(n*)t}`, wage
`B^AG'(1−n*)`, `p = B^AG'(1−n*)/(XF'(n*))`, consumptions equal outputs). -/
theorem matsuyama_equilibrium_exists (hT : MatsuyamaTechnology F G) (hη : 0 < η)
    (hγ : 0 < γA) (h2076 : γA < BA * G 1) (hX0 : 0 < X0) :
    ∃ X n p w cA cM : ℝ → ℝ, MatsuyamaEquilibrium F G η γA BA δ X0 X n p w cA cM := by
  obtain ⟨hB, _, _⟩ := matsuyama_ratio_bounds hT hγ h2076
  obtain ⟨hns, hφ⟩ := matsuyama_nstar_spec hT hη hγ h2076
  set ns := matsuyamaNstar F G η γA BA
  set g := δ * F ns with hgd
  have hd := hT.F_deriv_pos ns (Ioo_subset_Icc_self hns)
  have hdG := hT.G_deriv_pos (1 - ns) (matsuyama_one_sub_mem (Ioo_subset_Icc_self hns))
  have hF := matsuyama_F_pos hT ⟨hns.1, hns.2.le⟩
  set X : ℝ → ℝ := fun t => X0 * Real.exp (g * t) with hXd
  have hXpos : ∀ t, 0 < X t := fun t => by positivity
  set p : ℝ → ℝ := fun t => BA * deriv G (1 - ns) / (X t * deriv F ns) with hpd
  have hp : ∀ t, 0 < p t := fun t => by
    have := hXpos t; simp only [hpd]; positivity
  have hpX : ∀ t, p t * (X t * F ns) = BA * deriv G (1 - ns) * F ns / deriv F ns := by
    intro t; have := (hXpos t).ne'; simp only [hpd]; field_simp
  refine ⟨X, fun _ => ns, p, fun _ => BA * deriv G (1 - ns), fun _ => BA * G (1 - ns),
    fun t => X t * F ns, ?_⟩
  refine ⟨by simp [hXd], fun t _ => ?_, fun t _ => hns, fun t _ => hp t, fun t _ => rfl,
    fun t _ => ?_, fun t _ => ?_, fun t _ => rfl, fun t _ => rfl⟩
  · have h := ((hasDerivAt_id' t).const_mul g).exp.const_mul X0
    convert h using 1
    simp only [hXd, hgd]; ring
  · simp only [hpd]; have := (hXpos t).ne'; field_simp
  · have hfoc : BA * G (1 - ns) = γA + η * p t * (X t * F ns) := by
      rw [mul_assoc η, hpX t]
      unfold matsuyamaPhi at hφ
      rw [eq_div_iff hB.ne'] at hφ
      have : η * (BA * deriv G (1 - ns) * F ns / deriv F ns) =
          η * deriv G (1 - ns) * F ns / deriv F ns * BA := by field_simp
      rw [this]; linarith
    have hpm : 0 < p t * (X t * F ns) := by have := hXpos t; have := hp t; positivity
    refine (equation_20_77 hη (hp t) ?_).mpr ⟨hfoc, rfl⟩
    nlinarith

/-- Acemoglu, Proposition 20.12, MS p. 841: **agricultural productivity and
industrialisation**. Under (20.76) (`B^AG(1) > γ^A > 0`), `η, δ, X₀ > 0`: an equilibrium exists;
in every equilibrium the manufacturing employment share is constant at `n* = φ⁻¹(γ^A/B^A)` and
manufacturing output and consumption grow at the constant rate `δF(n*)`; and both `n*` and
`δF(n*)` are strictly increasing in agricultural productivity `B^A`. -/
theorem proposition_20_12 (hT : MatsuyamaTechnology F G) (hη : 0 < η) (hδ : 0 < δ)
    (hγ : 0 < γA) (h2076 : γA < BA * G 1) (hX0 : 0 < X0) :
    (∃ X n p w cA cM : ℝ → ℝ, MatsuyamaEquilibrium F G η γA BA δ X0 X n p w cA cM) ∧
    (∀ X n p w cA cM : ℝ → ℝ, MatsuyamaEquilibrium F G η γA BA δ X0 X n p w cA cM →
      ∀ t, 0 ≤ t → n t = matsuyamaNstar F G η γA BA ∧
        cM t = X0 * F (matsuyamaNstar F G η γA BA) *
          Real.exp (matsuyamaGrowth F G η γA BA δ * t)) ∧
    StrictMonoOn (fun B => matsuyamaNstar F G η γA B) {B | γA < B * G 1} ∧
    StrictMonoOn (fun B => matsuyamaGrowth F G η γA B δ) {B | γA < B * G 1} := by
  refine ⟨matsuyama_equilibrium_exists hT hη hγ h2076 hX0, fun X n p w cA cM hE t ht =>
    ⟨(matsuyama_equilibrium_path hT hη hγ h2076 hE ht).1,
      (matsuyama_equilibrium_path hT hη hγ h2076 hE ht).2.2.1⟩,
    matsuyama_nstar_strictMono hT hη hγ, ?_⟩
  intro B1 hB1 B2 hB2 hlt
  have hm := matsuyama_nstar_strictMono hT hη hγ hB1 hB2 hlt
  have h1 := (matsuyama_nstar_spec hT hη hγ hB1).1
  have h2 := (matsuyama_nstar_spec hT hη hγ hB2).1
  have := matsuyama_F_strictMono hT (Ioo_subset_Icc_self h1) (Ioo_subset_Icc_self h2) hm
  simp only [matsuyamaGrowth]
  exact mul_lt_mul_of_pos_left this hδ

/-- Non-vacuity of Proposition 20.12: with `F = G = x − x²/4`, `η = δ = X₀ = 1`, `γ^A = 1/2`,
`B^A = 1` ((20.76): `B^AG(1) = 3/4 > 1/2`), an equilibrium exists. -/
theorem proposition_20_12_instance :
    ∃ X n p w cA cM : ℝ → ℝ, MatsuyamaEquilibrium (fun y : ℝ => y - y ^ 2 / 4)
      (fun y : ℝ => y - y ^ 2 / 4) 1 (1 / 2) 1 1 1 X n p w cA cM :=
  matsuyama_equilibrium_exists matsuyama_example_technology one_pos (by norm_num) (by norm_num)
    one_pos

end MatsuyamaEquilibriumSection

section MatsuyamaExercise18

variable {F G : ℝ → ℝ} {η γA BA δ X0 : ℝ} {X n p w cA cM : ℝ → ℝ}

/-- Acemoglu, Exercise 20.18 (1), MS p. 847: **food consumption and production are constant**,
`c^A = Y^A = B^AG(1−n*) = γ^A + B^AηG'(1−n*)F(n*)/F'(n*)`. -/
theorem exercise_20_18_1 (hT : MatsuyamaTechnology F G) (hη : 0 < η) (hγ : 0 < γA)
    (h2076 : γA < BA * G 1) (hE : MatsuyamaEquilibrium F G η γA BA δ X0 X n p w cA cM) {t : ℝ}
    (ht : 0 ≤ t) :
    cA t = BA * G (1 - n t) ∧ cA t = BA * G (1 - matsuyamaNstar F G η γA BA) ∧
      BA * G (1 - matsuyamaNstar F G η γA BA) =
        γA + BA * η * deriv G (1 - matsuyamaNstar F G η γA BA) *
          F (matsuyamaNstar F G η γA BA) / deriv F (matsuyamaNstar F G η γA BA) := by
  obtain ⟨hB, _, _⟩ := matsuyama_ratio_bounds hT hγ h2076
  have hφ := (matsuyama_nstar_spec hT hη hγ h2076).2
  refine ⟨hE.clearA t ht, (matsuyama_equilibrium_path hT hη hγ h2076 hE ht).2.2.2.1, ?_⟩
  unfold matsuyamaPhi at hφ
  rw [eq_div_iff hB.ne'] at hφ
  have : BA * η * deriv G (1 - matsuyamaNstar F G η γA BA) * F (matsuyamaNstar F G η γA BA) /
      deriv F (matsuyamaNstar F G η γA BA) = η * deriv G (1 - matsuyamaNstar F G η γA BA) *
        F (matsuyamaNstar F G η γA BA) / deriv F (matsuyamaNstar F G η γA BA) * BA := by ring
  rw [this]; linarith

/-- Acemoglu, Exercise 20.18 (2), MS p. 847: **food output `B^AG(1−n*)` is strictly increasing in
`B^A`**: in the form `γ^A + ηB^A·G'(1−n*)·F(n*)/F'(n*)`, every factor rises with `B^A` (the
direct effect of `B^A`, and through `n*`: `G'(1−n*)` by concavity, `F/F'`). -/
theorem exercise_20_18_2 (hT : MatsuyamaTechnology F G) (hη : 0 < η) (hγ : 0 < γA) :
    StrictMonoOn (fun B => B * G (1 - matsuyamaNstar F G η γA B)) {B | γA < B * G 1} := by
  have hform : ∀ B, γA < B * G 1 → B * G (1 - matsuyamaNstar F G η γA B) =
      γA + η * B * (deriv G (1 - matsuyamaNstar F G η γA B) *
        (F (matsuyamaNstar F G η γA B) / deriv F (matsuyamaNstar F G η γA B))) := by
    intro B hB
    obtain ⟨hBp, _, _⟩ := matsuyama_ratio_bounds hT hγ hB
    have hφ := (matsuyama_nstar_spec hT hη hγ hB).2
    rw [matsuyama_phi_rewrite, eq_div_iff hBp.ne'] at hφ
    linarith
  intro B1 hB1 B2 hB2 hlt
  simp only [mem_ofPred_eq] at hB1 hB2
  simp only
  rw [hform B1 hB1, hform B2 hB2]
  obtain ⟨hBp1, _, _⟩ := matsuyama_ratio_bounds hT hγ hB1
  have hm := matsuyama_nstar_strictMono hT hη hγ hB1 hB2 hlt
  simp only at hm
  have h1 := Ioo_subset_Icc_self (matsuyama_nstar_spec hT hη hγ hB1).1
  have h2 := Ioo_subset_Icc_self (matsuyama_nstar_spec hT hη hγ hB2).1
  set n1 := matsuyamaNstar F G η γA B1
  set n2 := matsuyamaNstar F G η γA B2
  have hG : deriv G (1 - n1) < deriv G (1 - n2) :=
    matsuyama_G_deriv_anti hT (matsuyama_one_sub_mem h2) (matsuyama_one_sub_mem h1)
      (by linarith)
  have hFF := matsuyama_F_div_deriv_strictMono hT h1 h2 hm
  simp only at hFF
  have hG1 := hT.G_deriv_pos _ (matsuyama_one_sub_mem h1)
  have hF1 : 0 < F n1 / deriv F n1 :=
    div_pos (matsuyama_F_pos hT ⟨(matsuyama_nstar_spec hT hη hγ hB1).1.1, h1.2⟩)
      (hT.F_deriv_pos n1 h1)
  have hk : deriv G (1 - n1) * (F n1 / deriv F n1) < deriv G (1 - n2) * (F n2 / deriv F n2) :=
    mul_lt_mul hG hFF.le hF1 (by linarith)
  have hk1 : 0 < deriv G (1 - n1) * (F n1 / deriv F n1) := mul_pos hG1 hF1
  have : η * B1 * (deriv G (1 - n1) * (F n1 / deriv F n1)) <
      η * B2 * (deriv G (1 - n2) * (F n2 / deriv F n2)) := by
    have hB : η * B1 < η * B2 := mul_lt_mul_of_pos_left hlt hη
    have hB1' : 0 < η * B1 := mul_pos hη hBp1
    exact mul_lt_mul hB hk.le hk1 (by linarith)
  linarith

/-- Acemoglu, Exercise 20.18 (3), MS p. 847: **expenditure on food grows at the rate of aggregate
output**. Along the equilibrium path `p(t) = p(0)e^{−δF(n*)t}`; in units of the agricultural
good, food expenditure `c^A` and the value of aggregate output `c^A + pc^M` are both constant
(`pX` is constant), so the food expenditure share is constant; in units of the manufactured good
both `c^A/p` and `(c^A + pc^M)/p` grow at exactly `δF(n*)`. -/
theorem exercise_20_18_3 (hT : MatsuyamaTechnology F G) (hη : 0 < η) (hγ : 0 < γA)
    (h2076 : γA < BA * G 1) (hE : MatsuyamaEquilibrium F G η γA BA δ X0 X n p w cA cM) {t : ℝ}
    (ht : 0 ≤ t) :
    p t = p 0 * Real.exp (-(matsuyamaGrowth F G η γA BA δ * t)) ∧
      cA t = cA 0 ∧ cA t + p t * cM t = cA 0 + p 0 * cM 0 ∧
      cA t / p t = cA 0 / p 0 * Real.exp (matsuyamaGrowth F G η γA BA δ * t) ∧
      (cA t + p t * cM t) / p t =
        (cA 0 + p 0 * cM 0) / p 0 * Real.exp (matsuyamaGrowth F G η γA BA δ * t) := by
  have h0 := matsuyama_equilibrium_path hT hη hγ h2076 hE le_rfl
  have h1 := matsuyama_equilibrium_path hT hη hγ h2076 hE ht
  simp only [mul_zero, Real.exp_zero, mul_one, neg_zero] at h0
  set g := matsuyamaGrowth F G η γA BA δ
  have hp0 : p 0 ≠ 0 := (hE.price_pos 0 le_rfl).ne'
  have hpt : p t = p 0 * Real.exp (-(g * t)) := by rw [h1.2.2.2.2, h0.2.2.2.2]
  have he : Real.exp (-(g * t)) * Real.exp (g * t) = 1 := by
    rw [← Real.exp_add]; simp
  have hcA : cA t = cA 0 := by rw [h1.2.2.2.1, h0.2.2.2.1]
  have hval : p t * cM t = p 0 * cM 0 := by
    rw [hpt, h1.2.2.1, h0.2.2.1]
    calc p 0 * Real.exp (-(g * t)) * (X0 * F (matsuyamaNstar F G η γA BA) * Real.exp (g * t))
        = p 0 * (X0 * F (matsuyamaNstar F G η γA BA)) *
          (Real.exp (-(g * t)) * Real.exp (g * t)) := by ring
      _ = _ := by rw [he, mul_one]
  have hpinv : 1 / p t = 1 / p 0 * Real.exp (g * t) := by
    rw [hpt, Real.exp_neg]; field_simp
  refine ⟨hpt, hcA, by rw [hcA, hval], ?_, ?_⟩
  · rw [div_eq_mul_one_div, hpinv, hcA]; ring
  · rw [div_eq_mul_one_div, hpinv, hcA, hval]; ring

/-- Acemoglu, MS p. 841 (remark before Proposition 20.12): the text says expenditure on
agricultural goods increases; with the text's numeraire (the agricultural good) it is
constant along every equilibrium path, so it is **not** increasing. (It increases, at rate
`δF(n*)`, in units of the manufactured good: `exercise_20_18_3`.) -/
theorem matsuyama_agri_expenditure_printed_false (hT : MatsuyamaTechnology F G) (hη : 0 < η)
    (hγ : 0 < γA) (h2076 : γA < BA * G 1)
    (hE : MatsuyamaEquilibrium F G η γA BA δ X0 X n p w cA cM) :
    ¬ StrictMonoOn cA (Ici 0) := by
  intro hmono
  have h := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one)
    zero_lt_one
  rw [(exercise_20_18_3 hT hη hγ h2076 hE zero_le_one).2.1] at h
  exact lt_irrefl _ h

end MatsuyamaExercise18

end Acemoglu.StructuralChange
