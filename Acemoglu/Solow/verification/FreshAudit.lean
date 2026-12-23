import Solow1956.Growth.GeneralSolowExamples
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import DiscreteTime
import DifferenceEquations.LinearSystems
import AKMMSolow.OtherDynamics
import AcemogluDifferentialEquations.DifferenceEquationsB
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Sequences
import Mathlib
import AcemogluDifferentialEquations
import Solow1956
import AKMMSolow
import UzawaModern.Growth.Uzawa
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
set_option autoImplicit false

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Production, Euler's theorem and the intensive form (Acemoglu, §2.1)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 2, §2.1, MS pp. 35–40, and
Example 2.1 (MS pp. 43–44), Exercise 2.1.

* Definition 2.1 (homogeneity of degree `m` in `(x, y)`, with extra arguments `z` of any type):
  `definition_2_1`. Partial derivatives `productionDx`, `productionDy`.
* Theorem 2.1 (Euler): `theorem_2_1`. The identity `m g = g_x x + g_y y` at one point needs only
  homogeneity along the ray through it and differentiability there (`production_euler_at`); the
  homogeneity of degree `m − 1` of the partials needs no differentiability at all
  (`production_dx_homogeneous`, `production_dy_homogeneous`).
* Assumption 1 and Assumption 2 on `F(K, L, A)`: `assumption_1`, `assumption_2`. The book's
  `A ∈ ℝ₊` is read as `A > 0` (with `A = 0` the book's own Cobb–Douglas example has `F_K = 0`).
* The bridge to the intensive form `f(k) = F(k, 1, A)`: `production_intensive_form`
  (`F(K, L, A) = L f(K/L)`, (2.13)), `production_intensiveTechnology` (Assumptions 1–2 give
  `IntensiveTechnology f`, which allows `f(0) ≥ 0`), and `production_technology` (with
  `F(0, 1, A) = 0`, EconomicGrowth's `Technology f`).
* (2.5)–(2.6), first-order conditions of the firm: `equation_2_5_2_6`. (2.14), factor prices in
  intensive form: `equation_2_14`.
* Proposition 2.1 (zero profits, `Y = wL + RK`): `proposition_2_1`, `proposition_2_1_prices`.
* Example 2.1 (Cobb–Douglas `A K^α L^{1−α}`): `example_2_1_assumption_1`,
  `example_2_1_assumption_2` (the concrete instances of both assumptions), `example_2_1_intensive`,
  `example_2_1_prices`; `example_2_1_A_zero` (why `A > 0`).
* Exercise 2.1 (Assumption 1 makes `F` concave in `(K, L)`, not strictly): `exercise_2_1`, on
  `K ≥ 0, L > 0`.
-/

namespace Acemoglu.Solow

open Set Filter Topology Solow1956.Neoclassical

section Production

/-- Acemoglu, Definition 2.1, MS p. 35: `g` is homogeneous of degree `m` in `(x, y)` if
`g(λx, λy, z) = λ^m g(x, y, z)` for all `λ > 0` and all `z`. The book's `z ∈ ℝ^K` is generalised
to any type; `λ ∈ ℝ₊` is read as `λ > 0` (the degree-`m − 1` claim of Theorem 2.1 is obtained
by dividing by `λ`). -/
def definition_2_1 {Z : Type*} (m : ℝ) (g : ℝ → ℝ → Z → ℝ) : Prop :=
  ∀ l : ℝ, 0 < l → ∀ x y z, g (l * x) (l * y) z = l ^ m * g x y z

/-- The partial derivative `g_x(x, y, z)`. -/
noncomputable def productionDx {Z : Type*} (g : ℝ → ℝ → Z → ℝ) (x y : ℝ) (z : Z) : ℝ :=
  deriv (fun x' => g x' y z) x

/-- The partial derivative `g_y(x, y, z)`. -/
noncomputable def productionDy {Z : Type*} (g : ℝ → ℝ → Z → ℝ) (x y : ℝ) (z : Z) : ℝ :=
  deriv (fun y' => g x y' z) y

/-- Euler's identity at one point: if `g(λx, λy, z) = λ^m g(x, y, z)` for all `λ > 0` and
`(x', y') ↦ g(x', y', z)` is differentiable at `(x, y)`, then
`m g(x, y, z) = g_x(x, y, z) x + g_y(x, y, z) y`. -/
theorem production_euler_at {Z : Type*} {g : ℝ → ℝ → Z → ℝ} {m x y : ℝ} {z : Z}
    (hhom : ∀ l : ℝ, 0 < l → g (l * x) (l * y) z = l ^ m * g x y z)
    (hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => g p.1 p.2 z) (x, y)) :
    m * g x y z = productionDx g x y z * x + productionDy g x y z * y := by
  set G : ℝ × ℝ → ℝ := fun p => g p.1 p.2 z with hGdef
  set L := fderiv ℝ G (x, y) with hLdef
  have hG : HasFDerivAt G L (x, y) := hd.hasFDerivAt
  have hray : HasDerivAt (fun l : ℝ => G (l * x, l * y)) (L (x, y)) 1 := by
    have hc : HasDerivAt (fun l : ℝ => (l * x, l * y)) (x, y) 1 := by
      have := ((hasDerivAt_id (1 : ℝ)).mul_const x).prodMk ((hasDerivAt_id (1 : ℝ)).mul_const y)
      simpa using this
    exact hG.comp_hasDerivAt_of_eq 1 hc (by simp)
  have hcx : HasDerivAt (fun x' : ℝ => (x', y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
  have hcy : HasDerivAt (fun y' : ℝ => (x, y')) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  have hx : HasDerivAt (fun x' => g x' y z) (L (1, 0)) x := by
    have h := hG.comp_hasDerivAt x hcx
    exact h
  have hy : HasDerivAt (fun y' => g x y' z) (L (0, 1)) y := by
    have h := hG.comp_hasDerivAt y hcy
    exact h
  have hpow : HasDerivAt (fun l : ℝ => l ^ m * g x y z) (m * g x y z) 1 := by
    have := (Real.hasDerivAt_rpow_const (p := m) (Or.inl one_ne_zero)).mul_const (g x y z)
    simpa using this
  have heq : (fun l : ℝ => l ^ m * g x y z) =ᶠ[𝓝 1] fun l => G (l * x, l * y) := by
    filter_upwards [lt_mem_nhds one_pos] with l hl
    exact (hhom l hl).symm
  have huniq : L (x, y) = m * g x y z := (hray.congr_of_eventuallyEq heq).unique hpow
  have hL : L (x, y) = x * L (1, 0) + y * L (0, 1) := by
    have : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  unfold productionDx productionDy
  rw [hx.deriv, hy.deriv, ← huniq, hL]
  ring

/-- Homogeneity of degree `m − 1` of `g_x` at one point: if `g(λx', λy, z) = λ^m g(x', y, z)`
for `x'` near `x`, then `g_x(λx, λy, z) = λ^{m−1} g_x(x, y, z)`. No differentiability needed. -/
theorem production_dx_homogeneous_at {Z : Type*} {g : ℝ → ℝ → Z → ℝ} {m l x y : ℝ} {z : Z}
    (hl : 0 < l)
    (hhom : (fun x' => g (l * x') (l * y) z) =ᶠ[𝓝 x] fun x' => l ^ m * g x' y z) :
    productionDx g (l * x) (l * y) z = l ^ (m - 1) * productionDx g x y z := by
  have h1 : deriv (fun x' => g (l * x') (l * y) z) x = l * productionDx g (l * x) (l * y) z := by
    have := deriv_comp_mul_left l (fun u => g u (l * y) z) x
    simpa [productionDx, smul_eq_mul] using this
  have h2 : deriv (fun x' => g (l * x') (l * y) z) x = l ^ m * productionDx g x y z := by
    rw [hhom.deriv_eq]
    exact deriv_const_mul_field _
  rw [Real.rpow_sub_one hl.ne']
  field_simp
  linarith

/-- Homogeneity of degree `m − 1` of `g_y` at one point (the counterpart of
`production_dx_homogeneous_at`). -/
theorem production_dy_homogeneous_at {Z : Type*} {g : ℝ → ℝ → Z → ℝ} {m l x y : ℝ} {z : Z}
    (hl : 0 < l)
    (hhom : (fun y' => g (l * x) (l * y') z) =ᶠ[𝓝 y] fun y' => l ^ m * g x y' z) :
    productionDy g (l * x) (l * y) z = l ^ (m - 1) * productionDy g x y z := by
  have h1 : deriv (fun y' => g (l * x) (l * y') z) y = l * productionDy g (l * x) (l * y) z := by
    have := deriv_comp_mul_left l (fun u => g (l * x) u z) y
    simpa [productionDy, smul_eq_mul] using this
  have h2 : deriv (fun y' => g (l * x) (l * y') z) y = l ^ m * productionDy g x y z := by
    rw [hhom.deriv_eq]
    exact deriv_const_mul_field _
  rw [Real.rpow_sub_one hl.ne']
  field_simp
  linarith

/-- For `g` homogeneous of degree `m`, `g_x` is homogeneous of degree `m − 1`. -/
theorem production_dx_homogeneous {Z : Type*} {g : ℝ → ℝ → Z → ℝ} {m : ℝ}
    (hg : definition_2_1 m g) : definition_2_1 (m - 1) (productionDx g) :=
  fun l hl x y z => production_dx_homogeneous_at (x := x) hl
    (Eventually.of_forall fun x' => hg l hl x' y z)

/-- For `g` homogeneous of degree `m`, `g_y` is homogeneous of degree `m − 1`. -/
theorem production_dy_homogeneous {Z : Type*} {g : ℝ → ℝ → Z → ℝ} {m : ℝ}
    (hg : definition_2_1 m g) : definition_2_1 (m - 1) (productionDy g) :=
  fun l hl x y z => production_dy_homogeneous_at (y := y) hl
    (Eventually.of_forall fun y' => hg l hl x y' z)

/-- Acemoglu, Theorem 2.1 (Euler's theorem), MS p. 36: if `g` is homogeneous of degree `m` in
`(x, y)` and differentiable in `(x, y)`, then `m g(x, y, z) = g_x(x, y, z) x + g_y(x, y, z) y`
for all `x, y, z`; moreover `g_x` and `g_y` are homogeneous of degree `m − 1` in `(x, y)`. -/
theorem theorem_2_1 {Z : Type*} {m : ℝ} {g : ℝ → ℝ → Z → ℝ} (hg : definition_2_1 m g)
    (hd : ∀ x y z, DifferentiableAt ℝ (fun p : ℝ × ℝ => g p.1 p.2 z) (x, y)) :
    (∀ x y z, m * g x y z = productionDx g x y z * x + productionDy g x y z * y) ∧
      definition_2_1 (m - 1) (productionDx g) ∧ definition_2_1 (m - 1) (productionDy g) :=
  ⟨fun x y z => production_euler_at (fun l hl => hg l hl x y z) (hd x y z),
    production_dx_homogeneous hg, production_dy_homogeneous hg⟩

/-- A concrete instance of Theorem 2.1: `g(x, y, z) = z x² y` is homogeneous of degree `3`, so
`3 g = g_x x + g_y y` (here `2zxy · x + zx² · y`). -/
theorem theorem_2_1_instance :
    definition_2_1 3 (fun (x y : ℝ) (z : ℝ) => z * x ^ 2 * y) ∧
      ∀ x y z : ℝ, (3 : ℝ) * (z * x ^ 2 * y) = 2 * z * x * y * x + z * x ^ 2 * y := by
  refine ⟨fun l hl x y z => ?_, fun x y z => by ring⟩
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring

/-! ### Assumptions 1 and 2 -/

/-- Acemoglu, Assumption 1, MS p. 35: `F : ℝ³₊ → ℝ₊` is twice continuously differentiable in
`(K, L)` (on the open orthant; continuous on the closed one), has positive and diminishing
marginal products, and constant returns to scale in `(K, L)`. The technology level `A` is
positive. -/
structure assumption_1 (F : ℝ → ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ K L A, 0 ≤ K → 0 ≤ L → 0 < A → 0 ≤ F K L A
  continuous : ∀ A, 0 < A → ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2 A) (Ici 0 ×ˢ Ici 0)
  smooth : ∀ A, 0 < A → ContDiffOn ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2 A) (Ioi 0 ×ˢ Ioi 0)
  FK_pos : ∀ K L A, 0 < K → 0 < L → 0 < A → 0 < deriv (fun K' => F K' L A) K
  FL_pos : ∀ K L A, 0 < K → 0 < L → 0 < A → 0 < deriv (fun L' => F K L' A) L
  FKK_neg : ∀ K L A, 0 < K → 0 < L → 0 < A → deriv (deriv fun K' => F K' L A) K < 0
  FLL_neg : ∀ K L A, 0 < K → 0 < L → 0 < A → deriv (deriv fun L' => F K L' A) L < 0
  crs : ∀ l K L A, 0 < l → 0 ≤ K → 0 ≤ L → 0 < A → F (l * K) (l * L) A = l * F K L A

/-- Acemoglu, Assumption 2 (Inada conditions), MS p. 40: `F_K → ∞` as `K → 0` and `F_K → 0` as
`K → ∞` for `L > 0`; `F_L → ∞` as `L → 0` and `F_L → 0` as `L → ∞` for `K > 0`. -/
structure assumption_2 (F : ℝ → ℝ → ℝ → ℝ) : Prop where
  inada_K_zero : ∀ L A, 0 < L → 0 < A → Tendsto (deriv fun K => F K L A) (𝓝[>] 0) atTop
  inada_K_top : ∀ L A, 0 < L → 0 < A → Tendsto (deriv fun K => F K L A) atTop (𝓝 0)
  inada_L_zero : ∀ K A, 0 < K → 0 < A → Tendsto (deriv fun L => F K L A) (𝓝[>] 0) atTop
  inada_L_top : ∀ K A, 0 < K → 0 < A → Tendsto (deriv fun L => F K L A) atTop (𝓝 0)

/-- The per-worker technology of Assumptions 1–2 (Acemoglu, (2.13) and MS pp. 42–46): `f` is
continuous on `[0, ∞)` with `f(0) ≥ 0`, differentiable with `f' > 0` on `(0, ∞)`, strictly
concave, and satisfies the Inada conditions. Unlike EconomicGrowth's `Technology`, `f(0) > 0`
is allowed (Figure 2.3). -/
structure IntensiveTechnology (f : ℝ → ℝ) : Prop where
  continuous : ContinuousOn f (Ici 0)
  zero_nonneg : 0 ≤ f 0
  differentiable : ∀ k, 0 < k → DifferentiableAt ℝ f k
  concave : StrictConcaveOn ℝ (Ici 0) f
  marginal_positive : ∀ k, 0 < k → 0 < deriv f k
  inada_zero : Tendsto (deriv f) (𝓝[>] 0) atTop
  inada_top : Tendsto (deriv f) atTop (𝓝 0)

/-- EconomicGrowth's `Technology` (which has `f(0) = 0`) is an `IntensiveTechnology`. -/
theorem IntensiveTechnology.of_technology {f : ℝ → ℝ} (h : Technology f) :
    IntensiveTechnology f :=
  ⟨h.continuous, h.zero.ge, h.differentiable, h.concave, h.marginal_positive, h.inada_zero,
    h.inada_top⟩

/-- Acemoglu, (2.13), MS p. 42: with constant returns, `F(K, L, A) = L f(K/L)` where
`f(k) = F(k, 1, A)`. -/
theorem production_intensive_form {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) {K L A : ℝ}
    (hK : 0 ≤ K) (hL : 0 < L) (hA : 0 < A) : F K L A = L * F (K / L) 1 A := by
  have h := h1.crs L (K / L) 1 A hL (div_nonneg hK hL.le) zero_le_one hA
  rwa [mul_div_cancel₀ K hL.ne', mul_one] at h

/-- The bridge from Assumptions 1–2 on `F(K, L, A)` to the intensive form `f(k) = F(k, 1, A)`:
`f` is an `IntensiveTechnology` (`f(0) ≥ 0`). Strict concavity comes from `F_KK < 0`,
the Inada conditions on `f'` from those on `F_K` at `L = 1`. -/
theorem production_intensiveTechnology {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F)
    (h2 : assumption_2 F) {A : ℝ} (hA : 0 < A) : IntensiveTechnology (fun k => F k 1 A) := by
  have hc : ContinuousOn (fun k => F k 1 A) (Ici 0) := by
    refine (h1.continuous A hA).comp (continuous_id.prodMk continuous_const).continuousOn ?_
    intro k hk
    exact ⟨hk, show (0 : ℝ) ≤ 1 by norm_num⟩
  refine ⟨hc, h1.nonneg 0 1 A le_rfl zero_le_one hA, fun k hk => ?_, ?_,
    fun k hk => h1.FK_pos k 1 A hk one_pos hA, h2.inada_K_zero 1 A one_pos hA,
    h2.inada_K_top 1 A one_pos hA⟩
  · exact differentiableAt_of_deriv_ne_zero (h1.FK_pos k 1 A hk one_pos hA).ne'
  · refine strictConcaveOn_of_deriv2_neg (convex_Ici 0) hc fun k hk => ?_
    rw [interior_Ici] at hk
    exact h1.FKK_neg k 1 A hk one_pos hA

/-- The bridge to EconomicGrowth: under Assumptions 1–2 and `F(0, 1, A) = 0` (capital is
essential), `f(k) = F(k, 1, A)` is a `Technology` (via `technology_of_second_derivative`). -/
theorem production_technology {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) (h2 : assumption_2 F)
    {A : ℝ} (hA : 0 < A) (h0 : F 0 1 A = 0) : Technology (fun k => F k 1 A) := by
  have hI := production_intensiveTechnology h1 h2 hA
  exact technology_of_second_derivative hI.continuous h0 hI.differentiable
    (fun k hk => differentiableAt_of_deriv_ne_zero (h1.FKK_neg k 1 A hk one_pos hA).ne)
    hI.marginal_positive (fun k hk => h1.FKK_neg k 1 A hk one_pos hA) hI.inada_zero
    hI.inada_top

/-- Under Assumption 1, `(K, L) ↦ F(K, L, A)` is differentiable on the open orthant. -/
theorem production_differentiableAt {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) {K L A : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hA : 0 < A) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => F p.1 p.2 A) (K, L) := by
  have hmem : Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (K, L) :=
    (isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hK, hL⟩
  exact ((h1.smooth A hA).contDiffAt hmem).differentiableAt (by norm_num)

/-- Acemoglu, (2.14), MS p. 43: the rental rate and the wage in intensive form,
`F_K(K, L, A) = f'(k)` and `F_L(K, L, A) = f(k) − k f'(k)` with `k = K/L`, both positive. -/
theorem equation_2_14 {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) {K L A : ℝ} (hK : 0 < K)
    (hL : 0 < L) (hA : 0 < A) :
    deriv (fun K' => F K' L A) K = deriv (fun k => F k 1 A) (K / L) ∧
      deriv (fun L' => F K L' A) L =
        F (K / L) 1 A - K / L * deriv (fun k => F k 1 A) (K / L) ∧
      0 < deriv (fun K' => F K' L A) K ∧ 0 < deriv (fun L' => F K L' A) L := by
  set f : ℝ → ℝ := fun k => F k 1 A with hf
  have hk : 0 < K / L := div_pos hK hL
  have hfd : HasDerivAt f (deriv f (K / L)) (K / L) :=
    (differentiableAt_of_deriv_ne_zero (h1.FK_pos (K / L) 1 A hk one_pos hA).ne').hasDerivAt
  refine ⟨?_, ?_, h1.FK_pos K L A hK hL hA, h1.FL_pos K L A hK hL hA⟩
  · have hq : HasDerivAt (fun K' : ℝ => K' / L) (1 / L) K := (hasDerivAt_id' K).div_const L
    have hd : HasDerivAt (fun K' => L * f (K' / L)) (L * (deriv f (K / L) * (1 / L))) K := by
      have h := (hfd.comp K hq).const_mul L
      exact h
    have heq : (fun K' => F K' L A) =ᶠ[𝓝 K] fun K' => L * f (K' / L) := by
      filter_upwards [lt_mem_nhds hK] with K' hK'
      exact production_intensive_form h1 hK'.le hL hA
    rw [heq.deriv_eq, hd.deriv]
    field_simp
  · have hq : HasDerivAt (fun L' : ℝ => K / L') ((0 * L - K * 1) / L ^ 2) L :=
      (hasDerivAt_const L K).div (hasDerivAt_id L) hL.ne'
    have hd : HasDerivAt (fun L' => L' * f (K / L'))
        (1 * f (K / L) + L * (deriv f (K / L) * ((0 * L - K * 1) / L ^ 2))) L :=
      (hasDerivAt_id L).mul (hfd.comp L hq)
    have heq : (fun L' => F K L' A) =ᶠ[𝓝 L] fun L' => L' * f (K / L') := by
      filter_upwards [lt_mem_nhds hL] with L' hL'
      exact production_intensive_form h1 hK.le hL' hA
    rw [heq.deriv_eq, hd.deriv]
    field_simp
    ring

/-- Acemoglu, (2.5)–(2.6), MS p. 39: if `(K, L)` with `K, L > 0` maximises the representative
firm's profit `F(K', L', A) − w L' − R K'` over the nonnegative orthant, then the first-order
conditions hold: `w = F_L(K, L, A)` and `R = F_K(K, L, A)`. -/
theorem equation_2_5_2_6 {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) {K L A w R : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hA : 0 < A)
    (hmax : ∀ K' L', 0 ≤ K' → 0 ≤ L' → F K' L' A - w * L' - R * K' ≤ F K L A - w * L - R * K) :
    w = deriv (fun L' => F K L' A) L ∧ R = deriv (fun K' => F K' L A) K := by
  have hdK : DifferentiableAt ℝ (fun K' => F K' L A) K :=
    differentiableAt_of_deriv_ne_zero (h1.FK_pos K L A hK hL hA).ne'
  have hdL : DifferentiableAt ℝ (fun L' => F K L' A) L :=
    differentiableAt_of_deriv_ne_zero (h1.FL_pos K L A hK hL hA).ne'
  constructor
  · have hloc : IsLocalMax (fun L' => F K L' A - w * L' - R * K) L := by
      filter_upwards [lt_mem_nhds hL] with L' hL'
      exact hmax K L' hK.le hL'.le
    have hder : HasDerivAt (fun L' => F K L' A - w * L' - R * K)
        (deriv (fun L' => F K L' A) L - w * 1) L :=
      (hdL.hasDerivAt.sub ((hasDerivAt_id L).const_mul w)).sub_const _
    have := hloc.hasDerivAt_eq_zero hder
    linarith
  · have hloc : IsLocalMax (fun K' => F K' L A - w * L - R * K') K := by
      filter_upwards [lt_mem_nhds hK] with K' hK'
      exact hmax K' L hK'.le hL.le
    have hder : HasDerivAt (fun K' => F K' L A - w * L - R * K')
        (deriv (fun K' => F K' L A) K - R * 1) K :=
      (hdK.hasDerivAt.sub_const _).sub ((hasDerivAt_id K).const_mul R)
    have := hloc.hasDerivAt_eq_zero hder
    linarith

/-- Acemoglu, Proposition 2.1, MS p. 39: under Assumption 1, output is exhausted by factor
payments at marginal products, `F(K, L, A) = F_L L + F_K K` (Theorem 2.1 with `m = 1`), so
profits are zero. -/
theorem proposition_2_1 {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) {K L A : ℝ} (hK : 0 < K)
    (hL : 0 < L) (hA : 0 < A) :
    F K L A = deriv (fun L' => F K L' A) L * L + deriv (fun K' => F K' L A) K * K := by
  have h := production_euler_at (g := fun K L A => F K L A) (m := 1)
    (fun l hl => by rw [Real.rpow_one]; exact h1.crs l K L A hl hK.le hL.le hA)
    (production_differentiableAt h1 hK hL hA)
  simp only [one_mul, productionDx, productionDy] at h
  linarith

/-- Acemoglu, Proposition 2.1, MS p. 39, with competitive prices (2.5)–(2.6): if
`Y = F(K, L, A)`, `w = F_L` and `R = F_K`, then `Y = wL + RK` and profits `Y − wL − RK` are zero. -/
theorem proposition_2_1_prices {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) {K L A Y w R : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hA : 0 < A) (hY : Y = F K L A)
    (hw : w = deriv (fun L' => F K L' A) L) (hR : R = deriv (fun K' => F K' L A) K) :
    Y = w * L + R * K ∧ Y - w * L - R * K = 0 := by
  have h := proposition_2_1 h1 hK hL hA
  subst hY hw hR
  exact ⟨h, by linarith⟩

/-! ### Example 2.1: Cobb–Douglas -/

/-- Acemoglu, (2.15), MS p. 43: the Cobb–Douglas production function `A K^α L^{1−α}`. -/
noncomputable def productionCobbDouglas (α : ℝ) (K L A : ℝ) : ℝ := A * K ^ α * L ^ (1 - α)

theorem production_cobbDouglas_hasDerivAt_K {α K L A : ℝ} (hK : 0 < K) :
    HasDerivAt (fun K' => productionCobbDouglas α K' L A)
      (A * (α * K ^ (α - 1)) * L ^ (1 - α)) K :=
  ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hK.ne')).const_mul A).mul_const _

theorem production_cobbDouglas_hasDerivAt_L {α K L A : ℝ} (hL : 0 < L) :
    HasDerivAt (fun L' => productionCobbDouglas α K L' A)
      (A * K ^ α * ((1 - α) * L ^ (1 - α - 1))) L :=
  (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hL.ne')).const_mul _

theorem production_cobbDouglas_deriv_K {α L A : ℝ} :
    ∀ᶠ K in 𝓝[>] (0 : ℝ), deriv (fun K' => productionCobbDouglas α K' L A) K =
      A * α * L ^ (1 - α) * K ^ (α - 1) := by
  filter_upwards [self_mem_nhdsWithin] with K hK
  rw [(production_cobbDouglas_hasDerivAt_K hK).deriv]
  ring

/-- Acemoglu, Example 2.1, MS p. 43: Cobb–Douglas with `0 < α < 1` satisfies Assumption 1. -/
theorem example_2_1_assumption_1 {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    assumption_1 (productionCobbDouglas α) := by
  have h1α : 0 < 1 - α := by linarith
  refine ⟨fun K L A hK hL hA => ?_, fun A _ => ?_, fun A _ => ?_, fun K L A hK hL hA => ?_,
    fun K L A hK hL hA => ?_, fun K L A hK hL hA => ?_, fun K L A hK hL hA => ?_,
    fun l K L A hl hK hL _ => ?_⟩
  · unfold productionCobbDouglas; positivity
  · exact ((continuous_const.mul ((Real.continuous_rpow_const hα.le).comp continuous_fst)).mul
      ((Real.continuous_rpow_const h1α.le).comp continuous_snd)).continuousOn
  · intro p hp
    refine ContDiffAt.contDiffWithinAt ?_
    exact (contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne (ne_of_gt hp.1)).comp p
      contDiffAt_fst)).mul ((Real.contDiffAt_rpow_const_of_ne (ne_of_gt hp.2)).comp p
      contDiffAt_snd)
  · rw [(production_cobbDouglas_hasDerivAt_K hK).deriv]; positivity
  · rw [(production_cobbDouglas_hasDerivAt_L hL).deriv]; positivity
  · have heq : (deriv fun K' => productionCobbDouglas α K' L A) =ᶠ[𝓝 K]
        fun K' => A * (α * K' ^ (α - 1)) * L ^ (1 - α) := by
      filter_upwards [lt_mem_nhds hK] with K' hK'
      exact (production_cobbDouglas_hasDerivAt_K hK').deriv
    have hd : HasDerivAt (fun K' => A * (α * K' ^ (α - 1)) * L ^ (1 - α))
        (A * (α * ((α - 1) * K ^ (α - 1 - 1))) * L ^ (1 - α)) K :=
      (((Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hK.ne')).const_mul α).const_mul
        A).mul_const _
    rw [heq.deriv_eq, hd.deriv]
    have h1 : 0 < A * α * K ^ (α - 1 - 1) * L ^ (1 - α) := by positivity
    nlinarith
  · have heq : (deriv fun L' => productionCobbDouglas α K L' A) =ᶠ[𝓝 L]
        fun L' => A * K ^ α * ((1 - α) * L' ^ (1 - α - 1)) := by
      filter_upwards [lt_mem_nhds hL] with L' hL'
      exact (production_cobbDouglas_hasDerivAt_L hL').deriv
    have hd : HasDerivAt (fun L' => A * K ^ α * ((1 - α) * L' ^ (1 - α - 1)))
        (A * K ^ α * ((1 - α) * ((1 - α - 1) * L ^ (1 - α - 1 - 1)))) L :=
      ((Real.hasDerivAt_rpow_const (p := 1 - α - 1) (Or.inl hL.ne')).const_mul _).const_mul _
    rw [heq.deriv_eq, hd.deriv]
    have h1 : 0 < A * K ^ α * (1 - α) * L ^ (1 - α - 1 - 1) := by positivity
    nlinarith
  · unfold productionCobbDouglas
    rw [Real.mul_rpow hl.le hK, Real.mul_rpow hl.le hL]
    have : l ^ α * l ^ (1 - α) = l := by
      rw [← Real.rpow_add hl, show α + (1 - α) = 1 by ring, Real.rpow_one]
    calc A * (l ^ α * K ^ α) * (l ^ (1 - α) * L ^ (1 - α))
        = (l ^ α * l ^ (1 - α)) * (A * K ^ α * L ^ (1 - α)) := by ring
      _ = l * (A * K ^ α * L ^ (1 - α)) := by rw [this]

/-- Acemoglu, Example 2.1, MS p. 43: Cobb–Douglas with `0 < α < 1` satisfies the Inada
conditions, Assumption 2. -/
theorem example_2_1_assumption_2 {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    assumption_2 (productionCobbDouglas α) := by
  have h1α : 0 < 1 - α := by linarith
  refine ⟨fun L A hL hA => ?_, fun L A hL hA => ?_, fun K A hK hA => ?_, fun K A hK hA => ?_⟩
  · have h := (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hα1)).const_mul_atTop
      (show 0 < A * α * L ^ (1 - α) by positivity)
    exact h.congr' (production_cobbDouglas_deriv_K.mono fun K hK => hK.symm)
  · have h := (tendsto_rpow_neg_atTop h1α).const_mul (A * α * L ^ (1 - α))
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
    rw [(production_cobbDouglas_hasDerivAt_K hK).deriv, neg_sub]
    ring
  · have h := (tendsto_rpow_neg_nhdsGT_zero (show 1 - α - 1 < 0 by linarith)).const_mul_atTop
      (show 0 < A * K ^ α * (1 - α) by positivity)
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with L hL
    rw [(production_cobbDouglas_hasDerivAt_L hL).deriv]
    ring
  · have h := (tendsto_rpow_neg_atTop hα).const_mul (A * K ^ α * (1 - α))
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [(production_cobbDouglas_hasDerivAt_L hL).deriv, show 1 - α - 1 = -α by ring]
    ring

/-- Acemoglu, Example 2.1, MS p. 43: per worker, Cobb–Douglas is `y = A k^α`, and the intensive
form is a `Technology` (so `f(0) = 0` here). -/
theorem example_2_1_intensive {α A : ℝ} (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) :
    (fun k => productionCobbDouglas α k 1 A) = (fun k => A * k ^ α) ∧
      Technology (fun k => productionCobbDouglas α k 1 A) := by
  refine ⟨funext fun k => by simp [productionCobbDouglas], ?_⟩
  refine production_technology (example_2_1_assumption_1 hα hα1) (example_2_1_assumption_2 hα hα1)
    hA ?_
  simp [productionCobbDouglas, Real.zero_rpow hα.ne']

/-- Acemoglu, Example 2.1, MS pp. 43–44: the Cobb–Douglas factor prices,
`R = F_K = α A K^{α−1} L^{1−α} = α A k^{−(1−α)}` and
`w = F_L = (1 − α) A K^α L^{−α} = f(k) − k f'(k)`, with `k = K/L`. -/
theorem example_2_1_prices {α K L A : ℝ} (hK : 0 < K) (hL : 0 < L) :
    deriv (fun K' => productionCobbDouglas α K' L A) K = α * A * (K / L) ^ (-(1 - α)) ∧
      deriv (fun L' => productionCobbDouglas α K L' A) L = (1 - α) * A * K ^ α * L ^ (-α) ∧
      deriv (fun L' => productionCobbDouglas α K L' A) L =
        A * (K / L) ^ α - K / L * (α * A * (K / L) ^ (-(1 - α))) := by
  have hk : 0 < K / L := div_pos hK hL
  have hKα : K ^ α = (K / L) ^ α * L ^ α := by
    rw [Real.div_rpow hK.le hL.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hL α).ne']
  have hR : deriv (fun K' => productionCobbDouglas α K' L A) K = α * A * (K / L) ^ (-(1 - α)) := by
    rw [(production_cobbDouglas_hasDerivAt_K hK).deriv, Real.div_rpow hK.le hL.le,
      Real.rpow_neg hL.le, Real.rpow_neg hK.le, show α - 1 = -(1 - α) by ring,
      Real.rpow_neg hK.le]
    field_simp
  have hw : deriv (fun L' => productionCobbDouglas α K L' A) L =
      (1 - α) * A * K ^ α * L ^ (-α) := by
    rw [(production_cobbDouglas_hasDerivAt_L hL).deriv, show 1 - α - 1 = -α by ring]
    ring
  refine ⟨hR, hw, ?_⟩
  rw [hw]
  have hkpow : K / L * (K / L) ^ (-(1 - α)) = (K / L) ^ α := by
    have := Real.rpow_add hk 1 (-(1 - α))
    rw [Real.rpow_one] at this
    rw [← this]
    congr 1
    ring
  have hLα : L ^ (-α) = (L ^ α)⁻¹ := Real.rpow_neg hL.le α
  have hLpos : 0 < L ^ α := Real.rpow_pos_of_pos hL α
  calc (1 - α) * A * K ^ α * L ^ (-α) = (1 - α) * A * (K / L) ^ α := by
        rw [hKα, hLα]; field_simp
    _ = A * (K / L) ^ α - α * A * (K / L * (K / L) ^ (-(1 - α))) := by rw [hkpow]; ring
    _ = _ := by ring

/-- With `A = 0` the Cobb–Douglas function has `F_K = 0`, so Assumption 1 (`F_K > 0`) needs
`A > 0`: the book's `A ∈ ℝ₊` must exclude `0` for Example 2.1 to satisfy Assumption 1. -/
theorem example_2_1_A_zero {α K L : ℝ} (hK : 0 < K) :
    deriv (fun K' => productionCobbDouglas α K' L 0) K = 0 := by
  rw [(production_cobbDouglas_hasDerivAt_K hK).deriv]
  ring

/-! ### Exercise 2.1 -/

/-- The perspective `(K, L) ↦ L f(K/L)` of a concave `f` on `[0, ∞)` is concave on
`K ≥ 0, L > 0`. -/
theorem production_perspective_concave {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f) :
    ConcaveOn ℝ (Ici 0 ×ˢ Ioi 0) (fun p : ℝ × ℝ => p.2 * f (p.1 / p.2)) := by
  refine ⟨(convex_Ici 0).prod (convex_Ioi 0), ?_⟩
  rintro ⟨K₁, L₁⟩ ⟨hK₁, hL₁⟩ ⟨K₂, L₂⟩ ⟨hK₂, hL₂⟩ a b ha hb hab
  simp only [mem_Ici, mem_Ioi] at hK₁ hL₁ hK₂ hL₂
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  set Lm := a * L₁ + b * L₂ with hLm
  have hLmpos : 0 < Lm := by
    have hm : 0 < min L₁ L₂ := lt_min hL₁ hL₂
    have h1 := mul_le_mul_of_nonneg_left (min_le_left L₁ L₂) ha
    have h2 := mul_le_mul_of_nonneg_left (min_le_right L₁ L₂) hb
    have h3 : a * min L₁ L₂ + b * min L₁ L₂ = min L₁ L₂ := by rw [← add_mul, hab, one_mul]
    linarith
  have hw1 : 0 ≤ a * L₁ / Lm := div_nonneg (mul_nonneg ha hL₁.le) hLmpos.le
  have hw2 : 0 ≤ b * L₂ / Lm := div_nonneg (mul_nonneg hb hL₂.le) hLmpos.le
  have hwsum : a * L₁ / Lm + b * L₂ / Lm = 1 := by rw [← add_div, div_self hLmpos.ne']
  have hc := hf.2 (show K₁ / L₁ ∈ Ici 0 from div_nonneg hK₁ hL₁.le)
    (show K₂ / L₂ ∈ Ici 0 from div_nonneg hK₂ hL₂.le) hw1 hw2 hwsum
  simp only [smul_eq_mul] at hc
  have hpt : a * L₁ / Lm * (K₁ / L₁) + b * L₂ / Lm * (K₂ / L₂) = (a * K₁ + b * K₂) / Lm := by
    field_simp
  rw [hpt] at hc
  have hlhs : a * (L₁ * f (K₁ / L₁)) + b * (L₂ * f (K₂ / L₂)) =
      Lm * (a * L₁ / Lm * f (K₁ / L₁) + b * L₂ / Lm * f (K₂ / L₂)) := by
    field_simp
  rw [hlhs]
  exact mul_le_mul_of_nonneg_left hc hLmpos.le

/-- Acemoglu, Exercise 2.1, MS p. 80: Assumption 1 implies that `F(·, ·, A)` is concave in
`(K, L)` (on `K ≥ 0, L > 0`), but not strictly concave (it is linear along rays). -/
theorem exercise_2_1 {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) {A : ℝ} (hA : 0 < A) :
    ConcaveOn ℝ (Ici 0 ×ˢ Ioi 0) (fun p : ℝ × ℝ => F p.1 p.2 A) ∧
      ¬ StrictConcaveOn ℝ (Ici 0 ×ˢ Ioi 0) (fun p : ℝ × ℝ => F p.1 p.2 A) := by
  have hc : ContinuousOn (fun k => F k 1 A) (Ici 0) := by
    refine (h1.continuous A hA).comp (continuous_id.prodMk continuous_const).continuousOn ?_
    intro k hk
    exact ⟨hk, show (0 : ℝ) ≤ 1 by norm_num⟩
  have hfc : ConcaveOn ℝ (Ici 0) (fun k => F k 1 A) := by
    refine (strictConcaveOn_of_deriv2_neg (convex_Ici 0) hc fun k hk => ?_).concaveOn
    rw [interior_Ici] at hk
    exact h1.FKK_neg k 1 A hk one_pos hA
  have heq : EqOn (fun p : ℝ × ℝ => F p.1 p.2 A) (fun p : ℝ × ℝ => p.2 * F (p.1 / p.2) 1 A)
      (Ici 0 ×ˢ Ioi 0) := fun p hp => production_intensive_form h1 hp.1 hp.2 hA
  refine ⟨(production_perspective_concave hfc).congr heq.symm, fun hs => ?_⟩
  have hmem1 : ((1 : ℝ), (1 : ℝ)) ∈ Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hmem2 : ((2 : ℝ), (2 : ℝ)) ∈ Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
    ⟨by norm_num, by norm_num⟩
  have h := hs.2 hmem1 hmem2 (by simp) (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h
  have e1 := h1.crs 2 1 1 A two_pos zero_le_one zero_le_one hA
  have e2 := h1.crs (3 / 2) 1 1 A (by norm_num) zero_le_one zero_le_one hA
  norm_num at e1 e2 h
  rw [e1, e2] at h
  linarith

end Production

end Acemoglu.Solow

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The Solow model in discrete time: steady state and comparative statics (Acemoglu, §2.2)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 2, §2.2, MS pp. 40–50.

* (2.7)–(2.11) and (2.16): the aggregate law of motion and its per-worker form
  `k(t + 1) = s f(k(t)) + (1 − δ) k(t)` (`discreteSolowMap`): `equation_2_11`,
  `equation_2_11_nonneg`, `equation_2_16`.
* Definition 2.2 (equilibrium path): `definition_2_2`, with existence `definition_2_2_exists`.
  Definition 2.3 (steady-state equilibrium): `definition_2_3`; it holds exactly at stationary
  points of (2.16), `definition_2_3_iff`.
* Proposition 2.2 with `f(0) ≥ 0` (the book's generality, Figure 2.3; EconomicGrowth assumes
  `f(0) = 0`): `proposition_2_2` (unique positive steady state, (2.17), (2.18)–(2.19)),
  `proposition_2_2_zero` (`k = 0` is stationary iff `f(0) = 0`), `proposition_2_2_f0_pos`
  (with `f(0) > 0` the steady state is unique among all `k ≥ 0`), `proposition_2_2_limits`
  (`f(k)/k → ∞` at `0`, `→ 0` at `∞`). The EconomicGrowth form:
  `proposition_2_2_technology`. All of this is proved for the weakly concave
  `WeakIntensiveTechnology` (Exercise 2.6): `discreteSolow_existsUnique_steady`.
* (2.20): `equation_2_20`.
* Proposition 2.3 (`f = a f̃`): `proposition_2_3` (the six signs, from EconomicGrowth), the saving
  derivative `∂k*/∂s = δ k*² / (s² w*)`, `w* = f(k*) − k* f'(k*)`: `proposition_2_3_saving`.
  The printed formula has an extra factor `1/a`: `proposition_2_3_printed_ne`,
  `proposition_2_3_printed_false`.
* (2.21): `equation_2_21`. Proposition 2.4 (golden rule, `f'(k_gold) = δ`): `proposition_2_4`.
-/

namespace Acemoglu.Solow

open Set Filter Topology Solow1956.Neoclassical

section DiscreteSolow

/-- Acemoglu, (2.16), MS p. 44: the map `g(k) = s f(k) + (1 − δ) k` of the discrete-time Solow
model. (EconomicGrowth's `DiscreteTime.next f s δ 1` is the same map,
`discreteSolowMap_eq_next`.) -/
noncomputable def discreteSolowMap (f : ℝ → ℝ) (s δ k : ℝ) : ℝ := s * f k + (1 - δ) * k

theorem discreteSolowMap_eq_next (f : ℝ → ℝ) (s δ k : ℝ) :
    discreteSolowMap f s δ k = Solow1956.DiscreteTime.next f s δ 1 k :=
  (Solow1956.DiscreteTime.next_acemoglu s δ k).symm

/-- A positive `k` is stationary for (2.16) iff `s f(k) = δ k`. -/
theorem discreteSolowMap_eq_self_iff {f : ℝ → ℝ} {s δ k : ℝ} :
    discreteSolowMap f s δ k = k ↔ s * f k = δ * k := by
  unfold discreteSolowMap
  constructor <;> intro h <;> linarith

/-! ### A weakly concave technology with `f(0) ≥ 0` -/

/-- The intensive technology of Exercise 2.6: continuous on `[0, ∞)` with `f(0) ≥ 0`,
differentiable on `(0, ∞)`, (weakly) concave, with the Inada conditions. -/
structure WeakIntensiveTechnology (f : ℝ → ℝ) : Prop where
  continuous : ContinuousOn f (Ici 0)
  zero_nonneg : 0 ≤ f 0
  differentiable : ∀ k, 0 < k → DifferentiableAt ℝ f k
  concave : ConcaveOn ℝ (Ici 0) f
  inada_zero : Tendsto (deriv f) (𝓝[>] 0) atTop
  inada_top : Tendsto (deriv f) atTop (𝓝 0)

theorem IntensiveTechnology.toWeak {f : ℝ → ℝ} (h : IntensiveTechnology f) :
    WeakIntensiveTechnology f :=
  ⟨h.continuous, h.zero_nonneg, h.differentiable, h.concave.concaveOn, h.inada_zero,
    h.inada_top⟩

variable {f : ℝ → ℝ}

theorem WeakIntensiveTechnology.deriv_antitone (h : WeakIntensiveTechnology f) :
    AntitoneOn (deriv f) (Ioi 0) :=
  (h.concave.subset Ioi_subset_Ici_self (convex_Ioi 0)).antitoneOn_deriv
    fun k hk => h.differentiable k hk

/-- Concavity and `f' → 0` force `f' ≥ 0`. -/
theorem WeakIntensiveTechnology.deriv_nonneg (h : WeakIntensiveTechnology f) {k : ℝ}
    (hk : 0 < k) : 0 ≤ deriv f k := by
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨k', hk', hkk'⟩ :=
    ((h.inada_top.eventually (lt_mem_nhds hneg)).and (eventually_ge_atTop k)).exists
  have := h.deriv_antitone hk (hk.trans_le hkk') hkk'
  linarith

/-- `f(0) ≤ f(k) − k f'(k)`: the wage is at least `f(0)`. -/
theorem WeakIntensiveTechnology.zero_le_wage (h : WeakIntensiveTechnology f) {k : ℝ}
    (hk : 0 < k) : f 0 ≤ f k - k * deriv f k := by
  have hs := h.concave.deriv_le_slope (mem_Ici.mpr le_rfl : (0 : ℝ) ∈ Ici 0)
    (show k ∈ Ici 0 from hk.le) hk (h.differentiable k hk)
  rw [slope_def_field, sub_zero, le_div_iff₀ hk] at hs
  linarith

/-- The wage `f(k) − k f'(k)` is strictly positive: if `f(k) ≤ k f'(k)` then `f'` would be
bounded by `f'(k)` on `(0, k)`, against the Inada condition at zero. -/
theorem WeakIntensiveTechnology.wage_pos (h : WeakIntensiveTechnology f) {k : ℝ}
    (hk : 0 < k) : 0 < f k - k * deriv f k := by
  by_contra hle
  rw [not_lt] at hle
  have hbound : ∀ k', 0 < k' → k' < k → deriv f k' ≤ deriv f k := by
    intro k' hk' hlt
    have h1 := h.concave.deriv_le_slope (show k' ∈ Ici 0 from hk'.le)
      (show k ∈ Ici 0 from hk.le) hlt (h.differentiable k hk)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at h1
    have h2 := h.concave.deriv_le_slope (mem_Ici.mpr le_rfl : (0 : ℝ) ∈ Ici 0)
      (show k' ∈ Ici 0 from hk'.le) hk' (h.differentiable k' hk')
    rw [slope_def_field, sub_zero, le_div_iff₀ hk'] at h2
    have h0 := h.zero_nonneg
    have h3 : f k' ≤ k' * deriv f k := by nlinarith
    nlinarith
  obtain ⟨k', ⟨hbig, hk'pos⟩, hk'lt⟩ := (((h.inada_zero.eventually
    (eventually_gt_atTop (deriv f k))).and self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hk))).exists
  exact absurd (hbound k' hk'pos hk'lt) (not_le.mpr hbig)

/-- The average product `f(k)/k` is strictly decreasing on `(0, ∞)` (the step behind (2.20)). -/
theorem WeakIntensiveTechnology.average_strictAnti (h : WeakIntensiveTechnology f) :
    StrictAntiOn (fun k => f k / k) (Ioi 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) < a := ha
  have hb' : (0 : ℝ) < b := hb
  have hs := h.concave.slope_le_deriv (show a ∈ Ici 0 from ha'.le) (show b ∈ Ici 0 from hb'.le)
    hab (h.differentiable a ha')
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hab)] at hs
  have hw := h.wage_pos ha'
  simp only
  rw [div_lt_div_iff₀ hb' ha']
  nlinarith [mul_pos (sub_pos.mpr hab) hw]

/-- Existence and uniqueness of the positive steady state `s f(k) = δ k`, for a weakly concave
technology with `f(0) ≥ 0` (Propositions 2.2 and Exercise 2.6). The construction follows AKMM's
`solow_steady_existsUnique_weak`, without its `f(0) = 0`. -/
theorem discreteSolow_existsUnique_steady (h : WeakIntensiveTechnology f) {s δ : ℝ}
    (hs : 0 < s) (hδ : 0 < δ) : ∃! k : ℝ, 0 < k ∧ s * f k = δ * k := by
  -- a point near zero where saving exceeds depreciation
  obtain ⟨a, ha, hfa⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi 0).and
    (h.inada_zero.eventually (eventually_gt_atTop (δ / s)))).exists
  have ha' : (0 : ℝ) < a := ha
  have hga : δ * a < s * f a := by
    have hw := h.zero_le_wage ha'
    have h0 := h.zero_nonneg
    have := (div_lt_iff₀ hs).mp hfa
    nlinarith
  -- a large point where depreciation exceeds saving
  obtain ⟨b, hfb, hab⟩ := ((h.inada_top.eventually (gt_mem_nhds (div_pos hδ hs))).and
    (eventually_ge_atTop (a + 1))).exists
  have hb : 0 < b := by linarith
  set c := δ - s * deriv f b with hcdef
  have hcpos : 0 < c := by have := (lt_div_iff₀ hs).mp hfb; linarith
  set K := max (b + 1) ((s * f b - s * deriv f b * b) / c + 1) with hK
  have hbK : b < K := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hgK : s * f K - δ * K ≤ 0 := by
    have hsl := h.concave.slope_le_deriv (show b ∈ Ici 0 from hb.le)
      (show K ∈ Ici 0 from (hb.trans hbK).le) hbK (h.differentiable b hb)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hbK)] at hsl
    have h2 : (s * f b - s * deriv f b * b) / c + 1 ≤ K := le_max_right _ _
    have h3 : s * f b - s * deriv f b * b ≤ c * K := by
      have := (div_le_iff₀ hcpos).mp (by linarith : (s * f b - s * deriv f b * b) / c ≤ K)
      linarith
    have h4 := mul_le_mul_of_nonneg_left hsl hs.le
    nlinarith
  have haK : a ≤ K := by linarith
  have hcont : ContinuousOn (fun k => s * f k - δ * k) (Icc a K) :=
    ((h.continuous.mono (fun x hx => mem_Ici.mpr (ha'.le.trans hx.1))).const_mul s).sub
      (continuousOn_id.const_mul δ)
  obtain ⟨k, hk, hk0⟩ := intermediate_value_Icc' haK hcont
    ⟨hgK, by change 0 ≤ s * f a - δ * a; linarith⟩
  have hk0' : s * f k - δ * k = 0 := hk0
  have hkpos : 0 < k := ha'.trans_le hk.1
  refine ⟨k, ⟨hkpos, by linarith⟩, ?_⟩
  rintro y ⟨hy, hye⟩
  apply h.average_strictAnti.injOn (mem_Ioi.mpr hy) (mem_Ioi.mpr hkpos)
  change f y / y = f k / k
  rw [div_eq_div_iff hy.ne' hkpos.ne']
  have e1 : s * (f y * k) = δ * y * k := by rw [← mul_assoc, hye]
  have e2 : s * (f k * y) = δ * k * y := by rw [← mul_assoc, show s * f k = δ * k by linarith]
  have : s * (f y * k) = s * (f k * y) := by rw [e1, e2]; ring
  exact mul_left_cancel₀ hs.ne' this

/-! ### (2.11), (2.16) and Definitions 2.2–2.3 -/

/-- Acemoglu, (2.7)–(2.11), MS p. 41: from capital accumulation (2.7)
`K(t + 1) = (1 − δ) K(t) + I(t)`, the resource constraint (2.8) `Y = C + I`, saving equal to
investment `S = I`, and the saving rule (2.9) `S = sY` with `Y = F(K, L, A)`, follow
consumption (2.10) `C = (1 − s) Y` and the fundamental law of motion (2.11)
`K(t + 1) = s F(K(t), L(t), A(t)) + (1 − δ) K(t)`. -/
theorem equation_2_11 {F : ℝ → ℝ → ℝ → ℝ} {s δ : ℝ} {K Y C I S L A : ℕ → ℝ}
    (h7 : ∀ t, K (t + 1) = (1 - δ) * K t + I t) (h8 : ∀ t, Y t = C t + I t)
    (hSI : ∀ t, S t = I t) (h9 : ∀ t, S t = s * Y t) (hY : ∀ t, Y t = F (K t) (L t) (A t))
    (t : ℕ) :
    C t = (1 - s) * Y t ∧ K (t + 1) = s * F (K t) (L t) (A t) + (1 - δ) * K t := by
  have hI : I t = s * Y t := by rw [← hSI, h9]
  refine ⟨by linarith [h8 t], ?_⟩
  rw [h7, hI, hY]
  ring

/-- Acemoglu, (2.11), MS p. 41: with `0 ≤ s`, `δ ≤ 1` and `K(0) ≥ 0`, the aggregate law of motion
`K(t + 1) = s F(K(t), L(t), A(t)) + (1 − δ) K(t)` keeps the capital stock nonnegative. -/
theorem equation_2_11_nonneg {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) {s δ : ℝ}
    (hs : 0 ≤ s) (hδ : δ ≤ 1) {L A K : ℕ → ℝ} (hL : ∀ t, 0 ≤ L t) (hA : ∀ t, 0 < A t)
    (hK : ∀ t, K (t + 1) = s * F (K t) (L t) (A t) + (1 - δ) * K t) (hK0 : 0 ≤ K 0) (t : ℕ) :
    0 ≤ K t := by
  induction t with
  | zero => exact hK0
  | succ t ih =>
    rw [hK t]
    have := mul_nonneg hs (h1.nonneg _ _ _ ih (hL t) (hA t))
    have := mul_nonneg (sub_nonneg.mpr hδ) ih
    linarith

/-- Acemoglu, (2.16), MS p. 44: with constant labour `L > 0` and technology `A`, dividing (2.11)
by `L` gives `k(t + 1) = s f(k(t)) + (1 − δ) k(t)` for `k = K/L`, `f(k) = F(k, 1, A)`. -/
theorem equation_2_16 {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) {s δ L A : ℝ} (hL : 0 < L)
    (hA : 0 < A) {K : ℕ → ℝ} (hK : ∀ t, K (t + 1) = s * F (K t) L A + (1 - δ) * K t)
    (hnn : ∀ t, 0 ≤ K t) (t : ℕ) :
    K (t + 1) / L = discreteSolowMap (fun k => F k 1 A) s δ (K t / L) := by
  rw [hK t, production_intensive_form h1 (hnn t) hL hA, discreteSolowMap]
  field_simp

/-- Acemoglu, Definition 2.2, MS p. 42: given `L(t)`, `A(t)` and `K(0)`, an equilibrium path is a
sequence `(K, Y, C, w, R)` with `K` following (2.11), `Y = F(K, L, A)` (2.1),
`C = (1 − s) Y` (2.10), `w = F_L` (2.5) and `R = F_K` (2.6). -/
structure definition_2_2 (F : ℝ → ℝ → ℝ → ℝ) (s δ K₀ : ℝ) (L A K Y C w R : ℕ → ℝ) : Prop where
  initial : K 0 = K₀
  capital : ∀ t, K (t + 1) = s * F (K t) (L t) (A t) + (1 - δ) * K t
  output : ∀ t, Y t = F (K t) (L t) (A t)
  consumption : ∀ t, C t = (1 - s) * Y t
  wage : ∀ t, w t = deriv (fun L' => F (K t) L' (A t)) (L t)
  rental : ∀ t, R t = deriv (fun K' => F K' (L t) (A t)) (K t)

/-- The capital path of (2.11) from `K(0)`. -/
noncomputable def discreteSolowCapital (F : ℝ → ℝ → ℝ → ℝ) (s δ K₀ : ℝ) (L A : ℕ → ℝ) :
    ℕ → ℝ
  | 0 => K₀
  | t + 1 => s * F (discreteSolowCapital F s δ K₀ L A t) (L t) (A t) +
      (1 - δ) * discreteSolowCapital F s δ K₀ L A t

/-- Definition 2.2 is never empty: every `F`, `L`, `A`, `K(0)` has an equilibrium path, and its
capital path is unique. -/
theorem definition_2_2_exists (F : ℝ → ℝ → ℝ → ℝ) (s δ K₀ : ℝ) (L A : ℕ → ℝ) :
    (∃ K Y C w R : ℕ → ℝ, definition_2_2 F s δ K₀ L A K Y C w R) ∧
      ∀ K Y C w R K' Y' C' w' R', definition_2_2 F s δ K₀ L A K Y C w R →
        definition_2_2 F s δ K₀ L A K' Y' C' w' R' → K = K' := by
  refine ⟨⟨discreteSolowCapital F s δ K₀ L A,
    fun t => F (discreteSolowCapital F s δ K₀ L A t) (L t) (A t),
    fun t => (1 - s) * F (discreteSolowCapital F s δ K₀ L A t) (L t) (A t),
    fun t => deriv (fun L' => F (discreteSolowCapital F s δ K₀ L A t) L' (A t)) (L t),
    fun t => deriv (fun K' => F K' (L t) (A t)) (discreteSolowCapital F s δ K₀ L A t),
    ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩, ?_⟩
  intro K Y C w R K' Y' C' w' R' h h'
  funext t
  induction t with
  | zero => rw [h.initial, h'.initial]
  | succ t ih => rw [h.capital, h'.capital, ih]

/-- Acemoglu, Definition 2.3, MS p. 44: with constant `L` and `A`, a steady-state equilibrium is
an equilibrium path (from `K(0) = L k*`) along which `k(t) = K(t)/L = k*` for all `t`. -/
def definition_2_3 (F : ℝ → ℝ → ℝ → ℝ) (s δ L A kstar : ℝ) : Prop :=
  ∃ K Y C w R : ℕ → ℝ, definition_2_2 F s δ (L * kstar) (fun _ => L) (fun _ => A) K Y C w R ∧
    ∀ t, K t / L = kstar

/-- A steady-state equilibrium is exactly a stationary point of (2.16) (MS p. 44: "a stationary
point of the equilibrium difference equation"). -/
theorem definition_2_3_iff {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) {s δ L A kstar : ℝ}
    (hL : 0 < L) (hA : 0 < A) (hk : 0 ≤ kstar) :
    definition_2_3 F s δ L A kstar ↔
      discreteSolowMap (fun k => F k 1 A) s δ kstar = kstar := by
  constructor
  · rintro ⟨K, Y, C, w, R, hE, hconst⟩
    have hK0 : K 0 = L * kstar := hE.initial
    have hK1 : K 1 / L = kstar := hconst 1
    rw [hE.capital 0, hK0, production_intensive_form h1 (mul_nonneg hL.le hk) hL hA,
      show L * kstar / L = kstar by field_simp] at hK1
    rw [discreteSolowMap]
    calc s * F kstar 1 A + (1 - δ) * kstar
        = (s * (L * F kstar 1 A) + (1 - δ) * (L * kstar)) / L := by field_simp
      _ = kstar := hK1
  · intro hfix
    have hkF : F (L * kstar) L A = L * F kstar 1 A := by
      rw [production_intensive_form h1 (mul_nonneg hL.le hk) hL hA]
      field_simp
    refine ⟨fun _ => L * kstar, fun _ => F (L * kstar) L A, fun _ => (1 - s) * F (L * kstar) L A,
      fun _ => deriv (fun L' => F (L * kstar) L' A) L,
      fun _ => deriv (fun K' => F K' L A) (L * kstar),
      ⟨rfl, fun _ => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
      fun _ => by field_simp⟩
    rw [hkF]
    rw [discreteSolowMap] at hfix
    calc L * kstar = L * (s * F kstar 1 A + (1 - δ) * kstar) := by rw [hfix]
      _ = s * (L * F kstar 1 A) + (1 - δ) * (L * kstar) := by ring

/-! ### Proposition 2.2 -/

/-- Acemoglu, Proposition 2.2, MS p. 46, for a technology with `f(0) ≥ 0`: there is a unique
positive steady state `k*` of (2.16); it satisfies (2.17) `f(k*)/k* = δ/s`, and steady-state
consumption (2.19) is `c* = (1 − s) f(k*) = f(k*) − δ k*` (output per worker is (2.18)
`y* = f(k*)`). -/
theorem proposition_2_2 (h : IntensiveTechnology f) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    ∃! kstar : ℝ, 0 < kstar ∧ discreteSolowMap f s δ kstar = kstar ∧
      f kstar / kstar = δ / s ∧ (1 - s) * f kstar = f kstar - δ * kstar := by
  obtain ⟨k, ⟨hk, hkfix⟩, huniq⟩ := discreteSolow_existsUnique_steady h.toWeak hs hδ
  refine ⟨k, ⟨hk, discreteSolowMap_eq_self_iff.mpr hkfix, ?_, by linarith⟩, ?_⟩
  · rw [div_eq_div_iff hk.ne' hs.ne']; linarith
  · rintro y ⟨hy, hyfix, -, -⟩
    exact huniq y ⟨hy, discreteSolowMap_eq_self_iff.mp hyfix⟩

/-- Acemoglu, MS pp. 44–45 (the steady state at `k = 0` ignored by Proposition 2.2): `0` is a
stationary point of (2.16) iff `f(0) = 0` (given `s > 0`). -/
theorem proposition_2_2_zero {s δ : ℝ} (hs : 0 < s) :
    discreteSolowMap f s δ 0 = 0 ↔ f 0 = 0 := by
  simp [discreteSolowMap, hs.ne']

/-- Acemoglu, proof of Proposition 2.2, MS p. 46: `f(k)/k → ∞` as `k → 0` and `f(k)/k → 0` as
`k → ∞` (the book appeals to L'Hospital's rule; here concavity gives `f'(k) ≤ f(k)/k` and
`f(k)/k ≤ (f(b) − b f'(b))/k + f'(b)`). -/
theorem proposition_2_2_limits (h : WeakIntensiveTechnology f) :
    Tendsto (fun k => f k / k) (𝓝[>] 0) atTop ∧ Tendsto (fun k => f k / k) atTop (𝓝 0) := by
  have hfnn : ∀ k, 0 < k → 0 ≤ f k := fun k hk => by
    have := h.zero_le_wage hk
    have := mul_nonneg hk.le (h.deriv_nonneg hk)
    linarith [h.zero_nonneg]
  refine ⟨tendsto_atTop_mono' _ ?_ h.inada_zero, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with k hk
    have hk' : (0 : ℝ) < k := hk
    rw [le_div_iff₀ hk']
    have := h.zero_le_wage hk'
    linarith [h.zero_nonneg]
  · refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
      exact ha.trans_le (div_nonneg (hfnn k hk) hk.le)
    · obtain ⟨b, hb, hbpos⟩ := ((h.inada_top.eventually (gt_mem_nhds (half_pos ha))).and
        (eventually_gt_atTop (0 : ℝ))).exists
      set c := f b - b * deriv f b with hc
      have hcpos : 0 < c := h.wage_pos hbpos
      filter_upwards [eventually_gt_atTop (max b (2 * c / a))] with k hk
      have hbk : b < k := (le_max_left _ _).trans_lt hk
      have hck : 2 * c / a < k := (le_max_right _ _).trans_lt hk
      have hkpos : 0 < k := hbpos.trans hbk
      have hsl := h.concave.slope_le_deriv (mem_Ici.mpr hbpos.le) (mem_Ici.mpr hkpos.le) hbk
        (h.differentiable b hbpos)
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hbk)] at hsl
      have h2c : 2 * c < a * k := by rwa [div_lt_iff₀ ha, mul_comm k a] at hck
      rw [div_lt_iff₀ hkpos]
      nlinarith

/-- Acemoglu, Figure 2.3, MS pp. 45–46: if `f(0) > 0` (capital not essential), the steady state of
Proposition 2.2 is the unique stationary point of (2.16) among all `k ≥ 0`. -/
theorem proposition_2_2_f0_pos (h : IntensiveTechnology f) (hf0 : 0 < f 0) {s δ : ℝ}
    (hs : 0 < s) (hδ : 0 < δ) : ∃! kstar : ℝ, 0 ≤ kstar ∧ discreteSolowMap f s δ kstar = kstar := by
  obtain ⟨k, ⟨hk, hkfix⟩, huniq⟩ := discreteSolow_existsUnique_steady h.toWeak hs hδ
  refine ⟨k, ⟨hk.le, discreteSolowMap_eq_self_iff.mpr hkfix⟩, fun y ⟨hy, hyfix⟩ => ?_⟩
  rcases hy.eq_or_lt with h0 | hpos
  · rw [← h0] at hyfix
    exact absurd ((proposition_2_2_zero hs).mp hyfix) hf0.ne'
  · exact huniq y ⟨hpos, discreteSolowMap_eq_self_iff.mp hyfix⟩

/-- Acemoglu, Proposition 2.2, MS p. 46, in EconomicGrowth's form (`Technology`, so `f(0) = 0`,
and `δ ≤ 1`): the positive steady state is `DiscreteTime.steady h s δ 1`, with (2.17)–(2.19). -/
theorem proposition_2_2_technology (h : Technology f) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    0 < Solow1956.DiscreteTime.steady h s δ 1 ∧
      discreteSolowMap f s δ (Solow1956.DiscreteTime.steady h s δ 1) =
        Solow1956.DiscreteTime.steady h s δ 1 ∧
      s * f (Solow1956.DiscreteTime.steady h s δ 1) = δ * Solow1956.DiscreteTime.steady h s δ 1 ∧
      (∀ k, 0 < k → discreteSolowMap f s δ k = k → k = Solow1956.DiscreteTime.steady h s δ 1) := by
  have P : Solow1956.DiscreteTime.Params s δ 1 := ⟨hs, hδ1, one_pos, by linarith⟩
  obtain ⟨hk, hfix, hss, -⟩ := Solow1956.DiscreteTime.steady_state_equilibrium h P
  refine ⟨hk, by rw [discreteSolowMap_eq_next]; exact hfix, by
    rw [show (1 : ℝ) - 1 + δ = δ by ring] at hss; exact hss, fun k hk hkfix => ?_⟩
  rw [discreteSolowMap_eq_next] at hkfix
  exact (Solow1956.DiscreteTime.steady_eq h P hk hkfix).symm

/-- Acemoglu, (2.20), MS p. 47: `d/dk [f(k)/k] = (f'(k) k − f(k))/k² = −w/k²` with
`w = f(k) − k f'(k)`, and it is negative. -/
theorem equation_2_20 (h : IntensiveTechnology f) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun x => f x / x) (-(f k - k * deriv f k) / k ^ 2) k ∧
      -(f k - k * deriv f k) / k ^ 2 < 0 := by
  refine ⟨?_, div_neg_of_neg_of_pos (neg_neg_of_pos (h.toWeak.wage_pos hk)) (by positivity)⟩
  have := (h.differentiable k hk).hasDerivAt.div (hasDerivAt_id' k) hk.ne'
  convert this using 1
  ring

/-! ### Proposition 2.3 -/

/-- In Proposition 2.3, `f = a f̃`; the positive steady state for `(a f̃, s, δ)` is
EconomicGrowth's `steadyCapital h (s a) δ` for `f̃`. -/
theorem proposition_2_3_steady (h : Technology f) {a s δ : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hδ : 0 < δ) :
    0 < steadyCapital h (s * a) δ ∧
      discreteSolowMap (fun k => a * f k) s δ (steadyCapital h (s * a) δ) =
        steadyCapital h (s * a) δ := by
  obtain ⟨hk, hr⟩ := steadyCapital_spec h (mul_pos hs ha) hδ
  refine ⟨hk, discreteSolowMap_eq_self_iff.mpr ?_⟩
  unfold rate at hr
  linarith

/-- Acemoglu, Proposition 2.3, MS p. 48: with `f = a f̃`, the steady-state capital–labour ratio
`k*(a, s, δ)` rises with `a` and `s` and falls with `δ`, and so does steady-state output
`y*(a, s, δ) = a f̃(k*)`. Actual derivatives (EconomicGrowth's `acemoglu_capital_partials` and
`acemoglu_output_partials` with no population growth). -/
theorem proposition_2_3 (h : Technology f) {a s δ : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hδ : 0 < δ) :
    0 < deriv (fun a' => steadyCapital h (s * a') δ) a ∧
      0 < deriv (fun s' => steadyCapital h (s' * a) δ) s ∧
      deriv (fun δ' => steadyCapital h (s * a) δ') δ < 0 ∧
      0 < deriv (fun a' => a' * f (steadyCapital h (s * a') δ)) a ∧
      0 < deriv (fun s' => a * f (steadyCapital h (s' * a) δ)) s ∧
      deriv (fun δ' => a * f (steadyCapital h (s * a) δ')) δ < 0 := by
  have hm : (0 : ℝ) < δ + 0 := by linarith
  have hc := Solow1956.Neoclassical.acemoglu_capital_partials h ha hs hm
  have ho := Solow1956.Neoclassical.acemoglu_output_partials h ha hs hm
  simp only [add_zero] at hc ho
  exact ⟨hc.1, hc.2.1, hc.2.2.1, ho.1, ho.2.1, ho.2.2.1⟩

/-- Acemoglu, Proposition 2.3 (proof), MS p. 48, corrected: with `f = a f̃`,
`∂k*/∂s = δ k*² / (s² w*)` where `w* = f(k*) − k* f'(k*) = a (f̃(k*) − k* f̃'(k*))`. -/
theorem proposition_2_3_saving (h : Technology f) {a s δ : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hδ : 0 < δ) :
    HasDerivAt (fun s' => steadyCapital h (s' * a) δ)
      (δ * steadyCapital h (s * a) δ ^ 2 / (s ^ 2 * (a * (f (steadyCapital h (s * a) δ) -
        steadyCapital h (s * a) δ * deriv f (steadyCapital h (s * a) δ))))) s := by
  have hsave := steadyCapital_hasDerivAt_saving h (mul_pos hs ha) hδ
  have hcomp : HasDerivAt (fun s' => steadyCapital h (s' * a) δ)
      (savingResponse h (s * a) δ * a) s := by
    have h2 : HasDerivAt (fun s' : ℝ => s' * a) a s := by
      simpa using (hasDerivAt_id' s).mul_const a
    have := hsave.comp s h2
    exact this
  convert hcomp using 1
  set k := steadyCapital h (s * a) δ with hkdef
  have hk : 0 < k := (steadyCapital_spec h (mul_pos hs ha) hδ).1
  have hgap := h.output_gap hk
  have hw : 0 < f k - k * deriv f k := by nlinarith
  unfold savingResponse averageSlope
  rw [← hkdef]
  have hne : deriv f k * k - f k ≠ 0 := by intro h0; nlinarith
  have hne3 : k * deriv f k - f k ≠ 0 := by intro h0; nlinarith
  field_simp
  ring

/-- The printed formula of the proof of Proposition 2.3, `δ k*² / (a s² w*)`, is the true
derivative divided by `a`; it is wrong whenever `a ≠ 1`. -/
theorem proposition_2_3_printed_ne (h : Technology f) {a s δ : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (hs : 0 < s) (hδ : 0 < δ) :
    deriv (fun s' => steadyCapital h (s' * a) δ) s ≠
      δ * steadyCapital h (s * a) δ ^ 2 / (a * s ^ 2 * (a * (f (steadyCapital h (s * a) δ) -
        steadyCapital h (s * a) δ * deriv f (steadyCapital h (s * a) δ)))) := by
  rw [(proposition_2_3_saving h ha hs hδ).deriv]
  set k := steadyCapital h (s * a) δ
  have hk : 0 < k := (steadyCapital_spec h (mul_pos hs ha) hδ).1
  have hw : 0 < f k - k * deriv f k := by have := h.output_gap hk; nlinarith
  intro heq
  have hT : 0 < δ * k ^ 2 / (s ^ 2 * (a * (f k - k * deriv f k))) := by positivity
  have : δ * k ^ 2 / (a * s ^ 2 * (a * (f k - k * deriv f k))) =
      δ * k ^ 2 / (s ^ 2 * (a * (f k - k * deriv f k))) / a := by
    field_simp
  rw [this] at heq
  have h2 := (eq_div_iff ha.ne').mp heq
  have : δ * k ^ 2 / (s ^ 2 * (a * (f k - k * deriv f k))) * (a - 1) = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · exact hT.ne' h0
  · exact ha1 (by linarith)

/-- Acemoglu, Proposition 2.3 (proof), MS p. 48: the printed `∂k*/∂s = δ k*² / (a s² w*)` is
false (here for `f̃ = √k`, `a = 2`, `s = δ = 1/2`). -/
theorem proposition_2_3_printed_false :
    ¬ ∀ (g : ℝ → ℝ) (h : Technology g) (a s δ : ℝ), 0 < a → 0 < s → 0 < δ →
      deriv (fun s' => steadyCapital h (s' * a) δ) s =
        δ * steadyCapital h (s * a) δ ^ 2 / (a * s ^ 2 * (a * (g (steadyCapital h (s * a) δ) -
          steadyCapital h (s * a) δ * deriv g (steadyCapital h (s * a) δ)))) := by
  intro hall
  have hT := technology_rpow (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  exact proposition_2_3_printed_ne hT (a := 2) (s := 1 / 2) (δ := 1 / 2) two_pos (by norm_num)
    (by norm_num) (by norm_num) (hall _ hT 2 (1 / 2) (1 / 2) two_pos (by norm_num) (by norm_num))

/-! ### (2.21) and Proposition 2.4 -/

/-- Acemoglu, (2.21), MS p. 49: steady-state consumption `c*(s) = (1 − s) f(k*(s))` equals
`f(k*(s)) − δ k*(s)`, and `∂c*/∂s = (f'(k*(s)) − δ) ∂k*/∂s`. -/
theorem equation_2_21 (h : Technology f) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    (1 - s) * f (steadyCapital h s δ) = f (steadyCapital h s δ) - δ * steadyCapital h s δ ∧
      HasDerivAt (fun s' => (1 - s') * f (steadyCapital h s' δ))
        ((deriv f (steadyCapital h s δ) - δ) * savingResponse h s δ) s := by
  have hspec : ∀ s', 0 < s' →
      (1 - s') * f (steadyCapital h s' δ) =
        f (steadyCapital h s' δ) - δ * steadyCapital h s' δ := by
    intro s' hs'
    have hr := (steadyCapital_spec h hs' hδ).2
    unfold rate at hr
    linarith
  refine ⟨hspec s hs, ?_⟩
  have hk := (steadyCapital_spec h hs hδ).1
  have hsave := steadyCapital_hasDerivAt_saving h hs hδ
  have hf := (h.differentiable _ hk).hasDerivAt
  have hd : HasDerivAt (fun s' => f (steadyCapital h s' δ) - δ * steadyCapital h s' δ)
      (deriv f (steadyCapital h s δ) * savingResponse h s δ - δ * savingResponse h s δ) s :=
    (hf.comp s hsave).sub (hsave.const_mul δ)
  have heq : (fun s' => (1 - s') * f (steadyCapital h s' δ)) =ᶠ[𝓝 s]
      fun s' => f (steadyCapital h s' δ) - δ * steadyCapital h s' δ := by
    filter_upwards [lt_mem_nhds hs] with s' hs'
    exact hspec s' hs'
  rw [sub_mul]
  exact hd.congr_of_eventuallyEq heq

/-- Acemoglu, Proposition 2.4, MS p. 49: a unique saving rate `s_gold ∈ (0, 1)` maximises
steady-state consumption `(1 − s) f(k*(s))`, and its steady state `k*_gold` satisfies (2.22)
`f'(k*_gold) = δ` (EconomicGrowth's `acemoglu_golden_rule`). -/
theorem proposition_2_4 (h : Technology f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ kg sg : ℝ, 0 < kg ∧ deriv f kg = δ ∧ 0 < sg ∧ sg < 1 ∧ steadyCapital h sg δ = kg ∧
      ∀ s, 0 < s → s < 1 → s ≠ sg →
        (1 - s) * f (steadyCapital h s δ) < (1 - sg) * f kg := by
  have hst : ∀ s, Solow1956.DiscreteTime.steady h s δ 1 = steadyCapital h s δ := by
    intro s
    unfold Solow1956.DiscreteTime.steady
    rw [show (1 : ℝ) - 1 + δ = δ by ring]
  obtain ⟨kg, sg, hkg, hg, hsg, hsg1, hstock, hmax⟩ :=
    Solow1956.DiscreteTime.acemoglu_golden_rule h hδ
  refine ⟨kg, sg, hkg, hg, hsg, hsg1, by rw [← hst]; exact hstock, fun s hs hs1 hne => ?_⟩
  rw [← hst]
  exact hmax s hs hs1 hne

end DiscreteSolow

end Acemoglu.Solow

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Stability of difference equations (Acemoglu, §2.3)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 2, §2.3, MS pp. 51–53.

* Definition 2.4 (local and global asymptotic stability of a steady state of
  `x(t + 1) = G(x(t))`): `definition_2_4_local`, `definition_2_4_global`.
* Theorem 2.2 (linear systems `x(t + 1) = A x(t) + b` with all eigenvalues of `A` inside the
  unit circle): `theorem_2_2` (unique steady state, global stability), and the converse
  `theorem_2_2_converse`; the eigenvalue condition is Miao's `IsStableMatrix`, and the proof
  uses Miao's `tendsto_of_isStableMatrix`.
* Theorem 2.3 (local stability of `x(t + 1) = G(x(t))` in `ℝⁿ` when every eigenvalue of the
  Jacobian `DG(x*)` lies inside the unit circle): `theorem_2_3`, with the quantitative
  version `theorem_2_3_rate` (`‖x(t) − x*‖ ≤ C (3/4)^⌊t/N⌋ ‖x(0) − x*‖`). Only
  differentiability at `x*` is needed; `theorem_2_3_contDiff` is the book's `C¹` form. The proof:
  some power `A^N` has sup-norm operator bound `1/2` (`stability_exists_pow_contract`), so the
  iterate `G^N`, whose derivative at `x*` is `A^N`, is a local contraction
  (`stability_local_of_pow_contract`, in any normed space).
* Corollary 2.1: `corollary_2_1_linear`, `corollary_2_1_local` (from AKMM's
  `solow_local_stability`), `corollary_2_1_global`. The printed proof of the global part stops
  at `|x(t + 1) − x*| < |x(t) − x*|`; convergence needs a compactness step, done in
  `stability_global_of_dist_lt` (continuous `g`). Without continuity the inequality alone does
  not give convergence: `corollary_2_1_printed_proof_gap`.
-/

namespace Acemoglu.Solow

open Set Filter Topology
open scoped Matrix

section Stability

/-- Acemoglu, Definition 2.4, MS p. 51: the steady state `x*` of `x(t + 1) = G(x(t))` is
(locally) asymptotically stable if there is an open set `B ∋ x*` such that every solution
starting in `B` converges to `x*`. -/
def definition_2_4_local {α : Type*} [TopologicalSpace α] (G : α → α) (xs : α) : Prop :=
  ∃ B : Set α, IsOpen B ∧ xs ∈ B ∧
    ∀ x : ℕ → α, (∀ t, x (t + 1) = G (x t)) → x 0 ∈ B → Tendsto x atTop (𝓝 xs)

/-- Acemoglu, Definition 2.4, MS p. 51: `x*` is globally asymptotically stable if every
solution of `x(t + 1) = G(x(t))`, from any initial value, converges to `x*`. -/
def definition_2_4_global {α : Type*} [TopologicalSpace α] (G : α → α) (xs : α) : Prop :=
  ∀ x : ℕ → α, (∀ t, x (t + 1) = G (x t)) → Tendsto x atTop (𝓝 xs)

/-- Global asymptotic stability implies local asymptotic stability (take `B` the whole space). -/
theorem definition_2_4_global_local {α : Type*} [TopologicalSpace α] {G : α → α} {xs : α}
    (h : definition_2_4_global G xs) : definition_2_4_local G xs :=
  ⟨univ, isOpen_univ, mem_univ xs, fun x hx _ => h x hx⟩

/-- A solution of `x(t + 1) = G(x(t))` is the orbit of its initial value. -/
theorem stability_solution_eq_iterate {α : Type*} {G : α → α} {x : ℕ → α}
    (hx : ∀ t, x (t + 1) = G (x t)) (t : ℕ) : x t = G^[t] (x 0) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [hx t, ih, Function.iterate_succ_apply']

/-! ### Theorem 2.2: linear systems -/

/-- The deviation from a steady state of `x(t + 1) = A x(t) + b` is `Aᵗ (x(0) − x*)`. -/
theorem stability_linear_deviation {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b xs : Fin n → ℝ)
    (hxs : A *ᵥ xs + b = xs) {x : ℕ → Fin n → ℝ} (hx : ∀ t, x (t + 1) = A *ᵥ x t + b)
    (t : ℕ) : x t - xs = (A ^ t) *ᵥ (x 0 - xs) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih, hx t, Matrix.mulVec_sub]
    linear_combination hxs

/-- With all eigenvalues of `A` inside the unit circle, a vector fixed by `A` is zero. -/
theorem stability_fixed_vector_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : Miao.DifferenceEquations.IsStableMatrix (A.map Complex.ofRealHom)) {v : Fin n → ℝ}
    (hv : A *ᵥ v = v) : v = 0 := by
  have hpow : ∀ t : ℕ, (A ^ t) *ᵥ v = v := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hv, ih]
  have h := Miao.DifferenceEquations.tendsto_of_isStableMatrix A hA v
  simp only [hpow] at h
  exact tendsto_const_nhds_iff.mp h

/-- Acemoglu, Theorem 2.2, MS p. 52: if every eigenvalue of `A` lies strictly inside the unit
circle, then `x(t + 1) = A x(t) + b` has a unique steady state `x*` (`A x* + b = x*`), and it is
globally asymptotically stable: from every `x(0) ∈ ℝⁿ` the solution converges to `x*`. -/
theorem theorem_2_2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (hA : Miao.DifferenceEquations.IsStableMatrix (A.map Complex.ofRealHom)) :
    (∃! xs : Fin n → ℝ, A *ᵥ xs + b = xs) ∧
      ∀ xs, A *ᵥ xs + b = xs → definition_2_4_global (fun y => A *ᵥ y + b) xs := by
  have hdet : (1 - A).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    refine hv0 (stability_fixed_vector_zero A hA ?_)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
    exact hv.symm
  have hu : IsUnit (1 - A).det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨⟨(1 - A)⁻¹ *ᵥ b, ?_, ?_⟩, ?_⟩
  · have h1 : (1 - A) *ᵥ ((1 - A)⁻¹ *ᵥ b) = b := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
    linear_combination -h1
  · intro y hy
    have hfix := hy
    have h1 : (1 - A) *ᵥ y = b := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      linear_combination -hfix
    rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  · intro xs hxs x hx
    have h := Miao.DifferenceEquations.tendsto_of_isStableMatrix A hA (x 0 - xs)
    simp only [← stability_linear_deviation A b xs hxs hx] at h
    simpa using h.add_const xs

/-- The converse of Theorem 2.2 (Miao's Theorem 1.4.1, other direction): if every solution of
`x(t + 1) = A x(t) + b` converges to the steady state `x*`, all eigenvalues of `A` lie inside the
unit circle. -/
theorem theorem_2_2_converse {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b xs : Fin n → ℝ)
    (hxs : A *ᵥ xs + b = xs) (h : definition_2_4_global (fun y => A *ᵥ y + b) xs) :
    Miao.DifferenceEquations.IsStableMatrix (A.map Complex.ofRealHom) := by
  refine Miao.DifferenceEquations.isStableMatrix_of_tendsto A fun v => ?_
  set x : ℕ → Fin n → ℝ := fun t => (fun y => A *ᵥ y + b)^[t] (xs + v)
  have hx : ∀ t, x (t + 1) = A *ᵥ x t + b := fun t => Function.iterate_succ_apply' _ _ _
  have hlim := (h x hx).sub_const xs
  rw [sub_self] at hlim
  refine hlim.congr fun t => ?_
  rw [stability_linear_deviation A b xs hxs hx t]
  simp [x]

/-! ### Theorem 2.3: local stability from the linearisation -/

/-- If every eigenvalue of `A` lies inside the unit circle, some power `A^N` (`N ≥ 1`) has
sup-norm operator bound `1/2`. -/
theorem stability_exists_pow_contract {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : Miao.DifferenceEquations.IsStableMatrix (A.map Complex.ofRealHom)) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ v : Fin n → ℝ, ‖(A ^ N) *ᵥ v‖ ≤ ‖v‖ / 2 := by
  set ε : ℝ := 1 / (2 * ((n : ℝ) + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hcol : ∀ j : Fin n, ∀ᶠ t in atTop, ‖(A ^ t) *ᵥ Pi.single j 1‖ < ε := by
    intro j
    have h := Miao.DifferenceEquations.tendsto_of_isStableMatrix A hA (Pi.single j 1)
    exact (tendsto_zero_iff_norm_tendsto_zero.mp h).eventually (Iio_mem_nhds hε)
  obtain ⟨N, hN, hN1⟩ := ((eventually_all.mpr hcol).and (eventually_ge_atTop 1)).exists
  refine ⟨N, hN1, fun v => ?_⟩
  set M := A ^ N
  have hentry : ∀ i j, |M i j| ≤ ε := by
    intro i j
    have h1 : M i j = (M *ᵥ Pi.single j 1) i := by
      simp
    rw [h1]
    exact ((norm_le_pi_norm (M *ᵥ Pi.single j 1) i).trans (hN j).le)
  have hcoord : ∀ i, ‖(M *ᵥ v) i‖ ≤ ‖v‖ / 2 := by
    intro i
    rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
    calc |∑ j, M i j * v j| ≤ ∑ j, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, ε * ‖v‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hentry i j) (by simpa using norm_le_pi_norm v j) (abs_nonneg _)
            hε.le
      _ = n * ε * ‖v‖ := by simp [Finset.sum_const, mul_assoc]
      _ ≤ ‖v‖ / 2 := by
          have hn : (n : ℝ) * ε ≤ 1 / 2 := by
            rw [hεdef]
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          nlinarith [norm_nonneg v]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr hcoord

/-- Local contraction from a contracting power of the derivative, in any normed space: if
`G(x*) = x*`, `G` has derivative `L` at `x*` and `‖L^N v‖ ≤ ‖v‖/2` for some `N ≥ 1`, then there
are `ρ > 0` and `C ≥ 1` with `‖Gᵗ(x₀) − x*‖ ≤ C (3/4)^⌊t/N⌋ ‖x₀ − x*‖` whenever
`‖x₀ − x*‖ < ρ`. -/
theorem stability_local_of_pow_contract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → E} {L : E →L[ℝ] E} {xs : E} (hG : HasFDerivAt G L xs) (hfix : G xs = xs)
    {N : ℕ} (hN : 1 ≤ N) (hcontr : ∀ v, ‖(L ^ N) v‖ ≤ ‖v‖ / 2) :
    ∃ ρ > 0, ∃ C : ℝ, 1 ≤ C ∧ ∀ x₀, ‖x₀ - xs‖ < ρ →
      ∀ t, ‖G^[t] x₀ - xs‖ ≤ C * (3 / 4) ^ (t / N) * ‖x₀ - xs‖ := by
  -- one step: `‖G y − x*‖ ≤ C₁ ‖y − x*‖` near `x*`
  set C₁ : ℝ := ‖L‖ + 1 with hC₁
  have hC₁1 : 1 ≤ C₁ := by have := norm_nonneg L; linarith
  obtain ⟨r₂, hr₂, hstep⟩ : ∃ r₂ > 0, ∀ y, ‖y - xs‖ < r₂ → ‖G y - xs‖ ≤ C₁ * ‖y - xs‖ := by
    have hlo := hG.isLittleO.def (show (0 : ℝ) < 1 by norm_num)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hlo
    refine ⟨r, hr, fun y hy => ?_⟩
    have h1 := hball (by rwa [dist_eq_norm])
    rw [hfix, one_mul] at h1
    have h2 := L.le_opNorm (y - xs)
    have h3 : ‖G y - xs‖ ≤ ‖G y - xs - L (y - xs)‖ + ‖L (y - xs)‖ := by
      have := norm_add_le (G y - xs - L (y - xs)) (L (y - xs))
      rwa [sub_add_cancel] at this
    rw [hC₁]
    nlinarith [norm_nonneg (y - xs)]
  -- `N` steps: `‖G^N y − x*‖ ≤ (3/4) ‖y − x*‖` near `x*`
  have hGN : HasFDerivAt G^[N] (L ^ N) xs := hG.iterate hfix N
  have hfixN : G^[N] xs = xs := Function.iterate_fixed hfix N
  obtain ⟨r₁, hr₁, hcon⟩ : ∃ r₁ > 0, ∀ y, ‖y - xs‖ < r₁ →
      ‖G^[N] y - xs‖ ≤ 3 / 4 * ‖y - xs‖ := by
    have hlo := hGN.isLittleO.def (show (0 : ℝ) < 1 / 4 by norm_num)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hlo
    refine ⟨r, hr, fun y hy => ?_⟩
    have h1 := hball (by rwa [dist_eq_norm])
    rw [hfixN] at h1
    have h2 := hcontr (y - xs)
    have h3 : ‖G^[N] y - xs‖ ≤ ‖G^[N] y - xs - (L ^ N) (y - xs)‖ + ‖(L ^ N) (y - xs)‖ := by
      have := norm_add_le (G^[N] y - xs - (L ^ N) (y - xs)) ((L ^ N) (y - xs))
      rwa [sub_add_cancel] at this
    linarith
  set C : ℝ := C₁ ^ N with hC
  have hC1 : 1 ≤ C := one_le_pow₀ hC₁1
  have hCpos : 0 < C := by linarith
  set r : ℝ := min r₁ r₂ with hr
  have hrpos : 0 < r := lt_min hr₁ hr₂
  set ρ : ℝ := r / C with hρ
  have hρpos : 0 < ρ := div_pos hrpos hCpos
  have hρr : ρ ≤ r := div_le_self hrpos.le hC1
  have hCρ : C * ρ = r := by rw [hρ]; field_simp
  -- the first `N` steps stay where the one-step bound applies
  have hfirst : ∀ y, ‖y - xs‖ < ρ → ∀ j, j ≤ N → ‖G^[j] y - xs‖ ≤ C₁ ^ j * ‖y - xs‖ := by
    intro y hy j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj' := ih (by omega)
      have hpow : C₁ ^ j ≤ C := pow_le_pow_right₀ hC₁1 (by omega)
      have hlt : ‖G^[j] y - xs‖ < r₂ := by
        calc ‖G^[j] y - xs‖ ≤ C₁ ^ j * ‖y - xs‖ := hj'
          _ ≤ C * ‖y - xs‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
          _ < C * ρ := mul_lt_mul_of_pos_left hy hCpos
          _ = r := hCρ
          _ ≤ r₂ := min_le_right _ _
      rw [Function.iterate_succ_apply', pow_succ]
      calc ‖G (G^[j] y) - xs‖ ≤ C₁ * ‖G^[j] y - xs‖ := hstep _ hlt
        _ ≤ C₁ * (C₁ ^ j * ‖y - xs‖) := mul_le_mul_of_nonneg_left hj' (by linarith)
        _ = C₁ ^ j * C₁ * ‖y - xs‖ := by ring
  -- blocks of `N` steps contract
  have hblock : ∀ y, ‖y - xs‖ < ρ → ∀ m : ℕ, ‖G^[m * N] y - xs‖ ≤ (3 / 4) ^ m * ‖y - xs‖ := by
    intro y hy m
    induction m with
    | zero => simp
    | succ m ih =>
      have hlt : ‖G^[m * N] y - xs‖ < r₁ := by
        have h34 : (3 / 4 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc ‖G^[m * N] y - xs‖ ≤ (3 / 4) ^ m * ‖y - xs‖ := ih
          _ ≤ 1 * ‖y - xs‖ := mul_le_mul_of_nonneg_right h34 (norm_nonneg _)
          _ < ρ := by rw [one_mul]; exact hy
          _ ≤ r := hρr
          _ ≤ r₁ := min_le_left _ _
      rw [show (m + 1) * N = N + m * N by ring, Function.iterate_add_apply]
      calc ‖G^[N] (G^[m * N] y) - xs‖ ≤ 3 / 4 * ‖G^[m * N] y - xs‖ := hcon _ hlt
        _ ≤ 3 / 4 * ((3 / 4) ^ m * ‖y - xs‖) := by gcongr
        _ = (3 / 4) ^ (m + 1) * ‖y - xs‖ := by ring
  refine ⟨ρ, hρpos, C, hC1, fun x₀ hx₀ t => ?_⟩
  have hdecomp : G^[t] x₀ = G^[t % N] (G^[t / N * N] x₀) := by
    rw [← Function.iterate_add_apply, Nat.mod_add_div' t N]
  have hb := hblock x₀ hx₀ (t / N)
  have hyρ : ‖G^[t / N * N] x₀ - xs‖ < ρ := by
    have h34 : (3 / 4 : ℝ) ^ (t / N) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc ‖G^[t / N * N] x₀ - xs‖ ≤ (3 / 4) ^ (t / N) * ‖x₀ - xs‖ := hb
      _ ≤ 1 * ‖x₀ - xs‖ := mul_le_mul_of_nonneg_right h34 (norm_nonneg _)
      _ < ρ := by rw [one_mul]; exact hx₀
  have hmod := hfirst _ hyρ (t % N) (Nat.mod_lt t (by omega)).le
  have hpow : C₁ ^ (t % N) ≤ C := pow_le_pow_right₀ hC₁1 (Nat.mod_lt t (by omega)).le
  rw [hdecomp]
  calc ‖G^[t % N] (G^[t / N * N] x₀) - xs‖ ≤ C₁ ^ (t % N) * ‖G^[t / N * N] x₀ - xs‖ := hmod
    _ ≤ C * ((3 / 4) ^ (t / N) * ‖x₀ - xs‖) :=
        mul_le_mul hpow hb (norm_nonneg _) hCpos.le
    _ = C * (3 / 4) ^ (t / N) * ‖x₀ - xs‖ := by ring

/-- The matrix of a linear map on `ℝⁿ` represents its powers. -/
theorem stability_pow_apply_eq_mulVec {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (N : ℕ)
    (v : Fin n → ℝ) :
    (L ^ N) v = ((LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)) ^ N) *ᵥ v := by
  induction N generalizing v with
  | zero => simp
  | succ N ih =>
    rw [pow_succ]
    change (L ^ N) (L v) = _
    rw [ih, pow_succ, ← Matrix.mulVec_mulVec,
      ← Matrix.toLin'_apply (LinearMap.toMatrix' _), Matrix.toLin'_toMatrix']
    rfl

/-- Acemoglu, Theorem 2.3, MS p. 52, quantitative form: let `G : ℝⁿ → ℝⁿ` have the steady state
`x* = G(x*)` and be differentiable at `x*`, and let every eigenvalue of the Jacobian
`A = DG(x*)` lie strictly inside the unit circle. Then there are `ρ > 0`, `C ≥ 1` and `N ≥ 1`
such that every solution with `‖x(0) − x*‖ < ρ` satisfies
`‖x(t) − x*‖ ≤ C (3/4)^⌊t/N⌋ ‖x(0) − x*‖`, and so converges to `x*`. -/
theorem theorem_2_3_rate {n : ℕ} (G : (Fin n → ℝ) → Fin n → ℝ) (xs : Fin n → ℝ)
    (hfix : G xs = xs) (hG : DifferentiableAt ℝ G xs)
    (hA : Miao.DifferenceEquations.IsStableMatrix
      ((LinearMap.toMatrix' (fderiv ℝ G xs : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)).map
        Complex.ofRealHom)) :
    ∃ ρ > 0, ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ x : ℕ → Fin n → ℝ,
      (∀ t, x (t + 1) = G (x t)) → ‖x 0 - xs‖ < ρ →
        (∀ t, ‖x t - xs‖ ≤ C * (3 / 4) ^ (t / N) * ‖x 0 - xs‖) ∧
          Tendsto x atTop (𝓝 xs) := by
  obtain ⟨N, hN1, hNc⟩ := stability_exists_pow_contract _ hA
  have hcontr : ∀ v, ‖(fderiv ℝ G xs ^ N) v‖ ≤ ‖v‖ / 2 := fun v => by
    rw [stability_pow_apply_eq_mulVec]; exact hNc v
  obtain ⟨ρ, hρ, C, hC, hbound⟩ :=
    stability_local_of_pow_contract hG.hasFDerivAt hfix hN1 hcontr
  refine ⟨ρ, hρ, C, hC, N, hN1, fun x hx hx0 => ?_⟩
  have hb : ∀ t, ‖x t - xs‖ ≤ C * (3 / 4) ^ (t / N) * ‖x 0 - xs‖ := fun t => by
    rw [stability_solution_eq_iterate hx t]; exact hbound _ hx0 t
  refine ⟨hb, ?_⟩
  have hdiv : Tendsto (fun t : ℕ => t / N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b * N, fun t ht => (Nat.le_div_iff_mul_le hN1).mpr ht⟩
  have hgeo : Tendsto (fun t : ℕ => C * (3 / 4 : ℝ) ^ (t / N) * ‖x 0 - xs‖) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 3 / 4 by norm_num)
      (by norm_num)).comp hdiv
    have h2 := (h.const_mul C).mul_const ‖x 0 - xs‖
    simpa only [Function.comp_def, mul_zero, zero_mul] using h2
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun t => norm_nonneg _) hb hgeo)

/-- Acemoglu, Theorem 2.3, MS p. 52: if `G : ℝⁿ → ℝⁿ` is differentiable at a steady state
`x* = G(x*)` and every eigenvalue of `A = DG(x*)` lies strictly inside the unit circle, then
`x*` is locally asymptotically stable (Definition 2.4); the neighbourhood is an open ball. -/
theorem theorem_2_3 {n : ℕ} (G : (Fin n → ℝ) → Fin n → ℝ) (xs : Fin n → ℝ)
    (hfix : G xs = xs) (hG : DifferentiableAt ℝ G xs)
    (hA : Miao.DifferenceEquations.IsStableMatrix
      ((LinearMap.toMatrix' (fderiv ℝ G xs : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)).map
        Complex.ofRealHom)) :
    definition_2_4_local G xs := by
  obtain ⟨ρ, hρ, C, -, N, -, h⟩ := theorem_2_3_rate G xs hfix hG hA
  refine ⟨Metric.ball xs ρ, Metric.isOpen_ball, Metric.mem_ball_self hρ, fun x hx hx0 => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx0
  exact (h x hx hx0).2

/-- Acemoglu, Theorem 2.3, MS p. 52, with the book's hypothesis that `G` is continuously
differentiable at `x*`. -/
theorem theorem_2_3_contDiff {n : ℕ} (G : (Fin n → ℝ) → Fin n → ℝ) (xs : Fin n → ℝ)
    (hfix : G xs = xs) (hG : ContDiffAt ℝ 1 G xs)
    (hA : Miao.DifferenceEquations.IsStableMatrix
      ((LinearMap.toMatrix' (fderiv ℝ G xs : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)).map
        Complex.ofRealHom)) :
    definition_2_4_local G xs :=
  theorem_2_3 G xs hfix (hG.differentiableAt (by norm_num)) hA

/-! ### Corollary 2.1: the scalar case -/

/-- Acemoglu, Corollary 2.1 (first part), MS p. 52: for `|a| < 1`, the linear difference
equation `x(t + 1) = a x(t) + b` has the unique steady state `x* = b/(1 − a)`, and it is
globally asymptotically stable. -/
theorem corollary_2_1_linear {a b : ℝ} (ha : |a| < 1) :
    (∃! xs : ℝ, a * xs + b = xs) ∧ b / (1 - a) = a * (b / (1 - a)) + b ∧
      definition_2_4_global (fun x => a * x + b) (b / (1 - a)) := by
  have ha1 : a ≠ 1 := by
    intro h; rw [h, abs_one] at ha; exact lt_irrefl _ ha
  have hne : (1 - a) ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
  have hss := Acemoglu.DifferentialEquations.text_B_8_scalar_steady_state ha1 b
  refine ⟨⟨b / (1 - a), hss.symm, fun y hy => ?_⟩, hss, fun x hx =>
    Acemoglu.DifferentialEquations.text_B_8_scalar_tendsto ha hx⟩
  field_simp
  linarith

/-- Acemoglu, Corollary 2.1 (second part, local), MS pp. 52–53: if `g(x*) = x*`, `g` is
differentiable at `x*` and `|g'(x*)| < 1`, then `x*` is locally asymptotically stable
(AKMM's `solow_local_stability`; continuity of `g` is not needed). -/
theorem corollary_2_1_local {g : ℝ → ℝ} {xs g' : ℝ} (hg : HasDerivAt g g' xs)
    (hfix : g xs = xs) (hslope : |g'| < 1) : definition_2_4_local g xs := by
  obtain ⟨ε, hε, ρ, hρ0, hρ1, h⟩ := AKMM.Solow.solow_local_stability hg hfix hslope
  refine ⟨Metric.ball xs ε, Metric.isOpen_ball, Metric.mem_ball_self hε, fun x hx hx0 => ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hx0
  have hit : x = fun t => g^[t] (x 0) := funext (stability_solution_eq_iterate hx)
  rw [hit]
  exact (h (x 0) hx0).2

/-- The compactness step missing from the printed proof of Corollary 2.1: if `g` is continuous,
`g(x*) = x*` and `|g(x) − x*| < |x − x*|` for every `x ≠ x*`, then every solution of
`x(t + 1) = g(x(t))` converges to `x*`. (The distance to `x*` decreases to some `d`; a limit
point `y` of the bounded orbit has `|y − x*| = |g(y) − x*| = d`, so `d = 0`.) -/
theorem stability_global_of_dist_lt {g : ℝ → ℝ} {xs : ℝ} (hc : Continuous g) (hfix : g xs = xs)
    (hlt : ∀ x, x ≠ xs → |g x - xs| < |x - xs|) : definition_2_4_global g xs := by
  intro x hx
  set d : ℕ → ℝ := fun t => |x t - xs| with hd
  have hstep : ∀ t, d (t + 1) ≤ d t := by
    intro t
    simp only [hd, hx t]
    by_cases he : x t = xs
    · rw [he, hfix]
    · exact (hlt _ he).le
  have hanti : Antitone d := antitone_nat_of_succ_le hstep
  have hbdd : BddBelow (range d) := ⟨0, by rintro _ ⟨t, rfl⟩; exact abs_nonneg _⟩
  have hlim : Tendsto d atTop (𝓝 (⨅ t, d t)) := tendsto_atTop_ciInf hanti hbdd
  set D := ⨅ t, d t with hD
  have hD0 : 0 ≤ D := le_ciInf fun t => abs_nonneg _
  have hDzero : D = 0 := by
    by_contra hne
    have hDpos : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hne)
    have hmem : ∀ t, x t ∈ Metric.closedBall xs (d 0) := by
      intro t
      rw [Metric.mem_closedBall, Real.dist_eq]
      exact hanti (Nat.zero_le t)
    obtain ⟨y, -, φ, hφ, hy⟩ := (isCompact_closedBall xs (d 0)).tendsto_subseq hmem
    have h1 : Tendsto (fun k => d (φ k)) atTop (𝓝 |y - xs|) :=
      ((continuous_abs.comp (continuous_sub_right xs)).tendsto y).comp hy
    have h2 : Tendsto (fun k => d (φ k)) atTop (𝓝 D) := hlim.comp hφ.tendsto_atTop
    have hyD : |y - xs| = D := tendsto_nhds_unique h1 h2
    have h3 : Tendsto (fun k => d (φ k + 1)) atTop (𝓝 |g y - xs|) := by
      have : Tendsto (fun k => g (x (φ k))) atTop (𝓝 (g y)) := (hc.tendsto y).comp hy
      have h' := ((continuous_abs.comp (continuous_sub_right xs)).tendsto (g y)).comp this
      refine h'.congr fun k => ?_
      simp [hd, hx]
    have h4 : Tendsto (fun k => d (φ k + 1)) atTop (𝓝 D) :=
      hlim.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
    have hgyD : |g y - xs| = D := tendsto_nhds_unique h3 h4
    have hyne : y ≠ xs := by
      intro h; rw [h, sub_self, abs_zero] at hyD; exact hne hyD.symm
    have := hlt y hyne
    linarith
  rw [hDzero] at hlim
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hlim

/-- Acemoglu, Corollary 2.1 (second part, global), MS pp. 52–53: if `g` is differentiable on
`ℝ`, `g(x*) = x*` and `|g'(x)| < 1` for every `x`, then `x*` is globally asymptotically stable.
The mean value theorem gives `|g(x) − x*| < |x − x*|` for `x ≠ x*` (the printed proof stops
here), and `stability_global_of_dist_lt` supplies the convergence. -/
theorem corollary_2_1_global {g : ℝ → ℝ} {xs : ℝ} (hd : Differentiable ℝ g) (hfix : g xs = xs)
    (hslope : ∀ x, |deriv g x| < 1) : definition_2_4_global g xs := by
  refine stability_global_of_dist_lt hd.continuous hfix fun x hx => ?_
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope g hlt hd.continuous.continuousOn
      (fun y _ => (hd y).differentiableWithinAt)
    have hne : xs - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
    have heq : g xs - g x = deriv g c * (xs - x) := by rw [hc]; field_simp
    rw [hfix] at heq
    rw [abs_sub_comm, heq, abs_mul, abs_sub_comm x xs]
    exact mul_lt_of_lt_one_left (abs_pos.mpr hne) (hslope c)
  · obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope g hgt hd.continuous.continuousOn
      (fun y _ => (hd y).differentiableWithinAt)
    have hne : x - xs ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
    have heq : g x - g xs = deriv g c * (x - xs) := by rw [hc]; field_simp
    rw [hfix] at heq
    rw [heq, abs_mul]
    exact mul_lt_of_lt_one_left (abs_pos.mpr hne) (hslope c)

/-- The map `x ↦ (x + 1)/2` for `x > 1`, `x ↦ x/2` otherwise. -/
noncomputable def stabilityGapMap (x : ℝ) : ℝ := if 1 < x then (x + 1) / 2 else x / 2

/-- The printed proof of Corollary 2.1 (global part) only shows `|x(t + 1) − x*| < |x(t) − x*|`.
That inequality alone does not give convergence: `stabilityGapMap` fixes `0` and satisfies
`|g(x)| < |x|` for every `x ≠ 0`, yet the solution from `3` is `1 + 2 (1/2)ᵗ`, which tends to `1`.
(This map is discontinuous at `1`; for the book's differentiable `g` the corollary holds,
`corollary_2_1_global`.) -/
theorem corollary_2_1_printed_proof_gap :
    stabilityGapMap 0 = 0 ∧ (∀ x, x ≠ 0 → |stabilityGapMap x - 0| < |x - 0|) ∧
      ¬ definition_2_4_global stabilityGapMap 0 := by
  refine ⟨by norm_num [stabilityGapMap], fun x hx => ?_, ?_⟩
  · simp only [stabilityGapMap, sub_zero]
    split_ifs with h1
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
    · rw [abs_div, abs_two]
      have := abs_pos.mpr hx
      linarith
  · intro h
    set x : ℕ → ℝ := fun t => 1 + 2 * (1 / 2) ^ t with hxdef
    have hx : ∀ t, x (t + 1) = stabilityGapMap (x t) := by
      intro t
      have hpos : (0 : ℝ) < 2 * (1 / 2) ^ t := by positivity
      simp only [hxdef, stabilityGapMap, show 1 < 1 + 2 * (1 / 2 : ℝ) ^ t by linarith,
        ↓reduceIte, pow_succ]
      ring
    have hlim := h x hx
    have hge : ∀ t, 1 ≤ x t := fun t => by
      have : (0 : ℝ) ≤ 2 * (1 / 2) ^ t := by positivity
      simp only [hxdef]; linarith
    have := ge_of_tendsto' hlim hge
    norm_num at this

end Stability

end Acemoglu.Solow

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Transitional dynamics of the discrete-time Solow model (Acemoglu, §2.3)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 2, §2.3, MS pp. 53–55, and
Exercises 2.6–2.7 (MS p. 81).

* (2.28): `equation_2_28` (`f(k) > f(0) + k f'(k) ≥ k f'(k)`).
* Proposition 2.5 for a technology with `f(0) ≥ 0`: `proposition_2_5` (from every `k(0) > 0` the
  path is positive, strictly monotone toward `k*`, stays on its side, and converges),
  `proposition_2_5_local` (`g'(k*) ∈ (0, 1)` and local asymptotic stability, via Corollary 2.1),
  `proposition_2_5_f0_pos` (with `f(0) > 0`, also from `k(0) = 0`); EconomicGrowth's form
  `proposition_2_5_technology` (`IsPath.orbit`). The proof's `g'(k) > 0` needs `δ ≤ 1`, which the
  proposition does not state: `proposition_2_5_proof_printed_false` (a point with `g' < 0`) and
  `proposition_2_5_printed_false` (a non-monotone path) for `δ = 3`.
* Proposition 2.6 = Exercise 2.7 (wages rise and the rental rate falls along a path from below
  `k*`, the opposite from above): `proposition_2_6`, `exercise_2_7`,
  `proposition_2_6_technology` (EconomicGrowth's `factor_prices`).
* Exercise 2.6 (weak concavity): `exercise_2_6_concave` (joint weak concavity of `F` gives a
  concave `f`), `exercise_2_6_prop_2_2`, `exercise_2_6_prop_2_5` (monotone, not necessarily
  strictly monotone, convergence; general lemma `discreteSolow_weak_orbit`) and
  `exercise_2_6_prop_2_6` (Proposition 2.6 holds with weak monotonicity).
-/

namespace Acemoglu.Solow

open Set Filter Topology Solow1956.Neoclassical

section SolowDynamics

variable {f : ℝ → ℝ}

/-- Acemoglu, (2.28), MS p. 53: for a strictly concave differentiable `f` with `f(0) ≥ 0`,
`f(k) > f(0) + k f'(k) ≥ k f'(k)` for `k > 0`. -/
theorem equation_2_28 (h : IntensiveTechnology f) {k : ℝ} (hk : 0 < k) :
    f 0 + k * deriv f k < f k ∧ k * deriv f k ≤ f 0 + k * deriv f k := by
  have hs := h.concave.deriv_lt_slope (mem_Ici.mpr le_rfl : (0 : ℝ) ∈ Ici 0)
    (mem_Ici.mpr hk.le) hk (h.differentiable k hk)
  rw [slope_def_field, sub_zero, lt_div_iff₀ hk] at hs
  exact ⟨by linarith, by linarith [h.zero_nonneg]⟩

theorem IntensiveTechnology.strictMonoOn (h : IntensiveTechnology f) :
    StrictMonoOn f (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) h.continuous fun x hx =>
    h.marginal_positive x (by rwa [interior_Ici] at hx)

theorem WeakIntensiveTechnology.monotoneOn (h : WeakIntensiveTechnology f) :
    MonotoneOn f (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) h.continuous ?_ ?_
  · rw [interior_Ici]
    exact fun x hx => (h.differentiable x hx).differentiableWithinAt
  · rw [interior_Ici]
    exact fun x hx => h.deriv_nonneg hx

theorem discreteSolowMap_continuousOn (hc : ContinuousOn f (Ici 0)) (s δ : ℝ) :
    ContinuousOn (discreteSolowMap f s δ) (Ici 0) :=
  (hc.const_mul s).add (continuousOn_id.const_mul (1 - δ))

/-- Below a positive steady state the map lies above the diagonal. -/
theorem discreteSolow_below (h : WeakIntensiveTechnology f) {s δ ks y : ℝ} (hs : 0 < s)
    (hks : 0 < ks) (hfix : s * f ks = δ * ks) (hy : 0 < y) (hlt : y < ks) :
    y < discreteSolowMap f s δ y := by
  have ha := h.average_strictAnti hy hks hlt
  simp only at ha
  rw [div_lt_div_iff₀ hks hy] at ha
  have h1 := mul_lt_mul_of_pos_left ha hs
  unfold discreteSolowMap
  nlinarith

/-- Above a positive steady state the map lies below the diagonal. -/
theorem discreteSolow_above (h : WeakIntensiveTechnology f) {s δ ks y : ℝ} (hs : 0 < s)
    (hks : 0 < ks) (hfix : s * f ks = δ * ks) (hgt : ks < y) :
    discreteSolowMap f s δ y < y := by
  have hy : 0 < y := hks.trans hgt
  have ha := h.average_strictAnti hks hy hgt
  simp only at ha
  rw [div_lt_div_iff₀ hy hks] at ha
  have h1 := mul_lt_mul_of_pos_left ha hs
  unfold discreteSolowMap
  nlinarith

/-! ### Proposition 2.5 -/

/-- Acemoglu, Proposition 2.5, MS p. 53, for a technology with `f(0) ≥ 0` and `0 < δ ≤ 1`: let
`k*` be the positive steady state of (2.16). From every `k(0) > 0` the path is positive,
strictly increasing and below `k*` if `k(0) < k*`, strictly decreasing and above `k*` if
`k(0) > k*`, constant if `k(0) = k*`, and converges to `k*` (EconomicGrowth's
`Map.attracting_orbit`). -/
theorem proposition_2_5 (h : IntensiveTechnology f) {s δ : ℝ} (hs : 0 < s) (hδ1 : δ ≤ 1)
    {kstar : ℝ} (hks : 0 < kstar) (hfix : discreteSolowMap f s δ kstar = kstar)
    {k : ℕ → ℝ} (hk : ∀ t, k (t + 1) = discreteSolowMap f s δ (k t)) (hk0 : 0 < k 0) :
    (∀ t, 0 < k t) ∧ (k 0 < kstar → StrictMono k ∧ ∀ t, k t < kstar) ∧
      (kstar < k 0 → StrictAnti k ∧ ∀ t, kstar < k t) ∧ (k 0 = kstar → ∀ t, k t = kstar) ∧
      Tendsto k atTop (𝓝 kstar) := by
  have hfix' := discreteSolowMap_eq_self_iff.mp hfix
  have hmono : StrictMonoOn (discreteSolowMap f s δ) (Ioi 0) := by
    intro a ha b hb hab
    have h1 := mul_lt_mul_of_pos_left (h.strictMonoOn (mem_Ici.mpr (le_of_lt ha))
      (mem_Ici.mpr (le_of_lt hb)) hab) hs
    have h2 := mul_le_mul_of_nonneg_left hab.le (sub_nonneg.mpr hδ1)
    unfold discreteSolowMap
    linarith
  obtain ⟨hpos, hlow, hhigh, hconst, -, hlim⟩ := Solow1956.DiscreteTime.Map.attracting_orbit
    hmono ((discreteSolowMap_continuousOn h.continuous s δ).mono Ioi_subset_Ici_self) hks hfix
    (fun y hy hlt => discreteSolow_below h.toWeak hs hks hfix' hy hlt)
    (fun y hgt => discreteSolow_above h.toWeak hs hks hfix' hgt) hk0 hk
  exact ⟨hpos, hlow, hhigh, hconst, hlim⟩

/-- Acemoglu, Proposition 2.5 (local part of the proof), MS p. 53: `g'(k*) = s f'(k*) + 1 − δ`
lies in `(0, 1)` (using (2.28) and `δ ≤ 1`), so `k*` is locally asymptotically stable by
Corollary 2.1. -/
theorem proposition_2_5_local (h : IntensiveTechnology f) {s δ : ℝ} (hs : 0 < s) (hδ1 : δ ≤ 1)
    {kstar : ℝ} (hks : 0 < kstar) (hfix : discreteSolowMap f s δ kstar = kstar) :
    HasDerivAt (discreteSolowMap f s δ) (s * deriv f kstar + (1 - δ)) kstar ∧
      0 < s * deriv f kstar + (1 - δ) ∧ s * deriv f kstar + (1 - δ) < 1 ∧
      definition_2_4_local (discreteSolowMap f s δ) kstar := by
  have hfix' := discreteSolowMap_eq_self_iff.mp hfix
  have hd : HasDerivAt (discreteSolowMap f s δ) (s * deriv f kstar + (1 - δ)) kstar := by
    have h' : HasDerivAt (fun y => s * f y + (1 - δ) * y) (s * deriv f kstar + (1 - δ) * 1)
        kstar := ((h.differentiable kstar hks).hasDerivAt.const_mul s).add
      ((hasDerivAt_id' kstar).const_mul (1 - δ))
    rw [mul_one] at h'
    exact h'
  have hpos : 0 < s * deriv f kstar + (1 - δ) := by
    have := mul_pos hs (h.marginal_positive kstar hks); linarith
  have hlt : s * deriv f kstar + (1 - δ) < 1 := by
    have h28 := (equation_2_28 h hks).1
    have h0 := h.zero_nonneg
    have : s * (kstar * deriv f kstar) < δ * kstar := by nlinarith
    nlinarith
  refine ⟨hd, hpos, hlt, corollary_2_1_local hd hfix ?_⟩
  rw [abs_lt]
  exact ⟨by linarith, hlt⟩

/-- Acemoglu, Figure 2.3 (MS p. 46) with Proposition 2.5: if `f(0) > 0`, the path from `k(0) = 0`
also converges to `k*` (the first step is `k(1) = s f(0) > 0`). -/
theorem proposition_2_5_f0_pos (h : IntensiveTechnology f) (hf0 : 0 < f 0) {s δ : ℝ}
    (hs : 0 < s) (hδ1 : δ ≤ 1) {kstar : ℝ} (hks : 0 < kstar)
    (hfix : discreteSolowMap f s δ kstar = kstar) {k : ℕ → ℝ}
    (hk : ∀ t, k (t + 1) = discreteSolowMap f s δ (k t)) (hk0 : 0 ≤ k 0) :
    Tendsto k atTop (𝓝 kstar) := by
  have hk1 : 0 < k 1 := by
    rw [hk 0, discreteSolowMap]
    have h1 : 0 < s * f (k 0) := by
      rcases hk0.eq_or_lt with he | hlt
      · rw [← he]; exact mul_pos hs hf0
      · exact mul_pos hs (hf0.trans (h.strictMonoOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hlt.le)
          hlt))
    have := mul_nonneg (sub_nonneg.mpr hδ1) hk0
    linarith
  have := (proposition_2_5 h hs hδ1 hks hfix (k := fun t => k (t + 1))
    (fun t => hk (t + 1)) hk1).2.2.2.2
  exact (tendsto_add_atTop_iff_nat 1).mp this

/-- Acemoglu, Proposition 2.5, MS p. 53, in EconomicGrowth's form (`Technology`, `δ ≤ 1`):
every path of (2.16) from `k(0) > 0` converges monotonically to `DiscreteTime.steady h s δ 1`
(`IsPath.orbit`). -/
theorem proposition_2_5_technology (h : Technology f) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {k : ℕ → ℝ} (hk : ∀ t, k (t + 1) = discreteSolowMap f s δ (k t))
    (hk0 : 0 < k 0) :
    (∀ t, 0 < k t) ∧
      (k 0 < Solow1956.DiscreteTime.steady h s δ 1 →
        StrictMono k ∧ ∀ t, k t < Solow1956.DiscreteTime.steady h s δ 1) ∧
      (Solow1956.DiscreteTime.steady h s δ 1 < k 0 →
        StrictAnti k ∧ ∀ t, Solow1956.DiscreteTime.steady h s δ 1 < k t) ∧
      Tendsto k atTop (𝓝 (Solow1956.DiscreteTime.steady h s δ 1)) := by
  have P : Solow1956.DiscreteTime.Params s δ 1 := ⟨hs, hδ1, one_pos, by linarith⟩
  have hpath : Solow1956.DiscreteTime.IsPath f s δ 1 k :=
    ⟨hk0, fun t => by rw [hk t, discreteSolowMap_eq_next]⟩
  obtain ⟨hpos, hlow, hhigh, -, -, hlim⟩ := hpath.orbit h P
  exact ⟨hpos, hlow, hhigh, hlim⟩

/-- `(-7)^(1/2) = 0` for the real power function (negative base, `cos(π/2) = 0`). -/
theorem solowDynamics_rpow_neg_seven : (-7 : ℝ) ^ (1 / 2 : ℝ) = 0 := by
  rw [Real.rpow_def_of_neg (by norm_num), show 1 / 2 * Real.pi = Real.pi / 2 by ring,
    Real.cos_pi_div_two, mul_zero]

theorem solowDynamics_rpow_four : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Acemoglu, proof of Proposition 2.5, MS p. 53: "`g'(k) > 0` for all `k`" needs `δ ≤ 1`.
With `f = √k` (a `Technology`), `s = 1/2`, `δ = 3`: `g'(1) = 1/4 − 2 < 0`. -/
theorem proposition_2_5_proof_printed_false :
    Technology (fun k : ℝ => k ^ (1 / 2 : ℝ)) ∧
      HasDerivAt (discreteSolowMap (fun k : ℝ => k ^ (1 / 2 : ℝ)) (1 / 2) 3) (-7 / 4) 1 := by
  refine ⟨technology_rpow (by norm_num) (by norm_num), ?_⟩
  have h1 : HasDerivAt (fun k : ℝ => k ^ (1 / 2 : ℝ)) (1 / 2 * 1 ^ (1 / 2 - 1 : ℝ)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  have h2 : HasDerivAt (fun y : ℝ => 1 / 2 * y ^ (1 / 2 : ℝ) + (1 - 3) * y)
      (1 / 2 * (1 / 2 * 1 ^ (1 / 2 - 1 : ℝ)) + (1 - 3) * 1) 1 :=
    (h1.const_mul (1 / 2)).add ((hasDerivAt_id' (1 : ℝ)).const_mul (1 - 3))
  rw [Real.one_rpow, show (1 / 2 * (1 / 2 * 1) + (1 - 3) * 1 : ℝ) = -7 / 4 by norm_num] at h2
  exact h2

/-- Acemoglu, Proposition 2.5, MS p. 53, as printed (no `δ ≤ 1`) is false: with `f = √k`,
`s = 1/2`, `δ = 3` and `k(0) = 4`, the path is `4, −7, 14, …`, neither increasing nor
decreasing (and it leaves the positive reals). -/
theorem proposition_2_5_printed_false :
    ¬ ∀ (g : ℝ → ℝ), Technology g → ∀ s δ : ℝ, 0 < s → s < 1 → 0 < δ →
      ∀ k : ℕ → ℝ, (∀ t, k (t + 1) = discreteSolowMap g s δ (k t)) → 0 < k 0 →
        Monotone k ∨ Antitone k := by
  intro hall
  set k : ℕ → ℝ := fun t => (discreteSolowMap (fun x : ℝ => x ^ (1 / 2 : ℝ)) (1 / 2) 3)^[t] 4
    with hkdef
  have hk : ∀ t, k (t + 1) = discreteSolowMap (fun x : ℝ => x ^ (1 / 2 : ℝ)) (1 / 2) 3 (k t) :=
    fun t => Function.iterate_succ_apply' _ _ _
  have hk0 : k 0 = 4 := rfl
  have hk1 : k 1 = -7 := by
    rw [hk 0, hk0, discreteSolowMap, solowDynamics_rpow_four]; norm_num
  have hk2 : k 2 = 14 := by
    rw [hk 1, hk1, discreteSolowMap, solowDynamics_rpow_neg_seven]; norm_num
  rcases hall _ (technology_rpow (by norm_num) (by norm_num)) (1 / 2) 3 (by norm_num)
    (by norm_num) (by norm_num) k hk (by rw [hk0]; norm_num) with hm | ha
  · have := hm (show 0 ≤ 1 by norm_num)
    rw [hk0, hk1] at this
    norm_num at this
  · have := ha (show 1 ≤ 2 by norm_num)
    rw [hk1, hk2] at this
    norm_num at this

/-! ### Proposition 2.6 and Exercise 2.7 -/

/-- The competitive wage `w(k) = f(k) − k f'(k)` is strictly increasing for a strictly concave
`f` (EconomicGrowth's `wage_strictMono`, here without `f(0) = 0`). -/
theorem IntensiveTechnology.wage_strictMono (h : IntensiveTechnology f) :
    StrictMonoOn (Solow1956.DiscreteTime.wage f) (Ioi 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) < a := ha
  have hs := h.concave.deriv_lt_slope (mem_Ici.mpr ha'.le) (mem_Ici.mpr (ha'.trans hab).le) hab
    (h.differentiable b (ha'.trans hab))
  rw [slope_def_field] at hs
  have hs' := (lt_div_iff₀ (sub_pos.mpr hab)).mp hs
  have hm := (h.concave.subset Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv
    (fun x hx => h.differentiable x hx) ha hb hab
  unfold Solow1956.DiscreteTime.wage
  nlinarith

/-- Acemoglu, Proposition 2.6, MS p. 54 (`f(0) ≥ 0`, `0 < δ ≤ 1`): if `k(0) < k*` the wage
`w(t) = f(k(t)) − k(t) f'(k(t))` is strictly increasing and the rental rate `R(t) = f'(k(t))`
strictly decreasing; if `k(0) > k*` the opposite. -/
theorem proposition_2_6 (h : IntensiveTechnology f) {s δ : ℝ} (hs : 0 < s) (hδ1 : δ ≤ 1)
    {kstar : ℝ} (hks : 0 < kstar) (hfix : discreteSolowMap f s δ kstar = kstar)
    {k : ℕ → ℝ} (hk : ∀ t, k (t + 1) = discreteSolowMap f s δ (k t)) (hk0 : 0 < k 0) :
    (k 0 < kstar → StrictMono (fun t => Solow1956.DiscreteTime.wage f (k t)) ∧
        StrictAnti (fun t => deriv f (k t))) ∧
      (kstar < k 0 → StrictAnti (fun t => Solow1956.DiscreteTime.wage f (k t)) ∧
        StrictMono (fun t => deriv f (k t))) := by
  obtain ⟨hpos, hlow, hhigh, -, -⟩ := proposition_2_5 h hs hδ1 hks hfix hk hk0
  have hR := (h.concave.subset Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv
    (fun x hx => h.differentiable x hx)
  refine ⟨fun hlt => ⟨fun a b hab => ?_, fun a b hab => ?_⟩,
    fun hgt => ⟨fun a b hab => ?_, fun a b hab => ?_⟩⟩
  · exact h.wage_strictMono (hpos a) (hpos b) ((hlow hlt).1 hab)
  · exact hR (hpos a) (hpos b) ((hlow hlt).1 hab)
  · exact h.wage_strictMono (hpos b) (hpos a) ((hhigh hgt).1 hab)
  · exact hR (hpos b) (hpos a) ((hhigh hgt).1 hab)

/-- Acemoglu, Exercise 2.7, MS p. 81: prove Proposition 2.6. -/
theorem exercise_2_7 (h : IntensiveTechnology f) {s δ : ℝ} (hs : 0 < s) (hδ1 : δ ≤ 1)
    {kstar : ℝ} (hks : 0 < kstar) (hfix : discreteSolowMap f s δ kstar = kstar)
    {k : ℕ → ℝ} (hk : ∀ t, k (t + 1) = discreteSolowMap f s δ (k t)) (hk0 : 0 < k 0) :
    (k 0 < kstar → StrictMono (fun t => Solow1956.DiscreteTime.wage f (k t)) ∧
        StrictAnti (fun t => deriv f (k t))) ∧
      (kstar < k 0 → StrictAnti (fun t => Solow1956.DiscreteTime.wage f (k t)) ∧
        StrictMono (fun t => deriv f (k t))) :=
  proposition_2_6 h hs hδ1 hks hfix hk hk0

/-- Acemoglu, Proposition 2.6, MS p. 54, in EconomicGrowth's form (`factor_prices`). -/
theorem proposition_2_6_technology (h : Technology f) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {k : ℕ → ℝ} (hk : ∀ t, k (t + 1) = discreteSolowMap f s δ (k t))
    (hk0 : 0 < k 0) :
    (k 0 < Solow1956.DiscreteTime.steady h s δ 1 →
      StrictMono (fun t => Solow1956.DiscreteTime.wage f (k t)) ∧
        StrictAnti (fun t => deriv f (k t))) ∧
    (Solow1956.DiscreteTime.steady h s δ 1 < k 0 →
      StrictAnti (fun t => Solow1956.DiscreteTime.wage f (k t)) ∧
        StrictMono (fun t => deriv f (k t))) :=
  Solow1956.DiscreteTime.factor_prices h ⟨hs, hδ1, one_pos, by linarith⟩
    ⟨hk0, fun t => by rw [hk t, discreteSolowMap_eq_next]⟩

/-! ### Exercise 2.6: weak concavity -/

/-- Exercise 2.6, the bridge: if `F(·, ·, A)` is (weakly) concave in `(K, L)` on `K ≥ 0, L > 0`,
then `f(k) = F(k, 1, A)` is concave on `[0, ∞)`. -/
theorem exercise_2_6_concave {F : ℝ → ℝ → ℝ → ℝ} {A : ℝ}
    (hF : ConcaveOn ℝ (Ici 0 ×ˢ Ioi 0) (fun p : ℝ × ℝ => F p.1 p.2 A)) :
    ConcaveOn ℝ (Ici 0) (fun k => F k 1 A) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have h := hF.2 (show (x, (1 : ℝ)) ∈ Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨hx, by norm_num⟩)
    (show (y, (1 : ℝ)) ∈ Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨hy, by norm_num⟩) ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, hab] at h
  simpa only [smul_eq_mul] using h

/-- Acemoglu, Exercise 2.6 (Proposition 2.2), MS p. 81: with a weakly concave technology,
`f(0) ≥ 0` and the Inada conditions, the positive steady state of (2.16) exists and is
unique. -/
theorem exercise_2_6_prop_2_2 (h : WeakIntensiveTechnology f) {s δ : ℝ} (hs : 0 < s)
    (hδ : 0 < δ) : ∃! kstar : ℝ, 0 < kstar ∧ discreteSolowMap f s δ kstar = kstar := by
  obtain ⟨k, ⟨hk, hkfix⟩, huniq⟩ := discreteSolow_existsUnique_steady h hs hδ
  exact ⟨k, ⟨hk, discreteSolowMap_eq_self_iff.mpr hkfix⟩, fun y ⟨hy, hyfix⟩ =>
    huniq y ⟨hy, discreteSolowMap_eq_self_iff.mp hyfix⟩⟩

/-- Orbits of a monotone (not necessarily strictly monotone) map with a unique attracting
positive fixed point: positive, monotone toward `x*`, on its side, convergent. -/
theorem discreteSolow_weak_orbit {g : ℝ → ℝ} {xs : ℝ} {x : ℕ → ℝ}
    (hmono : MonotoneOn g (Ioi 0)) (hc : ContinuousOn g (Ioi 0)) (hxs : 0 < xs)
    (hfix : g xs = xs) (hbelow : ∀ y, 0 < y → y < xs → y < g y)
    (habove : ∀ y, xs < y → g y < y) (h0 : 0 < x 0) (hsucc : ∀ t, x (t + 1) = g (x t)) :
    (∀ t, 0 < x t) ∧ (x 0 ≤ xs → Monotone x ∧ ∀ t, x t ≤ xs) ∧
      (xs ≤ x 0 → Antitone x ∧ ∀ t, xs ≤ x t) ∧ Tendsto x atTop (𝓝 xs) := by
  have hlimit : ∀ L, 0 < L → Tendsto x atTop (𝓝 L) → L = xs := by
    intro L hL hx
    have h1 : Tendsto (fun t => x (t + 1)) atTop (𝓝 L) := hx.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun t => x (t + 1)) atTop (𝓝 (g L)) := by
      simp only [hsucc]
      exact ((hc.continuousAt (Ioi_mem_nhds hL)).tendsto).comp hx
    have hgL : g L = L := tendsto_nhds_unique h2 h1
    rcases lt_trichotomy L xs with hlt | heq | hgt
    · exact absurd hgL (ne_of_gt (hbelow L hL hlt))
    · exact heq
    · exact absurd hgL (ne_of_lt (habove L hgt))
  have hlow : x 0 ≤ xs → (∀ t, 0 < x t ∧ x t ≤ xs ∧ x t ≤ x (t + 1)) := by
    intro hx0 t
    induction t with
    | zero =>
      refine ⟨h0, hx0, ?_⟩
      rw [hsucc]
      rcases hx0.lt_or_eq with hlt | heq
      · exact (hbelow _ h0 hlt).le
      · rw [heq, hfix]
    | succ t ih =>
      obtain ⟨hp, hle, hstep⟩ := ih
      have hp' : 0 < x (t + 1) := hp.trans_le hstep
      have hle' : x (t + 1) ≤ xs := by rw [hsucc, ← hfix]; exact hmono hp hxs hle
      refine ⟨hp', hle', ?_⟩
      rw [hsucc (t + 1)]
      rcases hle'.lt_or_eq with hlt | heq
      · exact (hbelow _ hp' hlt).le
      · rw [heq, hfix]
  have hhigh : xs ≤ x 0 → (∀ t, xs ≤ x t ∧ x (t + 1) ≤ x t) := by
    intro hx0 t
    induction t with
    | zero =>
      refine ⟨hx0, ?_⟩
      rw [hsucc]
      rcases hx0.lt_or_eq with hlt | heq
      · exact (habove _ hlt).le
      · rw [← heq, hfix]
    | succ t ih =>
      obtain ⟨hge, hstep⟩ := ih
      have hge' : xs ≤ x (t + 1) := by
        rw [hsucc, ← hfix]; exact hmono hxs (hxs.trans_le hge) hge
      refine ⟨hge', ?_⟩
      rw [hsucc (t + 1)]
      rcases hge'.lt_or_eq with hlt | heq
      · exact (habove _ hlt).le
      · rw [← heq, hfix]
  have hpos : ∀ t, 0 < x t := by
    intro t
    rcases le_total (x 0) xs with hle | hge
    · exact (hlow hle t).1
    · exact hxs.trans_le (hhigh hge t).1
  refine ⟨hpos, fun hle => ⟨monotone_nat_of_le_succ fun t => (hlow hle t).2.2,
    fun t => (hlow hle t).2.1⟩, fun hge => ⟨antitone_nat_of_succ_le fun t => (hhigh hge t).2,
    fun t => (hhigh hge t).1⟩, ?_⟩
  rcases le_total (x 0) xs with hle | hge
  · have hm : Monotone x := monotone_nat_of_le_succ fun t => (hlow hle t).2.2
    have hbdd : BddAbove (range x) := ⟨xs, by rintro _ ⟨t, rfl⟩; exact (hlow hle t).2.1⟩
    have hx := tendsto_atTop_ciSup hm hbdd
    have hL : 0 < ⨆ t, x t := h0.trans_le (le_ciSup hbdd 0)
    rwa [hlimit _ hL hx] at hx
  · have hm : Antitone x := antitone_nat_of_succ_le fun t => (hhigh hge t).2
    have hbdd : BddBelow (range x) := ⟨xs, by rintro _ ⟨t, rfl⟩; exact (hhigh hge t).1⟩
    have hx := tendsto_atTop_ciInf hm hbdd
    have hL : 0 < ⨅ t, x t := hxs.trans_le (le_ciInf fun t => (hhigh hge t).1)
    rwa [hlimit _ hL hx] at hx

/-- Acemoglu, Exercise 2.6 (Proposition 2.5), MS p. 81: with a weakly concave technology and
`0 < δ ≤ 1`, every path from `k(0) > 0` is positive, monotone toward `k*`, stays on its side,
and converges to `k*`. (Monotone, not strictly: with a flat stretch of `f` and `δ = 1` the path
can reach `k*` in finite time.) -/
theorem exercise_2_6_prop_2_5 (h : WeakIntensiveTechnology f) {s δ : ℝ} (hs : 0 < s)
    (hδ1 : δ ≤ 1) {kstar : ℝ} (hks : 0 < kstar) (hfix : discreteSolowMap f s δ kstar = kstar)
    {k : ℕ → ℝ} (hk : ∀ t, k (t + 1) = discreteSolowMap f s δ (k t)) (hk0 : 0 < k 0) :
    (∀ t, 0 < k t) ∧ (k 0 ≤ kstar → Monotone k ∧ ∀ t, k t ≤ kstar) ∧
      (kstar ≤ k 0 → Antitone k ∧ ∀ t, kstar ≤ k t) ∧ Tendsto k atTop (𝓝 kstar) := by
  have hfix' := discreteSolowMap_eq_self_iff.mp hfix
  have hmono : MonotoneOn (discreteSolowMap f s δ) (Ioi 0) := by
    intro a ha b hb hab
    have h1 := mul_le_mul_of_nonneg_left (h.monotoneOn (mem_Ici.mpr (le_of_lt ha))
      (mem_Ici.mpr (le_of_lt hb)) hab) hs.le
    have h2 := mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hδ1)
    unfold discreteSolowMap
    linarith
  exact discreteSolow_weak_orbit hmono
    ((discreteSolowMap_continuousOn h.continuous s δ).mono Ioi_subset_Ici_self) hks hfix
    (fun y hy hlt => discreteSolow_below h hs hks hfix' hy hlt)
    (fun y hgt => discreteSolow_above h hs hks hfix' hgt) hk0 hk

/-- With a weakly concave `f`, the wage `f(k) − k f'(k)` is (weakly) increasing on `(0, ∞)`. -/
theorem WeakIntensiveTechnology.wage_monotoneOn (h : WeakIntensiveTechnology f) :
    MonotoneOn (Solow1956.DiscreteTime.wage f) (Ioi 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) < a := ha
  rcases hab.lt_or_eq with hlt | heq
  · have hs := h.concave.deriv_le_slope (mem_Ici.mpr ha'.le) (mem_Ici.mpr (ha'.trans hlt).le)
      hlt (h.differentiable b (ha'.trans hlt))
    rw [slope_def_field] at hs
    have hs' := (le_div_iff₀ (sub_pos.mpr hlt)).mp hs
    have hm := h.deriv_antitone ha hb hab
    unfold Solow1956.DiscreteTime.wage
    nlinarith
  · rw [heq]

/-- Acemoglu, Exercise 2.6 (modifying Proposition 2.6), MS p. 81: with a weakly concave
technology the factor-price monotonicity of Proposition 2.6 holds weakly: from below `k*` the
wage is nondecreasing and the rental rate nonincreasing; from above the opposite. -/
theorem exercise_2_6_prop_2_6 (h : WeakIntensiveTechnology f) {s δ : ℝ} (hs : 0 < s)
    (hδ1 : δ ≤ 1) {kstar : ℝ} (hks : 0 < kstar) (hfix : discreteSolowMap f s δ kstar = kstar)
    {k : ℕ → ℝ} (hk : ∀ t, k (t + 1) = discreteSolowMap f s δ (k t)) (hk0 : 0 < k 0) :
    (k 0 ≤ kstar → Monotone (fun t => Solow1956.DiscreteTime.wage f (k t)) ∧
        Antitone (fun t => deriv f (k t))) ∧
      (kstar ≤ k 0 → Antitone (fun t => Solow1956.DiscreteTime.wage f (k t)) ∧
        Monotone (fun t => deriv f (k t))) := by
  obtain ⟨hpos, hlow, hhigh, -⟩ := exercise_2_6_prop_2_5 h hs hδ1 hks hfix hk hk0
  refine ⟨fun hle => ⟨fun a b hab => ?_, fun a b hab => ?_⟩,
    fun hge => ⟨fun a b hab => ?_, fun a b hab => ?_⟩⟩
  · exact h.wage_monotoneOn (hpos a) (hpos b) ((hlow hle).1 hab)
  · exact h.deriv_antitone (hpos a) (hpos b) ((hlow hle).1 hab)
  · exact h.wage_monotoneOn (hpos b) (hpos a) ((hhigh hge).1 hab)
  · exact h.deriv_antitone (hpos b) (hpos a) ((hhigh hge).1 hab)

end SolowDynamics

end Acemoglu.Solow

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Scalar stability results for differential equations (Acemoglu §2.5, Theorem 2.6, Corollary 2.2)

Acemoglu, *Introduction to Modern Economic Growth*, §2.5, MS p. 60.

* Theorem 2.6: `theorem_2_6` (book form, `g : ℝ → ℝ` continuous) and `theorem_2_6_on` (on any
  interval `S`, e.g. `(0, ∞)` or `[0, ∞)`, as needed for Proposition 2.9). Every solution converges,
  also when solutions are not unique; the proof uses the nonincreasing squared distance
  `(x(t) - x*)²` and compactness.
* Corollary 2.2 (and Exercise 2.8): `corollary_2_2_linear` (`ẋ = a x`, `a < 0`; printed as a
  "difference" equation), `corollary_2_2_nonlinear` (`g'(x*) < 0`, from Appendix B's
  `section_B_4_local_stability`), `exercise_2_8`.
* Helpers: `scalarStab_antitoneOn`, `scalarStab_monotoneOn`, `scalarStab_sq_hasDerivAt`.
-/

namespace Acemoglu.Solow

open Filter Topology Set

section ScalarStability

/-- On `[a, ∞)`, a function with derivative `≤ 0` on `(a, ∞)` (and continuous) is antitone. -/
theorem scalarStab_antitoneOn {V V' : ℝ → ℝ} {a : ℝ}
    (hV : ∀ t, a ≤ t → HasDerivAt V (V' t) t) (hV' : ∀ t, a < t → V' t ≤ 0) :
    AntitoneOn V (Ici a) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := V') (convex_Ici a)
    (HasDerivAt.continuousOn fun t ht => hV t ht) (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Ici] at ht
    exact (hV t (le_of_lt ht)).hasDerivWithinAt
  · rw [interior_Ici] at ht
    exact hV' t ht

/-- On `[a, ∞)`, a function with derivative `≥ 0` on `(a, ∞)` (and continuous) is monotone. -/
theorem scalarStab_monotoneOn {V V' : ℝ → ℝ} {a : ℝ}
    (hV : ∀ t, a ≤ t → HasDerivAt V (V' t) t) (hV' : ∀ t, a < t → 0 ≤ V' t) :
    MonotoneOn V (Ici a) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := V') (convex_Ici a)
    (HasDerivAt.continuousOn fun t ht => hV t ht) (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Ici] at ht
    exact (hV t (le_of_lt ht)).hasDerivWithinAt
  · rw [interior_Ici] at ht
    exact hV' t ht

/-- The squared distance to `x*` along a solution of `ẋ = g(x)`. -/
theorem scalarStab_sq_hasDerivAt {g x : ℝ → ℝ} {xs t : ℝ} (hd : HasDerivAt x (g (x t)) t) :
    HasDerivAt (fun u => (x u - xs) ^ 2) (2 * ((x t - xs) * g (x t))) t := by
  have := (hd.sub_const xs).pow 2
  refine this.congr_deriv ?_
  push_cast
  ring

/-- **Theorem 2.6 on an interval.** Let `S` be an interval containing `x*`, `g` continuous on `S`,
positive on `S` below `x*` and negative on `S` above it. Then every solution of `ẋ = g(x)` on
`[0, ∞)` with values in `S` converges to `x*`. Works for merely continuous `g` (solutions need not
be unique): the squared distance `(x(t) - x*)²` is nonincreasing, and on the compact range of the
solution away from `x*` it decreases at a uniform rate. -/
theorem theorem_2_6_on {g : ℝ → ℝ} {xs : ℝ} {S : Set ℝ} (hS : S.OrdConnected) (hxsS : xs ∈ S)
    (hg : ContinuousOn g S) (hpos : ∀ y ∈ S, y < xs → 0 < g y)
    (hneg : ∀ y ∈ S, xs < y → g y < 0) {x : ℝ → ℝ} (hxS : ∀ t, 0 ≤ t → x t ∈ S)
    (hd : ∀ t, 0 ≤ t → HasDerivAt x (g (x t)) t) : Tendsto x atTop (𝓝 xs) := by
  have hstrict : ∀ y ∈ S, y ≠ xs → (y - xs) * g y < 0 := by
    intro y hy hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact mul_neg_of_neg_of_pos (by linarith) (hpos y hy h)
    · exact mul_neg_of_pos_of_neg (by linarith) (hneg y hy h)
  have hsign : ∀ y ∈ S, (y - xs) * g y ≤ 0 := by
    intro y hy
    by_cases h : y = xs
    · simp [h]
    · exact (hstrict y hy h).le
  set V := fun t => (x t - xs) ^ 2 with hVdef
  have hVd : ∀ t, 0 ≤ t → HasDerivAt V (2 * ((x t - xs) * g (x t))) t :=
    fun t ht => scalarStab_sq_hasDerivAt (hd t ht)
  have hVanti : AntitoneOn V (Ici 0) :=
    scalarStab_antitoneOn hVd fun t ht => by
      have := hsign (x t) (hxS t ht.le)
      linarith
  have hxc : ContinuousOn x (Ici 0) := HasDerivAt.continuousOn fun t ht => hd t ht
  set a := x 0 with ha
  -- the solution never crosses `x*`
  have hside : ∀ t, 0 ≤ t → 0 ≤ (x t - xs) * (a - xs) := by
    intro t ht
    by_contra hlt
    push Not at hlt
    have hmem : xs ∈ uIcc (x 0) (x t) := by
      have hane : a - xs ≠ 0 := by
        intro h
        rw [h, mul_zero] at hlt
        exact lt_irrefl 0 hlt
      rcases lt_or_gt_of_ne hane with h | h
      · have : 0 < x t - xs := by nlinarith
        exact Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)
      · have : x t - xs < 0 := by nlinarith
        exact Set.mem_uIcc.mpr (Or.inr ⟨by linarith, by linarith⟩)
    have hcont : ContinuousOn x (uIcc 0 t) := by
      rw [uIcc_of_le ht]
      exact hxc.mono Icc_subset_Ici_self
    obtain ⟨s, hs, hxs⟩ := intermediate_value_uIcc hcont hmem
    rw [uIcc_of_le ht] at hs
    have hVt : V t ≤ V s := hVanti hs.1 ht hs.2
    have hVs : V s = 0 := by simp [V, hxs]
    have : x t - xs = 0 := by
      have h0 : V t ≤ 0 := hVs ▸ hVt
      exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h0 (sq_nonneg _))
    rw [this, zero_mul] at hlt
    exact lt_irrefl 0 hlt
  have hrange : ∀ t, 0 ≤ t → x t ∈ Icc (min a xs) (max a xs) := by
    intro t ht
    have h1 := hside t ht
    have h2 : V t ≤ V 0 := hVanti self_mem_Ici ht ht
    have h2' : (x t - xs) ^ 2 ≤ (a - xs) ^ 2 := h2
    rcases le_total a xs with h | h
    · rw [min_eq_left h, max_eq_right h]
      constructor
      · by_contra hlt
        push Not at hlt
        nlinarith [mul_pos (sub_pos.2 hlt) (by linarith : 0 < 2 * xs - x t - a)]
      · by_contra hlt
        push Not at hlt
        have hax : a = xs := le_antisymm h (by nlinarith)
        rw [hax, sub_self] at h2'
        nlinarith [sq_pos_of_pos (sub_pos.2 hlt)]
    · rw [min_eq_right h, max_eq_left h]
      constructor
      · by_contra hlt
        push Not at hlt
        have hax : a = xs := le_antisymm (by nlinarith) h
        rw [hax, sub_self] at h2'
        nlinarith [sq_pos_of_pos (sub_pos.2 hlt)]
      · by_contra hlt
        push Not at hlt
        nlinarith [mul_pos (sub_pos.2 hlt) (by linarith : 0 < x t + a - 2 * xs)]
  have hKS : Icc (min a xs) (max a xs) ⊆ S := by
    have haS : a ∈ S := hxS 0 le_rfl
    rcases le_total a xs with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact hS.out haS hxsS
    · rw [min_eq_right h, max_eq_left h]
      exact hS.out hxsS haS
  -- for each `ε > 0`, the squared distance eventually drops below `ε`
  have hevent : ∀ ε > 0, ∃ t₀, 0 ≤ t₀ ∧ V t₀ < ε := by
    intro ε hε
    by_contra hno
    push Not at hno
    set Kε := Icc (min a xs) (max a xs) ∩ {y | ε ≤ (y - xs) ^ 2} with hKε
    have hKc : IsCompact Kε :=
      isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
    have hmemK : ∀ t, 0 ≤ t → x t ∈ Kε := fun t ht => ⟨hrange t ht, hno t ht⟩
    have hhc : ContinuousOn (fun y => (y - xs) * g y) Kε :=
      (continuousOn_id.sub continuousOn_const).mul
        (hg.mono (inter_subset_left.trans hKS))
    obtain ⟨y0, hy0, hmax⟩ := hKc.exists_isMaxOn ⟨x 0, hmemK 0 le_rfl⟩ hhc
    have hy0ne : y0 ≠ xs := by
      intro h
      have := hy0.2
      simp only [mem_ofPred_eq, h, sub_self] at this
      norm_num at this
      linarith
    set c := -((y0 - xs) * g y0) with hc
    have hcpos : 0 < c := by
      have := hstrict y0 (hKS hy0.1) hy0ne
      linarith
    have hW : AntitoneOn (fun t => V t + 2 * c * t) (Ici 0) := by
      refine scalarStab_antitoneOn (V' := fun t => 2 * ((x t - xs) * g (x t)) + 2 * c)
        (fun t ht => (hVd t ht).add ((hasDerivAt_id t).const_mul (2 * c) |>.congr_deriv
          (by simp))) fun t ht => ?_
      have := hmax (hmemK t ht.le)
      simp only [mem_ofPred_eq] at this
      linarith
    set T := V 0 / (2 * c) + 1 with hT
    have hTpos : 0 ≤ T := by
      have : 0 ≤ V 0 / (2 * c) := div_nonneg (sq_nonneg _) (by linarith)
      linarith
    have h1 := hW self_mem_Ici hTpos hTpos
    have h2 : 2 * c * T = V 0 + 2 * c := by
      rw [hT]
      field_simp
    simp only at h1
    have h3 := hno T hTpos
    nlinarith
  have hV0 : Tendsto V atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨t₀, ht₀, hV⟩ := hevent ε hε
    refine ⟨t₀, fun t ht => ?_⟩
    have := hVanti ht₀ (ht₀.trans ht) ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    linarith
  have hn : Tendsto (fun t => |x t - xs|) atTop (𝓝 0) := by
    have := hV0.sqrt
    simpa [V, Real.sqrt_sq_eq_abs] using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using hn

/-- Acemoglu, Theorem 2.6, MS p. 60: let `g : ℝ → ℝ` be continuous with a unique zero `x*`,
`g(x) < 0` for `x > x*` and `g(x) > 0` for `x < x*`. Then every solution of `ẋ = g(x)` (on
`[0, ∞)`, from any `x(0)`) converges to `x*`. The uniqueness of the zero is implied by the sign
conditions and is not used. Non-unique solutions (non-Lipschitz `g`) are covered. -/
theorem theorem_2_6 {g : ℝ → ℝ} (hg : Continuous g) {xs : ℝ} (_hzero : g xs = 0)
    (_huniq : ∀ y, g y = 0 → y = xs) (hneg : ∀ y, xs < y → g y < 0)
    (hpos : ∀ y, y < xs → 0 < g y) {x : ℝ → ℝ} (hd : ∀ t, 0 ≤ t → HasDerivAt x (g (x t)) t) :
    Tendsto x atTop (𝓝 xs) :=
  theorem_2_6_on (S := univ) ordConnected_univ (mem_univ xs) hg.continuousOn
    (fun y _ h => hpos y h) (fun y _ h => hneg y h) (fun _ _ => mem_univ _) hd

/-- Acemoglu, Corollary 2.2, MS p. 60, first part: for `a < 0`, every solution of `ẋ = a x`
converges to `0` (the printed statement calls this a "difference" equation; it is the differential
equation `ẋ = a x`). -/
theorem corollary_2_2_linear {a : ℝ} (ha : a < 0) {x : ℝ → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivAt x (a * x t) t) : Tendsto x atTop (𝓝 0) :=
  theorem_2_6 (g := fun y => a * y) (continuous_const.mul continuous_id) (by simp)
    (fun y hy => by simpa [ha.ne] using hy) (fun y hy => mul_neg_of_neg_of_pos ha hy)
    (fun y hy => mul_pos_of_neg_of_neg ha hy) hd

/-- Acemoglu, Corollary 2.2, MS p. 60, second part: if `g(x*) = 0` and `g` is differentiable at
`x*` with `g'(x*) < 0`, then `x*` is locally asymptotically stable; moreover
`|x(t) - x*|² ≤ |x(0) - x*|² e^{g'(x*) t / 2}`. From Appendix B (`section_B_4_local_stability`);
continuity of `g` is not needed. -/
theorem corollary_2_2_nonlinear {g : ℝ → ℝ} {xs g' : ℝ} (hg : HasDerivAt g g' xs)
    (hxs : g xs = 0) (hneg : g' < 0) :
    ∃ δ > 0, ∀ x : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (g (x t)) t) → |x 0 - xs| < δ →
      (∀ t, 0 ≤ t → |x t - xs| ^ 2 ≤ |x 0 - xs| ^ 2 * Real.exp (-(-g' / 2) * t)) ∧
        Tendsto x atTop (𝓝 xs) := by
  obtain ⟨δ, hδ, h⟩ := Acemoglu.DifferentialEquations.section_B_4_local_stability g
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g') xs hg.hasFDerivAt hxs
    (μ := -g') (by linarith) (fun v => by
      simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        smul_eq_mul, Real.norm_eq_abs, sq_abs, inner, star_trivial, RCLike.re_to_real]
      nlinarith [sq_nonneg v])
  refine ⟨δ, hδ, fun x hx hx0 => ?_⟩
  simpa [Real.norm_eq_abs] using h x hx (by simpa [Real.norm_eq_abs] using hx0)

/-- Acemoglu, Exercise 2.8, MS p. 81: proof of Corollary 2.2 (both parts). -/
theorem exercise_2_8 {a : ℝ} (ha : a < 0) {g : ℝ → ℝ} {xs g' : ℝ} (hg : HasDerivAt g g' xs)
    (hxs : g xs = 0) (hneg : g' < 0) :
    (∀ x : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (a * x t) t) → Tendsto x atTop (𝓝 0)) ∧
      ∃ δ > 0, ∀ x : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (g (x t)) t) → |x 0 - xs| < δ →
        Tendsto x atTop (𝓝 xs) := by
  refine ⟨fun x hd => corollary_2_2_linear ha hd, ?_⟩
  obtain ⟨δ, hδ, h⟩ := corollary_2_2_nonlinear hg hxs hneg
  exact ⟨δ, hδ, fun x hx hx0 => (h x hx hx0).2⟩

end ScalarStability

end Acemoglu.Solow

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Linear and linearised stability of differential equations (Acemoglu §2.5, Theorems 2.4–2.5)

Acemoglu, *Introduction to Modern Economic Growth*, §2.5, MS pp. 59–60. The hypothesis "all
eigenvalues of `A` have negative real parts" is `IsHurwitzMatrix A` (complex roots of
`det(A - μ I) = 0`, as Appendix B's `IsHyperbolic`).

* Key lemma: for Hurwitz `A`, `exp(tA) v → 0` for every `v ∈ ℝⁿ` (`hurwitz_exp_apply_tendsto`) and
  `‖exp(tA)‖ → 0` (`hurwitz_exp_norm_tendsto`). Proof: complexify, decompose into generalised
  eigenspaces (`Module.End.iSup_maxGenEigenspace_eq_top`); on the generalised eigenspace of `μ`,
  `exp(tA) w = e^{μt} Σ_{j<k} t^j/j! (A - μ)^j w` (`hurwitz_genEigen_tendsto`), which decays since
  `Re μ < 0`; the real and complex flows agree by uniqueness for linear systems (Appendix B).
* Theorem 2.4: `theorem_2_4` (every solution of `ẋ = Ax + b` on `[0, ∞)` tends to `x*`), with the
  steady state `theorem_2_4_steady_state` (`A` is invertible). Solutions on `[0, ∞)` are
  `exp(tA) x(0)`: `hurwitz_solution_eq_exp`.
* Theorem 2.5: `theorem_2_5` (open neighbourhood form), `theorem_2_5_bound` (with
  `‖x(t) - x*‖ ≤ C ‖x(0) - x*‖`), `theorem_2_5_jacobian` (`A` defined as the Jacobian of `G`).
  The general Banach-space statement `hurwitz_local_stability` assumes only `G` differentiable at
  `x*` with derivative `L` and `‖exp(tL)‖ → 0`; its proof compares the solution with the linear
  flow on a window `[0, T]` with `‖exp(TL)‖ ≤ 1/4` (barrier estimate `hurwitz_step_growth`,
  Grönwall `hurwitz_step_contract`) and iterates the halving.
* Non-vacuity: `hurwitz_neg_one`, and the Jordan block `hurwitz_jordan_block`, which is Hurwitz but
  not dissipative (`hurwitz_jordan_block_not_dissipative`), so it is outside Appendix B's
  `section_B_4_local_stability`.
-/

namespace Acemoglu.Solow

open Filter Topology Set NormedSpace Matrix
open Acemoglu.DifferentialEquations

section LinearStability

variable {n : ℕ}

/-- Acemoglu, §2.5, MS p. 59 (hypothesis of Theorems 2.4 and 2.5): every (complex) eigenvalue of
the real matrix `A` has negative real part, written with the characteristic equation
`det(A - μ I) = 0` as in Appendix B (`IsHyperbolic`). -/
def IsHurwitzMatrix (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ μ : ℂ, (A.map (algebraMap ℝ ℂ) - μ • 1).det = 0 → μ.re < 0

/-- A complex matrix acting on `ℂⁿ` as a continuous linear map. -/
noncomputable def hurwitzCLMc (M : Matrix (Fin n) (Fin n) ℂ) :
    (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)

theorem hurwitzCLMc_apply (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    hurwitzCLMc M v = M *ᵥ v := rfl

theorem hurwitz_smul_eq (c : ℂ) (X : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :
    c • X = algebraMap ℂ ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) c * X := by
  ext v i
  simp

theorem hurwitz_algebraMap_mul_apply (c : ℂ) (X : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
    (v : Fin n → ℂ) : (algebraMap ℂ ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) c * X) v = c • X v := by
  simp

theorem hurwitz_pow_apply (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (j : ℕ) (v : Fin n → ℂ) :
    ((hurwitzCLMc M - μ • 1) ^ j) v = ((M - μ • 1) ^ j) *ᵥ v := by
  induction j generalizing v with
  | zero => simp
  | succ j ih =>
    have h1 : ((hurwitzCLMc M - μ • 1) ^ (j + 1)) v =
        ((hurwitzCLMc M - μ • 1) ^ j) ((hurwitzCLMc M - μ • 1) v) := by
      rw [pow_succ]
      simp
    rw [h1, ih, pow_succ, ← Matrix.mulVec_mulVec]
    congr 1
    simp [hurwitzCLMc_apply, Matrix.sub_mulVec, Matrix.smul_mulVec]

/-- `t^j e^{r t} → 0` for `r < 0`. -/
theorem hurwitz_pow_mul_exp_tendsto (j : ℕ) {r : ℝ} (hr : r < 0) :
    Tendsto (fun t : ℝ => t ^ j * Real.exp (t * r)) atTop (𝓝 0) := by
  have hc : 0 < -r := by linarith
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
    (tendsto_id.const_mul_atTop hc)
  have h2 := h.const_mul ((-r)⁻¹ ^ j)
  rw [mul_zero] at h2
  refine h2.congr fun t => ?_
  simp only [Function.comp_def, id]
  have e1 : (-r)⁻¹ ^ j * (-r * t) ^ j = t ^ j := by
    rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
  have e2 : -(-r * t) = t * r := by ring
  rw [← mul_assoc, e1, e2]

/-- The exponential series applied to a vector killed by `N^k` is a finite sum. -/
theorem hurwitz_exp_apply_eq_sum (N : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (k : ℕ) (w : Fin n → ℂ)
    (hw : ∀ j, k ≤ j → (N ^ j) w = 0) (s : ℂ) :
    exp (s • N) w = ∑ j ∈ Finset.range k, ((j.factorial : ℂ)⁻¹ * s ^ j) • (N ^ j) w := by
  have hterm : ∀ j : ℕ, (((j.factorial : ℂ)⁻¹ • (s • N) ^ j) w) =
      ((j.factorial : ℂ)⁻¹ * s ^ j) • (N ^ j) w := by
    intro j
    rw [hurwitz_smul_eq s N, Commute.mul_pow (Algebra.commutes s N), ← map_pow,
      Algebra.smul_def ((j.factorial : ℂ)⁻¹)
        (algebraMap ℂ ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (s ^ j) * N ^ j),
      ← mul_assoc, ← map_mul, hurwitz_algebraMap_mul_apply]
  rw [congrFun (exp_eq_tsum ℂ) (s • N), tsum_apply (expSeries_summable' (𝕂 := ℂ) (s • N))]
  rw [tsum_eq_sum (s := Finset.range k)]
  · exact Finset.sum_congr rfl fun j _ => hterm j
  · intro j hj
    simp only [Finset.mem_range, not_lt] at hj
    rw [hterm j, hw j hj, smul_zero]

/-- Decay of `exp(tM) w` for a generalised eigenvector `w` of an eigenvalue with negative real
part. -/
theorem hurwitz_genEigen_tendsto (M : Matrix (Fin n) (Fin n) ℂ) {μ : ℂ} (hμ : μ.re < 0) (k : ℕ)
    (w : Fin n → ℂ) (hw : ((M - μ • 1) ^ k) *ᵥ w = 0) :
    Tendsto (fun t : ℝ => exp ((t : ℂ) • hurwitzCLMc M) w) atTop (𝓝 0) := by
  set N := hurwitzCLMc M - μ • (1 : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) with hNdef
  have hN : ∀ j, k ≤ j → (N ^ j) w = 0 := by
    intro j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [hNdef, hurwitz_pow_apply, add_comm, pow_add, ← Matrix.mulVec_mulVec, hw,
      Matrix.mulVec_zero]
  have hsplit : ∀ t : ℝ, exp ((t : ℂ) • hurwitzCLMc M) w =
      Complex.exp (t * μ) • exp ((t : ℂ) • N) w := by
    intro t
    have hM : (t : ℂ) • hurwitzCLMc M =
        algebraMap ℂ ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) ((t : ℂ) * μ) + (t : ℂ) • N := by
      ext v i
      simp [hNdef]
      ring
    have hc : Commute (algebraMap ℂ ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) ((t : ℂ) * μ))
        ((t : ℂ) • N) :=
      Algebra.commutes _ _
    let : NormedAlgebra ℚ ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :=
      NormedAlgebra.restrictScalars ℚ ℂ ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
    rw [hM, NormedSpace.exp_add_of_commute hc, ← algebraMap_exp_comm, hurwitz_algebraMap_mul_apply,
      Complex.exp_eq_exp_ℂ]
  have hbound : ∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • hurwitzCLMc M) w‖ ≤
      ∑ j ∈ Finset.range k, (t ^ j * Real.exp (t * μ.re)) * ‖(N ^ j) w‖ := by
    intro t ht
    rw [hsplit, norm_smul, Complex.norm_exp, hurwitz_exp_apply_eq_sum N k w hN,
      Complex.re_ofReal_mul]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht, Complex.norm_natCast]
    have hf : (j.factorial : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j))
    have h1 : (j.factorial : ℝ)⁻¹ * t ^ j ≤ t ^ j := by
      have := pow_nonneg ht j
      nlinarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) j.factorial)]
    have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg ((N ^ j) w))
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (t * μ.re)).le
    linarith [h3]
  have hlim : Tendsto (fun t : ℝ => ∑ j ∈ Finset.range k,
      (t ^ j * Real.exp (t * μ.re)) * ‖(N ^ j) w‖) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range k) fun j _ =>
      (hurwitz_pow_mul_exp_tendsto j hμ).mul_const ‖(N ^ j) w‖
    simpa using this
  exact squeeze_zero_norm' (eventually_atTop.mpr ⟨0, hbound⟩) hlim

/-- Every solution of the complex linear system `z' = M z` decays when every eigenvalue of `M` has
negative real part: decompose `w` into generalised eigenvectors. -/
theorem hurwitz_complex_tendsto (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ μ : ℂ, (M - μ • 1).det = 0 → μ.re < 0) (w : Fin n → ℂ) :
    Tendsto (fun t : ℝ => exp ((t : ℂ) • hurwitzCLMc M) w) atTop (𝓝 0) := by
  have hw : w ∈ ⨆ μ, Module.End.maxGenEigenspace (Matrix.toLin' M) μ := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]
    trivial
  refine Submodule.iSup_induction _
    (motive := fun w => Tendsto (fun t : ℝ => exp ((t : ℂ) • hurwitzCLMc M) w) atTop (𝓝 0))
    hw ?_ ?_ ?_
  · intro μ v hv
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hv
    have hk' : ((M - μ • 1) ^ k) *ᵥ v = 0 := by
      have e : (Matrix.toLin' M - μ • 1) ^ k = Matrix.toLin' ((M - μ • 1) ^ k) := by
        rw [Matrix.toLin'_pow, map_sub, map_smul, Matrix.toLin'_one]
        rfl
      rw [e, Matrix.toLin'_apply] at hk
      exact hk
    by_cases hv0 : v = 0
    · subst hv0
      simp
    · have hdet : (M - μ • 1).det = 0 := by
        have h1 : ((M - μ • 1) ^ k).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hk'⟩
        rw [Matrix.det_pow] at h1
        exact pow_eq_zero_iff'.mp h1 |>.1
      exact hurwitz_genEigen_tendsto M (hM μ hdet) k v hk'
  · simp
  · intro x y hx hy
    simpa using hx.add hy

/-- The complexification map `ℝⁿ → ℂⁿ`. -/
noncomputable def hurwitzComplexify : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

theorem hurwitzComplexify_apply (u : Fin n → ℝ) (i : Fin n) :
    hurwitzComplexify u i = (u i : ℂ) := rfl

/-- **Key lemma for Theorem 2.4.** If `A` is Hurwitz then `exp(tA) v → 0` for every `v ∈ ℝⁿ`. -/
theorem hurwitz_exp_apply_tendsto {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsHurwitzMatrix A)
    (v : Fin n → ℝ) :
    Tendsto (fun t : ℝ => exp (t • matrixCLM A) v) atTop (𝓝 0) := by
  set M := A.map (algebraMap ℝ ℂ) with hMdef
  set C := (hurwitzComplexify : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ))
  have hC : ∀ u, C (A *ᵥ u) = M *ᵥ C u := by
    intro u
    funext i
    exact RingHom.map_mulVec (algebraMap ℝ ℂ) A u i
  set Lc := (hurwitzCLMc M).restrictScalars ℝ
  set z := fun t : ℝ => C (exp (t • matrixCLM A) v) with hzdef
  set Z := fun t : ℝ => exp ((t : ℂ) • hurwitzCLMc M) (C v) with hZdef
  have hz : ∀ t, HasDerivAt z (Lc (z t)) t := by
    intro t
    have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (matrixCLM A) t).clm_apply
      (hasDerivAt_const t v)
    have h2 := C.hasFDerivAt.comp_hasDerivAt t h1
    refine h2.congr_deriv ?_
    simp [Lc, z, matrixCLM_apply, hC, hurwitzCLMc_apply]
  have hZ : ∀ t, HasDerivAt Z (Lc (Z t)) t := by
    intro t
    have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℂ) (hurwitzCLMc M) (t : ℂ)).clm_apply
      (hasDerivAt_const (t : ℂ) (C v))
    have h2 := h1.scomp t (Complex.ofRealCLM.hasDerivAt (x := t))
    have hcs : ((t : ℂ) • hurwitzCLMc M) = (t • hurwitzCLMc M) := by
      ext u i
      simp
    refine h2.congr_deriv ?_
    simp [Lc, Z, hcs]
  have heq : z = Z :=
    linearODE_unique (fun _ => Lc) continuous_const hz hZ (t₀ := 0) (by
      have h0 : ((0 : ℝ) : ℂ) • hurwitzCLMc M = 0 := by
        ext u i
        simp
      simp only [z, Z, zero_smul, NormedSpace.exp_zero, h0]
      rfl)
  have hR : Continuous (fun w : Fin n → ℂ => fun i => (w i).re) := by fun_prop
  have hlim := (hR.tendsto 0).comp (hurwitz_complex_tendsto M hA (C v))
  have hRC : ∀ u : Fin n → ℝ, (fun i => (C u i).re) = u := by
    intro u
    funext i
    simp [C, hurwitzComplexify_apply]
  refine (hlim.congr fun t => ?_).trans (le_of_eq (congrArg 𝓝 (funext fun i => by simp)))
  change (fun i => (Z t i).re) = _
  rw [← heq]
  exact hRC _

/-- On `ℝⁿ` with the sup norm, the operator norm is at most the sum of the norms of the images of
the standard basis vectors. -/
theorem hurwitz_opNorm_le_sum (T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    ‖T‖ ≤ ∑ j, ‖T (Pi.single j 1)‖ := by
  refine T.opNorm_le_bound (Finset.sum_nonneg fun j _ => norm_nonneg _) fun x => ?_
  have hx : x = ∑ j, x j • (Pi.single j 1 : Fin n → ℝ) := by
    funext i
    simp [Pi.single_apply]
  calc ‖T x‖ = ‖∑ j, x j • T (Pi.single j 1)‖ := by
        conv_lhs => rw [hx]
        simp [map_sum, map_smul]
    _ ≤ ∑ j, ‖x j • T (Pi.single j 1)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖x‖ * ‖T (Pi.single j 1)‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (norm_le_pi_norm x j) (norm_nonneg _)
    _ = (∑ j, ‖T (Pi.single j 1)‖) * ‖x‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- If `A` is Hurwitz then `‖exp(tA)‖ → 0`. -/
theorem hurwitz_exp_norm_tendsto {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsHurwitzMatrix A) :
    Tendsto (fun t : ℝ => ‖exp (t • matrixCLM A)‖) atTop (𝓝 0) := by
  have hsum : Tendsto (fun t : ℝ => ∑ j, ‖exp (t • matrixCLM A) (Pi.single j 1)‖) atTop
      (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun j _ =>
      (hurwitz_exp_apply_tendsto hA (Pi.single j 1)).norm
    simpa using this
  exact squeeze_zero (fun _ => norm_nonneg _) (fun t => hurwitz_opNorm_le_sum _) hsum

/-- A solution of `y' = L y` on `[0, ∞)` is `y(t) = exp(tL) y(0)` there. -/
theorem hurwitz_solution_eq_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (L : E →L[ℝ] E) {y : ℝ → E} (hy : ∀ t, 0 ≤ t → HasDerivAt y (L (y t)) t)
    {t : ℝ} (ht : 0 ≤ t) : y t = exp (t • L) (y 0) := by
  let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  set w := fun s : ℝ => exp ((-s) • L) (y s) with hwdef
  have hw : ∀ s, 0 ≤ s → HasDerivAt w 0 s := by
    intro s hs
    have h0 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) L (-s)).scomp s (hasDerivAt_neg s)
    have h1 : HasDerivAt (fun s : ℝ => exp ((-s) • L)) (-(L * exp ((-s) • L))) s :=
      h0.congr_deriv (by simp)
    have h2 := h1.clm_apply (hy s hs)
    refine h2.congr_deriv ?_
    have hc : Commute L (exp ((-s) • L)) := ((Commute.refl L).smul_right (-s)).exp_right
    have e1 : exp ((-s) • L) (L (y s)) = (L * exp ((-s) • L)) (y s) := by
      rw [hc.eq]
      rfl
    rw [e1, _root_.neg_apply, neg_add_cancel]
  have hconst := constant_of_has_deriv_right_zero (f := w) (a := 0) (b := t)
    (HasDerivAt.continuousOn fun s hs => hw s hs.1)
    (fun s hs => (hw s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  have hinv : exp (t • L) * exp ((-t) • L) = 1 := by
    rw [← NormedSpace.exp_add_of_commute ((Commute.refl L).smul_left t |>.smul_right (-t)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have h0 : w 0 = y 0 := by simp [w]
  calc y t = (exp (t • L) * exp ((-t) • L)) (y t) := by rw [hinv]; rfl
    _ = exp (t • L) (w t) := rfl
    _ = exp (t • L) (y 0) := by rw [hconst, h0]

/-- Acemoglu, Theorem 2.4, MS p. 59, steady state: a Hurwitz matrix is invertible, so
`A x* + b = 0` has exactly one solution `x* = -A⁻¹ b`. -/
theorem theorem_2_4_steady_state {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsHurwitzMatrix A)
    (b : Fin n → ℝ) : ∃! xs : Fin n → ℝ, A *ᵥ xs + b = 0 := by
  have hdet : A.det ≠ 0 := by
    intro h0
    have h1 : (A.map (algebraMap ℝ ℂ) - (0 : ℂ) • 1).det = 0 := by
      have e : (A.map (algebraMap ℝ ℂ)).det = algebraMap ℝ ℂ A.det :=
        (RingHom.map_det (algebraMap ℝ ℂ) A).symm
      rw [zero_smul, sub_zero, e, h0, map_zero]
    have := hA 0 h1
    simp at this
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨-(A⁻¹ *ᵥ b), ?_, fun y (hy : A *ᵥ y + b = 0) => ?_⟩
  · change A *ᵥ -(A⁻¹ *ᵥ b) + b = 0
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu, Matrix.one_mulVec,
      neg_add_cancel]
  · have h1 : A *ᵥ y = -b := eq_neg_of_add_eq_zero_left hy
    calc y = (A⁻¹ * A) *ᵥ y := by rw [Matrix.nonsing_inv_mul A hu, Matrix.one_mulVec]
      _ = -(A⁻¹ *ᵥ b) := by rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_neg]

/-- Acemoglu, Theorem 2.4, MS p. 59: if every eigenvalue of `A` has negative real part, every
solution of `ẋ = A x + b` (on `[0, ∞)`, from any initial value) converges to the steady state
`x*` with `A x* + b = 0`. Proved from the generalised eigenspace decomposition of the
complexified matrix (`hurwitz_exp_apply_tendsto`). -/
theorem theorem_2_4 {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsHurwitzMatrix A) (b xs : Fin n → ℝ)
    (hxs : A *ᵥ xs + b = 0) (x : ℝ → Fin n → ℝ)
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (A *ᵥ x t + b) t) : Tendsto x atTop (𝓝 xs) := by
  set y := fun t => x t - xs
  have hy : ∀ t, 0 ≤ t → HasDerivAt y (matrixCLM A (y t)) t := by
    intro t ht
    refine ((hx t ht).sub_const xs).congr_deriv ?_
    rw [matrixCLM_apply, Matrix.mulVec_sub]
    have : b = -(A *ᵥ xs) := eq_neg_of_add_eq_zero_right hxs
    rw [this]
    abel
  have hlim := hurwitz_exp_apply_tendsto hA (y 0)
  have hy' : Tendsto y atTop (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hurwitz_solution_eq_exp (matrixCLM A) hy ht).symm
  have := hy'.add_const xs
  simpa [y] using this

/-- First step of the linearised stability argument: as long as `‖x(0) - x*‖ e^{(‖L‖+2)T} < δ`,
where the remainder `G(y) - L(y - x*)` is at most `ε ‖y - x*‖ ≤ ‖y - x*‖` on the `δ`-ball, the
solution grows at most like `e^{(‖L‖+2)t}` on `[0, T]` (barrier argument). -/
theorem hurwitz_step_growth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E) (L : E →L[ℝ] E) (xs : E) {ε δ : ℝ} (hε : ε ≤ 1)
    (hrem : ∀ y, ‖y - xs‖ < δ → ‖G y - L (y - xs)‖ ≤ ε * ‖y - xs‖) {T : ℝ}
    (x : ℝ → E) (hx : ∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t)
    (hx0 : ‖x 0 - xs‖ * Real.exp ((‖L‖ + 2) * T) < δ) :
    ∀ t ∈ Icc 0 T, ‖x t - xs‖ ≤ ‖x 0 - xs‖ * Real.exp ((‖L‖ + 2) * t) := by
  intro t ht
  set K := ‖L‖ + 2 with hK
  have hKpos : 0 < K := by positivity
  have heT : 0 < Real.exp (K * T) := Real.exp_pos _
  have het : Real.exp (K * t) ≤ Real.exp (K * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hKpos.le)
  refine le_of_forall_pos_le_add fun η hη => ?_
  set gap := δ - ‖x 0 - xs‖ * Real.exp (K * T) with hgap
  have hgap0 : 0 < gap := by linarith
  set η' := min (η / Real.exp (K * T)) (gap / 2 / Real.exp (K * T)) with hη'
  have hη'pos : 0 < η' := lt_min (div_pos hη heT) (div_pos (half_pos hgap0) heT)
  have hη'1 : η' * Real.exp (K * T) ≤ η := by
    have := mul_le_mul_of_nonneg_right (min_le_left (η / Real.exp (K * T))
      (gap / 2 / Real.exp (K * T))) heT.le
    rwa [div_mul_cancel₀ _ heT.ne'] at this
  have hη'2 : η' * Real.exp (K * T) ≤ gap / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (η / Real.exp (K * T))
      (gap / 2 / Real.exp (K * T))) heT.le
    rwa [div_mul_cancel₀ _ heT.ne'] at this
  set c := ‖x 0 - xs‖ + η' with hc
  have hcpos : 0 < c := by positivity
  have hcδ : c * Real.exp (K * T) < δ := by
    rw [hc, add_mul]
    linarith
  have hB : ∀ s, HasDerivAt (fun s => c * Real.exp (K * s)) (K * (c * Real.exp (K * s))) s := by
    intro s
    refine (((hasDerivAt_id s).const_mul K).exp.const_mul c).congr_deriv ?_
    simp only [id]
    ring
  have hmain := image_norm_le_of_norm_deriv_right_lt_deriv_boundary (a := 0) (b := T)
    (f := fun s => x s - xs) (f' := fun s => G (x s))
    (HasDerivAt.continuousOn fun s hs => (hx s hs.1).sub_const xs)
    (fun s hs => ((hx s hs.1).sub_const xs).hasDerivWithinAt)
    (B := fun s => c * Real.exp (K * s)) (by simp [hc, hη'pos.le]) hB ?_ ht
  · have h1 : c * Real.exp (K * t) = ‖x 0 - xs‖ * Real.exp (K * t) + η' * Real.exp (K * t) := by
      rw [hc, add_mul]
    have h2 : η' * Real.exp (K * t) ≤ η' * Real.exp (K * T) :=
      mul_le_mul_of_nonneg_left het hη'pos.le
    linarith
  · intro s hs hEq
    have hes : Real.exp (K * s) ≤ Real.exp (K * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hKpos.le)
    have hBs : c * Real.exp (K * s) ≤ c * Real.exp (K * T) :=
      mul_le_mul_of_nonneg_left hes hcpos.le
    have hlt : ‖x s - xs‖ < δ := by rw [hEq]; linarith
    have hr := hrem (x s) hlt
    have hLx : ‖L (x s - xs)‖ ≤ ‖L‖ * ‖x s - xs‖ := L.le_opNorm _
    have htri : ‖G (x s)‖ ≤ ‖G (x s) - L (x s - xs)‖ + ‖L (x s - xs)‖ := by
      have := norm_add_le (G (x s) - L (x s - xs)) (L (x s - xs))
      simpa using this
    have hεn : ε * ‖x s - xs‖ ≤ ‖x s - xs‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hε
    have hpos : 0 < c * Real.exp (K * s) := mul_pos hcpos (Real.exp_pos _)
    rw [hEq] at hLx hεn
    rw [hK]
    nlinarith

/-- Second step: compared with the linear flow `exp(tL)(x(0) - x*)`, the error on `[0, T]` is at
most `ε M² ‖x(0) - x*‖` with `M = e^{(‖L‖+2)T}` (Grönwall); if moreover `‖exp(TL)‖ ≤ 1/4` and
`ε M² ≤ 1/4`, the distance to `x*` halves over `[0, T]`. -/
theorem hurwitz_step_contract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (G : E → E) (L : E →L[ℝ] E) (xs : E) {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1)
    (hrem : ∀ y, ‖y - xs‖ < δ → ‖G y - L (y - xs)‖ ≤ ε * ‖y - xs‖) {T : ℝ} (hT : 0 ≤ T)
    (hTL : ‖exp (T • L)‖ ≤ 1 / 4)
    (hεM : ε * Real.exp ((‖L‖ + 2) * T) ^ 2 ≤ 1 / 4)
    (x : ℝ → E) (hx : ∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t)
    (hx0 : ‖x 0 - xs‖ * Real.exp ((‖L‖ + 2) * T) < δ) :
    ‖x T - xs‖ ≤ 1 / 2 * ‖x 0 - xs‖ := by
  set y0 := x 0 - xs with hy0
  set M := Real.exp ((‖L‖ + 2) * T) with hM
  have hgrow := hurwitz_step_growth G L xs hε hrem x hx hx0
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  have hin : ∀ s ∈ Icc 0 T, ‖x s - xs‖ ≤ M * ‖y0‖ ∧ ‖x s - xs‖ < δ := by
    intro s hs
    have h1 := hgrow s hs
    have h2 : Real.exp ((‖L‖ + 2) * s) ≤ M :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity))
    have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg y0)
    constructor <;> nlinarith
  set e := fun s : ℝ => (x s - xs) - exp (s • L) y0 with hedef
  have hde : ∀ s, 0 ≤ s → HasDerivAt e (G (x s) - L (exp (s • L) y0)) s := by
    intro s hs
    have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) L s).clm_apply (hasDerivAt_const s y0)
    refine ((hx s hs).sub_const xs).sub (h1.congr_deriv ?_)
    simp
  set K := ‖L‖ + 1 with hK
  have hKpos : 0 < K := by positivity
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := e) (a := 0) (b := T)
    (δ := 0) (K := K) (ε := ε * (M * ‖y0‖))
    (HasDerivAt.continuousOn fun s hs => hde s hs.1)
    (fun s hs => (hde s hs.1).hasDerivWithinAt) (by simp [e, hy0]) ?_ T ⟨hT, le_rfl⟩
  · rw [gronwallBound_of_K_ne_0 hKpos.ne'] at hgr
    simp only [sub_zero, zero_mul, zero_add] at hgr
    have hexpK : Real.exp (K * T) ≤ M :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hT)
    have hK1 : 1 ≤ K := by linarith [norm_nonneg L]
    have hA : 0 ≤ ε * (M * ‖y0‖) := by positivity
    have hdiv : ε * (M * ‖y0‖) / K ≤ ε * (M * ‖y0‖) := div_le_self hA hK1
    have hb : ε * (M * ‖y0‖) / K * (Real.exp (K * T) - 1) ≤ ε * (M * ‖y0‖) * M := by
      have h1 : Real.exp (K * T) - 1 ≤ M := by linarith
      have h2 : 0 ≤ Real.exp (K * T) - 1 := by linarith [Real.one_le_exp (by positivity :
        0 ≤ K * T)]
      calc ε * (M * ‖y0‖) / K * (Real.exp (K * T) - 1)
          ≤ ε * (M * ‖y0‖) * (Real.exp (K * T) - 1) := mul_le_mul_of_nonneg_right hdiv h2
        _ ≤ ε * (M * ‖y0‖) * M := mul_le_mul_of_nonneg_left h1 hA
    have heT : ‖e T‖ ≤ 1 / 4 * ‖y0‖ := by
      have : ε * (M * ‖y0‖) * M = (ε * M ^ 2) * ‖y0‖ := by ring
      have h4 := mul_le_mul_of_nonneg_right hεM (norm_nonneg y0)
      linarith
    have hsplit : x T - xs = exp (T • L) y0 + e T := by simp [e]
    have hlin : ‖exp (T • L) y0‖ ≤ 1 / 4 * ‖y0‖ :=
      ((exp (T • L)).le_opNorm y0).trans (mul_le_mul_of_nonneg_right hTL (norm_nonneg _))
    rw [hsplit]
    linarith [norm_add_le (exp (T • L) y0) (e T)]
  · intro s hs
    obtain ⟨hb1, hb2⟩ := hin s (Ico_subset_Icc_self hs)
    have hr := hrem (x s) hb2
    have heq : G (x s) - L (exp (s • L) y0) = L (e s) + (G (x s) - L (x s - xs)) := by
      simp only [e, map_sub]
      abel
    rw [heq]
    have h1 := norm_add_le (L (e s)) (G (x s) - L (x s - xs))
    have h2 : ‖L (e s)‖ ≤ ‖L‖ * ‖e s‖ := L.le_opNorm _
    have h3 : ε * ‖x s - xs‖ ≤ ε * (M * ‖y0‖) := mul_le_mul_of_nonneg_left hb1 hε0
    have h4 : ‖L‖ * ‖e s‖ ≤ K * ‖e s‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith

/-- Linearised stability in a Banach space: if `G(x*) = 0`, `G` is differentiable at `x*` with
derivative `L`, and `‖exp(tL)‖ → 0`, then there are `δ > 0` and `C` such that every solution of
`ẋ = G(x)` on `[0, ∞)` with `‖x(0) - x*‖ < δ` stays within `C ‖x(0) - x*‖` of `x*` and converges to
`x*`. -/
theorem hurwitz_local_stability {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (G : E → E) (L : E →L[ℝ] E) (xs : E) (hG : HasFDerivAt G L xs)
    (hxs : G xs = 0) (hL : Tendsto (fun t : ℝ => ‖exp (t • L)‖) atTop (𝓝 0)) :
    ∃ δ > 0, ∃ C : ℝ, ∀ x : ℝ → E, (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) →
      ‖x 0 - xs‖ < δ → (∀ t, 0 ≤ t → ‖x t - xs‖ ≤ C * ‖x 0 - xs‖) ∧
        Tendsto x atTop (𝓝 xs) := by
  obtain ⟨T, hT, hTL⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hL.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)))).exists
  set M := Real.exp ((‖L‖ + 2) * T) with hM
  have hMpos : 0 < M := Real.exp_pos _
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  set ε := min 1 (1 / (4 * M ^ 2)) with hεdef
  have hεpos : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεM : ε * M ^ 2 ≤ 1 / 4 := by
    calc ε * M ^ 2 ≤ 1 / (4 * M ^ 2) * M ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg M)
      _ = 1 / 4 := by field_simp
  have hlo := hG.isLittleO
  rw [Asymptotics.isLittleO_iff] at hlo
  obtain ⟨δ0, hδ0, hball⟩ := Metric.eventually_nhds_iff.mp (hlo hεpos)
  have hrem : ∀ y, ‖y - xs‖ < δ0 → ‖G y - L (y - xs)‖ ≤ ε * ‖y - xs‖ := by
    intro y hy
    have h := hball (by rwa [dist_eq_norm])
    simpa [hxs] using h
  refine ⟨δ0 / M, div_pos hδ0 hMpos, M, fun x hx hx0 => ?_⟩
  -- one step, for any solution starting in the δ0/M ball
  have hstep : ∀ z : ℝ → E, (∀ t, 0 ≤ t → HasDerivAt z (G (z t)) t) → ‖z 0 - xs‖ < δ0 / M →
      ‖z T - xs‖ ≤ 1 / 2 * ‖z 0 - xs‖ ∧ ∀ t ∈ Icc 0 T, ‖z t - xs‖ ≤ M * ‖z 0 - xs‖ := by
    intro z hz hz0
    have hz0' : ‖z 0 - xs‖ * M < δ0 := (lt_div_iff₀ hMpos).mp hz0
    refine ⟨hurwitz_step_contract G L xs hεpos.le hε1 hrem hT.le hTL hεM z hz hz0', ?_⟩
    intro t ht
    have h1 := hurwitz_step_growth G L xs hε1 hrem z hz hz0' t ht
    have h2 : Real.exp ((‖L‖ + 2) * t) ≤ M :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
    have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (z 0 - xs))
    linarith
  -- shifted solutions
  have hshift : ∀ c : ℝ, 0 ≤ c → ∀ t, 0 ≤ t →
      HasDerivAt (fun s => x (s + c)) (G (x (t + c))) t :=
    fun c hc t ht => (hx (t + c) (by linarith)).comp_add_const t c
  have hgeom : ∀ k : ℕ, ‖x (k * T) - xs‖ ≤ (1 / 2) ^ k * ‖x 0 - xs‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hc : 0 ≤ (k : ℝ) * T := by positivity
      have hsmall : ‖x (0 + k * T) - xs‖ < δ0 / M := by
        rw [zero_add]
        refine ih.trans_lt ?_
        have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith [norm_nonneg (x 0 - xs)]
      have h := (hstep (fun s => x (s + k * T)) (hshift _ hc) hsmall).1
      simp only [zero_add] at h
      have e : (T + k * T) = ((k + 1 : ℕ) : ℝ) * T := by push_cast; ring
      rw [e] at h
      calc ‖x (((k + 1 : ℕ) : ℝ) * T) - xs‖ ≤ 1 / 2 * ‖x (k * T) - xs‖ := h
        _ ≤ 1 / 2 * ((1 / 2) ^ k * ‖x 0 - xs‖) := by linarith
        _ = (1 / 2) ^ (k + 1) * ‖x 0 - xs‖ := by ring
  have hbound : ∀ t, 0 ≤ t → ‖x t - xs‖ ≤ M * ((1 / 2) ^ ⌊t / T⌋₊ * ‖x 0 - xs‖) := by
    intro t ht
    set k := ⌊t / T⌋₊
    have hkT : (k : ℝ) * T ≤ t := by
      have := Nat.floor_le (div_nonneg ht hT.le)
      rwa [le_div_iff₀ hT] at this
    have hkT' : t < (k : ℝ) * T + T := by
      have := Nat.lt_floor_add_one (t / T)
      rw [div_lt_iff₀ hT] at this
      linarith
    have hc : 0 ≤ (k : ℝ) * T := by positivity
    have hsmall : ‖x (0 + k * T) - xs‖ < δ0 / M := by
      rw [zero_add]
      refine (hgeom k).trans_lt ?_
      have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [norm_nonneg (x 0 - xs)]
    have h := (hstep (fun s => x (s + k * T)) (hshift _ hc) hsmall).2 (t - k * T)
      ⟨by linarith, by linarith⟩
    simp only [zero_add, sub_add_cancel] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hgeom k) hMpos.le)
  refine ⟨fun t ht => (hbound t ht).trans ?_, ?_⟩
  · have : (1 / 2 : ℝ) ^ ⌊t / T⌋₊ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h := mul_le_mul_of_nonneg_right this (norm_nonneg (x 0 - xs))
    rw [one_mul] at h
    exact mul_le_mul_of_nonneg_left h hMpos.le
  · have hpow : Tendsto (fun t : ℝ => (1 / 2 : ℝ) ^ ⌊t / T⌋₊) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hT))
    have hR : Tendsto (fun t : ℝ => M * ((1 / 2) ^ ⌊t / T⌋₊ * ‖x 0 - xs‖)) atTop (𝓝 0) := by
      have := (hpow.mul_const ‖x 0 - xs‖).const_mul M
      simpa using this
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
      (eventually_atTop.mpr ⟨0, hbound⟩) hR

/-- Acemoglu, Theorem 2.5, MS pp. 59–60, quantitative form: if `G(x*) = 0`, `G` is differentiable
at `x*` with Jacobian `A` (`DG(x*) = A`), and every eigenvalue of `A` has negative real part, then
there are `δ > 0` and `C` such that every solution of `ẋ = G(x)` on `[0, ∞)` with
`‖x(0) - x*‖ < δ` satisfies `‖x(t) - x*‖ ≤ C ‖x(0) - x*‖` and `x(t) → x*`. Only differentiability
at `x*` is used (the book assumes continuous differentiability); existence of solutions is not
asserted. This strictly extends Appendix B's `section_B_4_local_stability`, which needs a
dissipative `DG(x*)` (see `hurwitz_jordan_block`). -/
theorem theorem_2_5_bound {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsHurwitzMatrix A)
    (G : (Fin n → ℝ) → Fin n → ℝ) (xs : Fin n → ℝ) (hG : HasFDerivAt G (matrixCLM A) xs)
    (hxs : G xs = 0) :
    ∃ δ > 0, ∃ C : ℝ, ∀ x : ℝ → Fin n → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) →
      ‖x 0 - xs‖ < δ → (∀ t, 0 ≤ t → ‖x t - xs‖ ≤ C * ‖x 0 - xs‖) ∧
        Tendsto x atTop (𝓝 xs) :=
  hurwitz_local_stability G (matrixCLM A) xs hG hxs (hurwitz_exp_norm_tendsto hA)

/-- Acemoglu, Theorem 2.5, MS pp. 59–60, in the book's form: there is an open neighbourhood
`B(x*)` of `x*` such that every solution of `ẋ = G(x)` on `[0, ∞)` starting in `B(x*)` converges
to `x*`. -/
theorem theorem_2_5 {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsHurwitzMatrix A)
    (G : (Fin n → ℝ) → Fin n → ℝ) (xs : Fin n → ℝ) (hG : HasFDerivAt G (matrixCLM A) xs)
    (hxs : G xs = 0) :
    ∃ B : Set (Fin n → ℝ), IsOpen B ∧ xs ∈ B ∧ ∀ x : ℝ → Fin n → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) → x 0 ∈ B → Tendsto x atTop (𝓝 xs) := by
  obtain ⟨δ, hδ, _, h⟩ := theorem_2_5_bound hA G xs hG hxs
  refine ⟨Metric.ball xs δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, fun x hx hx0 => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx0
  exact (h x hx hx0).2

/-- Acemoglu, Theorem 2.5 with `A` defined as the Jacobian matrix of `G` at `x*`
(`A ≡ DG(x*)`). -/
theorem theorem_2_5_jacobian (G : (Fin n → ℝ) → Fin n → ℝ) (xs : Fin n → ℝ)
    (hG : DifferentiableAt ℝ G xs) (hxs : G xs = 0)
    (hA : IsHurwitzMatrix (LinearMap.toMatrix' (fderiv ℝ G xs : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ))) :
    ∃ B : Set (Fin n → ℝ), IsOpen B ∧ xs ∈ B ∧ ∀ x : ℝ → Fin n → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) → x 0 ∈ B → Tendsto x atTop (𝓝 xs) := by
  have e : matrixCLM (LinearMap.toMatrix' (fderiv ℝ G xs : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)) =
      fderiv ℝ G xs := by
    ext v i
    rw [matrixCLM_apply, LinearMap.toMatrix'_mulVec]
    rfl
  refine theorem_2_5 hA G xs ?_ hxs
  rw [e]
  exact hG.hasFDerivAt

/-- Non-vacuity of the Hurwitz hypothesis: `-I` is Hurwitz (its only eigenvalue is `-1`). -/
theorem hurwitz_neg_one : IsHurwitzMatrix (-1 : Matrix (Fin n) (Fin n) ℝ) := by
  intro μ hμ
  have e : (-1 : Matrix (Fin n) (Fin n) ℝ).map (algebraMap ℝ ℂ) - μ • 1 = (-1 - μ) • 1 := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [e, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hμ
  have h0 : n ≠ 0 := by
    rintro rfl
    simp at hμ
  have : -1 - μ = 0 := pow_eq_zero_iff h0 |>.mp hμ
  have hμ1 : μ = -1 := by linear_combination -this
  rw [hμ1]
  norm_num

/-- A Hurwitz matrix which is not dissipative (its symmetric part `[[-1, 2], [2, -1]]` has the
eigenvalue `1`, so Appendix B's `section_B_4_local_stability` does not apply to it): the Jordan
block `[[-1, 4], [0, -1]]`, whose only eigenvalue is `-1`. -/
theorem hurwitz_jordan_block : IsHurwitzMatrix !![(-1 : ℝ), 4; 0, -1] := by
  intro μ hμ
  rw [Matrix.det_fin_two] at hμ
  simp only [Complex.coe_algebraMap, Fin.isValue, Matrix.sub_apply, Matrix.map_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    Complex.ofReal_neg, Complex.ofReal_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, Matrix.cons_val_one, Complex.ofReal_ofNat, ne_eq, zero_ne_one, not_false_eq_true,
    Matrix.one_apply_ne, mul_zero, sub_zero, Complex.ofReal_zero, one_ne_zero, sub_self,
    mul_eq_zero, or_self] at hμ
  have hμ1 : μ = -1 := by linear_combination -hμ
  rw [hμ1]
  norm_num

/-- The Jordan block of `hurwitz_jordan_block` is not uniformly dissipative for the Euclidean
inner product: `⟪Av, v⟫ = 2 > 0` at `v = (1, 1)`. -/
theorem hurwitz_jordan_block_not_dissipative :
    (!![(-1 : ℝ), 4; 0, -1] *ᵥ ![1, 1]) ⬝ᵥ ![1, 1] = 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

end LinearStability

end Acemoglu.Solow

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The Solow model in continuous time (Acemoglu §§2.4–2.5)

Acemoglu, *Introduction to Modern Economic Growth*, §§2.4–2.5, MS pp. 55–65, and Exercises 2.3,
2.4, 2.11, 2.14(4), 2.15. The neoclassical technology is EconomicGrowth's `Technology f`
(intensive form, `f(0) = 0`).

* (2.31) `equation_2_31`; `k̇/k = K̇/K - n`: `section_2_4_growth_rate`; (2.32) `equation_2_32`;
  Definition 2.5 `definition_2_5` with instance `definition_2_5_instance`;
  (2.33) `equation_2_33`.
* Proposition 2.7: `proposition_2_7` (= `exercise_2_3`); with `f(0) > 0`:
  `proposition_2_7_f0_pos` (hypotheses hold for `ctSolow_f0_pos_instance`).
* Proposition 2.8: `proposition_2_8` (= `exercise_2_4`), `proposition_2_8_steady`.
* Proposition 2.9: `proposition_2_9`, `proposition_2_9_via_theorem_2_6` (Theorem 2.6 on `(0, ∞)`;
  `theorem_2_6_needs_restriction` records why), `proposition_2_9_f0_pos`.
* Proposition 2.10 (AK, continuous time): `proposition_2_10`, `proposition_2_10_solution`.
* Exercise 2.11 (Kaldor saving): `exercise_2_11`. Exercise 2.14(4) (no cycles in continuous time):
  `exercise_2_14_4`, `exercise_2_14_4_solow`. Exercise 2.15 and (2.39): `exercise_2_15`.
-/

namespace Acemoglu.Solow

open Filter Topology Set
open Solow1956.Neoclassical

section ContinuousTimeSolow

/-- Acemoglu, (2.31), MS p. 56: `L(t) = exp(n t) L(0)` grows at the constant rate `n`,
`L̇ = n L`. -/
theorem equation_2_31 (n L0 t : ℝ) :
    HasDerivAt (fun u => Real.exp (n * u) * L0) (n * (Real.exp (n * t) * L0)) t := by
  have := ((hasDerivAt_id t).const_mul n).exp.mul_const L0
  refine this.congr_deriv ?_
  simp only [id, mul_one]
  ring

/-- Acemoglu, §2.4.2, MS p. 57: with `k = K/L` and `L̇/L = n`, `k̇/k = K̇/K - n`. -/
theorem section_2_4_growth_rate {K L : ℝ → ℝ} {K' n t : ℝ} (hK : 0 < K t) (hL : 0 < L t)
    (hK' : HasDerivAt K K' t) (hL' : HasDerivAt L (n * L t) t) :
    HasDerivAt (fun u => K u / L u) (K t / L t * (K' / K t - n)) t := by
  refine (hK'.div hL' hL.ne').congr_deriv ?_
  field_simp

/-- Acemoglu, (2.32), MS p. 57: from `K̇ = s F(K, L) - δ K`, `L̇ = n L` and constant returns
`F(K, L) = L f(K/L)`, the capital-labour ratio satisfies `k̇ = s f(k) - (n + δ) k`, i.e.
`k̇/k = s f(k)/k - (n + δ)`. Reuses EconomicGrowth's
`Solow1956.SolowSwan.hasDerivAt_capitalPerEffectiveWorker` (with zero technical progress). -/
theorem equation_2_32 {K L f : ℝ → ℝ} {Y s δ n t : ℝ} (hL : 0 < L t) (hK : 0 < K t)
    (hK' : HasDerivAt K (s * Y - δ * K t) t) (hL' : HasDerivAt L (n * L t) t)
    (hY : Y = L t * f (K t / L t)) :
    HasDerivAt (fun u => K u / L u) (s * f (K t / L t) - (n + δ) * (K t / L t)) t ∧
      (s * f (K t / L t) - (n + δ) * (K t / L t)) / (K t / L t) =
        s * (f (K t / L t) / (K t / L t)) - (n + δ) := by
  have hL'' : HasDerivAt L ((n + 0) * L t) t := by simpa using hL'
  have h := Solow1956.SolowSwan.hasDerivAt_capitalPerEffectiveWorker hL hK' hL'' hY
  have hk : 0 < K t / L t := div_pos hK hL
  refine ⟨h.congr_deriv (by ring), ?_⟩
  field_simp

/-- Acemoglu, Definition 2.5, MS p. 57: an equilibrium path of the continuous-time Solow model
with population growth `n` and no technical progress: `L` satisfies (2.31), `k = K/L` satisfies
(2.32) (written in intensive form with `f(k) = F(k, 1)`), `Y = F(K, L)`, `C = (1 - s) Y`, and the
factor prices are the marginal products `w = F_L`, `R = F_K`. -/
def definition_2_5 (F : ℝ → ℝ → ℝ) (s δ n : ℝ) (K L Y C w R : ℝ → ℝ) : Prop :=
  (∀ t, L t = Real.exp (n * t) * L 0) ∧
    (∀ t, 0 ≤ t → HasDerivAt (fun u => K u / L u)
      (s * F (K t / L t) 1 - (n + δ) * (K t / L t)) t) ∧
    ∀ t, 0 ≤ t → Y t = F (K t) (L t) ∧ C t = (1 - s) * Y t ∧
      w t = deriv (fun l => F (K t) l) (L t) ∧ R t = deriv (fun k => F k (L t)) (K t)

/-- Non-vacuity of Definition 2.5: with `F(K, L) = √(K L)`, `s = δ = 1/2`, `n = 0`, the constant
path `K = L = 1`, `Y = 1`, `C = 1/2`, `w = R = 1/2` is an equilibrium path. -/
theorem definition_2_5_instance :
    definition_2_5 (fun K L => Real.sqrt (K * L)) (1 / 2) (1 / 2) 0 (fun _ => 1) (fun _ => 1)
      (fun _ => 1) (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ => 1 / 2) := by
  have hd : deriv Real.sqrt 1 = 1 / 2 := by
    rw [(Real.hasDerivAt_sqrt one_ne_zero).deriv]
    norm_num
  refine ⟨fun t => by simp, fun t _ => ?_, fun t _ => ⟨by simp, by norm_num, ?_, ?_⟩⟩
  · convert hasDerivAt_const t (1 : ℝ) using 1
    · funext u
      simp
    · norm_num
  · simp only [one_mul]
    rw [hd]
  · simp only [mul_one]
    rw [hd]

/-- Acemoglu, (2.33), MS p. 57: for `k > 0`, `k` is a steady state of (2.32) iff
`f(k)/k = (n + δ)/s`. -/
theorem equation_2_33 {f : ℝ → ℝ} {s n δ k : ℝ} (hs : 0 < s) (hk : 0 < k) :
    rate f s (n + δ) k = 0 ↔ f k / k = (n + δ) / s := by
  rw [div_eq_div_iff hk.ne' hs.ne']
  unfold rate
  constructor <;> intro h <;> linarith

/-- Acemoglu, Proposition 2.7, MS p. 58: under Assumptions 1–2 there is a unique steady state
`k* ∈ (0, ∞)` of (2.32), characterised by (2.33); then `y* = f(k*)`, `c* = (1 - s) f(k*)`, and
the constant path at `k*` solves (2.32). Reuses EconomicGrowth `existsUnique_steadyState`. The
zero stock is also stationary (`rate_zero`); see `theorem_2_6_needs_restriction`. -/
theorem proposition_2_7 {f : ℝ → ℝ} (h : Technology f) {s n δ : ℝ} (hs : 0 < s)
    (hm : 0 < n + δ) :
    ∃! ks : ℝ, 0 < ks ∧ f ks / ks = (n + δ) / s ∧
      ∀ t, HasDerivAt (fun _ : ℝ => ks) (s * f ks - (n + δ) * ks) t := by
  obtain ⟨ks, ⟨hks, he⟩, hu⟩ := existsUnique_steadyState h hs hm
  refine ⟨ks, ⟨hks, (equation_2_33 hs hks).mp he, fun t => ?_⟩, fun y hy => ?_⟩
  · have : s * f ks - (n + δ) * ks = 0 := he
    rw [this]
    exact hasDerivAt_const t ks
  · exact hu y ⟨hy.1, (equation_2_33 hs hy.1).mpr hy.2.1⟩

/-- Acemoglu, Exercise 2.3, MS p. 80: proof of Proposition 2.7. -/
theorem exercise_2_3 {f : ℝ → ℝ} (h : Technology f) {s n δ : ℝ} (hs : 0 < s)
    (hm : 0 < n + δ) :
    ∃! ks : ℝ, 0 < ks ∧ f ks / ks = (n + δ) / s ∧
      ∀ t, HasDerivAt (fun _ : ℝ => ks) (s * f ks - (n + δ) * ks) t :=
  proposition_2_7 h hs hm

/-- Strict concavity of `f` makes `s f(k) - m k` strictly concave on `[0, ∞)`. -/
theorem ctSolow_comb {f : ℝ → ℝ} (hconc : StrictConcaveOn ℝ (Ici 0) f) {s m p q a b : ℝ}
    (hs : 0 < s) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ≠ q) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    a * rate f s m p + b * rate f s m q < rate f s m (a * p + b * q) := by
  have h := hconc.2 (mem_Ici.mpr hp) (mem_Ici.mpr hq) hpq ha hb hab
  simp only [smul_eq_mul] at h
  have h2 := mul_lt_mul_of_pos_left h hs
  unfold rate
  calc a * (s * f p - m * p) + b * (s * f q - m * q)
      = s * (a * f p + b * f q) - m * (a * p + b * q) := by ring
    _ < s * f (a * p + b * q) - m * (a * p + b * q) := by linarith

/-- Under `f(0) > 0` and strict concavity: `s f(k) - m k > 0` below a positive zero `k*` and
`< 0` above it (on `[0, ∞)`). -/
theorem ctSolow_sign_of_f0_pos {f : ℝ → ℝ} (h0 : 0 < f 0) (hconc : StrictConcaveOn ℝ (Ici 0) f)
    {s m ks : ℝ} (hs : 0 < s) (hks : 0 < ks) (hzero : rate f s m ks = 0) :
    (∀ y, 0 ≤ y → y < ks → 0 < rate f s m y) ∧ (∀ y, ks < y → rate f s m y < 0) := by
  have hr0 : rate f s m 0 = s * f 0 := by simp [rate]
  have hr0pos : 0 < rate f s m 0 := by rw [hr0]; positivity
  constructor
  · intro y hy hlt
    rcases hy.eq_or_lt with he | hpos
    · rw [← he]
      exact hr0pos
    · have hb : 0 < y / ks := div_pos hpos hks
      have hb1 : y / ks < 1 := (div_lt_one hks).mpr hlt
      have hc := ctSolow_comb hconc (m := m) hs le_rfl hks.le hks.ne (a := 1 - y / ks)
        (b := y / ks) (by linarith) hb (by ring)
      have he : (1 - y / ks) * 0 + y / ks * ks = y := by field_simp; ring
      rw [he, hzero, mul_zero, add_zero] at hc
      have := mul_pos (show (0 : ℝ) < 1 - y / ks by linarith) hr0pos
      linarith
  · intro y hlt
    have hy : 0 < y := hks.trans hlt
    have hb : 0 < ks / y := div_pos hks hy
    have hb1 : ks / y < 1 := (div_lt_one hy).mpr hlt
    have hc := ctSolow_comb hconc (m := m) hs le_rfl hy.le hy.ne (a := 1 - ks / y)
      (b := ks / y) (by linarith) hb (by ring)
    have he : (1 - ks / y) * 0 + ks / y * y = ks := by field_simp; ring
    rw [he, hzero] at hc
    have h1 := mul_pos (show (0 : ℝ) < 1 - ks / y by linarith) hr0pos
    by_contra hge
    push Not at hge
    have := mul_nonneg hb.le hge
    linarith

/-- Acemoglu, Proposition 2.7 when `f(0) > 0` (allowed by the book, Fig. 2.3, but excluded by
EconomicGrowth's `Technology`, which has `f(0) = 0`): with `f` continuous on `[0, ∞)`, strictly
concave, differentiable on `(0, ∞)` and `f'(k) → 0` as `k → ∞`, there is exactly one steady
state in `[0, ∞)`, and it is positive (zero is not stationary). -/
theorem proposition_2_7_f0_pos {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0)) (h0 : 0 < f 0)
    (hconc : StrictConcaveOn ℝ (Ici 0) f) (hd : ∀ k, 0 < k → DifferentiableAt ℝ f k)
    (hinf : Tendsto (deriv f) atTop (𝓝 0)) {s m : ℝ} (hs : 0 < s) (hm : 0 < m) :
    ∃! ks : ℝ, 0 ≤ ks ∧ rate f s m ks = 0 := by
  have hr0 : rate f s m 0 = s * f 0 := by simp [rate]
  have hr0pos : 0 < rate f s m 0 := by rw [hr0]; positivity
  -- a large stock with negative net investment
  obtain ⟨a, ha, hfa⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hinf.eventually (gt_mem_nhds (show (0 : ℝ) < m / (2 * s) by positivity)))).exists
  set K := a + 1 + 2 * s * |f a| / m with hK
  have haK : a < K := by
    have : 0 ≤ 2 * s * |f a| / m := by positivity
    linarith
  have hKpos : 0 < K := ha.trans haK
  have hslope := hconc.concaveOn.slope_le_of_hasDerivAt (mem_Ici.mpr ha.le)
    (mem_Ici.mpr hKpos.le) haK (hd a ha).hasDerivAt
  rw [slope_def_field] at hslope
  have htan : f K - f a ≤ deriv f a * (K - a) := (div_le_iff₀ (sub_pos.mpr haK)).mp hslope
  have hrK : rate f s m K < 0 := by
    have h1 : s * deriv f a < m / 2 := by
      have := mul_lt_mul_of_pos_left hfa hs
      rwa [mul_div_assoc', mul_comm s m, mul_div_mul_right _ _ hs.ne'] at this
    have h2 : s * (deriv f a * (K - a)) ≤ m / 2 * (K - a) := by
      have := mul_le_mul_of_nonneg_right h1.le (sub_pos.mpr haK).le
      linarith
    have h3 : 2 * s * |f a| / m * m = 2 * s * |f a| := div_mul_cancel₀ _ hm.ne'
    unfold rate
    nlinarith [le_abs_self (f a), mul_le_mul_of_nonneg_left htan hs.le]
  have hcont : ContinuousOn (rate f s m) (Icc 0 K) :=
    ((hc.mono Icc_subset_Ici_self).const_smul s).sub (continuousOn_id.const_smul m)
  obtain ⟨ks, hks, hzero⟩ := intermediate_value_Icc' hKpos.le hcont ⟨hrK.le, hr0pos.le⟩
  refine ⟨ks, ⟨hks.1, hzero⟩, fun y hy => ?_⟩
  have hkspos : 0 < ks := by
    rcases hks.1.eq_or_lt with he | hlt
    · rw [← he] at hzero
      linarith
    · exact hlt
  obtain ⟨hbelow, habove⟩ := ctSolow_sign_of_f0_pos h0 hconc hs hkspos hzero
  rcases lt_trichotomy y ks with hlt | heq | hgt
  · exact absurd hy.2 (hbelow y hy.1 hlt).ne'
  · exact heq
  · exact absurd hy.2 (habove y hgt).ne

/-- Non-vacuity of the `f(0) > 0` hypotheses: `f(k) = f₀(k) + c` with `f₀` neoclassical and
`c > 0` (e.g. `√k + 1`) satisfies them. -/
theorem ctSolow_f0_pos_instance {f₀ : ℝ → ℝ} (h : Technology f₀) {c : ℝ}
    (hc : 0 < c) :
    ContinuousOn (fun k => f₀ k + c) (Ici 0) ∧ 0 < f₀ 0 + c ∧
      StrictConcaveOn ℝ (Ici 0) (fun k => f₀ k + c) ∧
      (∀ k, 0 < k → DifferentiableAt ℝ (fun k => f₀ k + c) k) ∧
      Tendsto (deriv fun k => f₀ k + c) atTop (𝓝 0) := by
  refine ⟨h.continuous.add continuousOn_const, by rw [h.zero]; linarith, ?_,
    fun k hk => (h.differentiable k hk).add_const c, ?_⟩
  · refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have := h.concave.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at this ⊢
    have e : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    nlinarith
  · have : deriv (fun k => f₀ k + c) = deriv f₀ := by
      funext k
      exact deriv_add_const c
    rw [this]
    exact h.inada_top

/-- Acemoglu, Proposition 2.8, MS p. 59: with `f = a f̃` the steady state is
`k*(a, s, δ, n) = steadyCapital f̃ (s a) (δ + n)` (`proposition_2_8_steady`), and `k*` and `y*` rise
with `a` and `s` and fall with `δ` and `n`. Reuses EconomicGrowth `acemoglu_capital_partials` and
`acemoglu_output_partials`. -/
theorem proposition_2_8 {ft : ℝ → ℝ} (h : Technology ft) {a s δ n : ℝ} (ha : 0 < a)
    (hs : 0 < s) (hm : 0 < δ + n) :
    (0 < deriv (fun a => steadyCapital h (s * a) (δ + n)) a ∧
      0 < deriv (fun z => steadyCapital h (z * a) (δ + n)) s ∧
      deriv (fun z => steadyCapital h (s * a) (z + n)) δ < 0 ∧
      deriv (fun z => steadyCapital h (s * a) (δ + z)) n < 0) ∧
    (0 < deriv (fun a => a * ft (steadyCapital h (s * a) (δ + n))) a ∧
      0 < deriv (fun z => a * ft (steadyCapital h (z * a) (δ + n))) s ∧
      deriv (fun z => a * ft (steadyCapital h (s * a) (z + n))) δ < 0 ∧
      deriv (fun z => a * ft (steadyCapital h (s * a) (δ + z))) n < 0) :=
  ⟨acemoglu_capital_partials h ha hs hm, acemoglu_output_partials h ha hs hm⟩

/-- The comparative-statics object of Proposition 2.8 is the steady state of `f = a f̃`:
`s a f̃(k*) = (n + δ) k*`. -/
theorem proposition_2_8_steady {ft : ℝ → ℝ} (h : Technology ft) {a s δ n : ℝ} (ha : 0 < a)
    (hs : 0 < s) (hm : 0 < δ + n) :
    0 < steadyCapital h (s * a) (δ + n) ∧
      s * (a * ft (steadyCapital h (s * a) (δ + n))) -
        (n + δ) * steadyCapital h (s * a) (δ + n) = 0 := by
  obtain ⟨hk, he⟩ := steadyCapital_spec h (mul_pos hs ha) hm
  refine ⟨hk, ?_⟩
  unfold rate at he
  linarith

/-- Acemoglu, Exercise 2.4, MS p. 80: proof of Proposition 2.8. -/
theorem exercise_2_4 {ft : ℝ → ℝ} (h : Technology ft) {a s δ n : ℝ} (ha : 0 < a)
    (hs : 0 < s) (hm : 0 < δ + n) :
    (0 < deriv (fun a => steadyCapital h (s * a) (δ + n)) a ∧
      0 < deriv (fun z => steadyCapital h (z * a) (δ + n)) s ∧
      deriv (fun z => steadyCapital h (s * a) (z + n)) δ < 0 ∧
      deriv (fun z => steadyCapital h (s * a) (δ + z)) n < 0) ∧
    (0 < deriv (fun a => a * ft (steadyCapital h (s * a) (δ + n))) a ∧
      0 < deriv (fun z => a * ft (steadyCapital h (z * a) (δ + n))) s ∧
      deriv (fun z => a * ft (steadyCapital h (s * a) (z + n))) δ < 0 ∧
      deriv (fun z => a * ft (steadyCapital h (s * a) (δ + z))) n < 0) :=
  proposition_2_8 h ha hs hm

/-- Acemoglu, Theorem 2.6 / Proposition 2.9, MS p. 60 (printed gap): the book applies Theorem 2.6
(a function on `ℝ` with a *unique* zero) to `g(k) = s f(k) - (n + δ) k`, which has two zeros on
`[0, ∞)` when `f(0) = 0`: `0` and `k*`. Theorem 2.6 must be applied on `(0, ∞)`
(`theorem_2_6_on`, used in `proposition_2_9_via_theorem_2_6`). -/
theorem theorem_2_6_needs_restriction {f : ℝ → ℝ} (h : Technology f) {s m : ℝ} (hs : 0 < s)
    (hm : 0 < m) :
    rate f s m 0 = 0 ∧ rate f s m (steadyCapital h s m) = 0 ∧ steadyCapital h s m ≠ 0 :=
  ⟨rate_zero h s m, (steadyCapital_spec h hs hm).2, (steadyCapital_spec h hs hm).1.ne'⟩

/-- Acemoglu, Proposition 2.9, MS p. 60: under Assumptions 1–2 every solution of (2.32) from
`k(0) > 0` converges to `k*`. Reuses EconomicGrowth `every_path_converges`. -/
theorem proposition_2_9 {f : ℝ → ℝ} (h : Technology f) {s n δ : ℝ} (hs : 0 < s)
    (hm : 0 < n + δ) {k : ℝ → ℝ} (h0 : 0 < k 0) (hk : ∀ t, 0 ≤ t → 0 ≤ k t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * f (k t) - (n + δ) * k t) t) :
    Tendsto k atTop (𝓝 (steadyCapital h s (n + δ))) :=
  every_path_converges h hs hm h0 hk hd

/-- Acemoglu, Proposition 2.9 by the book's route: Theorem 2.6 applied on `(0, ∞)`
(`theorem_2_6_on`), with the signs of `s f(k) - (n + δ) k` around `k*` (EconomicGrowth
`rate_pos_below`, `rate_neg_above`) and positivity of paths (`capital_positive`). -/
theorem proposition_2_9_via_theorem_2_6 {f : ℝ → ℝ} (h : Technology f) {s n δ : ℝ}
    (hs : 0 < s) (hm : 0 < n + δ) {k : ℝ → ℝ} (h0 : 0 < k 0) (hk : ∀ t, 0 ≤ t → 0 ≤ k t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * f (k t) - (n + δ) * k t) t) :
    Tendsto k atTop (𝓝 (steadyCapital h s (n + δ))) := by
  obtain ⟨hks, he⟩ := steadyCapital_spec h hs hm
  have hcont : ContinuousOn (rate f s (n + δ)) (Ioi 0) := fun y hy =>
    (rate_hasDerivAt h s (n + δ) hy).continuousAt.continuousWithinAt
  exact theorem_2_6_on (S := Ioi 0) ordConnected_Ioi hks hcont
    (fun y hy hlt => rate_pos_below h hs hy hlt he)
    (fun y _ hlt => rate_neg_above h hs hks hlt he)
    (fun t ht => capital_positive h hs.le h0 hk hd ht) hd

/-- Acemoglu, Proposition 2.9 when `f(0) > 0` (hypotheses of `proposition_2_7_f0_pos`): every
nonnegative solution of `k̇ = s f(k) - m k`, including one starting from `k(0) = 0`, converges
to the unique steady state `k*`. -/
theorem proposition_2_9_f0_pos {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0)) (h0 : 0 < f 0)
    (hconc : StrictConcaveOn ℝ (Ici 0) f) {s m ks : ℝ} (hs : 0 < s) (hks : 0 ≤ ks)
    (hzero : rate f s m ks = 0) {k : ℝ → ℝ} (hk : ∀ t, 0 ≤ t → 0 ≤ k t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (rate f s m (k t)) t) :
    Tendsto k atTop (𝓝 ks) := by
  have hkspos : 0 < ks := by
    rcases hks.eq_or_lt with he | hlt
    · rw [← he] at hzero
      have : rate f s m 0 = s * f 0 := by simp [rate]
      rw [this] at hzero
      have : 0 < s * f 0 := by positivity
      linarith
    · exact hlt
  obtain ⟨hbelow, habove⟩ := ctSolow_sign_of_f0_pos h0 hconc hs hkspos hzero
  have hcont : ContinuousOn (rate f s m) (Ici 0) :=
    (hc.const_smul s).sub (continuousOn_id.const_smul m)
  exact theorem_2_6_on (S := Ici 0) ordConnected_Ici hks hcont
    (fun y hy hlt => hbelow y hy hlt) (fun y _ hlt => habove y hlt) hk hd

/-- Solutions of `ẋ = a x` on `[0, ∞)` are `x(t) = e^{a t} x(0)`. -/
theorem ctSolow_linear_solution {a : ℝ} {x : ℝ → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivAt x (a * x t) t) {t : ℝ} (ht : 0 ≤ t) :
    x t = Real.exp (a * t) * x 0 := by
  set w := fun u => x u * Real.exp (-(a * u)) with hw
  have hwd : ∀ u, 0 ≤ u → HasDerivAt w 0 u := by
    intro u hu
    have h1 := ((hasDerivAt_id u).const_mul a).neg.exp
    refine ((hd u hu).mul h1).congr_deriv ?_
    simp only [id, mul_one]
    ring
  have hconst := constant_of_has_deriv_right_zero (f := w) (a := 0) (b := t)
    (HasDerivAt.continuousOn fun u hu => hwd u hu.1)
    (fun u hu => (hwd u hu.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simp only [w, mul_zero, neg_zero, Real.exp_zero, mul_one] at hconst
  have he : Real.exp (a * t) * Real.exp (-(a * t)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc x t = x t * (Real.exp (-(a * t)) * Real.exp (a * t)) := by rw [mul_comm (Real.exp _), he,
        mul_one]
    _ = Real.exp (a * t) * x 0 := by rw [← mul_assoc, hconst, mul_comm]

/-- Acemoglu, Proposition 2.10, MS p. 64 (AK model `F = A K`, in continuous time): every solution
of `k̇ = s A k - (δ + n) k` is `k(t) = e^{(sA - δ - n) t} k(0)`, output per worker is
`y(t) = e^{(sA - δ - n) t} A k(0)`, both grow at the rate `sA - δ - n` for all `t ≥ 0`, and with
`sA - δ - n > 0` and `k(0) > 0` capital per worker grows without bound (sustained growth). -/
theorem proposition_2_10 {s A δ n : ℝ} (hg : 0 < s * A - δ - n) {k : ℝ → ℝ} (hk0 : 0 < k 0)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * (A * k t) - (δ + n) * k t) t) :
    (∀ t, 0 ≤ t → k t = Real.exp ((s * A - δ - n) * t) * k 0 ∧
      A * k t = Real.exp ((s * A - δ - n) * t) * (A * k 0)) ∧
    (∀ t, 0 ≤ t → deriv k t / k t = s * A - δ - n) ∧ Tendsto k atTop atTop := by
  have hd' : ∀ t, 0 ≤ t → HasDerivAt k ((s * A - δ - n) * k t) t :=
    fun t ht => (hd t ht).congr_deriv (by ring)
  have hsol := fun t (ht : 0 ≤ t) => ctSolow_linear_solution hd' ht
  refine ⟨fun t ht => ⟨hsol t ht, by rw [hsol t ht]; ring⟩, fun t ht => ?_, ?_⟩
  · have hkt : 0 < k t := by rw [hsol t ht]; positivity
    rw [(hd' t ht).deriv]
    field_simp
  · have h1 : Tendsto (fun t => Real.exp ((s * A - δ - n) * t) * k 0) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hg)).atTop_mul_const hk0
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hsol t ht).symm

/-- The AK path of Proposition 2.10 exists: `k(t) = e^{(sA - δ - n) t} k(0)` solves the law of
motion. -/
theorem proposition_2_10_solution (s A δ n k0 t : ℝ) :
    HasDerivAt (fun t => Real.exp ((s * A - δ - n) * t) * k0)
      (s * (A * (Real.exp ((s * A - δ - n) * t) * k0)) -
        (δ + n) * (Real.exp ((s * A - δ - n) * t) * k0)) t := by
  have := (((hasDerivAt_id t).const_mul (s * A - δ - n)).exp).mul_const k0
  refine this.congr_deriv ?_
  simp only [id, mul_one]
  ring

/-- Acemoglu, Exercise 2.15, MS p. 83, and (2.39): `F = A_K K + A_L L`, no population growth,
`k̇ = s (A_K k + A_L) - δ k`. If `s A_K < δ` capital per worker converges to
`s A_L / (δ - s A_K)`; if `s A_K > δ` (and `k(0) ≥ 0`, `A_K, A_L > 0`, `s > 0`) it grows without
bound, its growth rate tends to `s A_K - δ`, and the labour share `A_L / (A_K k + A_L)` tends to
`0`. -/
theorem exercise_2_15 {s δ AK AL : ℝ} {k : ℝ → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * (AK * k t + AL) - δ * k t) t) :
    (s * AK - δ < 0 → Tendsto k atTop (𝓝 (s * AL / (δ - s * AK)))) ∧
      (0 < s * AK - δ → 0 ≤ k 0 → 0 < s → 0 < AK → 0 < AL →
        Tendsto k atTop atTop ∧
          Tendsto (fun t => (s * (AK * k t + AL) - δ * k t) / k t) atTop (𝓝 (s * AK - δ)) ∧
          Tendsto (fun t => AL / (AK * k t + AL)) atTop (𝓝 0)) := by
  set a := s * AK - δ with ha
  set b := s * AL with hb
  have hsol : a ≠ 0 → ∀ t, 0 ≤ t → k t = -b / a + Real.exp (a * t) * (k 0 + b / a) := by
    intro ha0 t ht
    have hy : ∀ u, 0 ≤ u → HasDerivAt (fun u => k u + b / a) (a * (k u + b / a)) u := by
      intro u hu
      refine ((hd u hu).add_const (b / a)).congr_deriv ?_
      field_simp
      ring
    have := ctSolow_linear_solution hy ht
    rw [neg_div]
    linarith
  constructor
  · intro hneg
    have hlim : Tendsto (fun t => -b / a + Real.exp (a * t) * (k 0 + b / a)) atTop
        (𝓝 (-b / a)) := by
      have h1 := (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg hneg)).mul_const (k 0 + b / a)
      have := h1.const_add (-b / a)
      simpa using this
    have he : -b / a = s * AL / (δ - s * AK) := by
      rw [hb, ha, neg_div, ← div_neg]
      congr 1
      ring
    rw [← he]
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hsol hneg.ne t ht).symm
  · intro hpos hk0 hs hAK hAL
    have hbpos : 0 < b := mul_pos hs hAL
    have hc : 0 < k 0 + b / a := by
      have := div_pos hbpos hpos
      linarith
    have hk : Tendsto k atTop atTop := by
      have h1 : Tendsto (fun t => Real.exp (a * t) * (k 0 + b / a)) atTop atTop :=
        (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hpos)).atTop_mul_const hc
      refine (tendsto_atTop_add_const_left _ (-b / a) h1).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact (hsol hpos.ne' t ht).symm
    refine ⟨hk, ?_, ?_⟩
    · have hinv : Tendsto (fun t => b / k t) atTop (𝓝 0) := hk.const_div_atTop b
      have := hinv.const_add a
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [hk.eventually_gt_atTop 0] with t ht
      field_simp
      ring
    · have hden : Tendsto (fun t => AK * k t + AL) atTop atTop :=
        tendsto_atTop_add_const_right _ AL (hk.const_mul_atTop hAK)
      exact hden.const_div_atTop AL

/-- Acemoglu, Exercise 2.11, MS p. 82 (Kaldor saving: capitalists save `s_K` of capital income,
workers consume): `k̇ = s_K f'(k) k - (n + δ) k`. (1) There is a unique positive steady state, with
`f'(k*) = (n + δ)/s_K`, and every positive solution converges to it; (2) relative to the golden rule
stock `f'(k_gold) = n + δ`, `k* < k_gold` iff `s_K < 1` and `k* = k_gold` iff `s_K = 1`.
Positivity of the path is assumed (capital per worker is positive). -/
theorem exercise_2_11 {f : ℝ → ℝ} (h : Technology f) {sK n δ : ℝ} (hs : 0 < sK)
    (hm : 0 < n + δ) :
    ∃ ks : ℝ, 0 < ks ∧ deriv f ks = (n + δ) / sK ∧
      (∀ k, 0 < k → deriv f k = (n + δ) / sK → k = ks) ∧
      (∀ k : ℝ → ℝ, (∀ t, 0 ≤ t → 0 < k t) →
        (∀ t, 0 ≤ t → HasDerivAt k (sK * deriv f (k t) * k t - (n + δ) * k t) t) →
        Tendsto k atTop (𝓝 ks)) ∧
      ∀ kg, 0 < kg → deriv f kg = n + δ → (ks < kg ↔ sK < 1) ∧ (ks = kg ↔ sK = 1) := by
  set c := (n + δ) / sK with hc
  have hcpos : 0 < c := div_pos hm hs
  have hz : ∀ᶠ k : ℝ in 𝓝[>] (0 : ℝ), 0 < k := self_mem_nhdsWithin
  obtain ⟨a, ha, hfa⟩ := (hz.and (h.inada_zero.eventually_gt_atTop c)).exists
  obtain ⟨b, hb, hfb⟩ := ((eventually_gt_atTop a).and
    (h.inada_top.eventually (gt_mem_nhds hcpos))).exists
  have hcont : ContinuousOn (deriv f) (Icc a b) :=
    h.derivative_continuous.mono fun y hy => (mem_Ioi.mp ha).trans_le hy.1
  obtain ⟨ks, hks, hfks⟩ := intermediate_value_Icc' hb.le hcont ⟨hfb.le, hfa.le⟩
  have hkspos : 0 < ks := (mem_Ioi.mp ha).trans_le hks.1
  have hanti := h.marginal_strictAnti
  have huniq : ∀ k, 0 < k → deriv f k = c → k = ks := fun k hk hfk =>
    hanti.injOn hk hkspos (hfk.trans hfks.symm)
  refine ⟨ks, hkspos, hfks, huniq, fun k hkpos hd => ?_, fun kg hkg hfkg => ?_⟩
  · have hgc : ContinuousOn (fun y => sK * deriv f y * y - (n + δ) * y) (Ioi 0) :=
      ((continuousOn_const.mul h.derivative_continuous).mul continuousOn_id).sub
        (continuousOn_const.mul continuousOn_id)
    have hsc : sK * c = n + δ := by rw [hc]; field_simp
    refine theorem_2_6_on (S := Ioi 0) ordConnected_Ioi hkspos hgc (fun y hy hlt => ?_)
      (fun y hy hlt => ?_) hkpos hd
    · have hfy : c < deriv f y := hfks ▸ hanti hy hkspos hlt
      have : 0 < sK * deriv f y - (n + δ) := by
        have := mul_lt_mul_of_pos_left hfy hs
        linarith
      have hy' : 0 < y := hy
      nlinarith
    · have hfy : deriv f y < c := hfks ▸ hanti hkspos (hkspos.trans hlt) hlt
      have : sK * deriv f y - (n + δ) < 0 := by
        have := mul_lt_mul_of_pos_left hfy hs
        linarith
      have hy' : 0 < y := hkspos.trans hlt
      nlinarith
  · have hiff : c > n + δ ↔ sK < 1 := by
      rw [hc, gt_iff_lt, lt_div_iff₀ hs]
      constructor
      · intro h1
        by_contra h2
        push Not at h2
        nlinarith
      · intro h1
        nlinarith
    have hiff2 : c = n + δ ↔ sK = 1 := by
      rw [hc, div_eq_iff hs.ne']
      constructor
      · intro h1
        have : (n + δ) * (1 - sK) = 0 := by linarith
        rcases mul_eq_zero.mp this with h2 | h2
        · linarith
        · linarith
      · intro h1
        rw [h1, mul_one]
    constructor
    · rw [← hiff, ← hfks, ← hfkg, gt_iff_lt]
      exact (StrictAntiOn.lt_iff_gt h.marginal_strictAnti (mem_Ioi.mpr hkg)
        (mem_Ioi.mpr hkspos)).symm
    · rw [← hiff2, ← hfks, ← hfkg]
      exact ⟨fun h1 => by rw [h1], fun h1 => hanti.injOn hkspos hkg h1⟩

/-- Acemoglu, Exercise 2.14(4), MS p. 83: in continuous time there are no cycles: for continuous
`g`, a solution of `ẋ = g(x)` with `x(T) = x(0)`, `T > 0`, is constant on `[0, T]`. (Along a
solution, `Φ(x(t))` with `Φ' = g` has derivative `ẋ² ≥ 0`.) -/
theorem exercise_2_14_4 {g : ℝ → ℝ} (hg : Continuous g) {x : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hd : ∀ t, 0 ≤ t → HasDerivAt x (g (x t)) t) (hper : x T = x 0) :
    ∀ t ∈ Icc 0 T, x t = x 0 := by
  set Φ := fun y => ∫ u in (0 : ℝ)..y, g u with hΦ
  have hΦd : ∀ y, HasDerivAt Φ (g y) y := fun y => (hg.integral_hasStrictDerivAt 0 y).hasDerivAt
  set P := fun t => Φ (x t) with hP
  have hPd : ∀ t, 0 ≤ t → HasDerivAt P (g (x t) * g (x t)) t :=
    fun t ht => (hΦd (x t)).comp t (hd t ht)
  have hmono : MonotoneOn P (Ici 0) :=
    scalarStab_monotoneOn hPd fun t _ => mul_self_nonneg _
  have hconst : ∀ t ∈ Icc 0 T, P t = P 0 := by
    intro t ht
    have h1 := hmono self_mem_Ici (mem_Ici.mpr ht.1) ht.1
    have h2 := hmono (mem_Ici.mpr ht.1) (mem_Ici.mpr hT.le) ht.2
    have h3 : P T = P 0 := by simp [P, hper]
    linarith
  have hzero : ∀ t ∈ Ioo 0 T, g (x t) = 0 := by
    intro t ht
    have hloc : HasDerivAt P 0 t := by
      refine (hasDerivAt_const t (P 0)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      exact hconst u (Ioo_subset_Icc_self hu)
    have := (hPd t ht.1.le).unique hloc
    exact mul_self_eq_zero.mp this
  intro t ht
  rcases ht.1.eq_or_lt with he | htpos
  · rw [← he]
  · obtain ⟨c, hc, hcv⟩ := exists_hasDerivAt_eq_slope x (fun u => g (x u)) htpos
      (HasDerivAt.continuousOn fun u hu => hd u hu.1) (fun u hu => hd u hu.1.le)
    rw [hzero c ⟨hc.1, hc.2.trans_le ht.2⟩, sub_zero, eq_comm, div_eq_zero_iff] at hcv
    rcases hcv with h1 | h1
    · linarith [sub_eq_zero.mp h1]
    · linarith

/-- Exercise 2.14(4) for the Solow equation: with any continuous (possibly non-neoclassical)
production function, `k̇ = s f(k) - (n + δ) k` has no nonconstant periodic solution. -/
theorem exercise_2_14_4_solow {f : ℝ → ℝ} (hf : Continuous f) (s n δ : ℝ) {k : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * f (k t) - (n + δ) * k t) t)
    (hper : k T = k 0) : ∀ t ∈ Icc 0 T, k t = k 0 :=
  exercise_2_14_4 (g := fun y => s * f y - (n + δ) * y)
    ((continuous_const.mul hf).sub (continuous_const.mul continuous_id)) hT hd hper

end ContinuousTimeSolow

end Acemoglu.Solow

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Cobb–Douglas dynamics, the elasticity of substitution and CES (Acemoglu §2.5)

Acemoglu, *Introduction to Modern Economic Growth*, §2.5, MS pp. 60–64, and Exercises 2.9, 2.16,
2.17.

* Example 2.2: steady state `example_2_2_steady_state`, `example_2_2_steady_state_eq`, its
  comparative statics `example_2_2_comparative`; corrected
  closed form `example_2_2` / `example_2_2_solution` and the misprint `example_2_2_printed_false`
  (`sA/δ` for `sA/(n+δ)`); `k*` increasing in `α` iff `sA > n + δ`: `example_2_2_alpha`,
  `example_2_2_alpha_printed_false`; convergence rate `(1-α)(n+δ)`: `example_2_2_gap`; constant
  shares `example_2_2_shares`.
* (2.36): `equation_2_36` (definition of `σ`), `equation_2_36_power`, Cobb–Douglas `σ = 1`:
  `equation_2_36_cobbDouglas`.
* Example 2.3 (CES (2.37), `cesProduction`): marginal products `ces_hasDerivAt_K`,
  `ces_hasDerivAt_L`; `σ` is the elasticity: `example_2_3_sigma`; limits `σ → 1` (Cobb–Douglas)
  `example_2_3_limit_one`, `σ → ∞` (linear) `example_2_3_limit_top`, `σ → 0` (Leontief
  `min(A_K K, A_L L)`) `example_2_3_limit_zero`; the printed Leontief limit with weights is false:
  `example_2_3_leontief_printed_false`.
* Exercise 2.9: `exercise_2_9`. Exercise 2.16: `exercise_2_16_1`, `exercise_2_16_3`,
  `exercise_2_16_4`. Exercise 2.17: corrected `exercise_2_17`, `exercise_2_17_printed_false`.
-/

namespace Acemoglu.Solow

open Filter Topology Set
open Solow1956.SolowSwan.CobbDouglas

section CobbDouglasDynamics

/-- Acemoglu, Example 2.2, MS p. 62: with `f(k) = A k^α` the unique positive steady state of
`k̇ = s A k^α - (n + δ) k` is `k* = (sA/(n + δ))^{1/(1-α)}`. Reuses EconomicGrowth
`existsUnique_positive_steadyState` (with `b = sA`, `m = n + δ`). -/
theorem example_2_2_steady_state {s A n δ α : ℝ} (hs : 0 < s) (hA : 0 < A) (hm : 0 < n + δ)
    (hα : α < 1) :
    ∃! k : ℝ, 0 < k ∧ s * A * k ^ α - (n + δ) * k = 0 := by
  have := existsUnique_positive_steadyState (mul_pos hs hA) hm hα
  simpa [rate] using this

theorem example_2_2_steady_state_eq (s A n δ α : ℝ) :
    steadyState (s * A) (n + δ) α = (s * A / (n + δ)) ^ (1 / (1 - α)) := by
  rw [steadyState, one_div]

/-- Acemoglu, Example 2.2, MS p. 62: `k* = (sA/(n+δ))^{1/(1-α)}` is increasing in `s` and `A` and
decreasing in `n` and `δ`. Reuses EconomicGrowth `steadyState_strictMono_investment` and
`steadyState_strictAnti_dilution`. -/
theorem example_2_2_comparative {s A n δ α : ℝ} (hs : 0 < s) (hA : 0 < A) (hm : 0 < n + δ)
    (hα : α < 1) :
    (∀ s', s < s' → steadyState (s * A) (n + δ) α < steadyState (s' * A) (n + δ) α) ∧
      (∀ A', A < A' → steadyState (s * A) (n + δ) α < steadyState (s * A') (n + δ) α) ∧
      (∀ n', n < n' → steadyState (s * A) (n' + δ) α < steadyState (s * A) (n + δ) α) ∧
      (∀ δ', δ < δ' → steadyState (s * A) (n + δ') α < steadyState (s * A) (n + δ) α) := by
  have hb := mul_pos hs hA
  refine ⟨fun s' hs' => steadyState_strictMono_investment hb
      (mul_lt_mul_of_pos_right hs' hA) hm hα,
    fun A' hA' => steadyState_strictMono_investment hb (mul_lt_mul_of_pos_left hA' hs) hm hα,
    fun n' hn' => steadyState_strictAnti_dilution hb hm (by linarith) hα,
    fun δ' hδ' => steadyState_strictAnti_dilution hb hm (by linarith) hα⟩

/-- Acemoglu, Example 2.2, MS p. 62, closed form (corrected): every positive solution of
`k̇ = s A k^α - (n + δ) k` is
`k(t) = [sA/(n+δ) + (k(0)^{1-α} - sA/(n+δ)) e^{-(1-α)(n+δ)t}]^{1/(1-α)}`. The book prints `sA/δ`
in place of the second `sA/(n+δ)` (`example_2_2_printed_false`). Reuses EconomicGrowth
`solution_eq_path`. -/
theorem example_2_2 {s A n δ α : ℝ} (hm : 0 < n + δ) (hα : α < 1) {k : ℝ → ℝ}
    (hk : ∀ t, 0 ≤ t → 0 < k t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * A * k t ^ α - (n + δ) * k t) t) {t : ℝ} (ht : 0 ≤ t) :
    k t = (s * A / (n + δ) + (k 0 ^ (1 - α) - s * A / (n + δ)) *
      Real.exp (-((1 - α) * (n + δ)) * t)) ^ (1 / (1 - α)) := by
  rw [solution_eq_path hm hα ht hk (fun u hu => hd u hu), path, transformedPath, one_div]

/-- The corrected closed form of Example 2.2 exists: from any `k(0) > 0` it is a positive
solution and converges to `k*`. Reuses EconomicGrowth `positive_dynamics`. -/
theorem example_2_2_solution {s A n δ α k0 : ℝ} (hs : 0 < s) (hA : 0 < A) (hm : 0 < n + δ)
    (hα0 : 0 < α) (hα : α < 1) (hk0 : 0 < k0) :
    path (s * A) (n + δ) α k0 0 = k0 ∧
      (∀ t, 0 ≤ t → 0 < path (s * A) (n + δ) α k0 t ∧
        HasDerivAt (path (s * A) (n + δ) α k0)
          (s * A * path (s * A) (n + δ) α k0 t ^ α - (n + δ) * path (s * A) (n + δ) α k0 t) t) ∧
      Tendsto (path (s * A) (n + δ) α k0) atTop (𝓝 ((s * A / (n + δ)) ^ (1 / (1 - α)))) := by
  obtain ⟨⟨h0, hpos⟩, hlim, _⟩ := positive_dynamics (mul_pos hs hA) hm hα0 hα hk0
  refine ⟨h0, fun t ht => hpos t ht, ?_⟩
  rw [← example_2_2_steady_state_eq]
  exact hlim

/-- Acemoglu, Example 2.2, MS p. 62: the printed closed form
`k(t) = [sA/(n+δ) + (k(0)^{1-α} - sA/δ) e^{-(1-α)(n+δ)t}]^{1/(1-α)}` is false: with `s = A = 1`,
`α = 1/2`, `n = δ = 1`, `k(0) = 1`, the actual solution starts at `1` but the printed formula gives
`1/4` at `t = 0`. -/
theorem example_2_2_printed_false :
    ¬ ∀ (s A n δ α : ℝ) (k : ℝ → ℝ), 0 < s → 0 < A → 0 < n → 0 < δ → 0 < α → α < 1 →
      (∀ t, 0 ≤ t → 0 < k t) →
      (∀ t, 0 ≤ t → HasDerivAt k (s * A * k t ^ α - (n + δ) * k t) t) →
      ∀ t, 0 ≤ t → k t = (s * A / (n + δ) + (k 0 ^ (1 - α) - s * A / δ) *
        Real.exp (-((1 - α) * (n + δ)) * t)) ^ (1 / (1 - α)) := by
  intro h
  obtain ⟨h0, hpos, _⟩ := example_2_2_solution (s := 1) (A := 1) (n := 1) (δ := 1) (α := 1 / 2)
    (k0 := 1) one_pos one_pos (by norm_num) (by norm_num) (by norm_num) one_pos
  have := h 1 1 1 1 (1 / 2) _ one_pos one_pos one_pos one_pos (by norm_num) (by norm_num)
    (fun t ht => (hpos t ht).1) (fun t ht => (hpos t ht).2) 0 le_rfl
  rw [h0] at this
  norm_num at this

/-- Acemoglu, Example 2.2, MS p. 62 (corrected): `k*(α) = (sA/(n+δ))^{1/(1-α)}` is strictly
increasing in `α ∈ (0, 1)` when `sA > n + δ`, and strictly decreasing when `sA < n + δ`. -/
theorem example_2_2_alpha {s A n δ : ℝ} (hm : 0 < n + δ) :
    (n + δ < s * A → StrictMonoOn (fun α : ℝ => (s * A / (n + δ)) ^ (1 / (1 - α))) (Iio 1)) ∧
      (0 < s * A → s * A < n + δ →
        StrictAntiOn (fun α : ℝ => (s * A / (n + δ)) ^ (1 / (1 - α))) (Iio 1)) := by
  have hexp : ∀ a b : ℝ, a < 1 → b < 1 → a < b → 1 / (1 - a) < 1 / (1 - b) := by
    intro a b _ hb hab
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  constructor
  · intro hgt a ha b hb hab
    have hr : 1 < s * A / (n + δ) := (one_lt_div hm).mpr hgt
    exact Real.rpow_lt_rpow_of_exponent_lt hr (hexp a b (mem_Iio.mp ha) (mem_Iio.mp hb) hab)
  · intro hpos hlt a ha b hb hab
    have hr0 : 0 < s * A / (n + δ) := div_pos hpos hm
    have hr1 : s * A / (n + δ) < 1 := (div_lt_one hm).mpr hlt
    exact Real.rpow_lt_rpow_of_exponent_gt hr0 hr1
      (hexp a b (mem_Iio.mp ha) (mem_Iio.mp hb) hab)

/-- Acemoglu, Example 2.2, MS p. 62: the printed claim "`k*` is increasing in `α`" fails without
`sA > n + δ`: for `s = A = 1`, `n + δ = 2`, `k*(1/2) < k*(1/4)`. -/
theorem example_2_2_alpha_printed_false :
    ¬ ∀ s A n δ : ℝ, 0 < s → 0 < A → 0 < n + δ →
      StrictMonoOn (fun α : ℝ => (s * A / (n + δ)) ^ (1 / (1 - α))) (Ioo 0 1) := by
  intro h
  have hmono := h 1 1 1 1 one_pos one_pos (by norm_num)
  have hanti := (example_2_2_alpha (s := 1) (A := 1) (n := 1) (δ := 1) (by norm_num)).2
    (by norm_num) (by norm_num)
  have h1 := hmono (show (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
    (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num) (by norm_num)
  have h2 := hanti (show (1 / 4 : ℝ) ∈ Iio (1 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) ∈ Iio (1 : ℝ) by norm_num) (by norm_num)
  linarith

/-- Acemoglu, Example 2.2, MS p. 62: in the transformed variable `x = k^{1-α}` the gap to the
steady state closes at the exponential rate `(1 - α)(n + δ)`:
`x(t) - x* = (x(0) - x*) e^{-(1-α)(n+δ)t}`. Reuses EconomicGrowth `path_power_gap`. -/
theorem example_2_2_gap {s A n δ α : ℝ} (hs : 0 < s) (hA : 0 < A) (hm : 0 < n + δ)
    (hα : α < 1) {k : ℝ → ℝ} (hk : ∀ t, 0 ≤ t → 0 < k t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * A * k t ^ α - (n + δ) * k t) t) {t : ℝ} (ht : 0 ≤ t) :
    k t ^ (1 - α) - s * A / (n + δ) =
      (k 0 ^ (1 - α) - s * A / (n + δ)) * Real.exp (-((1 - α) * (n + δ)) * t) := by
  have h := path_power_gap (mul_pos hs hA) hm hα (hk 0 le_rfl) ht
  rw [steadyState_power (mul_pos hs hA) hm hα] at h
  rw [solution_eq_path hm hα ht hk (fun u hu => hd u hu)]
  exact h

/-- Acemoglu, Example 2.2, MS p. 62: with Cobb–Douglas technology and competitive factor markets
the factor shares are constant: `F_K K / Y = α` and `F_L L / Y = 1 - α` (here in effective-labour
form). Reuses AKMM `solow_cobbDouglas_shares`. -/
theorem example_2_2_shares {α K L : ℝ} (hα : 0 < α) (hα1 : α < 1) (hK : 0 < K) (hL : 0 < L) :
    deriv (fun K' => K' ^ α * L ^ (1 - α)) K * K / (K ^ α * L ^ (1 - α)) = α ∧
      deriv (fun L' => K ^ α * L' ^ (1 - α)) L * L / (K ^ α * L ^ (1 - α)) = 1 - α :=
  AKMM.Solow.solow_cobbDouglas_shares hα hα1 hK hL

end CobbDouglasDynamics

section ElasticityCES

/-- Acemoglu, (2.36), MS p. 61: the elasticity of substitution
`σ = -[∂ ln(F_K/F_L) / ∂ ln(K/L)]⁻¹`, for a homothetic `F` whose ratio of marginal products is
`ratio (K/L)`. -/
noncomputable def equation_2_36 (ratio : ℝ → ℝ) (κ : ℝ) : ℝ :=
  -(deriv (fun u => Real.log (ratio (Real.exp u))) (Real.log κ))⁻¹

/-- If `F_K/F_L = c κ^e` then `σ = -1/e`. -/
theorem equation_2_36_power {c e κ : ℝ} (hc : 0 < c) :
    equation_2_36 (fun κ => c * κ ^ e) κ = -e⁻¹ := by
  have hfun : (fun u => Real.log (c * Real.exp u ^ e)) = fun u => Real.log c + e * u := by
    funext u
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos (Real.exp_pos u) e).ne',
      Real.log_rpow (Real.exp_pos u), Real.log_exp]
  have hd : deriv (fun u => Real.log c + e * u) (Real.log κ) = e := by
    have h := (((hasDerivAt_id (Real.log κ)).const_mul e).const_add (Real.log c)).deriv
    simp only [id, mul_one] at h
    exact h
  simp only [equation_2_36]
  rw [hfun, hd]

/-- Marginal products of `F(K, L) = A K^α L^{1-α}`. -/
theorem cobbDouglas_hasDerivAt_K {A α K L : ℝ} (hK : 0 < K) :
    HasDerivAt (fun K => A * K ^ α * L ^ (1 - α)) (A * (α * K ^ (α - 1)) * L ^ (1 - α)) K :=
  ((Real.hasDerivAt_rpow_const (Or.inl hK.ne')).const_mul A).mul_const _

theorem cobbDouglas_hasDerivAt_L {A α K L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun L => A * K ^ α * L ^ (1 - α)) (A * K ^ α * ((1 - α) * L ^ (1 - α - 1))) L :=
  (Real.hasDerivAt_rpow_const (Or.inl hL.ne')).const_mul _

/-- Acemoglu, (2.36) and Example 2.2, MS p. 61: for Cobb–Douglas `F_K/F_L = (α/(1-α)) (K/L)⁻¹`,
hence `σ = 1`. -/
theorem equation_2_36_cobbDouglas {A α K L : ℝ} (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1)
    (hK : 0 < K) (hL : 0 < L) :
    deriv (fun K => A * K ^ α * L ^ (1 - α)) K / deriv (fun L => A * K ^ α * L ^ (1 - α)) L =
      α / (1 - α) * (K / L) ^ (-1 : ℝ) ∧
      equation_2_36 (fun κ => α / (1 - α) * κ ^ (-1 : ℝ)) (K / L) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [(cobbDouglas_hasDerivAt_K (A := A) (α := α) (L := L) hK).deriv,
      (cobbDouglas_hasDerivAt_L (A := A) (α := α) (K := K) hL).deriv]
    have h1 : K ^ (α - 1) = K ^ α / K := Real.rpow_sub_one hK.ne' α
    have h2 : L ^ (1 - α - 1) = L ^ (1 - α) / L := Real.rpow_sub_one hL.ne' (1 - α)
    have h3 : (K / L) ^ (-1 : ℝ) = L / K := by rw [Real.rpow_neg_one, inv_div]
    have hKa : 0 < K ^ α := Real.rpow_pos_of_pos hK α
    have hLa : 0 < L ^ (1 - α) := Real.rpow_pos_of_pos hL (1 - α)
    have h1a : (1 - α) ≠ 0 := by linarith
    rw [h1, h2, h3]
    field_simp
  · rw [equation_2_36_power (div_pos hα (by linarith))]
    norm_num

/-- Acemoglu, (2.37), MS p. 63: the CES production function
`F = A_H [γ (A_K K)^{(σ-1)/σ} + (1-γ) (A_L L)^{(σ-1)/σ}]^{σ/(σ-1)}`. -/
noncomputable def cesProduction (AH AK AL γ σ K L : ℝ) : ℝ :=
  AH * (γ * (AK * K) ^ ((σ - 1) / σ) + (1 - γ) * (AL * L) ^ ((σ - 1) / σ)) ^ (σ / (σ - 1))

theorem ces_exponent_inv {σ : ℝ} : σ / (σ - 1) = ((σ - 1) / σ)⁻¹ := (inv_div _ _).symm

/-- The CES aggregate inside the brackets is positive. -/
theorem ces_inner_pos {AK AL γ r K L : ℝ} (hAK : 0 < AK) (hAL : 0 < AL) (hγ : 0 < γ)
    (hγ1 : γ < 1) (hK : 0 < K) (hL : 0 < L) :
    0 < γ * (AK * K) ^ r + (1 - γ) * (AL * L) ^ r := by
  have := Real.rpow_pos_of_pos (mul_pos hAK hK) r
  have := Real.rpow_pos_of_pos (mul_pos hAL hL) r
  have : 0 < 1 - γ := by linarith
  positivity

/-- The marginal product of capital of the CES function:
`F_K = A_H γ A_K (A_K K)^{r-1} B^{q-1}` with `r = (σ-1)/σ`, `q = σ/(σ-1)`. -/
theorem ces_hasDerivAt_K {AH AK AL γ σ K L : ℝ} (hAK : 0 < AK) (hAL : 0 < AL) (hγ : 0 < γ)
    (hγ1 : γ < 1) (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hK : 0 < K) (hL : 0 < L) :
    HasDerivAt (fun K => cesProduction AH AK AL γ σ K L)
      (AH * γ * AK * (AK * K) ^ ((σ - 1) / σ - 1) *
        (γ * (AK * K) ^ ((σ - 1) / σ) + (1 - γ) * (AL * L) ^ ((σ - 1) / σ)) ^
          (σ / (σ - 1) - 1)) K := by
  set r := (σ - 1) / σ
  have hB := ces_inner_pos (r := r) hAK hAL hγ hγ1 hK hL
  have hin : HasDerivAt (fun K => γ * (AK * K) ^ r + (1 - γ) * (AL * L) ^ r)
      (γ * (AK * r * (AK * K) ^ (r - 1))) K := by
    have h1 := ((hasDerivAt_id K).const_mul AK).rpow_const (p := r)
      (Or.inl (mul_pos hAK hK).ne')
    simp only [id, mul_one] at h1
    exact (h1.const_mul γ).add_const _
  have hout := (hin.rpow_const (p := σ / (σ - 1)) (Or.inl hB.ne')).const_mul AH
  refine hout.congr_deriv ?_
  have hrq : r * (σ / (σ - 1)) = 1 := by
    have : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ1
    simp only [r]
    field_simp
  calc AH * (γ * (AK * r * (AK * K) ^ (r - 1)) * (σ / (σ - 1)) *
        (γ * (AK * K) ^ r + (1 - γ) * (AL * L) ^ r) ^ (σ / (σ - 1) - 1))
      = AH * γ * AK * (AK * K) ^ (r - 1) * (r * (σ / (σ - 1))) *
        (γ * (AK * K) ^ r + (1 - γ) * (AL * L) ^ r) ^ (σ / (σ - 1) - 1) := by ring
    _ = _ := by rw [hrq, mul_one]

/-- The marginal product of labour of the CES function. -/
theorem ces_hasDerivAt_L {AH AK AL γ σ K L : ℝ} (hAK : 0 < AK) (hAL : 0 < AL) (hγ : 0 < γ)
    (hγ1 : γ < 1) (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hK : 0 < K) (hL : 0 < L) :
    HasDerivAt (fun L => cesProduction AH AK AL γ σ K L)
      (AH * (1 - γ) * AL * (AL * L) ^ ((σ - 1) / σ - 1) *
        (γ * (AK * K) ^ ((σ - 1) / σ) + (1 - γ) * (AL * L) ^ ((σ - 1) / σ)) ^
          (σ / (σ - 1) - 1)) L := by
  set r := (σ - 1) / σ
  have hB := ces_inner_pos (r := r) hAK hAL hγ hγ1 hK hL
  have hin : HasDerivAt (fun L => γ * (AK * K) ^ r + (1 - γ) * (AL * L) ^ r)
      ((1 - γ) * (AL * r * (AL * L) ^ (r - 1))) L := by
    have h1 := ((hasDerivAt_id L).const_mul AL).rpow_const (p := r)
      (Or.inl (mul_pos hAL hL).ne')
    simp only [id, mul_one] at h1
    exact (h1.const_mul (1 - γ)).const_add _
  have hout := (hin.rpow_const (p := σ / (σ - 1)) (Or.inl hB.ne')).const_mul AH
  refine hout.congr_deriv ?_
  have hrq : r * (σ / (σ - 1)) = 1 := by
    have : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ1
    simp only [r]
    field_simp
  calc AH * ((1 - γ) * (AL * r * (AL * L) ^ (r - 1)) * (σ / (σ - 1)) *
        (γ * (AK * K) ^ r + (1 - γ) * (AL * L) ^ r) ^ (σ / (σ - 1) - 1))
      = AH * (1 - γ) * AL * (AL * L) ^ (r - 1) * (r * (σ / (σ - 1))) *
        (γ * (AK * K) ^ r + (1 - γ) * (AL * L) ^ r) ^ (σ / (σ - 1) - 1) := by ring
    _ = _ := by rw [hrq, mul_one]

/-- Acemoglu, Example 2.3, MS p. 63: for CES, `F_K/F_L = c (K/L)^{-1/σ}` with
`c = γ A_K A_K^{-1/σ} / ((1-γ) A_L A_L^{-1/σ})`, so by (2.36) the elasticity of substitution is the
constant `σ`. -/
theorem example_2_3_sigma {AH AK AL γ σ K L : ℝ} (hAH : 0 < AH) (hAK : 0 < AK) (hAL : 0 < AL)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hK : 0 < K) (hL : 0 < L) :
    deriv (fun K => cesProduction AH AK AL γ σ K L) K /
        deriv (fun L => cesProduction AH AK AL γ σ K L) L =
      γ * AK * AK ^ ((σ - 1) / σ - 1) / ((1 - γ) * AL * AL ^ ((σ - 1) / σ - 1)) *
        (K / L) ^ ((σ - 1) / σ - 1) ∧
      equation_2_36 (fun κ => γ * AK * AK ^ ((σ - 1) / σ - 1) /
        ((1 - γ) * AL * AL ^ ((σ - 1) / σ - 1)) * κ ^ ((σ - 1) / σ - 1)) (K / L) = σ := by
  set r := (σ - 1) / σ with hr
  clear_value r
  have hc : 0 < γ * AK * AK ^ (r - 1) / ((1 - γ) * AL * AL ^ (r - 1)) := by
    have := Real.rpow_pos_of_pos hAK (r - 1)
    have := Real.rpow_pos_of_pos hAL (r - 1)
    have : 0 < 1 - γ := by linarith
    positivity
  refine ⟨?_, ?_⟩
  · rw [(ces_hasDerivAt_K (AH := AH) hAK hAL hγ hγ1 hσ hσ1 hK hL).deriv,
      (ces_hasDerivAt_L (AH := AH) hAK hAL hγ hγ1 hσ hσ1 hK hL).deriv, ← hr]
    have hB := ces_inner_pos (r := r) hAK hAL hγ hγ1 hK hL
    have hBq := Real.rpow_pos_of_pos hB (σ / (σ - 1) - 1)
    set Bq := (γ * (AK * K) ^ r + (1 - γ) * (AL * L) ^ r) ^ (σ / (σ - 1) - 1)
    clear_value Bq
    rw [Real.mul_rpow (z := r - 1) hAK.le hK.le, Real.mul_rpow (z := r - 1) hAL.le hL.le,
      Real.div_rpow hK.le hL.le]
    have := Real.rpow_pos_of_pos hAK (r - 1)
    have := Real.rpow_pos_of_pos hAL (r - 1)
    have := Real.rpow_pos_of_pos hK (r - 1)
    have := Real.rpow_pos_of_pos hL (r - 1)
    have : (1 - γ) ≠ 0 := by linarith
    field_simp
  · rw [equation_2_36_power hc]
    have : r - 1 = -σ⁻¹ := by
      rw [hr]
      field_simp
      ring
    rw [this, neg_inv, neg_neg, inv_inv]

/-- The CES aggregator `G_t(X, Y) = (γ X^t + (1-γ) Y^t)^{1/t}` (so that
`F = A_H G_{(σ-1)/σ}(A_K K, A_L L)`). -/
noncomputable def cesMean (γ X Y t : ℝ) : ℝ := (γ * X ^ t + (1 - γ) * Y ^ t) ^ t⁻¹

theorem cesProduction_eq_cesMean (AH AK AL γ σ K L : ℝ) :
    cesProduction AH AK AL γ σ K L = AH * cesMean γ (AK * K) (AL * L) ((σ - 1) / σ) := by
  rw [cesProduction, cesMean, ces_exponent_inv]

/-- `G_t → X^γ Y^{1-γ}` as `t → 0`. -/
theorem cesMean_tendsto_zero {γ X Y : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hX : 0 < X) (hY : 0 < Y) :
    Tendsto (cesMean γ X Y) (𝓝[≠] 0) (𝓝 (X ^ γ * Y ^ (1 - γ))) := by
  set a := Real.log X
  set b := Real.log Y
  set g := fun t => γ * Real.exp (a * t) + (1 - γ) * Real.exp (b * t) with hg
  have hgpos : ∀ t, 0 < g t := fun t => by
    have : 0 < 1 - γ := by linarith
    positivity
  have hg0 : g 0 = 1 := by simp [g]
  have hgd : HasDerivAt g (γ * a + (1 - γ) * b) 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul a).exp.const_mul γ).add
      (((hasDerivAt_id (0 : ℝ)).const_mul b).exp.const_mul (1 - γ))
    refine h1.congr_deriv ?_
    simp
  have hhd : HasDerivAt (fun t => Real.log (g t)) (γ * a + (1 - γ) * b) 0 := by
    have := hgd.log (by rw [hg0]; exact one_ne_zero)
    rwa [hg0, div_one] at this
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hhd
  simp only [zero_add, hg0, Real.log_one, sub_zero, smul_eq_mul] at hslope
  have hexp := (Real.continuous_exp.tendsto _).comp hslope
  have hlim : Real.exp (γ * a + (1 - γ) * b) = X ^ γ * Y ^ (1 - γ) := by
    rw [Real.exp_add, Real.rpow_def_of_pos hX, Real.rpow_def_of_pos hY, mul_comm γ,
      mul_comm (1 - γ)]
  rw [← hlim]
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply, cesMean]
  have e : γ * X ^ t + (1 - γ) * Y ^ t = g t := by
    simp only [g, a, b, Real.rpow_def_of_pos hX, Real.rpow_def_of_pos hY]
  rw [e, Real.rpow_def_of_pos (hgpos t), mul_comm]

/-- Acemoglu, Example 2.3, MS p. 63: as `σ → 1` the CES function converges to the Cobb–Douglas
function `A_H (A_K K)^γ (A_L L)^{1-γ}`. -/
theorem example_2_3_limit_one {AH AK AL γ K L : ℝ} (hAK : 0 < AK) (hAL : 0 < AL) (hγ : 0 < γ)
    (hγ1 : γ < 1) (hK : 0 < K) (hL : 0 < L) :
    Tendsto (fun σ => cesProduction AH AK AL γ σ K L) (𝓝[≠] 1)
      (𝓝 (AH * ((AK * K) ^ γ * (AL * L) ^ (1 - γ)))) := by
  have hr : Tendsto (fun σ : ℝ => (σ - 1) / σ) (𝓝[≠] 1) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : ContinuousAt (fun σ : ℝ => (σ - 1) / σ) 1 :=
        (continuousAt_id.sub continuousAt_const).div continuousAt_id one_ne_zero
      have h := this.tendsto
      simp only [sub_self, zero_div] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with σ h1 h2
      exact div_ne_zero (sub_ne_zero.mpr h1) (ne_of_gt h2)
  have := ((cesMean_tendsto_zero hγ hγ1 (mul_pos hAK hK) (mul_pos hAL hL)).comp hr).const_mul AH
  refine this.congr fun σ => ?_
  simp [cesProduction_eq_cesMean]

/-- Acemoglu, Example 2.3, MS p. 63: as `σ → ∞` the CES function becomes linear,
`A_H (γ A_K K + (1-γ) A_L L)`. -/
theorem example_2_3_limit_top {AH AK AL γ K L : ℝ} (hAK : 0 < AK) (hAL : 0 < AL) (hγ : 0 < γ)
    (hγ1 : γ < 1) (hK : 0 < K) (hL : 0 < L) :
    Tendsto (fun σ => cesProduction AH AK AL γ σ K L) atTop
      (𝓝 (AH * (γ * (AK * K) + (1 - γ) * (AL * L)))) := by
  have hr : Tendsto (fun σ : ℝ => (σ - 1) / σ) atTop (𝓝 1) := by
    have h : Tendsto (fun σ : ℝ => 1 - σ⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_inv_atTop_zero
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with σ hσ
    field_simp
  have hX := (tendsto_const_nhds (x := AK * K)).rpow hr (Or.inl (mul_pos hAK hK).ne')
  have hY := (tendsto_const_nhds (x := AL * L)).rpow hr (Or.inl (mul_pos hAL hL).ne')
  have hB := (hX.const_mul γ).add (hY.const_mul (1 - γ))
  rw [Real.rpow_one, Real.rpow_one] at hB
  have hq : Tendsto (fun σ : ℝ => ((σ - 1) / σ)⁻¹) atTop (𝓝 1) := by
    have := hr.inv₀ one_ne_zero
    rwa [inv_one] at this
  have hpos : γ * (AK * K) + (1 - γ) * (AL * L) ≠ 0 := by
    have := mul_pos hAK hK
    have := mul_pos hAL hL
    have : 0 < 1 - γ := by linarith
    positivity
  have := (hB.rpow hq (Or.inl hpos)).const_mul AH
  rw [Real.rpow_one] at this
  refine this.congr fun σ => ?_
  simp [cesProduction_eq_cesMean, cesMean]

/-- `G_t → min(X, Y)` as `t → -∞`. -/
theorem cesMean_tendsto_atBot {γ X Y : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hX : 0 < X)
    (hY : 0 < Y) : Tendsto (cesMean γ X Y) atBot (𝓝 (min X Y)) := by
  set m := min X Y with hm
  have hmpos : 0 < m := lt_min hX hY
  set c := min γ (1 - γ) with hc
  have hcpos : 0 < c := lt_min hγ (by linarith)
  have hupper : Tendsto (fun t : ℝ => c ^ t⁻¹ * m) atBot (𝓝 m) := by
    have h := (tendsto_const_nhds (x := c)).rpow tendsto_inv_atBot_zero (Or.inl hcpos.ne')
    rw [Real.rpow_zero] at h
    simpa using h.mul_const m
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    have hB : γ * X ^ t + (1 - γ) * Y ^ t ≤ m ^ t := by
      have h1 : X ^ t ≤ m ^ t := Real.rpow_le_rpow_of_nonpos hmpos (min_le_left X Y) ht.le
      have h2 : Y ^ t ≤ m ^ t := Real.rpow_le_rpow_of_nonpos hmpos (min_le_right X Y) ht.le
      have : 0 < 1 - γ := by linarith
      nlinarith
    have hBpos : 0 < γ * X ^ t + (1 - γ) * Y ^ t := by
      have := Real.rpow_pos_of_pos hX t
      have := Real.rpow_pos_of_pos hY t
      have : 0 < 1 - γ := by linarith
      positivity
    have := Real.rpow_le_rpow_of_nonpos hBpos hB (inv_nonpos.mpr ht.le)
    rwa [Real.rpow_rpow_inv hmpos.le ht.ne] at this
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    have hmt : 0 < m ^ t := Real.rpow_pos_of_pos hmpos t
    have hB : c * m ^ t ≤ γ * X ^ t + (1 - γ) * Y ^ t := by
      have hXt := Real.rpow_pos_of_pos hX t
      have hYt := Real.rpow_pos_of_pos hY t
      have h1γ : 0 < 1 - γ := by linarith
      rcases min_choice X Y with h | h
      · rw [hm, h]
        have := mul_le_mul_of_nonneg_right (min_le_left γ (1 - γ)) hXt.le
        nlinarith
      · rw [hm, h]
        have := mul_le_mul_of_nonneg_right (min_le_right γ (1 - γ)) hYt.le
        nlinarith
    have hcm : 0 < c * m ^ t := mul_pos hcpos hmt
    have := Real.rpow_le_rpow_of_nonpos hcm hB (inv_nonpos.mpr ht.le)
    rw [Real.mul_rpow hcpos.le hmt.le, Real.rpow_rpow_inv hmpos.le ht.ne] at this
    exact this

/-- Acemoglu, Example 2.3, MS p. 63 (corrected): as `σ → 0` the CES function converges to the
Leontief function `A_H min(A_K K, A_L L)`; the distribution weights `γ, 1-γ` disappear in the
limit. -/
theorem example_2_3_limit_zero {AH AK AL γ K L : ℝ} (hAK : 0 < AK) (hAL : 0 < AL) (hγ : 0 < γ)
    (hγ1 : γ < 1) (hK : 0 < K) (hL : 0 < L) :
    Tendsto (fun σ => cesProduction AH AK AL γ σ K L) (𝓝[>] 0)
      (𝓝 (AH * min (AK * K) (AL * L))) := by
  have hr : Tendsto (fun σ : ℝ => (σ - 1) / σ) (𝓝[>] 0) atBot := by
    have h : Tendsto (fun σ : ℝ => 1 + -σ⁻¹) (𝓝[>] 0) atBot :=
      tendsto_atBot_add_const_left _ 1 (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero)
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have : σ ≠ 0 := ne_of_gt hσ
    field_simp
    ring
  have := ((cesMean_tendsto_atBot hγ hγ1 (mul_pos hAK hK) (mul_pos hAL hL)).comp hr).const_mul AH
  refine this.congr fun σ => ?_
  simp [cesProduction_eq_cesMean]

/-- Acemoglu, Example 2.3, MS p. 63: the printed Leontief limit
`A_H min(γ A_K K, (1-γ) A_L L)` is false: with all productivities, inputs and `A_H` equal to `1` and
`γ = 1/2`, the CES function equals `1` for every `σ`, while the printed limit is `1/2`. -/
theorem example_2_3_leontief_printed_false :
    ¬ ∀ AH AK AL γ K L : ℝ, 0 < AH → 0 < AK → 0 < AL → 0 < γ → γ < 1 → 0 < K → 0 < L →
      Tendsto (fun σ => cesProduction AH AK AL γ σ K L) (𝓝[>] 0)
        (𝓝 (AH * min (γ * AK * K) ((1 - γ) * AL * L))) := by
  intro h
  have h1 := h 1 1 1 (1 / 2) 1 1 one_pos one_pos one_pos (by norm_num) (by norm_num) one_pos
    one_pos
  have hconst : (fun σ => cesProduction 1 1 1 (1 / 2) σ 1 1) = fun _ => 1 := by
    funext σ
    simp only [cesProduction, mul_one, Real.one_rpow, one_mul]
    norm_num
  rw [hconst] at h1
  have := tendsto_nhds_unique h1 tendsto_const_nhds
  norm_num at this

end ElasticityCES

section CESExercises

/-- Acemoglu, Exercise 2.9, MS p. 81: with constant returns, `y = f(k)`, competitive wage
`w = f(k) - k f'(k)` (whose derivative is `-k f''(k)`), the elasticity of output per worker with
respect to the wage, `ε_{y,w} = (dy/dw)(w/y) = (f'(k)/(-k f''(k))) (w/y)`, equals the elasticity of
substitution `σ` of (2.36) (with `F_K/F_L = f'(k)/(f(k) - k f'(k))`). -/
theorem exercise_2_9 {f f' : ℝ → ℝ} {k f2 : ℝ} (hk : 0 < k)
    (hf : ∀ κ, 0 < κ → HasDerivAt f (f' κ) κ) (hf' : HasDerivAt f' f2 k) (hy : 0 < f k)
    (hmp : 0 < f' k) (hw : 0 < f k - k * f' k) (hf2 : f2 ≠ 0) :
    HasDerivAt (fun κ => f κ - κ * f' κ) (-(k * f2)) k ∧
      equation_2_36 (fun κ => f' κ / (f κ - κ * f' κ)) k =
        f' k / (-(k * f2)) * ((f k - k * f' k) / f k) := by
  have hwd : HasDerivAt (fun κ => f κ - κ * f' κ) (-(k * f2)) k := by
    refine ((hf k hk).sub ((hasDerivAt_id k).mul hf')).congr_deriv ?_
    simp only [id, one_mul]
    ring
  refine ⟨hwd, ?_⟩
  set w := f k - k * f' k with hwdef
  have hρ : HasDerivAt (fun κ => f' κ / (f κ - κ * f' κ))
      ((f2 * w - f' k * (-(k * f2))) / w ^ 2) k := hf'.div hwd hw.ne'
  have hρk : HasDerivAt (fun κ => f' κ / (f κ - κ * f' κ))
      ((f2 * w - f' k * (-(k * f2))) / w ^ 2) (Real.exp (Real.log k)) := by
    rw [Real.exp_log hk]
    exact hρ
  have hρe := hρk.comp (Real.log k) (Real.hasDerivAt_exp (Real.log k))
  have hpos : f' k / w ≠ 0 := (div_pos hmp hw).ne'
  have hlog := hρe.log (by simp only [Function.comp_apply, Real.exp_log hk]; exact hpos)
  simp only [equation_2_36]
  rw [show (fun u => Real.log (f' (Real.exp u) / (f (Real.exp u) - Real.exp u * f' (Real.exp u))))
    = fun u => Real.log (((fun κ => f' κ / (f κ - κ * f' κ)) ∘ Real.exp) u) from rfl, hlog.deriv]
  simp only [Function.comp_apply, Real.exp_log hk]
  have hk0 := hk.ne'
  have hw0 := hw.ne'
  have hmp0 := hmp.ne'
  have hy0 := hy.ne'
  have hfw : f k = w + k * f' k := by rw [hwdef]; ring
  rw [← hwdef]
  field_simp
  rw [hfw]
  have h3 : w + k * f' k ≠ 0 := by rw [← hfw]; exact hy0
  field_simp
  rw [sub_neg_eq_add, div_self h3]

/-- Bounds on the CES marginal product: `γ X^{r-1} (γ X^r + c)^{q-1}` against `γ^q`, `rq = 1`. -/
theorem ces_mp_bound {γ c X r q : ℝ} (hγ : 0 < γ) (hc : 0 ≤ c) (hX : 0 < X) (hrq : r * q = 1) :
    (0 ≤ q - 1 → γ ^ q ≤ γ * X ^ (r - 1) * (γ * X ^ r + c) ^ (q - 1)) ∧
      (q - 1 ≤ 0 → γ * X ^ (r - 1) * (γ * X ^ r + c) ^ (q - 1) ≤ γ ^ q) := by
  have hXr : 0 < X ^ r := Real.rpow_pos_of_pos hX r
  have hγX : 0 < γ * X ^ r := mul_pos hγ hXr
  have hkey : γ * X ^ (r - 1) * (γ * X ^ r) ^ (q - 1) = γ ^ q := by
    rw [Real.mul_rpow hγ.le hXr.le, ← Real.rpow_mul hX.le, Real.rpow_sub_one hγ.ne' q]
    have h1 : X ^ (r - 1) * X ^ (r * (q - 1)) = 1 := by
      rw [← Real.rpow_add hX]
      have : r - 1 + r * (q - 1) = 0 := by linear_combination hrq
      rw [this, Real.rpow_zero]
    calc γ * X ^ (r - 1) * (γ ^ q / γ * X ^ (r * (q - 1)))
        = γ ^ q * (X ^ (r - 1) * X ^ (r * (q - 1))) := by field_simp
      _ = γ ^ q := by rw [h1, mul_one]
  have hpre : 0 ≤ γ * X ^ (r - 1) := mul_nonneg hγ.le (Real.rpow_pos_of_pos hX _).le
  constructor
  · intro hq
    have := Real.rpow_le_rpow hγX.le (le_add_of_nonneg_right hc) hq
    calc γ ^ q = γ * X ^ (r - 1) * (γ * X ^ r) ^ (q - 1) := hkey.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left this hpre
  · intro hq
    have := Real.rpow_le_rpow_of_nonpos hγX (le_add_of_nonneg_right hc) hq
    calc γ * X ^ (r - 1) * (γ * X ^ r + c) ^ (q - 1)
        ≤ γ * X ^ (r - 1) * (γ * X ^ r) ^ (q - 1) := mul_le_mul_of_nonneg_left this hpre
      _ = γ ^ q := hkey

theorem ces_rq {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) : (σ - 1) / σ * (σ / (σ - 1)) = 1 := by
  have : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ1
  field_simp

/-- Acemoglu, Exercise 2.16(1), MS p. 84: the CES function (with `L = 1`) violates Assumption 2
unless `σ = 1`: for `σ > 1` the marginal product of capital is bounded below by
`A_H A_K γ^{σ/(σ-1)} > 0`, so it does not tend to `0` as `k → ∞`; for `σ < 1` it is bounded above
by the same constant, so it does not tend to `∞` as `k → 0`. -/
theorem exercise_2_16_1 {AH AK AL γ σ : ℝ} (hAH : 0 < AH) (hAK : 0 < AK) (hAL : 0 < AL)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hσ : 0 < σ) :
    (1 < σ → (∀ k, 0 < k → AH * AK * γ ^ (σ / (σ - 1)) ≤
        deriv (fun K => cesProduction AH AK AL γ σ K 1) k) ∧
      ¬ Tendsto (fun k => deriv (fun K => cesProduction AH AK AL γ σ K 1) k) atTop (𝓝 0)) ∧
    (σ < 1 → (∀ k, 0 < k → deriv (fun K => cesProduction AH AK AL γ σ K 1) k ≤
        AH * AK * γ ^ (σ / (σ - 1))) ∧
      ¬ Tendsto (fun k => deriv (fun K => cesProduction AH AK AL γ σ K 1) k) (𝓝[>] 0)
        atTop) := by
  have hb : 0 < AH * AK * γ ^ (σ / (σ - 1)) := by
    have := Real.rpow_pos_of_pos hγ (σ / (σ - 1))
    positivity
  have hc : 0 ≤ (1 - γ) * (AL * 1) ^ ((σ - 1) / σ) := by
    have := Real.rpow_pos_of_pos (mul_pos hAL one_pos) ((σ - 1) / σ)
    have : 0 < 1 - γ := by linarith
    positivity
  have hform : ∀ k, 0 < k → σ ≠ 1 → deriv (fun K => cesProduction AH AK AL γ σ K 1) k =
      AH * AK * (γ * (AK * k) ^ ((σ - 1) / σ - 1) * (γ * (AK * k) ^ ((σ - 1) / σ) +
        (1 - γ) * (AL * 1) ^ ((σ - 1) / σ)) ^ (σ / (σ - 1) - 1)) := by
    intro k hk hσ1
    rw [(ces_hasDerivAt_K (AH := AH) hAK hAL hγ hγ1 hσ hσ1 hk one_pos).deriv]
    ring
  constructor
  · intro hσ1
    have hq : 0 ≤ σ / (σ - 1) - 1 := by
      rw [div_sub_one (by linarith : σ - 1 ≠ 0)]
      exact div_nonneg (by linarith) (by linarith)
    have hlow : ∀ k, 0 < k → AH * AK * γ ^ (σ / (σ - 1)) ≤
        deriv (fun K => cesProduction AH AK AL γ σ K 1) k := by
      intro k hk
      rw [hform k hk hσ1.ne']
      have := (ces_mp_bound hγ hc (mul_pos hAK hk) (ces_rq hσ hσ1.ne')).1 hq
      exact mul_le_mul_of_nonneg_left this (by positivity)
    refine ⟨hlow, fun hlim => ?_⟩
    obtain ⟨k, hk, hk2⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (hlim.eventually (gt_mem_nhds (half_pos hb)))).exists
    have := hlow k hk
    linarith
  · intro hσ1
    have hq : σ / (σ - 1) - 1 ≤ 0 := by
      rw [div_sub_one (by linarith : σ - 1 ≠ 0)]
      exact div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hup : ∀ k, 0 < k → deriv (fun K => cesProduction AH AK AL γ σ K 1) k ≤
        AH * AK * γ ^ (σ / (σ - 1)) := by
      intro k hk
      rw [hform k hk hσ1.ne]
      have := (ces_mp_bound hγ hc (mul_pos hAK hk) (ces_rq hσ hσ1.ne)).2 hq
      exact mul_le_mul_of_nonneg_left this (by positivity)
    refine ⟨hup, fun hlim => ?_⟩
    have hz : ∀ᶠ k : ℝ in 𝓝[>] (0 : ℝ), 0 < k := self_mem_nhdsWithin
    obtain ⟨k, hk, hk2⟩ := (hz.and
      (hlim.eventually_gt_atTop (AH * AK * γ ^ (σ / (σ - 1))))).exists
    have := hup k hk
    linarith

/-- Acemoglu, Exercise 2.16(3), MS p. 84: for `σ > 1` the CES function satisfies
`f(k) ≥ A_H γ^{σ/(σ-1)} A_K k`, so if `s A_H γ^{σ/(σ-1)} A_K > n + δ` every positive solution of
`k̇ = s f(k) - (n + δ) k` grows at least exponentially, as in the AK model (sustained growth). -/
theorem exercise_2_16_3 {AH AK AL γ σ s n δ : ℝ} (hAH : 0 < AH) (hAK : 0 < AK) (hAL : 0 < AL)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hσ : 1 < σ) (hs : 0 < s)
    (hg : n + δ < s * (AH * γ ^ (σ / (σ - 1)) * AK)) :
    (∀ k, 0 < k → AH * γ ^ (σ / (σ - 1)) * AK * k ≤ cesProduction AH AK AL γ σ k 1) ∧
      ∀ k : ℝ → ℝ, (∀ t, 0 ≤ t → 0 < k t) →
        (∀ t, 0 ≤ t → HasDerivAt k (s * cesProduction AH AK AL γ σ (k t) 1 - (n + δ) * k t) t) →
        (∀ t, 0 ≤ t →
          k 0 * Real.exp ((s * (AH * γ ^ (σ / (σ - 1)) * AK) - (n + δ)) * t) ≤ k t) ∧
        Tendsto k atTop atTop := by
  set c := AH * γ ^ (σ / (σ - 1)) * AK with hcdef
  have hq : 0 < σ / (σ - 1) := div_pos (by linarith) (by linarith)
  have hlow : ∀ k, 0 < k → c * k ≤ cesProduction AH AK AL γ σ k 1 := by
    intro k hk
    have hX := Real.rpow_pos_of_pos (mul_pos hAK hk) ((σ - 1) / σ)
    have hY := Real.rpow_pos_of_pos (mul_pos hAL one_pos) ((σ - 1) / σ)
    have h1γ : 0 < 1 - γ := by linarith
    have hle : γ * (AK * k) ^ ((σ - 1) / σ) ≤
        γ * (AK * k) ^ ((σ - 1) / σ) + (1 - γ) * (AL * 1) ^ ((σ - 1) / σ) := by
      nlinarith
    have := Real.rpow_le_rpow (by positivity) hle hq.le
    rw [Real.mul_rpow hγ.le hX.le, ces_exponent_inv,
      Real.rpow_rpow_inv (mul_pos hAK hk).le (by
        have : σ ≠ 0 := by linarith
        exact div_ne_zero (by linarith) this), ← ces_exponent_inv] at this
    rw [cesProduction, hcdef]
    have := mul_le_mul_of_nonneg_left this hAH.le
    linarith
  refine ⟨hlow, fun k hkpos hd => ?_⟩
  set g := s * c - (n + δ) with hgdef
  have hgpos : 0 < g := by linarith
  have hmono : MonotoneOn (fun t => k t * Real.exp ((-g) * t)) (Ici 0) := by
    refine scalarStab_monotoneOn (V' := fun t => (s * cesProduction AH AK AL γ σ (k t) 1 -
      (n + δ) * k t) * Real.exp ((-g) * t) + k t * (-(g) * Real.exp ((-g) * t)))
      (fun t ht => ?_) (fun t ht => ?_)
    · have h1 := ((hasDerivAt_id t).const_mul (-g)).exp
      refine ((hd t ht).mul h1).congr_deriv ?_
      simp only [id, mul_one]
      ring
    · have hk := hkpos t ht.le
      have h1 := hlow (k t) hk
      have he := Real.exp_pos ((-g) * t)
      have : g * k t ≤ s * cesProduction AH AK AL γ σ (k t) 1 - (n + δ) * k t := by
        have := mul_le_mul_of_nonneg_left h1 hs.le
        rw [hgdef]
        nlinarith
      nlinarith
  have hbound : ∀ t, 0 ≤ t → k 0 * Real.exp (g * t) ≤ k t := by
    intro t ht
    have := hmono self_mem_Ici (mem_Ici.mpr ht) ht
    simp only [mul_zero, Real.exp_zero, mul_one] at this
    have he : Real.exp ((-g) * t) * Real.exp (g * t) = 1 := by
      rw [← Real.exp_add, show (-g) * t + g * t = 0 by ring, Real.exp_zero]
    calc k 0 * Real.exp (g * t) ≤ k t * Real.exp ((-g) * t) * Real.exp (g * t) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = k t := by rw [mul_assoc, he, mul_one]
  refine ⟨hbound, ?_⟩
  have h1 : Tendsto (fun t => k 0 * Real.exp (g * t)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hgpos)).const_mul_atTop
      (hkpos 0 le_rfl)
  exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨0, hbound⟩) h1

/-- Acemoglu, Exercise 2.16(4), MS p. 84: with the Leontief technology (in the exercise's form)
`f(k) = min(γ A_K k, (1-γ) A_L)`, a steady state with full employment and no idle capital
(`γ A_K k = (1-γ) A_L` and `s f(k) = (n + δ) k`) exists iff the knife-edge condition
`s γ A_K = n + δ` holds. -/
theorem exercise_2_16_4 {AK AL γ s n δ : ℝ} (hAK : 0 < AK) (hAL : 0 < AL) (hγ : 0 < γ)
    (hγ1 : γ < 1) :
    (∃ k, 0 < k ∧ γ * AK * k = (1 - γ) * AL ∧
      s * min (γ * AK * k) ((1 - γ) * AL) = (n + δ) * k) ↔ s * (γ * AK) = n + δ := by
  constructor
  · rintro ⟨k, hk, hfull, hss⟩
    rw [hfull, min_self, ← hfull] at hss
    have : (s * (γ * AK) - (n + δ)) * k = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  · intro h
    have hγAK : 0 < γ * AK := mul_pos hγ hAK
    refine ⟨(1 - γ) * AL / (γ * AK), div_pos (mul_pos (by linarith) hAL) hγAK, ?_, ?_⟩
    · field_simp
    · have e : γ * AK * ((1 - γ) * AL / (γ * AK)) = (1 - γ) * AL := by field_simp
      rw [e, min_self, ← h]
      field_simp

/-- The function `y(k) = [α^{1/σ} + c₀ k^{(σ-1)/σ}]^{σ/(σ-1)}` of Exercise 2.17. -/
noncomputable def acmsSolution (α σ c0 k : ℝ) : ℝ :=
  (α ^ (1 / σ) + c0 * k ^ ((σ - 1) / σ)) ^ (σ / (σ - 1))

/-- Its derivative `y'(k) = c₀ k^{(σ-1)/σ - 1} [α^{1/σ} + c₀ k^{(σ-1)/σ}]^{σ/(σ-1) - 1}`. -/
noncomputable def acmsDeriv (α σ c0 k : ℝ) : ℝ :=
  c0 * k ^ ((σ - 1) / σ - 1) * (α ^ (1 / σ) + c0 * k ^ ((σ - 1) / σ)) ^ (σ / (σ - 1) - 1)

/-- Acemoglu, Exercise 2.17(1), MS p. 84 (corrected): `y(k) = [α^{1/σ} + c₀ k^{(σ-1)/σ}]^{σ/(σ-1)}`
has derivative `acmsDeriv` and satisfies `y = α⁻¹ w^σ` with `w = y - k y'` (the wage). So it
solves the ODE `y = α⁻¹ (y - k y')^{σ}`, i.e. the ACMS relation `y = c w^{σ}` with a positive
exponent, not the printed `y = α (y - k y')^{-σ}` (`exercise_2_17_printed_false`). -/
theorem exercise_2_17 {α σ c0 k : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hc0 : 0 ≤ c0)
    (hk : 0 < k) :
    HasDerivAt (acmsSolution α σ c0) (acmsDeriv α σ c0 k) k ∧
      acmsSolution α σ c0 k = α⁻¹ * (acmsSolution α σ c0 k - k * acmsDeriv α σ c0 k) ^ σ := by
  set r := (σ - 1) / σ with hr
  set q := σ / (σ - 1) with hq
  set a := α ^ (1 / σ) with ha
  have hapos : 0 < a := Real.rpow_pos_of_pos hα _
  have hkr : 0 < k ^ r := Real.rpow_pos_of_pos hk r
  set B := a + c0 * k ^ r with hB
  have hBpos : 0 < B := by positivity
  have hrq : r * q = 1 := ces_rq hσ hσ1
  constructor
  · have hin : HasDerivAt (fun κ => a + c0 * κ ^ r) (c0 * (r * k ^ (r - 1))) k :=
      ((Real.hasDerivAt_rpow_const (Or.inl hk.ne')).const_mul c0).const_add a
    have hout := hin.rpow_const (p := q) (Or.inl hBpos.ne')
    refine hout.congr_deriv ?_
    simp only [acmsDeriv, ← hr, ← hq, ← ha, ← hB]
    calc c0 * (r * k ^ (r - 1)) * q * B ^ (q - 1)
        = c0 * k ^ (r - 1) * B ^ (q - 1) * (r * q) := by ring
      _ = _ := by rw [hrq, mul_one]
  · simp only [acmsSolution, acmsDeriv, ← hr, ← hq, ← ha, ← hB]
    have hkk : k * k ^ (r - 1) = k ^ r := by
      rw [Real.rpow_sub_one hk.ne']
      field_simp
    have hBB : B ^ q = B * B ^ (q - 1) := by
      rw [Real.rpow_sub_one hBpos.ne']
      field_simp
    have hw : B ^ q - k * (c0 * k ^ (r - 1) * B ^ (q - 1)) = a * B ^ (q - 1) := by
      rw [hBB]
      have : k * (c0 * k ^ (r - 1) * B ^ (q - 1)) = c0 * (k * k ^ (r - 1)) * B ^ (q - 1) := by
        ring
      rw [this, hkk, hB]
      ring
    rw [hw, Real.mul_rpow hapos.le (Real.rpow_pos_of_pos hBpos _).le, ← Real.rpow_mul hBpos.le,
      ha, ← Real.rpow_mul hα.le]
    have h1 : 1 / σ * σ = 1 := by field_simp
    have h2 : (q - 1) * σ = q := by
      rw [hq]
      have : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ1
      field_simp
      ring
    rw [h1, h2, Real.rpow_one, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]

/-- Acemoglu, Exercise 2.17(1), MS p. 84: the printed claim that
`y(k) = [α^{1/σ} + c₀ k^{(σ-1)/σ}]^{σ/(σ-1)}` solves `y = α (y - k y')^{-σ}` is false: at
`α = c₀ = k = 1`, `σ = 2`, `y = 4`, `y' = 2`, so `α (y - k y')^{-σ} = 1/4 ≠ 4`. -/
theorem exercise_2_17_printed_false :
    ¬ ∀ α σ c0 k : ℝ, 0 < α → 0 < σ → σ ≠ 1 → 0 ≤ c0 → 0 < k →
      acmsSolution α σ c0 k = α * (acmsSolution α σ c0 k - k * acmsDeriv α σ c0 k) ^ (-σ) := by
  intro h
  have h1 := h 1 2 1 1 one_pos two_pos (by norm_num) zero_le_one one_pos
  have e1 : acmsSolution 1 2 1 1 = 4 := by
    simp only [acmsSolution, Real.one_rpow, mul_one]
    norm_num
  have e2 : acmsDeriv 1 2 1 1 = 2 := by
    simp only [acmsDeriv, Real.one_rpow, mul_one, one_mul]
    norm_num
  rw [e1, e2] at h1
  norm_num at h1

end CESExercises

end Acemoglu.Solow

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Exercises 2.2 and 2.14 (Acemoglu §2.10)

Acemoglu, *Introduction to Modern Economic Growth*, Exercises 2.2 and 2.14, MS pp. 80, 83.

* Exercise 2.2: violations `exercise_2_2_1`; "three steady states" is false in general
  (`exercise_2_2_2_printed_false`); corrected count and stability for `s = 1`, `n + δ = 1/10`:
  three positive steady states, `0` and the middle one locally stable, the outer two repelling
  (`exercise_2_2_2`; repelling criterion `scalarStab_repelling`).
* Exercise 2.14: `exercise_2_14_1`; part (2) is false as printed (`exercise_2_14_2_printed_false`;
  corrected `exercise_2_14_2`, needs `A - n - δ = -1`); part (3) example `exercise_2_14_3`; part
  (4) is in `ContinuousSolow`. Theorem 2.6 fails in discrete time: `theorem_2_6_discrete_false`.
-/

namespace Acemoglu.Solow

open Filter Topology Set

section RepellingSteadyState

/-- A steady state `x*` with `g'(x*) > 0` repels: there is `η > 0` such that no solution of
`ẋ = g(x)` on `[0, ∞)` starting at distance in `(0, η)` from `x*` converges to `x*`. -/
theorem scalarStab_repelling {g : ℝ → ℝ} {xs g' : ℝ} (hg : HasDerivAt g g' xs) (hxs : g xs = 0)
    (hpos : 0 < g') :
    ∃ η > 0, ∀ x : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (g (x t)) t) → x 0 ≠ xs →
      |x 0 - xs| < η → ¬ Tendsto x atTop (𝓝 xs) := by
  have hlo := hg.hasFDerivAt.isLittleO
  rw [Asymptotics.isLittleO_iff] at hlo
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp (hlo (half_pos hpos))
  have hsign : ∀ y, |y - xs| < η → 0 ≤ (y - xs) * g y := by
    intro y hy
    have h := hball (by rwa [Real.dist_eq])
    simp only [hxs, sub_zero, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      Real.norm_eq_abs] at h
    have h2 := abs_le.mp h
    rcases le_total 0 (y - xs) with h3 | h3
    · rw [abs_of_nonneg h3] at h2
      nlinarith [mul_le_mul_of_nonneg_left h2.1 h3]
    · rw [abs_of_nonpos h3] at h2
      nlinarith [mul_le_mul_of_nonpos_left h2.2 h3]
  refine ⟨η, hη, fun x hd hx0 hx0η hlim => ?_⟩
  set V := fun t => (x t - xs) ^ 2 with hVdef
  have hVd : ∀ t, 0 ≤ t → HasDerivAt V (2 * ((x t - xs) * g (x t))) t :=
    fun t ht => scalarStab_sq_hasDerivAt (hd t ht)
  have hV0 : 0 < V 0 := by
    have : x 0 - xs ≠ 0 := sub_ne_zero.mpr hx0
    positivity
  have hVlim : Tendsto V atTop (𝓝 0) := by
    have := (hlim.sub_const xs).pow 2
    simpa [V] using this
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds xs hη))
  -- `τ`: the last time at distance at least `η` (or `0` if there is none)
  set S := Ici (0 : ℝ) ∩ (fun t => |x t - xs|) ⁻¹' Ici η with hS
  have hxc : ContinuousOn x (Ici 0) := HasDerivAt.continuousOn fun t ht => hd t ht
  have hSc : IsClosed S :=
    ((hxc.sub continuousOn_const).abs).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  have hSb : BddAbove S := by
    refine ⟨max T0 0, fun t ht => ?_⟩
    by_contra hlt
    push Not at hlt
    have h1 := hT0 t ((le_max_left _ _).trans hlt.le)
    rw [Real.dist_eq] at h1
    exact absurd ht.2 (not_le.mpr h1)
  have hmono : ∀ τ, 0 ≤ τ → (∀ t, τ < t → |x t - xs| < η) → ∀ t, τ ≤ t → V τ ≤ V t := by
    intro τ hτ hafter t ht
    have hm := scalarStab_monotoneOn (a := τ) (fun u hu => hVd u (hτ.trans hu))
      (fun u hu => by have := hsign (x u) (hafter u hu); linarith)
    exact hm self_mem_Ici (mem_Ici.mpr ht) ht
  have hlow : ∃ c > 0, ∃ τ, 0 ≤ τ ∧ ∀ t, τ ≤ t → c ≤ V t := by
    by_cases hne : S.Nonempty
    · set τ := sSup S
      have hτS := hSc.csSup_mem hne hSb
      have hafter : ∀ t, τ < t → |x t - xs| < η := by
        intro t ht
        by_contra hge
        push Not at hge
        have : t ∈ S := ⟨hτS.1.trans ht.le, hge⟩
        exact absurd (le_csSup hSb this) (not_le.mpr ht)
      refine ⟨η ^ 2, by positivity, τ, hτS.1, fun t ht => ?_⟩
      have h1 := hmono τ hτS.1 hafter t ht
      have h2 : η ^ 2 ≤ V τ := by
        have := hτS.2
        simp only [mem_preimage, mem_Ici] at this
        have := pow_le_pow_left₀ hη.le this 2
        simpa [V, sq_abs] using this
      linarith
    · have hafter : ∀ t, 0 < t → |x t - xs| < η := by
        intro t ht
        by_contra hge
        push Not at hge
        exact hne ⟨t, ht.le, hge⟩
      exact ⟨V 0, hV0, 0, le_rfl, fun t ht => hmono 0 le_rfl hafter t ht⟩
  obtain ⟨c, hc, τ, _, hτ⟩ := hlow
  obtain ⟨t, ht1, ht2⟩ := ((eventually_ge_atTop τ).and
    (hVlim.eventually (gt_mem_nhds hc))).exists
  linarith [hτ t ht1]

end RepellingSteadyState

section Exercise22

/-- The per-worker production function of Exercise 2.2, `f(k) = k⁴ - 6k³ + 11k² - 6k`
`= k (k - 1)(k - 2)(k - 3)`. -/
def exercise22F (k : ℝ) : ℝ := k ^ 4 - 6 * k ^ 3 + 11 * k ^ 2 - 6 * k

theorem exercise22F_hasDerivAt (k : ℝ) :
    HasDerivAt exercise22F (4 * k ^ 3 - 18 * k ^ 2 + 22 * k - 6) k := by
  have := (((((hasDerivAt_pow 4 k).sub ((hasDerivAt_pow 3 k).const_mul 6)).add
    ((hasDerivAt_pow 2 k).const_mul 11)).sub ((hasDerivAt_id k).const_mul 6)))
  refine this.congr_deriv ?_
  push_cast
  ring

theorem exercise22F_deriv_hasDerivAt (k : ℝ) :
    HasDerivAt (fun k : ℝ => 4 * k ^ 3 - 18 * k ^ 2 + 22 * k - 6) (12 * k ^ 2 - 36 * k + 22) k := by
  have := ((((hasDerivAt_pow 3 k).const_mul 4).sub ((hasDerivAt_pow 2 k).const_mul 18)).add
    ((hasDerivAt_id k).const_mul 22)).sub_const 6
  refine this.congr_deriv ?_
  push_cast
  ring

/-- Acemoglu, Exercise 2.2(1), MS p. 80: `f(k) = k⁴ - 6k³ + 11k² - 6k` violates Assumptions 1–2:
output is negative at `k = 1/2`, the marginal product is negative at `0` (`f'(0) = -6`), `f` is not
concave (`f''(3) = 22 > 0`), and the marginal product does not tend to `0` (it is at least `1` for
`k ≥ 5`), so neither Inada condition holds. -/
theorem exercise_2_2_1 :
    exercise22F (1 / 2) < 0 ∧ deriv exercise22F 0 = -6 ∧
      deriv (deriv exercise22F) 3 = 22 ∧
      ¬ Tendsto (deriv exercise22F) atTop (𝓝 0) := by
  have hd : deriv exercise22F = fun k => 4 * k ^ 3 - 18 * k ^ 2 + 22 * k - 6 :=
    funext fun k => (exercise22F_hasDerivAt k).deriv
  refine ⟨by norm_num [exercise22F], by rw [hd]; norm_num, ?_, ?_⟩
  · rw [hd, (exercise22F_deriv_hasDerivAt 3).deriv]
    norm_num
  · intro hlim
    obtain ⟨k, hk, hk2⟩ := ((eventually_ge_atTop (5 : ℝ)).and
      (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))).exists
    rw [hd] at hk2
    nlinarith [sq_nonneg k, mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg k)]

/-- The steady states of Exercise 2.2: `s f(k) = (n + δ) k`. -/
def exercise22Steady (s m k : ℝ) : Prop := s * exercise22F k = m * k

/-- Acemoglu, Exercise 2.2(2), MS p. 80: the claim that this production function gives three
steady states is false in general: with `s = 1/2` and `n + δ = 1` the only steady states in
`[0, ∞)` are `0` and one stock above `3`, so there are no three distinct ones. (For
`s = 1`, `n + δ = 1/10` there are three positive ones, `exercise_2_2_2`.) -/
theorem exercise_2_2_2_printed_false :
    ¬ ∀ s m : ℝ, 0 < s → s < 1 → 0 < m → ∃ k₁ k₂ k₃ : ℝ, 0 ≤ k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      exercise22Steady s m k₁ ∧ exercise22Steady s m k₂ ∧ exercise22Steady s m k₃ := by
  intro h
  obtain ⟨k₁, k₂, k₃, h0, h12, h23, hs1, hs2, hs3⟩ := h (1 / 2) 1 (by norm_num) (by norm_num)
    one_pos
  -- a positive steady state solves `(k - 1)(k - 2)(k - 3) = 2` and lies above `3`
  have hcub : ∀ k, 0 < k → exercise22Steady (1 / 2) 1 k → (k - 1) * (k - 2) * (k - 3) = 2 := by
    intro k hk hss
    unfold exercise22Steady exercise22F at hss
    have : k * ((k - 1) * (k - 2) * (k - 3) - 2) = 0 := by linear_combination 2 * hss
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · linarith
  have habove : ∀ k, 0 < k → exercise22Steady (1 / 2) 1 k → 3 < k := by
    intro k hk hss
    have hc := hcub k hk hss
    by_contra hle
    push Not at hle
    rcases le_total k 1 with h1 | h1
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (show k ≤ 2 by linarith))]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hle), sq_nonneg (k - 2)]
  have h2pos : 0 < k₂ := h0.trans_lt h12
  have h3pos : 0 < k₃ := h2pos.trans h23
  have hk2 := habove k₂ h2pos hs2
  have hk3 := habove k₃ h3pos hs3
  have hc2 := hcub k₂ h2pos hs2
  have hc3 := hcub k₃ h3pos hs3
  have hprod : (k₃ - k₂) * (k₂ ^ 2 + k₂ * k₃ + k₃ ^ 2 - 6 * k₂ - 6 * k₃ + 11) = 0 := by
    linear_combination hc3 - hc2
  rcases mul_eq_zero.mp hprod with h | h
  · linarith
  · nlinarith [mul_pos (sub_pos.mpr hk2) (sub_pos.mpr hk3)]

/-- Net investment `s f(k) - (n + δ) k` for `s = 1`, `n + δ = 1/10`. -/
noncomputable def exercise22G (k : ℝ) : ℝ := exercise22F k - 1 / 10 * k

theorem exercise22G_hasDerivAt (k : ℝ) :
    HasDerivAt exercise22G (4 * k ^ 3 - 18 * k ^ 2 + 22 * k - 6 - 1 / 10) k := by
  have := (exercise22F_hasDerivAt k).sub ((hasDerivAt_id k).const_mul (1 / 10))
  refine this.congr_deriv ?_
  ring

theorem exercise22G_continuous : Continuous exercise22G := by
  unfold exercise22G exercise22F
  fun_prop

/-- Acemoglu, Exercise 2.2(2)–(3), MS p. 80 (corrected): for `s = 1`, `n + δ = 1/10` there are three
positive steady states `k₁ ∈ (1.05, 1.1)`, `k₂ ∈ (1.8, 1.9)`, `k₃ ∈ (3.04, 3.05)`, besides `k = 0`.
The derivative `g'` of net investment is negative at `0` and `k₂` and positive at `k₁` and `k₃`:
`0` and `k₂` are locally asymptotically stable (Corollary 2.2), while `k₁` and `k₃` repel (no
solution starting near them, other than the stationary one, converges to them). So exactly one
positive steady state is stable, not two as printed. -/
theorem exercise_2_2_2 :
    ∃ k₁ k₂ k₃ : ℝ, 1.05 < k₁ ∧ k₁ < 1.1 ∧ 1.8 < k₂ ∧ k₂ < 1.9 ∧ 3.04 < k₃ ∧ k₃ < 3.05 ∧
      exercise22G k₁ = 0 ∧ exercise22G k₂ = 0 ∧ exercise22G k₃ = 0 ∧ exercise22G 0 = 0 ∧
      (∃ δ > 0, ∀ x : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (exercise22G (x t)) t) →
        |x 0 - 0| < δ → Tendsto x atTop (𝓝 0)) ∧
      (∃ δ > 0, ∀ x : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (exercise22G (x t)) t) →
        |x 0 - k₂| < δ → Tendsto x atTop (𝓝 k₂)) ∧
      (∃ η > 0, ∀ x : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (exercise22G (x t)) t) →
        x 0 ≠ k₁ → |x 0 - k₁| < η → ¬ Tendsto x atTop (𝓝 k₁)) ∧
      (∃ η > 0, ∀ x : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (exercise22G (x t)) t) →
        x 0 ≠ k₃ → |x 0 - k₃| < η → ¬ Tendsto x atTop (𝓝 k₃)) := by
  have hc := exercise22G_continuous.continuousOn (s := Icc (1.05 : ℝ) 1.1)
  obtain ⟨k₁, hk₁, h₁⟩ := intermediate_value_Ioo (show (1.05 : ℝ) ≤ 1.1 by norm_num) hc
    (show (0 : ℝ) ∈ Ioo (exercise22G 1.05) (exercise22G 1.1) by
      norm_num [exercise22G, exercise22F])
  obtain ⟨k₂, hk₂, h₂⟩ := intermediate_value_Ioo' (show (1.8 : ℝ) ≤ 1.9 by norm_num)
    (exercise22G_continuous.continuousOn)
    (show (0 : ℝ) ∈ Ioo (exercise22G 1.9) (exercise22G 1.8) by
      norm_num [exercise22G, exercise22F])
  obtain ⟨k₃, hk₃, h₃⟩ := intermediate_value_Ioo (show (3.04 : ℝ) ≤ 3.05 by norm_num)
    (exercise22G_continuous.continuousOn)
    (show (0 : ℝ) ∈ Ioo (exercise22G 3.04) (exercise22G 3.05) by
      norm_num [exercise22G, exercise22F])
  have hg0 : exercise22G 0 = 0 := by norm_num [exercise22G, exercise22F]
  refine ⟨k₁, k₂, k₃, hk₁.1, hk₁.2, hk₂.1, hk₂.2, hk₃.1, hk₃.2, h₁, h₂, h₃, hg0, ?_, ?_, ?_, ?_⟩
  · obtain ⟨δ, hδ, h⟩ := corollary_2_2_nonlinear (exercise22G_hasDerivAt 0) hg0 (by norm_num)
    exact ⟨δ, hδ, fun x hx hx0 => (h x hx hx0).2⟩
  · obtain ⟨δ, hδ, h⟩ := corollary_2_2_nonlinear (exercise22G_hasDerivAt k₂) h₂ (by
      obtain ⟨a, b⟩ := hk₂
      nlinarith [mul_pos (sub_pos.mpr a) (sub_pos.mpr b)])
    exact ⟨δ, hδ, fun x hx hx0 => (h x hx hx0).2⟩
  · exact scalarStab_repelling (exercise22G_hasDerivAt k₁) h₁ (by
      obtain ⟨a, b⟩ := hk₁
      nlinarith [mul_pos (sub_pos.mpr a) (sub_pos.mpr b)])
  · exact scalarStab_repelling (exercise22G_hasDerivAt k₃) h₃ (by
      obtain ⟨a, b⟩ := hk₃
      nlinarith [mul_pos (sub_pos.mpr a) (sub_pos.mpr b)])

end Exercise22

section Exercise214

/-- The map of Exercise 2.14, `k ↦ f(k) - (n + δ) k = (A - n - δ) k + b` for `f(k) = A k + b`. -/
def exercise214Map (A n δ b k : ℝ) : ℝ := (A * k + b) - (n + δ) * k

/-- Acemoglu, Exercise 2.14(1), MS p. 83: `f(k) = A k + b` is not neoclassical: `f(0) = b > 0`,
its marginal product is the constant `A` (so neither Inada condition holds) and it is not strictly
concave (it is affine). -/
theorem exercise_2_14_1 {A b : ℝ} (hA : 0 < A) (hb : 0 < b) :
    0 < A * 0 + b ∧ (∀ k, deriv (fun k => A * k + b) k = A) ∧
      ¬ Tendsto (deriv fun k => A * k + b) atTop (𝓝 0) ∧
      ¬ Tendsto (deriv fun k => A * k + b) (𝓝[>] 0) atTop ∧
      ¬ StrictConcaveOn ℝ (Ici 0) (fun k => A * k + b) := by
  have hd : ∀ k, deriv (fun k => A * k + b) k = A := fun k => by
    have h := (((hasDerivAt_id k).const_mul A).add_const b).deriv
    simp only [id, mul_one] at h
    exact h
  have hd' : deriv (fun k => A * k + b) = fun _ => A := funext hd
  refine ⟨by simpa using hb, hd, ?_, ?_, ?_⟩
  · rw [hd']
    intro h
    exact hA.ne' (tendsto_nhds_unique tendsto_const_nhds h)
  · rw [hd']
    intro h
    exact not_tendsto_const_atTop A _ h
  · intro h
    have := h.2 (show (0 : ℝ) ∈ Ici 0 by simp) (show (1 : ℝ) ∈ Ici 0 by simp) zero_ne_one
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    norm_num at this
    linarith

/-- Acemoglu, Exercise 2.14(2), MS p. 83: the printed claim (with `A - n - δ = 1` the economy cycles
between `k(0)` and `b - k(0)`) is false: with `A = 2`, `n = δ = 1/2`, `b = 1`, `k(0) = 1`, the next
stock is `2`, not `b - k(0) = 0`. -/
theorem exercise_2_14_2_printed_false :
    ¬ ∀ A n δ b k0 : ℝ, 0 < A → 0 < b → A - n - δ = 1 → k0 ≠ b / 2 →
      ∀ t : ℕ, (exercise214Map A n δ b)^[2 * t] k0 = k0 ∧
        (exercise214Map A n δ b)^[2 * t + 1] k0 = b - k0 := by
  intro h
  have := (h 2 (1 / 2) (1 / 2) 1 1 two_pos one_pos (by norm_num) (by norm_num) 0).2
  norm_num [exercise214Map] at this

/-- Acemoglu, Exercise 2.14(2), MS p. 83 (corrected): if `A - n - δ = -1` the map is
`k ↦ b - k`, so from any `k(0) ≠ b/2` the economy alternates forever between `k(0)` and
`b - k(0) ≠ k(0)`; if `A - n - δ = 1` (as printed) the stock moves by `b` each period. -/
theorem exercise_2_14_2 {A n δ b k0 : ℝ} :
    (A - n - δ = -1 → k0 ≠ b / 2 → b - k0 ≠ k0 ∧ ∀ t : ℕ,
      (exercise214Map A n δ b)^[2 * t] k0 = k0 ∧
        (exercise214Map A n δ b)^[2 * t + 1] k0 = b - k0) ∧
      (A - n - δ = 1 → ∀ t : ℕ, (exercise214Map A n δ b)^[t] k0 = k0 + t * b) := by
  constructor
  · intro hA hk0
    have hmap : ∀ k, exercise214Map A n δ b k = b - k := by
      intro k
      unfold exercise214Map
      linear_combination k * hA
    have h2 : ∀ k, exercise214Map A n δ b (exercise214Map A n δ b k) = k := by
      intro k
      rw [hmap, hmap]
      ring
    refine ⟨fun h => hk0 (by linarith), fun t => ?_⟩
    have heven : (exercise214Map A n δ b)^[2 * t] k0 = k0 := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [show 2 * (t + 1) = 2 + 2 * t by ring, Function.iterate_add_apply, ih]
        simp [h2]
    refine ⟨heven, ?_⟩
    rw [Function.iterate_succ_apply', heven, hmap]
  · intro hA t
    have hmap : ∀ k, exercise214Map A n δ b k = k + b := by
      intro k
      unfold exercise214Map
      linear_combination k * hA
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih, hmap]
      push_cast
      ring

/-- The continuous map of `exercise_2_14_3`: `(k + 1)/2` on `[0, 2]`, joined to the two-cycle
`3 ↦ 5 ↦ 3` by straight lines. -/
noncomputable def exercise214Phi (k : ℝ) : ℝ := max ((k + 1) / 2) (min (7 * k / 2 - 11 / 2) (8 - k))

/-- Acemoglu, Exercise 2.14(3), MS p. 83: a continuous non-neoclassical production function
(`f(k) = φ(k) + (n + δ) k` with the map `φ = exercise214Phi`) can have both a two-cycle
`k₁ = 3`, `k₂ = 5` (`k₂ = f(k₁) - (n + δ) k₁`, `k₁ = f(k₂) - (n + δ) k₂`) and a stable steady state
`k = 1`: from any `k(0) ∈ [0, 2]`, `k(t) - 1 = (k(0) - 1)/2^t → 0`. -/
theorem exercise_2_14_3 (n δ : ℝ) :
    Continuous (fun k => exercise214Phi k + (n + δ) * k) ∧
      (exercise214Phi 3 + (n + δ) * 3) - (n + δ) * 3 = 5 ∧
      (exercise214Phi 5 + (n + δ) * 5) - (n + δ) * 5 = 3 ∧ exercise214Phi 1 = 1 ∧
      ∀ k0 ∈ Icc (0 : ℝ) 2, ∀ t : ℕ, exercise214Phi^[t] k0 - 1 = (k0 - 1) / 2 ^ t ∧
        Tendsto (fun t : ℕ => exercise214Phi^[t] k0) atTop (𝓝 1) := by
  have hlow : ∀ k ∈ Icc (0 : ℝ) 2, exercise214Phi k = (k + 1) / 2 := by
    intro k hk
    unfold exercise214Phi
    refine max_eq_left ((min_le_left _ _).trans ?_)
    linarith [hk.2]
  have hstep : ∀ k0 ∈ Icc (0 : ℝ) 2, ∀ t : ℕ, exercise214Phi^[t] k0 ∈ Icc (0 : ℝ) 2 ∧
      exercise214Phi^[t] k0 - 1 = (k0 - 1) / 2 ^ t := by
    intro k0 hk0 t
    induction t with
    | zero => simpa using hk0
    | succ t ih =>
      rw [Function.iterate_succ_apply', hlow _ ih.1]
      obtain ⟨⟨h1, h2⟩, h3⟩ := ih
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      have e : (exercise214Phi^[t] k0 + 1) / 2 - 1 = (exercise214Phi^[t] k0 - 1) / 2 := by ring
      rw [e, h3, pow_succ, div_div]
  refine ⟨by unfold exercise214Phi; fun_prop, by norm_num [exercise214Phi],
    by norm_num [exercise214Phi], by norm_num [exercise214Phi], fun k0 hk0 t => ⟨(hstep k0 hk0 t).2,
      ?_⟩⟩
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)).const_mul (k0 - 1)).const_add 1
  rw [mul_zero, add_zero] at h
  refine h.congr fun t => ?_
  have := (hstep k0 hk0 t).2
  rw [one_div_pow, mul_one_div, ← this]
  ring

/-- Acemoglu, §2.5, MS p. 60 ("the equivalent of Theorem 2.6 is not true in discrete time"): the
map `k ↦ b - k` has a unique steady state `b/2`, the increment `g(k) = (b - k) - k` is positive
below it and negative above it, yet from any `k(0) ≠ b/2` the iterates do not converge. -/
theorem theorem_2_6_discrete_false (b k0 : ℝ) (hk0 : k0 ≠ b / 2) :
    (∀ k, (b - k) - k = 0 ↔ k = b / 2) ∧ (∀ k, k < b / 2 → 0 < (b - k) - k) ∧
      (∀ k, b / 2 < k → (b - k) - k < 0) ∧
      ¬ ∃ l, Tendsto (fun t : ℕ => (fun k => b - k)^[t] k0) atTop (𝓝 l) := by
  refine ⟨fun k => ⟨fun h => by linarith, fun h => by rw [h]; ring⟩, fun k hk => by linarith,
    fun k hk => by linarith, ?_⟩
  rintro ⟨l, hl⟩
  have hev : ∀ t : ℕ, (fun k => b - k)^[2 * t] k0 = k0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show 2 * (t + 1) = 2 + 2 * t by ring, Function.iterate_add_apply, ih]
      simp
  have hodd : ∀ t : ℕ, (fun k => b - k)^[2 * t + 1] k0 = b - k0 := by
    intro t
    rw [Function.iterate_succ_apply', hev]
  have hm1 : Tendsto (fun t : ℕ => 2 * t) atTop atTop :=
    tendsto_atTop_atTop.mpr fun c => ⟨c, fun a ha => by omega⟩
  have hm2 : Tendsto (fun t : ℕ => 2 * t + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun c => ⟨c, fun a ha => by omega⟩
  have h1 : Tendsto (fun t : ℕ => (fun k => b - k)^[2 * t] k0) atTop (𝓝 l) := hl.comp hm1
  have h2 : Tendsto (fun t : ℕ => (fun k => b - k)^[2 * t + 1] k0) atTop (𝓝 l) := hl.comp hm2
  simp only [hev] at h1
  simp only [hodd] at h2
  have e1 := tendsto_nhds_unique tendsto_const_nhds h1
  have e2 := tendsto_nhds_unique tendsto_const_nhds h2
  exact hk0 (by linarith)

end Exercise214

end Acemoglu.Solow

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The Solow model with Harrod-neutral technical progress (Acemoglu §2.6.4)

Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript), Chapter 2, MS pp. 73–76.
The intensive technology `f` satisfies EconomicGrowth's `Solow1956.Neoclassical.Technology`
(the intensive form of Assumptions 1–2, with `f(0) = 0`); aggregate output is
`Y = F(K, A L) = A L f(K / (A L))`.

* (2.43)–(2.44): `equation_2_44` (`k̇/k = K̇/K - g - n`).
* (2.45): `equation_2_45` (`y = Y/L = A f(k)` for a constant-returns `F`).
* (2.46): `equation_2_46` (`k̇ = s f(k) - (δ + g + n) k`).
* Proposition 2.11 and (2.47): `proposition_2_11` (unique `k* > 0` with
  `f(k*)/k* = (δ+g+n)/s`), `proposition_2_11_balanced_growth` (the path `K = k* A L` is an
  equilibrium; per capita output and consumption grow at `g`; the growth-rate clause, not in
  EconomicGrowth), `proposition_2_11_unique_bgp` (every equilibrium with constant `k` has `k = k*`).
* Proposition 2.12 = Exercise 2.18: `proposition_2_12_capital` (`∂k*/∂A(0) = 0`, `∂k*/∂s > 0`,
  `∂k*/∂δ < 0`, `∂k*/∂n < 0`), `proposition_2_12_output` (the four signs for `y*(A(0),s,δ,n,t)`),
  `exercise_2_18`.
* Proposition 2.13 = Exercise 2.19: `proposition_2_13`, `exercise_2_19` (from EconomicGrowth's
  `effective_labour_convergence`).
-/

open Set Filter Topology
open Solow1956.Neoclassical

namespace Acemoglu.Solow

section HarrodSolow

variable {f : ℝ → ℝ}

/-- Effective labour `A L` grows at `g + n` when `Ȧ/A = g` (2.41) and `L̇/L = n`. -/
theorem harrodSolow_effectiveLabour_hasDerivAt {A L : ℝ → ℝ} {g n t : ℝ}
    (hA : HasDerivAt A (g * A t) t) (hL : HasDerivAt L (n * L t) t) :
    HasDerivAt (fun u => A u * L u) ((n + g) * (A t * L t)) t :=
  (hA.mul hL).congr_deriv (by ring)

/-- Acemoglu (2.43)–(2.44), MS pp. 73–74: with `k = K/(A L)`, `k̇/k = K̇/K - g - n`. -/
theorem equation_2_44 {K A L : ℝ → ℝ} {Kdot g n t : ℝ} (hK0 : 0 < K t) (hA0 : 0 < A t)
    (hL0 : 0 < L t) (hK : HasDerivAt K Kdot t) (hA : HasDerivAt A (g * A t) t)
    (hL : HasDerivAt L (n * L t) t) :
    ∃ kdot, HasDerivAt (fun u => K u / (A u * L u)) kdot t ∧
      kdot / (K t / (A t * L t)) = Kdot / K t - g - n := by
  have hE := harrodSolow_effectiveLabour_hasDerivAt (A := A) (L := L) hA hL
  have hEpos := mul_pos hA0 hL0
  refine ⟨_, hK.div hE (ne_of_gt hEpos), ?_⟩
  field_simp
  ring

/-- Acemoglu (2.45), MS p. 74: for a constant-returns `F`, income per capita is
`y = Y/L = A f(k)` with `f(k) = F(k, 1)` and `k = K/(A L)`. -/
theorem equation_2_45 {F : ℝ → ℝ → ℝ}
    (hF : ∀ a k e, 0 < a → 0 < k → 0 < e → F (a * k) (a * e) = a * F k e)
    {K A L : ℝ} (hK : 0 < K) (hA : 0 < A) (hL : 0 < L) :
    F K (A * L) / L = A * F (K / (A * L)) 1 := by
  have hE := mul_pos hA hL
  have := hF (A * L) (K / (A * L)) 1 hE (div_pos hK hE) one_pos
  rw [mul_div_cancel₀ K (ne_of_gt hE), mul_one] at this
  rw [this]
  field_simp

/-- Acemoglu (2.46), MS p. 74: with `K̇ = s Y - δ K` (2.42) and `Y = A L f(K/(A L))`, the
effective capital-labour ratio obeys `k̇ = s f(k) - (δ + g + n) k`. -/
theorem equation_2_46 {K A L Y : ℝ → ℝ} {s δ g n t : ℝ} (hA0 : 0 < A t) (hL0 : 0 < L t)
    (hK : HasDerivAt K (s * Y t - δ * K t) t) (hA : HasDerivAt A (g * A t) t)
    (hL : HasDerivAt L (n * L t) t) (hY : Y t = A t * L t * f (K t / (A t * L t))) :
    HasDerivAt (fun u => K u / (A u * L u))
      (rate f s (δ + g + n) (K t / (A t * L t))) t := by
  have h := Solow1956.SolowSwan.hasDerivAt_capitalPerEffectiveWorker
    (E := fun u => A u * L u) (mul_pos hA0 hL0) hK
    (harrodSolow_effectiveLabour_hasDerivAt hA hL) hY
  refine h.congr_deriv ?_
  unfold rate
  ring

/-- Acemoglu, Proposition 2.11 and (2.47), MS p. 75: there is a unique `k* ∈ (0, ∞)` with
`f(k*)/k* = (δ + g + n)/s`. -/
theorem proposition_2_11 (h : Technology f) {s δ g n : ℝ} (hs : 0 < s)
    (hm : 0 < δ + g + n) :
    ∃! k : ℝ, 0 < k ∧ f k / k = (δ + g + n) / s := by
  obtain ⟨k, ⟨hk, he⟩, hu⟩ := existsUnique_steadyState h hs hm
  have hiff : ∀ x, 0 < x → (rate f s (δ + g + n) x = 0 ↔ f x / x = (δ + g + n) / s) := by
    intro x hx
    rw [div_eq_div_iff (ne_of_gt hx) (ne_of_gt hs)]
    unfold rate
    constructor <;> intro e <;> linarith
  refine ⟨k, ⟨hk, (hiff k hk).mp he⟩, fun y hy => hu y ⟨hy.1, (hiff y hy.1).mpr hy.2⟩⟩

/-- Acemoglu, Proposition 2.11, MS p. 75 (balanced growth): with `Ȧ = g A`, `L̇ = n L`, the
path `K = k* A L` satisfies `K̇ = s Y - δ K` with `Y = A L f(K/(A L))`; per capita output
`y = Y/L` and per capita consumption `(1 - s) y` grow at exactly the rate `g`. -/
theorem proposition_2_11_balanced_growth (h : Technology f) {s δ g n : ℝ} (hs : 0 < s)
    (hm : 0 < δ + g + n) {A L : ℝ → ℝ} (hA : ∀ t, HasDerivAt A (g * A t) t)
    (hL : ∀ t, HasDerivAt L (n * L t) t) (hApos : ∀ t, 0 < A t) (hLpos : ∀ t, 0 < L t) :
    let ks := steadyCapital h s (δ + g + n)
    let K := fun t => ks * (A t * L t)
    let Y := fun t => A t * L t * f (K t / (A t * L t))
    (∀ t, K t / (A t * L t) = ks) ∧
    (∀ t, HasDerivAt K (s * Y t - δ * K t) t) ∧
    (∀ t, HasDerivAt (fun u => Y u / L u) (g * (Y t / L t)) t) ∧
    (∀ t, HasDerivAt (fun u => (1 - s) * (Y u / L u)) (g * ((1 - s) * (Y t / L t))) t) := by
  intro ks K Y
  have hspec := steadyCapital_spec h hs hm
  have hKE : ∀ t, K t / (A t * L t) = ks := fun t =>
    mul_div_cancel_right₀ ks (ne_of_gt (mul_pos (hApos t) (hLpos t)))
  have hy : ∀ t, Y t / L t = f ks * A t := by
    intro t
    change A t * L t * f (K t / (A t * L t)) / L t = f ks * A t
    rw [hKE t]
    field_simp [ne_of_gt (hLpos t)]
  have hyd : ∀ t, HasDerivAt (fun u => Y u / L u) (g * (Y t / L t)) t := by
    intro t
    have := (hA t).const_mul (f ks)
    rw [funext hy, hy t]
    exact this.congr_deriv (by ring)
  refine ⟨hKE, fun t => ?_, hyd, fun t => ((hyd t).const_mul (1 - s)).congr_deriv (by ring)⟩
  have hE := harrodSolow_effectiveLabour_hasDerivAt (hA t) (hL t)
  refine (hE.const_mul ks).congr_deriv ?_
  change ks * ((n + g) * (A t * L t)) =
    s * (A t * L t * f (K t / (A t * L t))) - δ * (ks * (A t * L t))
  rw [hKE t]
  have he := hspec.2
  unfold rate at he
  linear_combination (-(A t * L t)) * he

/-- Acemoglu, Proposition 2.11, MS p. 75 (uniqueness of the balanced growth path): along any
equilibrium (`K̇ = s Y - δ K`, `Y = A L f(K/(A L))`) on which the effective capital-labour ratio
is a positive constant, that constant is `k*`. -/
theorem proposition_2_11_unique_bgp (h : Technology f) {s δ g n κ : ℝ} (hs : 0 < s)
    (hm : 0 < δ + g + n) {K A L Y : ℝ → ℝ} (hA : HasDerivAt A (g * A 0) 0)
    (hL : HasDerivAt L (n * L 0) 0) (hA0 : 0 < A 0) (hL0 : 0 < L 0)
    (hK : HasDerivAt K (s * Y 0 - δ * K 0) 0) (hY : Y 0 = A 0 * L 0 * f (K 0 / (A 0 * L 0)))
    (hκ : 0 < κ) (hconst : ∀ t, K t / (A t * L t) = κ) :
    κ = steadyCapital h s (δ + g + n) := by
  have hd := equation_2_46 (f := f) hA0 hL0 hK hA hL hY
  have hc : HasDerivAt (fun u => K u / (A u * L u)) 0 0 := by
    rw [funext hconst]; exact hasDerivAt_const 0 κ
  have h0 := hd.unique hc
  rw [hconst 0] at h0
  exact (steadyCapital_eq h hs hm hκ h0).symm

/-- The balanced-growth effective capital-labour ratio `k*(A(0), s, δ, n)` of Proposition 2.12
(for a fixed progress rate `g`); it does not depend on `A(0)`. -/
noncomputable def bgpCapital (h : Technology f) (g _A0 s δ n : ℝ) : ℝ :=
  steadyCapital h s (δ + g + n)

/-- Balanced-growth output per capita `y*(A(0), s, δ, n, t) = A(0) e^{g t} f(k*)`. -/
noncomputable def bgpOutput (h : Technology f) (g A0 s δ n t : ℝ) : ℝ :=
  A0 * Real.exp (g * t) * f (bgpCapital h g A0 s δ n)

theorem harrodSolow_capital_hasDerivAt_delta (h : Technology f) {g A0 s δ n : ℝ}
    (hs : 0 < s) (hm : 0 < δ + g + n) :
    HasDerivAt (fun z => bgpCapital h g A0 s z n)
      (dilutionResponse h s (δ + g + n)) δ := by
  change HasDerivAt (fun z => steadyCapital h s (z + g + n)) _ δ
  have := (steadyCapital_hasDerivAt_dilution h hs hm).comp δ
    (((hasDerivAt_id δ).add_const g).add_const n)
  simpa only [Function.comp_def, id_eq, mul_one] using this

theorem harrodSolow_capital_hasDerivAt_n (h : Technology f) {g A0 s δ n : ℝ}
    (hs : 0 < s) (hm : 0 < δ + g + n) :
    HasDerivAt (fun z => bgpCapital h g A0 s δ z)
      (dilutionResponse h s (δ + g + n)) n := by
  change HasDerivAt (fun z => steadyCapital h s (δ + g + z)) _ n
  have := (steadyCapital_hasDerivAt_dilution h hs hm).comp n
    ((hasDerivAt_id n).const_add (δ + g))
  simpa only [Function.comp_def, id_eq, mul_one] using this

/-- Acemoglu, Proposition 2.12, MS p. 75 (capital): `∂k*/∂A(0) = 0`, `∂k*/∂s > 0`,
`∂k*/∂n < 0`, `∂k*/∂δ < 0`. -/
theorem proposition_2_12_capital (h : Technology f) {g A0 s δ n : ℝ} (hs : 0 < s)
    (hm : 0 < δ + g + n) :
    deriv (fun a => bgpCapital h g a s δ n) A0 = 0 ∧
    0 < deriv (fun z => bgpCapital h g A0 z δ n) s ∧
    deriv (fun z => bgpCapital h g A0 s δ z) n < 0 ∧
    deriv (fun z => bgpCapital h g A0 s z n) δ < 0 := by
  refine ⟨deriv_const A0 _, ?_, ?_, ?_⟩
  · rw [show (fun z => bgpCapital h g A0 z δ n) = fun z => steadyCapital h z (δ + g + n) from
      rfl, (steadyCapital_hasDerivAt_saving h hs hm).deriv]
    exact savingResponse_pos h hs hm
  · rw [(harrodSolow_capital_hasDerivAt_n (A0 := A0) h hs hm).deriv]
    exact dilutionResponse_neg h hs hm
  · rw [(harrodSolow_capital_hasDerivAt_delta (A0 := A0) h hs hm).deriv]
    exact dilutionResponse_neg h hs hm

/-- Acemoglu, Proposition 2.12, MS p. 75 (output per capita), for each `t` and `A(0) > 0`:
`∂y*/∂A(0) > 0`, `∂y*/∂s > 0`, `∂y*/∂n < 0`, `∂y*/∂δ < 0`. -/
theorem proposition_2_12_output (h : Technology f) {g A0 s δ n : ℝ} (t : ℝ) (hA0 : 0 < A0)
    (hs : 0 < s) (hm : 0 < δ + g + n) :
    0 < deriv (fun a => bgpOutput h g a s δ n t) A0 ∧
    0 < deriv (fun z => bgpOutput h g A0 z δ n t) s ∧
    deriv (fun z => bgpOutput h g A0 s δ z t) n < 0 ∧
    deriv (fun z => bgpOutput h g A0 s z n t) δ < 0 := by
  have hk := (steadyCapital_spec h hs hm).1
  have hf := (h.differentiable _ hk).hasDerivAt
  have hfp := h.marginal_positive _ hk
  have hc : 0 < A0 * Real.exp (g * t) := mul_pos hA0 (Real.exp_pos _)
  have hA : HasDerivAt (fun a => bgpOutput h g a s δ n t)
      (Real.exp (g * t) * f (steadyCapital h s (δ + g + n))) A0 := by
    change HasDerivAt (fun a => a * Real.exp (g * t) * f (steadyCapital h s (δ + g + n))) _ A0
    have := (((hasDerivAt_id A0).mul_const (Real.exp (g * t))).mul_const
      (f (steadyCapital h s (δ + g + n))))
    simpa only [id_eq, one_mul] using this
  have hS : HasDerivAt (fun z => bgpOutput h g A0 z δ n t)
      (A0 * Real.exp (g * t) * (deriv f (steadyCapital h s (δ + g + n)) *
        savingResponse h s (δ + g + n))) s :=
    (hf.comp s (steadyCapital_hasDerivAt_saving h hs hm)).const_mul _
  have hN : HasDerivAt (fun z => bgpOutput h g A0 s δ z t)
      (A0 * Real.exp (g * t) * (deriv f (steadyCapital h s (δ + g + n)) *
        dilutionResponse h s (δ + g + n))) n :=
    (hf.comp n (harrodSolow_capital_hasDerivAt_n (A0 := A0) h hs hm)).const_mul _
  have hD : HasDerivAt (fun z => bgpOutput h g A0 s z n t)
      (A0 * Real.exp (g * t) * (deriv f (steadyCapital h s (δ + g + n)) *
        dilutionResponse h s (δ + g + n))) δ :=
    (hf.comp δ (harrodSolow_capital_hasDerivAt_delta (A0 := A0) h hs hm)).const_mul _
  rw [hA.deriv, hS.deriv, hN.deriv, hD.deriv]
  have hpos := savingResponse_pos h hs hm
  have hneg := dilutionResponse_neg h hs hm
  exact ⟨mul_pos (Real.exp_pos _) (h.output_pos hk), mul_pos hc (mul_pos hfp hpos),
    mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg hfp hneg),
    mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg hfp hneg)⟩

/-- Acemoglu, Exercise 2.18, MS p. 84: prove Proposition 2.12. -/
theorem exercise_2_18 (h : Technology f) {g A0 s δ n : ℝ} (t : ℝ) (hA0 : 0 < A0)
    (hs : 0 < s) (hm : 0 < δ + g + n) :
    (deriv (fun a => bgpCapital h g a s δ n) A0 = 0 ∧
      0 < deriv (fun z => bgpCapital h g A0 z δ n) s ∧
      deriv (fun z => bgpCapital h g A0 s δ z) n < 0 ∧
      deriv (fun z => bgpCapital h g A0 s z n) δ < 0) ∧
    (0 < deriv (fun a => bgpOutput h g a s δ n t) A0 ∧
      0 < deriv (fun z => bgpOutput h g A0 z δ n t) s ∧
      deriv (fun z => bgpOutput h g A0 s δ z t) n < 0 ∧
      deriv (fun z => bgpOutput h g A0 s z n t) δ < 0) :=
  ⟨proposition_2_12_capital h hs hm, proposition_2_12_output h t hA0 hs hm⟩

/-- Acemoglu, Proposition 2.13, MS p. 76: with Harrod-neutral progress (`Ȧ = g A`), population
growth (`L̇ = n L`), `K̇ = s Y - δ K` and `Y = A L f(K/(A L))`, every path from `K(0) > 0`
has `k(t) = K(t)/(A(t) L(t)) → k*`. -/
theorem proposition_2_13 (h : Technology f) {K A L Y : ℝ → ℝ} {s δ g n : ℝ} (hs : 0 < s)
    (hm : 0 < δ + g + n) (hK0 : 0 < K 0) (hK : ∀ t, 0 ≤ t → 0 ≤ K t)
    (hApos : ∀ t, 0 ≤ t → 0 < A t) (hLpos : ∀ t, 0 ≤ t → 0 < L t)
    (hKd : ∀ t, 0 ≤ t → HasDerivAt K (s * Y t - δ * K t) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (g * A t) t) (hL : ∀ t, 0 ≤ t → HasDerivAt L (n * L t) t)
    (hY : ∀ t, 0 ≤ t → Y t = A t * L t * f (K t / (A t * L t))) :
    Tendsto (fun t => K t / (A t * L t)) atTop (𝓝 (steadyCapital h s (δ + g + n))) := by
  have hm' : 0 < n + g + δ := by linarith
  have := effective_labour_convergence h (E := fun t => A t * L t) hs hm' hK0 hK
    (fun t ht => mul_pos (hApos t ht) (hLpos t ht)) hKd
    (fun t ht => harrodSolow_effectiveLabour_hasDerivAt (hA t ht) (hL t ht)) hY
  rwa [show n + g + δ = δ + g + n by ring] at this

/-- Acemoglu, Exercise 2.19, MS p. 84: prove Proposition 2.13. -/
theorem exercise_2_19 (h : Technology f) {K A L Y : ℝ → ℝ} {s δ g n : ℝ} (hs : 0 < s)
    (hm : 0 < δ + g + n) (hK0 : 0 < K 0) (hK : ∀ t, 0 ≤ t → 0 ≤ K t)
    (hApos : ∀ t, 0 ≤ t → 0 < A t) (hLpos : ∀ t, 0 ≤ t → 0 < L t)
    (hKd : ∀ t, 0 ≤ t → HasDerivAt K (s * Y t - δ * K t) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (g * A t) t) (hL : ∀ t, 0 ≤ t → HasDerivAt L (n * L t) t)
    (hY : ∀ t, 0 ≤ t → Y t = A t * L t * f (K t / (A t * L t))) :
    Tendsto (fun t => K t / (A t * L t)) atTop (𝓝 (steadyCapital h s (δ + g + n))) :=
  proposition_2_13 h hs hm hK0 hK hApos hLpos hKd hA hL hY

end HarrodSolow

end Acemoglu.Solow

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Comparative dynamics in the Solow model (Acemoglu §2.7)

Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript), Chapter 2, MS pp. 76–77.
The law of motion is (2.46), `k̇ = s f(k) - m k` with `m = δ + g + n`, written with
EconomicGrowth's `rate f s m k` and `Technology f`. The section's claims are made from Figure 2.13;
here they are theorems about classical trajectories (the economy starts at the old steady state,
`k` being a state variable).

* Permanent rise in `s` (unanticipated, one-time): `comparativeDynamics_saving_increase`
  (EconomicGrowth's `saving_increase_transition`, with `m = δ + g + n`).
* Permanent fall in `δ` or `n` ("identical" dynamics): `comparativeDynamics_dilution_decrease`,
  `comparativeDynamics_depreciation_decrease`, `comparativeDynamics_population_decrease`.
* Temporary rise of `s` on `[t′, t″)` (normalised to `[0, T)`):
  `comparativeDynamics_temporary_saving_increase`. The path is the concatenation of the
  high-saving flow from `k*(s)` on `[0, T]` and the original flow from `k(T)` afterwards: it
  rises strictly up to `T`, then falls strictly and converges back to `k*(s)`, staying above it.
-/

open Set Filter Topology
open Solow1956.Neoclassical

namespace Acemoglu.Solow

section ComparativeDynamics

variable {f : ℝ → ℝ}

/-- From a positive stock below the steady state the unique path rises strictly to it. -/
theorem compDyn_rise_from_below (h : Technology f) {s m k0 : ℝ} (hs : 0 < s) (hm : 0 < m)
    (hk0 : 0 < k0) (hlt : k0 < steadyCapital h s m) :
    ∃ k : ℝ → ℝ, k 0 = k0 ∧ (∀ t, 0 ≤ t → 0 < k t ∧ HasDerivAt k (rate f s m (k t)) t) ∧
      StrictMonoOn k (Ici 0) ∧ (∀ t, 0 ≤ t → k t < steadyCapital h s m) ∧
      Tendsto k atTop (𝓝 (steadyCapital h s m)) := by
  obtain ⟨ks, hks, he, _, k, hk0', hk, hlow, _, _, _, hlim, _⟩ := general_solow h hs hm hk0
  have heq := steadyCapital_eq h hs hm hks he
  rw [heq] at hlt ⊢
  exact ⟨k, hk0', hk, (hlow hlt).1, (hlow hlt).2, hlim⟩

/-- From a stock above the steady state the unique path falls strictly to it. -/
theorem compDyn_fall_from_above (h : Technology f) {s m k0 : ℝ} (hs : 0 < s) (hm : 0 < m)
    (hgt : steadyCapital h s m < k0) :
    ∃ k : ℝ → ℝ, k 0 = k0 ∧ (∀ t, 0 ≤ t → 0 < k t ∧ HasDerivAt k (rate f s m (k t)) t) ∧
      StrictAntiOn k (Ici 0) ∧ (∀ t, 0 ≤ t → steadyCapital h s m < k t) ∧
      Tendsto k atTop (𝓝 (steadyCapital h s m)) := by
  have hk0 := (steadyCapital_spec h hs hm).1.trans hgt
  obtain ⟨ks, hks, he, _, k, hk0', hk, _, hhigh, _, _, hlim, _⟩ := general_solow h hs hm hk0
  have heq := steadyCapital_eq h hs hm hks he
  rw [heq] at hgt ⊢
  exact ⟨k, hk0', hk, (hhigh hgt).1, (hhigh hgt).2, hlim⟩

/-- Acemoglu §2.7, MS pp. 76–77 (Figure 2.13): after a one-time, unanticipated, permanent rise
in the saving rate from `s` to `s'`, effective capital starts at the old `k*`, rises strictly,
stays below and converges to the new `k**`; consumption per effective worker drops on impact. -/
theorem comparativeDynamics_saving_increase (h : Technology f) {s s' δ g n : ℝ} (hs : 0 < s)
    (hss : s < s') (hm : 0 < δ + g + n) :
    ∃ k : ℝ → ℝ, k 0 = steadyCapital h s (δ + g + n) ∧
      (∀ t, 0 ≤ t → 0 < k t ∧ HasDerivAt k (rate f s' (δ + g + n) (k t)) t) ∧
      StrictMonoOn k (Ici 0) ∧ (∀ t, 0 ≤ t → k t < steadyCapital h s' (δ + g + n)) ∧
      Tendsto k atTop (𝓝 (steadyCapital h s' (δ + g + n))) ∧
      (1 - s') * f (k 0) < (1 - s) * f (k 0) :=
  saving_increase_transition h hs hss hm

/-- Acemoglu §2.7, MS p. 77: a permanent fall in the effective dilution rate from `m₀` to `m₁`
produces the same dynamics as a saving rise: from the old `k*` effective capital rises strictly
to the new, higher steady state. -/
theorem comparativeDynamics_dilution_decrease (h : Technology f) {s m₀ m₁ : ℝ} (hs : 0 < s)
    (hm₁ : 0 < m₁) (hlt : m₁ < m₀) :
    steadyCapital h s m₀ < steadyCapital h s m₁ ∧
    ∃ k : ℝ → ℝ, k 0 = steadyCapital h s m₀ ∧
      (∀ t, 0 ≤ t → 0 < k t ∧ HasDerivAt k (rate f s m₁ (k t)) t) ∧
      StrictMonoOn k (Ici 0) ∧ (∀ t, 0 ≤ t → k t < steadyCapital h s m₁) ∧
      Tendsto k atTop (𝓝 (steadyCapital h s m₁)) := by
  have hm₀ := hm₁.trans hlt
  have hgap : steadyCapital h s m₀ < steadyCapital h s m₁ :=
    steadyCapital_strictAnti_dilution h hs hm₁ hm₀ hlt
  exact ⟨hgap, compDyn_rise_from_below h hs hm₁ (steadyCapital_spec h hs hm₀).1 hgap⟩

/-- Acemoglu §2.7, MS p. 77: a permanent fall in depreciation from `δ` to `δ'`. -/
theorem comparativeDynamics_depreciation_decrease (h : Technology f) {s δ δ' g n : ℝ}
    (hs : 0 < s) (hm : 0 < δ' + g + n) (hδ : δ' < δ) :
    steadyCapital h s (δ + g + n) < steadyCapital h s (δ' + g + n) ∧
    ∃ k : ℝ → ℝ, k 0 = steadyCapital h s (δ + g + n) ∧
      (∀ t, 0 ≤ t → 0 < k t ∧ HasDerivAt k (rate f s (δ' + g + n) (k t)) t) ∧
      StrictMonoOn k (Ici 0) ∧ (∀ t, 0 ≤ t → k t < steadyCapital h s (δ' + g + n)) ∧
      Tendsto k atTop (𝓝 (steadyCapital h s (δ' + g + n))) :=
  comparativeDynamics_dilution_decrease h hs hm (by linarith)

/-- Acemoglu §2.7, MS p. 77: a permanent fall in population growth from `n` to `n'`. -/
theorem comparativeDynamics_population_decrease (h : Technology f) {s δ g n n' : ℝ}
    (hs : 0 < s) (hm : 0 < δ + g + n') (hn : n' < n) :
    steadyCapital h s (δ + g + n) < steadyCapital h s (δ + g + n') ∧
    ∃ k : ℝ → ℝ, k 0 = steadyCapital h s (δ + g + n) ∧
      (∀ t, 0 ≤ t → 0 < k t ∧ HasDerivAt k (rate f s (δ + g + n') (k t)) t) ∧
      StrictMonoOn k (Ici 0) ∧ (∀ t, 0 ≤ t → k t < steadyCapital h s (δ + g + n')) ∧
      Tendsto k atTop (𝓝 (steadyCapital h s (δ + g + n'))) :=
  comparativeDynamics_dilution_decrease h hs hm (by linarith)

/-- Acemoglu §2.7, MS p. 77: an unanticipated temporary rise of the saving rate from `s` to
`s'` on `[t′, t″) = [0, T)`, reverting to `s` from `T` on. Starting from `k*(s)`, there is a
continuous path solving the `s'`-equation on `[0, T)` and the `s`-equation on `(T, ∞)` (with
right derivative at `T`) that rises strictly on `[0, T]`, then falls strictly on `[T, ∞)`,
staying above `k*(s)` and converging back to it. -/
theorem comparativeDynamics_temporary_saving_increase (h : Technology f) {s s' m T : ℝ}
    (hs : 0 < s) (hss : s < s') (hm : 0 < m) (hT : 0 < T) :
    ∃ k : ℝ → ℝ, k 0 = steadyCapital h s m ∧
      (∀ t, 0 ≤ t → t < T → HasDerivAt k (rate f s' m (k t)) t) ∧
      (∀ t, T < t → HasDerivAt k (rate f s m (k t)) t) ∧
      HasDerivWithinAt k (rate f s m (k T)) (Ici T) T ∧ ContinuousAt k T ∧
      (∀ t, 0 ≤ t → 0 < k t) ∧
      StrictMonoOn k (Icc 0 T) ∧ StrictAntiOn k (Ici T) ∧
      (∀ t, 0 ≤ t → t ≤ T → k t < steadyCapital h s' m) ∧
      (∀ t, T ≤ t → steadyCapital h s m < k t) ∧
      Tendsto k atTop (𝓝 (steadyCapital h s m)) := by
  have hs' := hs.trans hss
  have hk0 := (steadyCapital_spec h hs hm).1
  have hlt : steadyCapital h s m < steadyCapital h s' m :=
    steadyCapital_strictMono_saving h hm hs hs' hss
  obtain ⟨k₁, h₁0, h₁, h₁mono, h₁below, -⟩ := compDyn_rise_from_below h hs' hm hk0 hlt
  have hk₁T : steadyCapital h s m < k₁ T := by
    rw [← h₁0]; exact h₁mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT.le) hT
  obtain ⟨k₂, h₂0, h₂, h₂anti, h₂above, h₂lim⟩ := compDyn_fall_from_above h hs hm hk₁T
  let k : ℝ → ℝ := fun t => if t ≤ T then k₁ t else k₂ (t - T)
  have hkle : ∀ t, t ≤ T → k t = k₁ t := fun t ht => by simp [k, ht]
  have hkge : ∀ t, T ≤ t → k t = k₂ (t - T) := by
    intro t ht
    rcases ht.eq_or_lt with he | he
    · subst he; rw [hkle T le_rfl, sub_self, h₂0]
    · simp [k, not_le.mpr he]
  have hd₂ : ∀ t, T ≤ t → HasDerivAt (fun u => k₂ (u - T)) (rate f s m (k t)) t := by
    intro t ht
    rw [hkge t ht]
    exact (h₂ (t - T) (sub_nonneg.mpr ht)).2.comp_sub_const t T
  refine ⟨k, by rw [hkle 0 hT.le, h₁0], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht0 htT
    have hev : k =ᶠ[𝓝 t] k₁ := by
      filter_upwards [Iio_mem_nhds htT] with u hu using hkle u (le_of_lt hu)
    rw [hkle t htT.le]
    exact (h₁ t ht0).2.congr_of_eventuallyEq hev
  · intro t ht
    have hev : k =ᶠ[𝓝 t] fun u => k₂ (u - T) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu using hkge u (le_of_lt hu)
    exact (hd₂ t ht.le).congr_of_eventuallyEq hev
  · exact (hd₂ T le_rfl).hasDerivWithinAt.congr (fun u hu => hkge u hu) (hkge T le_rfl)
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · exact (h₁ T hT.le).2.continuousAt.continuousWithinAt.congr (fun u hu => hkle u hu)
        (hkle T le_rfl)
    · exact (hd₂ T le_rfl).continuousAt.continuousWithinAt.congr (fun u hu => hkge u hu)
        (hkge T le_rfl)
  · intro t ht
    rcases le_total t T with htT | htT
    · rw [hkle t htT]; exact (h₁ t ht).1
    · rw [hkge t htT]; exact (h₂ (t - T) (sub_nonneg.mpr htT)).1
  · intro a ha b hb hab
    rw [hkle a ha.2, hkle b hb.2]
    exact h₁mono ha.1 hb.1 hab
  · intro a ha b hb hab
    rw [hkge a ha, hkge b hb]
    exact h₂anti (mem_Ici.mpr (sub_nonneg.mpr ha)) (mem_Ici.mpr (sub_nonneg.mpr hb))
      (by linarith)
  · intro t ht htT
    rw [hkle t htT]
    exact h₁below t ht
  · intro t ht
    rw [hkge t ht]
    exact h₂above (t - T) (sub_nonneg.mpr ht)
  · have hsh : Tendsto (fun t => t - T) atTop atTop := by
      exact (tendsto_atTop_add_const_right atTop (-T) tendsto_id).congr
        (fun t => by simp [sub_eq_add_neg])
    apply (h₂lim.comp hsh).congr'
    filter_upwards [eventually_ge_atTop T] with t ht
    exact (hkge t ht).symm

end ComparativeDynamics

end Acemoglu.Solow

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Exercise 2.10: the Solow model with land (Acemoglu Chapter 2)

Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript), Exercise 2.10, MS
pp. 81–82. Production `F(K, L, Z) = L^β K^α Z^{1-α-β}` with fixed land `Z`, `α, β > 0`,
`α + β < 1`, saving rate `s`, depreciation `δ`, continuous time.

* (1) Constant population: `exercise_2_10_1` (unique positive steady state of the capital-labour
  ratio, equal to the Cobb–Douglas closed form, and global convergence, from EconomicGrowth).
* (2) Population growth at `n > 0`: `exercise_2_10_2`. Writing `x = K^{1-α}` turns
  `K̇ = s F - δ K` into the linear equation `ẋ = (1-α)(s Z^{1-α-β} L^β - δ x)`, solved in closed
  form; hence the capital-labour ratio, output per worker and the wage tend to `0`, and the land
  rent tends to `+∞`. `exercise_2_10_factor_prices` identifies the wage `β Y/L` and rent
  `(1-α-β) Y/Z` as marginal products.
* (3) (whether `n` or `s` would change over time) is a discussion question, not formalised.
-/

open Set Filter Topology
open Solow1956.Neoclassical

namespace Acemoglu.Solow

section LandExercise

theorem landEx_exp_tendsto_zero {r : ℝ} (hr : r < 0) :
    Tendsto (fun t => Real.exp (r * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hr tendsto_id)

theorem landEx_exp_tendsto_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t => Real.exp (r * t)) atTop atTop :=
  Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hr tendsto_id)

/-- `L^β K^α Z^γ = (s B)`-form: with constant `L`, output is `L B (K/L)^α`,
`B = L^{α+β-1} Z^{1-α-β}`. -/
theorem landEx_output_per_worker {α β K L Z : ℝ} (hK : 0 ≤ K) (hL : 0 < L) :
    L ^ β * K ^ α * Z ^ (1 - α - β) =
      L ^ (α + β - 1) * Z ^ (1 - α - β) * (L * (K / L) ^ α) := by
  rw [Real.div_rpow hK hL.le, Real.rpow_sub_one (ne_of_gt hL), Real.rpow_add hL]
  have : 0 < L ^ α := Real.rpow_pos_of_pos hL α
  field_simp

/-- Acemoglu, Exercise 2.10(1), MS p. 82: with constant population `L` the capital-labour ratio
`k = K/L` obeys `k̇ = s B k^α - δ k` (`B = L^{α+β-1} Z^{1-α-β}`); its positive steady state is
unique, equals `(s B/δ)^{1/(1-α)}`, and every path converges to it. Only `0 < α < 1` is used
(the book's `β > 0`, `α + β < 1` are not needed here). -/
theorem exercise_2_10_1 {α β δ s L Z : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hs : 0 < s) (hδ : 0 < δ) (hL : 0 < L) (hZ : 0 < Z) {K : ℝ → ℝ} (hK0 : 0 < K 0)
    (hK : ∀ t, 0 ≤ t → 0 ≤ K t)
    (hKd : ∀ t, 0 ≤ t → HasDerivAt K (s * (L ^ β * K t ^ α * Z ^ (1 - α - β)) - δ * K t) t) :
    let h := technology_rpow hα hα1
    let B := L ^ (α + β - 1) * Z ^ (1 - α - β)
    (∃! k : ℝ, 0 < k ∧ rate (fun k => k ^ α) (s * B) δ k = 0) ∧
    steadyCapital h (s * B) δ = Solow1956.SolowSwan.CobbDouglas.steadyState (s * B) δ α ∧
    Tendsto (fun t => K t / L) atTop (𝓝 (steadyCapital h (s * B) δ)) := by
  intro h B
  have hB : 0 < s * B := mul_pos hs (mul_pos (Real.rpow_pos_of_pos hL _)
    (Real.rpow_pos_of_pos hZ _))
  refine ⟨existsUnique_steadyState h hB hδ, ?_, ?_⟩
  · exact steadyCapital_eq h hB hδ (Solow1956.SolowSwan.CobbDouglas.steadyState_pos hB hδ)
      (Solow1956.SolowSwan.CobbDouglas.rate_steadyState hB hδ hα1)
  · have := effective_labour_convergence h (E := fun _ => L) (Y := fun t => L * (K t / L) ^ α)
      (δ := δ) (n := 0) (g := 0) hB (by linarith) hK0 hK (fun _ _ => hL)
      (fun t ht => (hKd t ht).congr_deriv (by
        rw [landEx_output_per_worker (hK t ht) hL]; simp only [B]; ring))
      (fun t _ => by simpa using hasDerivAt_const t L) (fun t _ => rfl)
    simpa only [zero_add] using this

/-- Acemoglu, Exercise 2.10(2), MS p. 82: competitive factor prices. The wage
`∂F/∂L = β F/L` and the land rent `∂F/∂Z = (1-α-β) F/Z`. -/
theorem exercise_2_10_factor_prices {α β K L Z : ℝ} (hL : 0 < L) (hZ : 0 < Z) :
    HasDerivAt (fun l => l ^ β * K ^ α * Z ^ (1 - α - β))
      (β * (L ^ β * K ^ α * Z ^ (1 - α - β)) / L) L ∧
    HasDerivAt (fun z => L ^ β * K ^ α * z ^ (1 - α - β))
      ((1 - α - β) * (L ^ β * K ^ α * Z ^ (1 - α - β)) / Z) Z := by
  constructor
  · refine (((Real.hasDerivAt_rpow_const (p := β) (Or.inl (ne_of_gt hL))).mul_const
      (K ^ α)).mul_const (Z ^ (1 - α - β))).congr_deriv ?_
    rw [Real.rpow_sub_one (ne_of_gt hL)]
    field_simp
  · refine ((Real.hasDerivAt_rpow_const (p := 1 - α - β) (Or.inl (ne_of_gt hZ))).const_mul
      (L ^ β * K ^ α)).congr_deriv ?_
    rw [Real.rpow_sub_one (ne_of_gt hZ)]
    field_simp

/-- Acemoglu, Exercise 2.10(2), MS p. 82: with population growth `L = L₀ e^{nt}`, `n > 0`,
`δ ≥ 0`, along any positive solution of `K̇ = s L^β K^α Z^{1-α-β} - δ K`: the capital-labour
ratio, output per worker and the wage `β Y/L` tend to `0`, and the land rent `(1-α-β) Y/Z`
tends to `+∞`. -/
theorem exercise_2_10_2 {α β δ s n L0 Z : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hs : 0 < s) (hδ : 0 ≤ δ) (hn : 0 < n) (hL0 : 0 < L0) (hZ : 0 < Z) {K : ℝ → ℝ}
    (hKpos : ∀ t, 0 ≤ t → 0 < K t)
    (hKd : ∀ t, 0 ≤ t → HasDerivAt K
      (s * ((L0 * Real.exp (n * t)) ^ β * K t ^ α * Z ^ (1 - α - β)) - δ * K t) t) :
    let L := fun t => L0 * Real.exp (n * t)
    let Y := fun t => L t ^ β * K t ^ α * Z ^ (1 - α - β)
    Tendsto (fun t => K t / L t) atTop (𝓝 0) ∧ Tendsto (fun t => Y t / L t) atTop (𝓝 0) ∧
    Tendsto (fun t => β * Y t / L t) atTop (𝓝 0) ∧
    Tendsto (fun t => (1 - α - β) * Y t / Z) atTop atTop := by
  intro L Y
  have hp : 0 < 1 - α := by linarith
  have hZγ : 0 < Z ^ (1 - α - β) := Real.rpow_pos_of_pos hZ _
  have hLpos : ∀ t, 0 < L t := fun t => mul_pos hL0 (Real.exp_pos _)
  obtain ⟨b, hb⟩ : ∃ b, b = (1 - α) * δ := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (1 - α) * δ + β * n := ⟨_, rfl⟩
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 = (1 - α) * s * Z ^ (1 - α - β) * L0 ^ β := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hρpos : 0 < ρ := by rw [hρ]; nlinarith
  have ha0pos : 0 < a0 := by rw [ha0]; have := Real.rpow_pos_of_pos hL0 β; positivity
  -- `x = K^{1-α}` solves a linear equation
  have hxd : ∀ t, 0 ≤ t → HasDerivAt (fun u => K u ^ (1 - α))
      (a0 * Real.exp (β * n * t) - b * K t ^ (1 - α)) t := by
    intro t ht
    have hK := hKpos t ht
    refine ((hKd t ht).rpow_const (p := 1 - α) (Or.inl (ne_of_gt hK))).congr_deriv ?_
    have h1 : K t ^ α * K t ^ (1 - α - 1) = 1 := by
      rw [← Real.rpow_add hK, show α + (1 - α - 1) = 0 by ring, Real.rpow_zero]
    have h2 : K t * K t ^ (1 - α - 1) = K t ^ (1 - α) := by
      rw [Real.rpow_sub_one (ne_of_gt hK)]; field_simp
    have hLβ : (L0 * Real.exp (n * t)) ^ β = L0 ^ β * Real.exp (β * n * t) := by
      rw [Real.mul_rpow hL0.le (Real.exp_pos _).le, ← Real.exp_mul]; ring_nf
    rw [ha0, hb]
    linear_combination (1 - α) * s * (L0 * Real.exp (n * t)) ^ β * Z ^ (1 - α - β) * h1 -
      (1 - α) * δ * h2 + (1 - α) * s * Z ^ (1 - α - β) * hLβ
  -- the integrating factor gives a closed form
  have hΦd : ∀ t, 0 ≤ t → HasDerivAt
      (fun u => K u ^ (1 - α) * Real.exp (b * u) - a0 / ρ * Real.exp (ρ * u)) 0 t := by
    intro t ht
    have he : HasDerivAt (fun u => Real.exp (b * u)) (Real.exp (b * t) * (b * 1)) t :=
      ((hasDerivAt_id t).const_mul b).exp
    have hr : HasDerivAt (fun u => Real.exp (ρ * u)) (Real.exp (ρ * t) * (ρ * 1)) t :=
      ((hasDerivAt_id t).const_mul ρ).exp
    refine (((hxd t ht).mul he).sub (hr.const_mul (a0 / ρ))).congr_deriv ?_
    have hE : Real.exp (β * n * t) * Real.exp (b * t) = Real.exp (ρ * t) := by
      rw [← Real.exp_add, hρ, hb]; ring_nf
    have hc : a0 / ρ * (Real.exp (ρ * t) * (ρ * 1)) = a0 * Real.exp (ρ * t) := by
      field_simp
    rw [hc]
    linear_combination a0 * hE
  set Φ0 := K 0 ^ (1 - α) - a0 / ρ with hΦ0
  have hΦ : ∀ t, 0 ≤ t → K t ^ (1 - α) * Real.exp (b * t) - a0 / ρ * Real.exp (ρ * t) = Φ0 := by
    intro t ht
    have := constant_of_has_deriv_right_zero
      (f := fun u => K u ^ (1 - α) * Real.exp (b * u) - a0 / ρ * Real.exp (ρ * u))
      (a := 0) (b := t) (HasDerivAt.continuousOn fun u hu => hΦd u hu.1)
      (fun u hu => (hΦd u hu.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
    simpa using this
  have hx : ∀ t, 0 ≤ t → K t ^ (1 - α) =
      Φ0 * Real.exp (-(b * t)) + a0 / ρ * Real.exp (β * n * t) := by
    intro t ht
    have heb : Real.exp (b * t) * Real.exp (-(b * t)) = 1 := by
      rw [← Real.exp_add]; simp
    have hE : Real.exp (ρ * t) = Real.exp (b * t) * Real.exp (β * n * t) := by
      rw [← Real.exp_add, hρ, hb]; ring_nf
    have h := hΦ t ht
    rw [hE] at h
    linear_combination Real.exp (-(b * t)) * h -
      (K t ^ (1 - α) - a0 / ρ * Real.exp (β * n * t)) * heb
  -- (a) the capital-labour ratio
  have hLp : ∀ t, L t ^ (1 - α) = L0 ^ (1 - α) * Real.exp (n * t * (1 - α)) := fun t => by
    simp only [L]; rw [Real.mul_rpow hL0.le (Real.exp_pos _).le, ← Real.exp_mul]
  have hL0p : 0 < L0 ^ (1 - α) := Real.rpow_pos_of_pos hL0 _
  have hkp : Tendsto (fun t => (K t / L t) ^ (1 - α)) atTop (𝓝 0) := by
    have hE1 := landEx_exp_tendsto_zero (r := -(b + (1 - α) * n)) (by nlinarith)
    have hE2 := landEx_exp_tendsto_zero (r := (α + β - 1) * n) (by nlinarith)
    have hG := ((hE1.const_mul Φ0).add (hE2.const_mul (a0 / ρ))).div_const (L0 ^ (1 - α))
    simp only [mul_zero, add_zero, zero_div] at hG
    apply hG.congr'
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [Real.div_rpow (hKpos t ht).le (hLpos t).le, hLp t, hx t ht,
      div_eq_div_iff (ne_of_gt hL0p) (ne_of_gt (mul_pos hL0p (Real.exp_pos _)))]
    have e1 : Real.exp (-(b + (1 - α) * n) * t) * Real.exp (n * t * (1 - α)) =
        Real.exp (-(b * t)) := by rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp ((α + β - 1) * n * t) * Real.exp (n * t * (1 - α)) =
        Real.exp (β * n * t) := by rw [← Real.exp_add]; ring_nf
    linear_combination (L0 ^ (1 - α) * Φ0) * e1 + (L0 ^ (1 - α) * (a0 / ρ)) * e2
  have hk : Tendsto (fun t => K t / L t) atTop (𝓝 0) := by
    have := hkp.rpow_const (p := (1 - α)⁻¹) (Or.inr (inv_nonneg.mpr hp.le))
    rw [Real.zero_rpow (ne_of_gt (inv_pos.mpr hp))] at this
    apply this.congr'
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact Real.rpow_rpow_inv (div_nonneg (hKpos t ht).le (hLpos t).le) (ne_of_gt hp)
  -- (b) output per worker
  have hLq : Tendsto (fun t => L t ^ (α + β - 1)) atTop (𝓝 0) := by
    have := (landEx_exp_tendsto_zero (r := (α + β - 1) * n) (by nlinarith)).const_mul
      (L0 ^ (α + β - 1))
    rw [mul_zero] at this
    apply this.congr'
    filter_upwards with t
    simp only [L]
    rw [Real.mul_rpow hL0.le (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
  have hy : Tendsto (fun t => Y t / L t) atTop (𝓝 0) := by
    have hka := hk.rpow_const (p := α) (Or.inr hα.le)
    rw [Real.zero_rpow (ne_of_gt hα)] at hka
    have := (hka.mul hLq).mul_const (Z ^ (1 - α - β))
    rw [zero_mul, zero_mul] at this
    apply this.congr'
    filter_upwards [eventually_ge_atTop 0] with t ht
    have hLt := hLpos t
    simp only [Y]
    rw [Real.div_rpow (hKpos t ht).le hLt.le, Real.rpow_sub_one (ne_of_gt hLt),
      Real.rpow_add hLt]
    have : 0 < L t ^ α := Real.rpow_pos_of_pos hLt α
    field_simp
  refine ⟨hk, hy, by simpa [mul_div_assoc] using hy.const_mul β, ?_⟩
  -- (d) the land rent
  have hxlow : ∀ t, 0 ≤ t → a0 / ρ * Real.exp (β * n * t) - |Φ0| ≤ K t ^ (1 - α) := by
    intro t ht
    rw [hx t ht]
    have hle : Real.exp (-(b * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hpos := Real.exp_pos (-(b * t))
    have : -|Φ0| ≤ Φ0 * Real.exp (-(b * t)) := by
      rcases le_total 0 Φ0 with h | h
      · nlinarith [abs_nonneg Φ0]
      · rw [abs_of_nonpos h]; nlinarith
    linarith
  have hxtop : Tendsto (fun t => K t ^ (1 - α)) atTop atTop := by
    have hlow : Tendsto (fun t => a0 / ρ * Real.exp (β * n * t) - |Φ0|) atTop atTop := by
      have := (landEx_exp_tendsto_atTop (r := β * n) (by positivity)).const_mul_atTop
        (div_pos ha0pos hρpos)
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-|Φ0|) this
    apply tendsto_atTop_mono' atTop _ hlow
    filter_upwards [eventually_ge_atTop 0] with t ht using hxlow t ht
  have hKtop : Tendsto K atTop atTop := by
    apply ((tendsto_rpow_atTop (inv_pos.mpr hp)).comp hxtop).congr'
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact Real.rpow_rpow_inv (hKpos t ht).le (ne_of_gt hp)
  have hLtop : Tendsto L atTop atTop := by
    have := (landEx_exp_tendsto_atTop (r := n) hn).const_mul_atTop hL0
    simpa [L] using this
  have hYtop : Tendsto Y atTop atTop :=
    (((tendsto_rpow_atTop hβ).comp hLtop).atTop_mul_atTop₀
      ((tendsto_rpow_atTop hα).comp hKtop)).atTop_mul_const hZγ
  have hγ : 0 < (1 - α - β) / Z := div_pos (by linarith) hZ
  apply (hYtop.atTop_mul_const hγ).congr
  intro t
  ring

end LandExercise

end Acemoglu.Solow

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Local exponential stability under a Hurwitz linearisation (Acemoglu §B.4, Theorem 2.5)

Acemoglu, *Introduction to Modern Economic Growth*, Appendix B, §B.4, MS p. 1170 (the
linearisation argument behind Theorems 2.5 and 7.19), and §2.5, Theorem 2.5, MS pp. 59–60.

Appendix B's `section_B_4_local_stability` proves local stability of a steady state `x*` of
`ẋ = G(x)` only when `L = DG(x*)` is uniformly dissipative, `⟪L v, v⟫ ≤ -μ ‖v‖²`. This module
proves the general case, "every eigenvalue of `DG(x*)` has negative real part", in the same form:
a `δ`-ball of initial conditions, an exponential bound, and convergence.

* `hurwitz_local_stability_exponential`: Banach-space form. If `G(x*) = 0`, `G` is differentiable
  at `x*` with derivative `L` and `‖exp(tL)‖ → 0`, there are `δ > 0`, `C` and `λ > 0` with
  `‖x(t) - x*‖ ≤ C ‖x(0) - x*‖ e^{-λt}` for every solution on `[0, ∞)` starting within `δ`.
  It sharpens Chapter 2's `hurwitz_local_stability` (bounded and convergent) to an exponential
  rate by the same halving iteration (`hurwitz_step_contract`, `hurwitz_step_growth`) and
  `hurwitzExp_half_pow_floor_le`.
* §B.4 in Appendix B's notion (real inner product space, squared distance):
  `section_B_4_local_stability_hurwitz` (hypothesis `‖exp(tL)‖ → 0`) and
  `section_B_4_local_stability_hurwitz_matrix` (`ℝⁿ` with the Euclidean inner product, `DG(x*)`
  a Hurwitz matrix `A`; the decay `‖exp(tA)‖ → 0` in the Euclidean norm is
  `hurwitzExp_euclidean_tendsto`). Only differentiability of `G` at `x*` is used; the book
  assumes `G` continuously differentiable.
* The constant `C` cannot in general be `1` as in `section_B_4_local_stability`:
  `section_B_4_unit_constant_dissipative` shows that for a linear system the bound
  `‖x(t)‖² ≤ ‖x(0)‖² e^{-ct}` near `0` forces `⟪L v, v⟫ ≤ -(c/2) ‖v‖²`, and
  `section_B_4_unit_constant_fails_jordan` shows Appendix B's conclusion fails for the Hurwitz
  Jordan block `[[-1, 4], [0, -1]]` for every `μ > 0`, while
  `section_B_4_local_stability_hurwitz_jordan` gives the exponential bound with a constant.
* Theorem 2.5 with an exponential rate: `theorem_2_5_exponential` (`DG(x*) = A`) and
  `theorem_2_5_jacobian_exponential` (`A` the Jacobian matrix of `G` at `x*`).
-/

namespace Acemoglu.Solow

open Filter Topology Set NormedSpace Matrix
open Acemoglu.DifferentialEquations

section HurwitzLocalStability

variable {n : ℕ}

/-- The halving factor after `⌊t/T⌋` windows of length `T` decays exponentially:
`(1/2)^⌊t/T⌋ ≤ 2 e^{-(log 2 / T) t}`. -/
theorem hurwitzExp_half_pow_floor_le (T t : ℝ) :
    (1 / 2 : ℝ) ^ ⌊t / T⌋₊ ≤ 2 * Real.exp (-(Real.log 2 / T) * t) := by
  set k := ⌊t / T⌋₊
  have hk : t / T < k + 1 := Nat.lt_floor_add_one (t / T)
  have h2 : (1 / 2 : ℝ) ^ k = Real.exp (-(k * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div,
      inv_pow]
  have h3 : 2 * Real.exp (-(Real.log 2 / T) * t) =
      Real.exp (Real.log 2 + -(Real.log 2 / T) * t) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [h2, h3]
  refine Real.exp_le_exp.mpr ?_
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have e : Real.log 2 / T * t = Real.log 2 * (t / T) := by ring
  have h4 := mul_lt_mul_of_pos_left hk hl
  nlinarith

/-- An exponential bound `‖x(t) - x*‖ ≤ C a e^{-λt}` on `[0, ∞)` with `λ > 0` gives
`x(t) → x*`. -/
theorem hurwitzExp_tendsto_of_bound {E : Type*} [NormedAddCommGroup E] (x : ℝ → E) (xs : E)
    {C a lam : ℝ} (hlam : 0 < lam)
    (h : ∀ t, 0 ≤ t → ‖x t - xs‖ ≤ C * a * Real.exp (-lam * t)) : Tendsto x atTop (𝓝 xs) := by
  have he : Tendsto (fun t : ℝ => Real.exp (-lam * t)) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hlam)
    refine this.congr fun t => ?_
    simp [neg_mul]
  have hR : Tendsto (fun t : ℝ => C * a * Real.exp (-lam * t)) atTop (𝓝 0) := by
    simpa using he.const_mul (C * a)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
    (eventually_atTop.mpr ⟨0, h⟩) hR

/-- Linearised exponential stability in a Banach space (the general case of Acemoglu §B.4,
MS p. 1170): if `G(x*) = 0`, `G` is differentiable at `x*` with derivative `L`, and
`‖exp(tL)‖ → 0` (for `L` a matrix: every eigenvalue has negative real part), then there are
`δ > 0`, `C` and `λ > 0` such that every solution of `ẋ = G(x)` on `[0, ∞)` with
`‖x(0) - x*‖ < δ` satisfies `‖x(t) - x*‖ ≤ C ‖x(0) - x*‖ e^{-λt}` and converges to `x*`. -/
theorem hurwitz_local_stability_exponential {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (G : E → E) (L : E →L[ℝ] E) (xs : E)
    (hG : HasFDerivAt G L xs) (hxs : G xs = 0)
    (hL : Tendsto (fun t : ℝ => ‖exp (t • L)‖) atTop (𝓝 0)) :
    ∃ δ > 0, ∃ C : ℝ, ∃ lam > 0, ∀ x : ℝ → E, (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) →
      ‖x 0 - xs‖ < δ →
        (∀ t, 0 ≤ t → ‖x t - xs‖ ≤ C * ‖x 0 - xs‖ * Real.exp (-lam * t)) ∧
          Tendsto x atTop (𝓝 xs) := by
  obtain ⟨T, hT, hTL⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hL.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)))).exists
  set M := Real.exp ((‖L‖ + 2) * T) with hM
  have hMpos : 0 < M := Real.exp_pos _
  set ε := min 1 (1 / (4 * M ^ 2)) with hεdef
  have hεpos : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεM : ε * M ^ 2 ≤ 1 / 4 := by
    calc ε * M ^ 2 ≤ 1 / (4 * M ^ 2) * M ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg M)
      _ = 1 / 4 := by field_simp
  have hlo := hG.isLittleO
  rw [Asymptotics.isLittleO_iff] at hlo
  obtain ⟨δ0, hδ0, hball⟩ := Metric.eventually_nhds_iff.mp (hlo hεpos)
  have hrem : ∀ y, ‖y - xs‖ < δ0 → ‖G y - L (y - xs)‖ ≤ ε * ‖y - xs‖ := by
    intro y hy
    have h := hball (by rwa [dist_eq_norm])
    simpa [hxs] using h
  have hlam : 0 < Real.log 2 / T := div_pos (Real.log_pos one_lt_two) hT
  refine ⟨δ0 / M, div_pos hδ0 hMpos, 2 * M, Real.log 2 / T, hlam, fun x hx hx0 => ?_⟩
  -- one window of length `T`, for any solution starting in the `δ0/M` ball
  have hstep : ∀ z : ℝ → E, (∀ t, 0 ≤ t → HasDerivAt z (G (z t)) t) → ‖z 0 - xs‖ < δ0 / M →
      ‖z T - xs‖ ≤ 1 / 2 * ‖z 0 - xs‖ ∧ ∀ t ∈ Icc 0 T, ‖z t - xs‖ ≤ M * ‖z 0 - xs‖ := by
    intro z hz hz0
    have hz0' : ‖z 0 - xs‖ * M < δ0 := (lt_div_iff₀ hMpos).mp hz0
    refine ⟨hurwitz_step_contract G L xs hεpos.le hε1 hrem hT.le hTL hεM z hz hz0', ?_⟩
    intro t ht
    have h1 := hurwitz_step_growth G L xs hε1 hrem z hz hz0' t ht
    have h2 : Real.exp ((‖L‖ + 2) * t) ≤ M :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
    have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (z 0 - xs))
    linarith
  have hshift : ∀ c : ℝ, 0 ≤ c → ∀ t, 0 ≤ t →
      HasDerivAt (fun s => x (s + c)) (G (x (t + c))) t :=
    fun c hc t ht => (hx (t + c) (by linarith)).comp_add_const t c
  have hgeom : ∀ k : ℕ, ‖x (k * T) - xs‖ ≤ (1 / 2) ^ k * ‖x 0 - xs‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hc : 0 ≤ (k : ℝ) * T := by positivity
      have hsmall : ‖x (0 + k * T) - xs‖ < δ0 / M := by
        rw [zero_add]
        refine ih.trans_lt ?_
        have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith [norm_nonneg (x 0 - xs)]
      have h := (hstep (fun s => x (s + k * T)) (hshift _ hc) hsmall).1
      simp only [zero_add] at h
      have e : (T + k * T) = ((k + 1 : ℕ) : ℝ) * T := by push_cast; ring
      rw [e] at h
      calc ‖x (((k + 1 : ℕ) : ℝ) * T) - xs‖ ≤ 1 / 2 * ‖x (k * T) - xs‖ := h
        _ ≤ 1 / 2 * ((1 / 2) ^ k * ‖x 0 - xs‖) := by linarith
        _ = (1 / 2) ^ (k + 1) * ‖x 0 - xs‖ := by ring
  have hbound : ∀ t, 0 ≤ t → ‖x t - xs‖ ≤ M * ((1 / 2) ^ ⌊t / T⌋₊ * ‖x 0 - xs‖) := by
    intro t ht
    set k := ⌊t / T⌋₊
    have hkT : (k : ℝ) * T ≤ t := by
      have := Nat.floor_le (div_nonneg ht hT.le)
      rwa [le_div_iff₀ hT] at this
    have hkT' : t < (k : ℝ) * T + T := by
      have := Nat.lt_floor_add_one (t / T)
      rw [div_lt_iff₀ hT] at this
      linarith
    have hc : 0 ≤ (k : ℝ) * T := by positivity
    have hsmall : ‖x (0 + k * T) - xs‖ < δ0 / M := by
      rw [zero_add]
      refine (hgeom k).trans_lt ?_
      have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [norm_nonneg (x 0 - xs)]
    have h := (hstep (fun s => x (s + k * T)) (hshift _ hc) hsmall).2 (t - k * T)
      ⟨by linarith, by linarith⟩
    simp only [zero_add, sub_add_cancel] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hgeom k) hMpos.le)
  have hexp : ∀ t, 0 ≤ t →
      ‖x t - xs‖ ≤ 2 * M * ‖x 0 - xs‖ * Real.exp (-(Real.log 2 / T) * t) := by
    intro t ht
    have h := mul_le_mul_of_nonneg_left (hurwitzExp_half_pow_floor_le T t)
      (mul_nonneg hMpos.le (norm_nonneg (x 0 - xs)))
    calc ‖x t - xs‖ ≤ M * ((1 / 2) ^ ⌊t / T⌋₊ * ‖x 0 - xs‖) := hbound t ht
      _ = M * ‖x 0 - xs‖ * (1 / 2) ^ ⌊t / T⌋₊ := by ring
      _ ≤ M * ‖x 0 - xs‖ * (2 * Real.exp (-(Real.log 2 / T) * t)) := h
      _ = 2 * M * ‖x 0 - xs‖ * Real.exp (-(Real.log 2 / T) * t) := by ring
  exact ⟨hexp, hurwitzExp_tendsto_of_bound x xs hlam hexp⟩

/-- Acemoglu, §B.4, MS p. 1170, general case, in Appendix B's notion (the form of
`section_B_4_local_stability`, real inner product space, squared distance): if `G(x*) = 0`, `G` is
differentiable at `x*` with derivative `L` and `‖exp(tL)‖ → 0`, then there are `δ > 0`, `C` and
`μ > 0` such that every solution on `[0, ∞)` with `‖x(0) - x*‖ < δ` satisfies
`‖x(t) - x*‖² ≤ C ‖x(0) - x*‖² e^{-μt}` and converges to `x*`. Unlike the dissipative case the
constant `C` cannot be taken to be `1` (`section_B_4_unit_constant_fails_jordan`). -/
theorem section_B_4_local_stability_hurwitz {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (G : F → F) (L : F →L[ℝ] F) (xs : F)
    (hG : HasFDerivAt G L xs) (hxs : G xs = 0)
    (hL : Tendsto (fun t : ℝ => ‖exp (t • L)‖) atTop (𝓝 0)) :
    ∃ δ > 0, ∃ C : ℝ, ∃ μ > 0, ∀ x : ℝ → F, (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) →
      ‖x 0 - xs‖ < δ →
        (∀ t, 0 ≤ t → ‖x t - xs‖ ^ 2 ≤ C * ‖x 0 - xs‖ ^ 2 * Real.exp (-μ * t)) ∧
          Tendsto x atTop (𝓝 xs) := by
  obtain ⟨δ, hδ, C, lam, hlam, h⟩ := hurwitz_local_stability_exponential G L xs hG hxs hL
  refine ⟨δ, hδ, C ^ 2, 2 * lam, by positivity, fun x hx hx0 => ⟨fun t ht => ?_, (h x hx hx0).2⟩⟩
  have h1 := pow_le_pow_left₀ (norm_nonneg _) ((h x hx hx0).1 t ht) 2
  have e : Real.exp (-lam * t) ^ 2 = Real.exp (-(2 * lam) * t) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  calc ‖x t - xs‖ ^ 2 ≤ (C * ‖x 0 - xs‖ * Real.exp (-lam * t)) ^ 2 := h1
    _ = C ^ 2 * ‖x 0 - xs‖ ^ 2 * Real.exp (-(2 * lam) * t) := by
        rw [mul_pow, mul_pow, e]

/-- For a Hurwitz matrix `A` acting on Euclidean `ℝⁿ`, `‖exp(tA)‖ → 0` in the Euclidean operator
norm (transported from the sup-norm statement `hurwitz_exp_norm_tendsto` through the identity
`EuclideanSpace ℝ (Fin n) ≃ (Fin n → ℝ)`, using that both sides solve `ẏ = A y`). -/
theorem hurwitzExp_euclidean_tendsto {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsHurwitzMatrix A) :
    Tendsto (fun t : ℝ => ‖exp (t • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A)‖) atTop
      (𝓝 0) := by
  have : CompleteSpace (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    FiniteDimensional.complete ℝ _
  set L := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A with hLdef
  set e := EuclideanSpace.equiv (Fin n) ℝ with hedef
  have he : ∀ v, e (L v) = matrixCLM A (e v) := fun v => rfl
  have hsol : ∀ v (t : ℝ), 0 ≤ t → e (exp (t • L) v) = exp (t • matrixCLM A) (e v) := by
    intro v t ht
    have hy : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun s => e (exp (s • L) v))
        (matrixCLM A (e (exp (s • L) v))) s := by
      intro s _
      have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) L s).clm_apply (hasDerivAt_const s v)
      have h2 := (e : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt s h1
      refine h2.congr_deriv ?_
      simp [he]
    have := hurwitz_solution_eq_exp (matrixCLM A) hy ht
    have h0 : exp ((0 : ℝ) • L) v = v := by
      have hz : (0 : ℝ) • L = 0 := zero_smul ℝ L
      rw [hz, exp_zero]
      rfl
    beta_reduce at this
    rwa [h0] at this
  set K1 := ‖(e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖
  set K2 := ‖(e : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))‖
  have hle : ∀ t : ℝ, 0 ≤ t → ‖exp (t • L)‖ ≤ K1 * ‖exp (t • matrixCLM A)‖ * K2 := by
    intro t ht
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h1 : exp (t • L) v = e.symm (exp (t • matrixCLM A) (e v)) := by
      rw [← hsol v t ht, ContinuousLinearEquiv.symm_apply_apply]
    have h2 := (e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).le_opNorm
      (exp (t • matrixCLM A) (e v))
    have h3 := (exp (t • matrixCLM A)).le_opNorm (e v)
    have h4 := (e : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)).le_opNorm v
    simp only [ContinuousLinearEquiv.coe_coe] at h2 h4
    rw [h1]
    calc ‖e.symm (exp (t • matrixCLM A) (e v))‖ ≤ K1 * ‖exp (t • matrixCLM A) (e v)‖ := h2
      _ ≤ K1 * (‖exp (t • matrixCLM A)‖ * ‖e v‖) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ ≤ K1 * (‖exp (t • matrixCLM A)‖ * (K2 * ‖v‖)) := by gcongr
      _ = K1 * ‖exp (t • matrixCLM A)‖ * K2 * ‖v‖ := by ring
  have hR : Tendsto (fun t : ℝ => K1 * ‖exp (t • matrixCLM A)‖ * K2) atTop (𝓝 0) := by
    simpa using ((hurwitz_exp_norm_tendsto hA).const_mul K1).mul_const K2
  exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
    (eventually_atTop.mpr ⟨0, hle⟩) hR

/-- Acemoglu, §B.4, MS p. 1170, general case for `ℝⁿ` with the Euclidean inner product (Appendix
B's notion): if `G(x*) = 0`, `G` is differentiable at `x*` with `DG(x*) = A` and every eigenvalue
of `A` has negative real part, then `x*` is locally exponentially stable: there are `δ > 0`, `C`
and `μ > 0` such that every solution on `[0, ∞)` with `‖x(0) - x*‖ < δ` satisfies
`‖x(t) - x*‖² ≤ C ‖x(0) - x*‖² e^{-μt}` and converges to `x*`. The book assumes `G` continuously
differentiable; differentiability at `x*` suffices. -/
theorem section_B_4_local_stability_hurwitz_matrix {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsHurwitzMatrix A) (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xs : EuclideanSpace ℝ (Fin n))
    (hG : HasFDerivAt G (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A) xs) (hxs : G xs = 0) :
    ∃ δ > 0, ∃ C : ℝ, ∃ μ > 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
      (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) → ‖x 0 - xs‖ < δ →
        (∀ t, 0 ≤ t → ‖x t - xs‖ ^ 2 ≤ C * ‖x 0 - xs‖ ^ 2 * Real.exp (-μ * t)) ∧
          Tendsto x atTop (𝓝 xs) :=
  section_B_4_local_stability_hurwitz G _ xs hG hxs (hurwitzExp_euclidean_tendsto hA)

/-- The Jordan block `J = [[-1, 4], [0, -1]]` acting on Euclidean `ℝ²`. -/
noncomputable def hurwitzJordanCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) !![(-1 : ℝ), 4; 0, -1]

/-- Acemoglu, §B.4, MS p. 1170, instance: the linear system `ẋ = J x` with the Jordan block
`J = [[-1, 4], [0, -1]]` (Hurwitz, not dissipative) is locally exponentially stable in Appendix B's
squared form with a constant, by `section_B_4_local_stability_hurwitz_matrix`. -/
theorem section_B_4_local_stability_hurwitz_jordan :
    ∃ δ > 0, ∃ C : ℝ, ∃ μ > 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ t, 0 ≤ t → HasDerivAt x (hurwitzJordanCLM (x t)) t) → ‖x 0 - 0‖ < δ →
        (∀ t, 0 ≤ t → ‖x t - 0‖ ^ 2 ≤ C * ‖x 0 - 0‖ ^ 2 * Real.exp (-μ * t)) ∧
          Tendsto x atTop (𝓝 0) :=
  section_B_4_local_stability_hurwitz_matrix hurwitz_jordan_block hurwitzJordanCLM 0
    hurwitzJordanCLM.hasFDerivAt (map_zero _)

/-- The unit-constant bound of `section_B_4_local_stability` forces dissipativity: if for the
linear system `ẋ = L x` every solution with `‖x(0)‖ < δ` satisfies `‖x(t)‖² ≤ ‖x(0)‖² e^{-ct}` on
`[0, ∞)`, then `⟪L v, v⟫ ≤ -(c/2) ‖v‖²` for every `v` (differentiate at `t = 0` along
`x(t) = exp(tL) v`). -/
theorem section_B_4_unit_constant_dissipative {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (L : F →L[ℝ] F) {δ c : ℝ} (hδ : 0 < δ)
    (h : ∀ x : ℝ → F, (∀ t, 0 ≤ t → HasDerivAt x (L (x t)) t) → ‖x 0‖ < δ →
      ∀ t, 0 ≤ t → ‖x t‖ ^ 2 ≤ ‖x 0‖ ^ 2 * Real.exp (-c * t)) (v : F) :
    inner ℝ (L v) v ≤ -(c / 2) * ‖v‖ ^ 2 := by
  have key : ∀ w : F, ‖w‖ < δ → inner ℝ (L w) w ≤ -(c / 2) * ‖w‖ ^ 2 := by
    intro w hw
    set x := fun t : ℝ => exp (t • L) w with hxdef
    have hx : ∀ t, HasDerivAt x (L (x t)) t := by
      intro t
      have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) L t).clm_apply (hasDerivAt_const t w)
      refine h1.congr_deriv ?_
      simp [hxdef]
    have hx0 : x 0 = w := by simp [hxdef]
    have hb := h x (fun t _ => hx t) (by rwa [hx0])
    rw [hx0] at hb
    set f := fun t : ℝ => ‖w‖ ^ 2 * Real.exp (-c * t) - ‖x t‖ ^ 2 with hfdef
    have hf : HasDerivAt f (‖w‖ ^ 2 * (Real.exp (-c * 0) * (-c * 1)) -
        2 * inner ℝ (x 0) (L (x 0))) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_mul (-c)).exp).const_mul (‖w‖ ^ 2)).sub (hx 0).norm_sq
    have hf0 : f 0 = 0 := by simp [hfdef, hx0]
    have hslope := hf.tendsto_slope_zero_right
    have hnn : 0 ≤ ‖w‖ ^ 2 * (Real.exp (-c * 0) * (-c * 1)) - 2 * inner ℝ (x 0) (L (x 0)) := by
      refine ge_of_tendsto hslope (eventually_nhdsWithin_of_forall fun t ht => ?_)
      have ht' : (0 : ℝ) < t := ht
      have h1 : 0 ≤ f (0 + t) := by
        rw [zero_add]
        simp only [hfdef]
        linarith [hb t ht'.le]
      rw [hf0, sub_zero, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ht'.le) h1
    rw [hx0, real_inner_comm] at hnn
    simp only [mul_zero, Real.exp_zero, one_mul, mul_one] at hnn
    linarith
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  set s := δ / (2 * ‖v‖) with hsdef
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hspos : 0 < s := by positivity
  have hsv : ‖s • v‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg hspos.le, hsdef]
    field_simp
    linarith
  have h1 := key (s • v) hsv
  rw [map_smul, inner_smul_left, inner_smul_right, norm_smul, Real.norm_of_nonneg hspos.le] at h1
  simp only [conj_trivial] at h1
  have hs2 : 0 < s * s := mul_pos hspos hspos
  have h2 : s * s * inner ℝ (L v) v ≤ s * s * (-(c / 2) * ‖v‖ ^ 2) := by
    calc s * s * inner ℝ (L v) v = s * (s * inner ℝ (L v) v) := by ring
      _ ≤ -(c / 2) * (s * ‖v‖) ^ 2 := h1
      _ = s * s * (-(c / 2) * ‖v‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left h2 hs2

/-- Appendix B's unit-constant conclusion fails for a Hurwitz linearisation: for the Jordan block
`J = [[-1, 4], [0, -1]]` (every eigenvalue `-1`) on Euclidean `ℝ²`, there are no `μ > 0` and
`δ > 0` with `‖x(t)‖² ≤ ‖x(0)‖² e^{-μt/2}` for all solutions of `ẋ = J x` starting within `δ`
of `0` (the conclusion of `section_B_4_local_stability`), since `⟪J v, v⟫ = 2 > 0` at
`v = (1, 1)`. So the general case needs the constant `C` of
`section_B_4_local_stability_hurwitz`. -/
theorem section_B_4_unit_constant_fails_jordan :
    ¬ ∃ μ > 0, ∃ δ > 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ t, 0 ≤ t → HasDerivAt x (hurwitzJordanCLM (x t)) t) → ‖x 0 - 0‖ < δ →
        (∀ t, 0 ≤ t → ‖x t - 0‖ ^ 2 ≤ ‖x 0 - 0‖ ^ 2 * Real.exp (-(μ / 2) * t)) ∧
          Tendsto x atTop (𝓝 0) := by
  rintro ⟨μ, hμ, δ, hδ, h⟩
  have hd := section_B_4_unit_constant_dissipative hurwitzJordanCLM (c := μ / 2) hδ
    (fun x hx hx0 t ht => by
      have := (h x hx (by simpa using hx0)).1 t ht
      simpa using this) (WithLp.toLp 2 ![1, 1])
  have hin : inner ℝ (hurwitzJordanCLM (WithLp.toLp 2 ![1, 1])) (WithLp.toLp 2 ![1, 1]) = 2 := by
    rw [hurwitzJordanCLM, Matrix.toEuclideanCLM_toLp]
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    norm_num
  have hn : ‖(WithLp.toLp 2 ![(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
    norm_num
  rw [hin, hn] at hd
  nlinarith

/-- Acemoglu, Theorem 2.5, MS pp. 59–60, with an exponential rate: if `G(x*) = 0`, `G` is
differentiable at `x*` with `DG(x*) = A` and every eigenvalue of `A` has negative real part, there
are `δ > 0`, `C` and `λ > 0` such that every solution of `ẋ = G(x)` on `[0, ∞)` with
`‖x(0) - x*‖ < δ` satisfies `‖x(t) - x*‖ ≤ C ‖x(0) - x*‖ e^{-λt}` and converges to `x*`. -/
theorem theorem_2_5_exponential {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsHurwitzMatrix A)
    (G : (Fin n → ℝ) → Fin n → ℝ) (xs : Fin n → ℝ) (hG : HasFDerivAt G (matrixCLM A) xs)
    (hxs : G xs = 0) :
    ∃ δ > 0, ∃ C : ℝ, ∃ lam > 0, ∀ x : ℝ → Fin n → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) → ‖x 0 - xs‖ < δ →
        (∀ t, 0 ≤ t → ‖x t - xs‖ ≤ C * ‖x 0 - xs‖ * Real.exp (-lam * t)) ∧
          Tendsto x atTop (𝓝 xs) :=
  hurwitz_local_stability_exponential G (matrixCLM A) xs hG hxs (hurwitz_exp_norm_tendsto hA)

/-- Acemoglu, Theorem 2.5, MS pp. 59–60, exponential form with `A` the Jacobian matrix of `G` at
`x*` (`A ≡ DG(x*)`), `G` differentiable at `x*`. -/
theorem theorem_2_5_jacobian_exponential (G : (Fin n → ℝ) → Fin n → ℝ) (xs : Fin n → ℝ)
    (hG : DifferentiableAt ℝ G xs) (hxs : G xs = 0)
    (hA : IsHurwitzMatrix (LinearMap.toMatrix' (fderiv ℝ G xs : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ))) :
    ∃ δ > 0, ∃ C : ℝ, ∃ lam > 0, ∀ x : ℝ → Fin n → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) → ‖x 0 - xs‖ < δ →
        (∀ t, 0 ≤ t → ‖x t - xs‖ ≤ C * ‖x 0 - xs‖ * Real.exp (-lam * t)) ∧
          Tendsto x atTop (𝓝 xs) := by
  have e : matrixCLM (LinearMap.toMatrix' (fderiv ℝ G xs : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)) =
      fderiv ℝ G xs := by
    ext v i
    rw [matrixCLM_apply, LinearMap.toMatrix'_mulVec]
    rfl
  refine theorem_2_5_exponential hA G xs ?_ hxs
  rw [e]
  exact hG.hasFDerivAt

end HurwitzLocalStability

end Acemoglu.Solow

set_option linter.style.longLine false
#print axioms Acemoglu.Solow.definition_2_1
#print axioms Acemoglu.Solow.productionDx
#print axioms Acemoglu.Solow.productionDy
#print axioms Acemoglu.Solow.production_euler_at
#print axioms Acemoglu.Solow.production_dx_homogeneous_at
#print axioms Acemoglu.Solow.production_dy_homogeneous_at
#print axioms Acemoglu.Solow.production_dx_homogeneous
#print axioms Acemoglu.Solow.production_dy_homogeneous
#print axioms Acemoglu.Solow.theorem_2_1
#print axioms Acemoglu.Solow.theorem_2_1_instance
#print axioms Acemoglu.Solow.assumption_1
#print axioms Acemoglu.Solow.assumption_1.mk
#print axioms Acemoglu.Solow.assumption_1.nonneg
#print axioms Acemoglu.Solow.assumption_1.continuous
#print axioms Acemoglu.Solow.assumption_1.smooth
#print axioms Acemoglu.Solow.assumption_1.FK_pos
#print axioms Acemoglu.Solow.assumption_1.FL_pos
#print axioms Acemoglu.Solow.assumption_1.FKK_neg
#print axioms Acemoglu.Solow.assumption_1.FLL_neg
#print axioms Acemoglu.Solow.assumption_1.crs
#print axioms Acemoglu.Solow.assumption_2
#print axioms Acemoglu.Solow.assumption_2.mk
#print axioms Acemoglu.Solow.assumption_2.inada_K_zero
#print axioms Acemoglu.Solow.assumption_2.inada_K_top
#print axioms Acemoglu.Solow.assumption_2.inada_L_zero
#print axioms Acemoglu.Solow.assumption_2.inada_L_top
#print axioms Acemoglu.Solow.IntensiveTechnology
#print axioms Acemoglu.Solow.IntensiveTechnology.mk
#print axioms Acemoglu.Solow.IntensiveTechnology.continuous
#print axioms Acemoglu.Solow.IntensiveTechnology.zero_nonneg
#print axioms Acemoglu.Solow.IntensiveTechnology.differentiable
#print axioms Acemoglu.Solow.IntensiveTechnology.concave
#print axioms Acemoglu.Solow.IntensiveTechnology.marginal_positive
#print axioms Acemoglu.Solow.IntensiveTechnology.inada_zero
#print axioms Acemoglu.Solow.IntensiveTechnology.inada_top
#print axioms Acemoglu.Solow.IntensiveTechnology.of_technology
#print axioms Acemoglu.Solow.production_intensive_form
#print axioms Acemoglu.Solow.production_intensiveTechnology
#print axioms Acemoglu.Solow.production_technology
#print axioms Acemoglu.Solow.production_differentiableAt
#print axioms Acemoglu.Solow.equation_2_14
#print axioms Acemoglu.Solow.equation_2_5_2_6
#print axioms Acemoglu.Solow.proposition_2_1
#print axioms Acemoglu.Solow.proposition_2_1_prices
#print axioms Acemoglu.Solow.productionCobbDouglas
#print axioms Acemoglu.Solow.production_cobbDouglas_hasDerivAt_K
#print axioms Acemoglu.Solow.production_cobbDouglas_hasDerivAt_L
#print axioms Acemoglu.Solow.production_cobbDouglas_deriv_K
#print axioms Acemoglu.Solow.example_2_1_assumption_1
#print axioms Acemoglu.Solow.example_2_1_assumption_2
#print axioms Acemoglu.Solow.example_2_1_intensive
#print axioms Acemoglu.Solow.example_2_1_prices
#print axioms Acemoglu.Solow.example_2_1_A_zero
#print axioms Acemoglu.Solow.production_perspective_concave
#print axioms Acemoglu.Solow.exercise_2_1
#print axioms Acemoglu.Solow.discreteSolowMap
#print axioms Acemoglu.Solow.discreteSolowMap_eq_next
#print axioms Acemoglu.Solow.discreteSolowMap_eq_self_iff
#print axioms Acemoglu.Solow.WeakIntensiveTechnology
#print axioms Acemoglu.Solow.WeakIntensiveTechnology.mk
#print axioms Acemoglu.Solow.WeakIntensiveTechnology.continuous
#print axioms Acemoglu.Solow.WeakIntensiveTechnology.zero_nonneg
#print axioms Acemoglu.Solow.WeakIntensiveTechnology.differentiable
#print axioms Acemoglu.Solow.WeakIntensiveTechnology.concave
#print axioms Acemoglu.Solow.WeakIntensiveTechnology.inada_zero
#print axioms Acemoglu.Solow.WeakIntensiveTechnology.inada_top
#print axioms Acemoglu.Solow.IntensiveTechnology.toWeak
#print axioms Acemoglu.Solow.WeakIntensiveTechnology.deriv_antitone
#print axioms Acemoglu.Solow.WeakIntensiveTechnology.deriv_nonneg
#print axioms Acemoglu.Solow.WeakIntensiveTechnology.zero_le_wage
#print axioms Acemoglu.Solow.WeakIntensiveTechnology.wage_pos
#print axioms Acemoglu.Solow.WeakIntensiveTechnology.average_strictAnti
#print axioms Acemoglu.Solow.discreteSolow_existsUnique_steady
#print axioms Acemoglu.Solow.equation_2_11
#print axioms Acemoglu.Solow.equation_2_11_nonneg
#print axioms Acemoglu.Solow.equation_2_16
#print axioms Acemoglu.Solow.definition_2_2
#print axioms Acemoglu.Solow.definition_2_2.mk
#print axioms Acemoglu.Solow.definition_2_2.initial
#print axioms Acemoglu.Solow.definition_2_2.capital
#print axioms Acemoglu.Solow.definition_2_2.output
#print axioms Acemoglu.Solow.definition_2_2.consumption
#print axioms Acemoglu.Solow.definition_2_2.wage
#print axioms Acemoglu.Solow.definition_2_2.rental
#print axioms Acemoglu.Solow.discreteSolowCapital
#print axioms Acemoglu.Solow.definition_2_2_exists
#print axioms Acemoglu.Solow.definition_2_3
#print axioms Acemoglu.Solow.definition_2_3_iff
#print axioms Acemoglu.Solow.proposition_2_2
#print axioms Acemoglu.Solow.proposition_2_2_zero
#print axioms Acemoglu.Solow.proposition_2_2_limits
#print axioms Acemoglu.Solow.proposition_2_2_f0_pos
#print axioms Acemoglu.Solow.proposition_2_2_technology
#print axioms Acemoglu.Solow.equation_2_20
#print axioms Acemoglu.Solow.proposition_2_3_steady
#print axioms Acemoglu.Solow.proposition_2_3
#print axioms Acemoglu.Solow.proposition_2_3_saving
#print axioms Acemoglu.Solow.proposition_2_3_printed_ne
#print axioms Acemoglu.Solow.proposition_2_3_printed_false
#print axioms Acemoglu.Solow.equation_2_21
#print axioms Acemoglu.Solow.proposition_2_4
#print axioms Acemoglu.Solow.definition_2_4_local
#print axioms Acemoglu.Solow.definition_2_4_global
#print axioms Acemoglu.Solow.definition_2_4_global_local
#print axioms Acemoglu.Solow.stability_solution_eq_iterate
#print axioms Acemoglu.Solow.stability_linear_deviation
#print axioms Acemoglu.Solow.stability_fixed_vector_zero
#print axioms Acemoglu.Solow.theorem_2_2
#print axioms Acemoglu.Solow.theorem_2_2_converse
#print axioms Acemoglu.Solow.stability_exists_pow_contract
#print axioms Acemoglu.Solow.stability_local_of_pow_contract
#print axioms Acemoglu.Solow.stability_pow_apply_eq_mulVec
#print axioms Acemoglu.Solow.theorem_2_3_rate
#print axioms Acemoglu.Solow.theorem_2_3
#print axioms Acemoglu.Solow.theorem_2_3_contDiff
#print axioms Acemoglu.Solow.corollary_2_1_linear
#print axioms Acemoglu.Solow.corollary_2_1_local
#print axioms Acemoglu.Solow.stability_global_of_dist_lt
#print axioms Acemoglu.Solow.corollary_2_1_global
#print axioms Acemoglu.Solow.stabilityGapMap
#print axioms Acemoglu.Solow.corollary_2_1_printed_proof_gap
#print axioms Acemoglu.Solow.equation_2_28
#print axioms Acemoglu.Solow.IntensiveTechnology.strictMonoOn
#print axioms Acemoglu.Solow.WeakIntensiveTechnology.monotoneOn
#print axioms Acemoglu.Solow.discreteSolowMap_continuousOn
#print axioms Acemoglu.Solow.discreteSolow_below
#print axioms Acemoglu.Solow.discreteSolow_above
#print axioms Acemoglu.Solow.proposition_2_5
#print axioms Acemoglu.Solow.proposition_2_5_local
#print axioms Acemoglu.Solow.proposition_2_5_f0_pos
#print axioms Acemoglu.Solow.proposition_2_5_technology
#print axioms Acemoglu.Solow.solowDynamics_rpow_neg_seven
#print axioms Acemoglu.Solow.solowDynamics_rpow_four
#print axioms Acemoglu.Solow.proposition_2_5_proof_printed_false
#print axioms Acemoglu.Solow.proposition_2_5_printed_false
#print axioms Acemoglu.Solow.IntensiveTechnology.wage_strictMono
#print axioms Acemoglu.Solow.proposition_2_6
#print axioms Acemoglu.Solow.exercise_2_7
#print axioms Acemoglu.Solow.proposition_2_6_technology
#print axioms Acemoglu.Solow.exercise_2_6_concave
#print axioms Acemoglu.Solow.exercise_2_6_prop_2_2
#print axioms Acemoglu.Solow.discreteSolow_weak_orbit
#print axioms Acemoglu.Solow.exercise_2_6_prop_2_5
#print axioms Acemoglu.Solow.WeakIntensiveTechnology.wage_monotoneOn
#print axioms Acemoglu.Solow.exercise_2_6_prop_2_6
#print axioms Acemoglu.Solow.scalarStab_antitoneOn
#print axioms Acemoglu.Solow.scalarStab_monotoneOn
#print axioms Acemoglu.Solow.scalarStab_sq_hasDerivAt
#print axioms Acemoglu.Solow.theorem_2_6_on
#print axioms Acemoglu.Solow.theorem_2_6
#print axioms Acemoglu.Solow.corollary_2_2_linear
#print axioms Acemoglu.Solow.corollary_2_2_nonlinear
#print axioms Acemoglu.Solow.exercise_2_8
#print axioms Acemoglu.Solow.IsHurwitzMatrix
#print axioms Acemoglu.Solow.hurwitzCLMc
#print axioms Acemoglu.Solow.hurwitzCLMc_apply
#print axioms Acemoglu.Solow.hurwitz_smul_eq
#print axioms Acemoglu.Solow.hurwitz_algebraMap_mul_apply
#print axioms Acemoglu.Solow.hurwitz_pow_apply
#print axioms Acemoglu.Solow.hurwitz_pow_mul_exp_tendsto
#print axioms Acemoglu.Solow.hurwitz_exp_apply_eq_sum
#print axioms Acemoglu.Solow.hurwitz_genEigen_tendsto
#print axioms Acemoglu.Solow.hurwitz_complex_tendsto
#print axioms Acemoglu.Solow.hurwitzComplexify
#print axioms Acemoglu.Solow.hurwitzComplexify_apply
#print axioms Acemoglu.Solow.hurwitz_exp_apply_tendsto
#print axioms Acemoglu.Solow.hurwitz_opNorm_le_sum
#print axioms Acemoglu.Solow.hurwitz_exp_norm_tendsto
#print axioms Acemoglu.Solow.hurwitz_solution_eq_exp
#print axioms Acemoglu.Solow.theorem_2_4_steady_state
#print axioms Acemoglu.Solow.theorem_2_4
#print axioms Acemoglu.Solow.hurwitz_step_growth
#print axioms Acemoglu.Solow.hurwitz_step_contract
#print axioms Acemoglu.Solow.hurwitz_local_stability
#print axioms Acemoglu.Solow.theorem_2_5_bound
#print axioms Acemoglu.Solow.theorem_2_5
#print axioms Acemoglu.Solow.theorem_2_5_jacobian
#print axioms Acemoglu.Solow.hurwitz_neg_one
#print axioms Acemoglu.Solow.hurwitz_jordan_block
#print axioms Acemoglu.Solow.hurwitz_jordan_block_not_dissipative
#print axioms Acemoglu.Solow.equation_2_31
#print axioms Acemoglu.Solow.section_2_4_growth_rate
#print axioms Acemoglu.Solow.equation_2_32
#print axioms Acemoglu.Solow.definition_2_5
#print axioms Acemoglu.Solow.definition_2_5_instance
#print axioms Acemoglu.Solow.equation_2_33
#print axioms Acemoglu.Solow.proposition_2_7
#print axioms Acemoglu.Solow.exercise_2_3
#print axioms Acemoglu.Solow.ctSolow_comb
#print axioms Acemoglu.Solow.ctSolow_sign_of_f0_pos
#print axioms Acemoglu.Solow.proposition_2_7_f0_pos
#print axioms Acemoglu.Solow.ctSolow_f0_pos_instance
#print axioms Acemoglu.Solow.proposition_2_8
#print axioms Acemoglu.Solow.proposition_2_8_steady
#print axioms Acemoglu.Solow.exercise_2_4
#print axioms Acemoglu.Solow.theorem_2_6_needs_restriction
#print axioms Acemoglu.Solow.proposition_2_9
#print axioms Acemoglu.Solow.proposition_2_9_via_theorem_2_6
#print axioms Acemoglu.Solow.proposition_2_9_f0_pos
#print axioms Acemoglu.Solow.ctSolow_linear_solution
#print axioms Acemoglu.Solow.proposition_2_10
#print axioms Acemoglu.Solow.proposition_2_10_solution
#print axioms Acemoglu.Solow.exercise_2_15
#print axioms Acemoglu.Solow.exercise_2_11
#print axioms Acemoglu.Solow.exercise_2_14_4
#print axioms Acemoglu.Solow.exercise_2_14_4_solow
#print axioms Acemoglu.Solow.example_2_2_steady_state
#print axioms Acemoglu.Solow.example_2_2_steady_state_eq
#print axioms Acemoglu.Solow.example_2_2_comparative
#print axioms Acemoglu.Solow.example_2_2
#print axioms Acemoglu.Solow.example_2_2_solution
#print axioms Acemoglu.Solow.example_2_2_printed_false
#print axioms Acemoglu.Solow.example_2_2_alpha
#print axioms Acemoglu.Solow.example_2_2_alpha_printed_false
#print axioms Acemoglu.Solow.example_2_2_gap
#print axioms Acemoglu.Solow.example_2_2_shares
#print axioms Acemoglu.Solow.equation_2_36
#print axioms Acemoglu.Solow.equation_2_36_power
#print axioms Acemoglu.Solow.cobbDouglas_hasDerivAt_K
#print axioms Acemoglu.Solow.cobbDouglas_hasDerivAt_L
#print axioms Acemoglu.Solow.equation_2_36_cobbDouglas
#print axioms Acemoglu.Solow.cesProduction
#print axioms Acemoglu.Solow.ces_exponent_inv
#print axioms Acemoglu.Solow.ces_inner_pos
#print axioms Acemoglu.Solow.ces_hasDerivAt_K
#print axioms Acemoglu.Solow.ces_hasDerivAt_L
#print axioms Acemoglu.Solow.example_2_3_sigma
#print axioms Acemoglu.Solow.cesMean
#print axioms Acemoglu.Solow.cesProduction_eq_cesMean
#print axioms Acemoglu.Solow.cesMean_tendsto_zero
#print axioms Acemoglu.Solow.example_2_3_limit_one
#print axioms Acemoglu.Solow.example_2_3_limit_top
#print axioms Acemoglu.Solow.cesMean_tendsto_atBot
#print axioms Acemoglu.Solow.example_2_3_limit_zero
#print axioms Acemoglu.Solow.example_2_3_leontief_printed_false
#print axioms Acemoglu.Solow.exercise_2_9
#print axioms Acemoglu.Solow.ces_mp_bound
#print axioms Acemoglu.Solow.ces_rq
#print axioms Acemoglu.Solow.exercise_2_16_1
#print axioms Acemoglu.Solow.exercise_2_16_3
#print axioms Acemoglu.Solow.exercise_2_16_4
#print axioms Acemoglu.Solow.acmsSolution
#print axioms Acemoglu.Solow.acmsDeriv
#print axioms Acemoglu.Solow.exercise_2_17
#print axioms Acemoglu.Solow.exercise_2_17_printed_false
#print axioms Acemoglu.Solow.scalarStab_repelling
#print axioms Acemoglu.Solow.exercise22F
#print axioms Acemoglu.Solow.exercise22F_hasDerivAt
#print axioms Acemoglu.Solow.exercise22F_deriv_hasDerivAt
#print axioms Acemoglu.Solow.exercise_2_2_1
#print axioms Acemoglu.Solow.exercise22Steady
#print axioms Acemoglu.Solow.exercise_2_2_2_printed_false
#print axioms Acemoglu.Solow.exercise22G
#print axioms Acemoglu.Solow.exercise22G_hasDerivAt
#print axioms Acemoglu.Solow.exercise22G_continuous
#print axioms Acemoglu.Solow.exercise_2_2_2
#print axioms Acemoglu.Solow.exercise214Map
#print axioms Acemoglu.Solow.exercise_2_14_1
#print axioms Acemoglu.Solow.exercise_2_14_2_printed_false
#print axioms Acemoglu.Solow.exercise_2_14_2
#print axioms Acemoglu.Solow.exercise214Phi
#print axioms Acemoglu.Solow.exercise_2_14_3
#print axioms Acemoglu.Solow.theorem_2_6_discrete_false
#print axioms Acemoglu.Solow.IsGeneralNeutral
#print axioms Acemoglu.Solow.IsHicksNeutral
#print axioms Acemoglu.Solow.IsSolowNeutral
#print axioms Acemoglu.Solow.IsHarrodNeutral
#print axioms Acemoglu.Solow.equation_2_40_nests_hicks
#print axioms Acemoglu.Solow.equation_2_40_nests_solow
#print axioms Acemoglu.Solow.equation_2_40_nests_harrod
#print axioms Acemoglu.Solow.uzawaTechnology
#print axioms Acemoglu.Solow.uzawa_technology_pos
#print axioms Acemoglu.Solow.uzawa_technology_hasDerivAt
#print axioms Acemoglu.Solow.uzawa_exp_of_growth
#print axioms Acemoglu.Solow.UzawaPath
#print axioms Acemoglu.Solow.uzawa_investment_eq
#print axioms Acemoglu.Solow.theorem_2_7
#print axioms Acemoglu.Solow.theorem_2_7_printed_part1
#print axioms Acemoglu.Solow.theorem_2_7_printed_false
#print axioms Acemoglu.Solow.theorem_2_7_consumption_rate_printed_false
#print axioms Acemoglu.Solow.corollary_2_3
#print axioms Acemoglu.Solow.neutral_cobbDouglas_harrod_representation
#print axioms Acemoglu.Solow.neutral_cobbDouglas_technology_growth
#print axioms Acemoglu.Solow.uzawaCapitalShare
#print axioms Acemoglu.Solow.uzawaLabourShare
#print axioms Acemoglu.Solow.uzawa_deriv_fst_homogeneous
#print axioms Acemoglu.Solow.uzawa_deriv_snd_homogeneous
#print axioms Acemoglu.Solow.corollary_2_4
#print axioms Acemoglu.Solow.corollary_2_4_tendsto
#print axioms Acemoglu.Solow.uzawaShareExampleF
#print axioms Acemoglu.Solow.uzawaShareExampleTech
#print axioms Acemoglu.Solow.uzawa_shareExample_capitalShare
#print axioms Acemoglu.Solow.uzawaPath_shareExample
#print axioms Acemoglu.Solow.corollary_2_4_printed_false
#print axioms Acemoglu.Solow.harrodSolow_effectiveLabour_hasDerivAt
#print axioms Acemoglu.Solow.equation_2_44
#print axioms Acemoglu.Solow.equation_2_45
#print axioms Acemoglu.Solow.equation_2_46
#print axioms Acemoglu.Solow.proposition_2_11
#print axioms Acemoglu.Solow.proposition_2_11_balanced_growth
#print axioms Acemoglu.Solow.proposition_2_11_unique_bgp
#print axioms Acemoglu.Solow.bgpCapital
#print axioms Acemoglu.Solow.bgpOutput
#print axioms Acemoglu.Solow.harrodSolow_capital_hasDerivAt_delta
#print axioms Acemoglu.Solow.harrodSolow_capital_hasDerivAt_n
#print axioms Acemoglu.Solow.proposition_2_12_capital
#print axioms Acemoglu.Solow.proposition_2_12_output
#print axioms Acemoglu.Solow.exercise_2_18
#print axioms Acemoglu.Solow.proposition_2_13
#print axioms Acemoglu.Solow.exercise_2_19
#print axioms Acemoglu.Solow.compDyn_rise_from_below
#print axioms Acemoglu.Solow.compDyn_fall_from_above
#print axioms Acemoglu.Solow.comparativeDynamics_saving_increase
#print axioms Acemoglu.Solow.comparativeDynamics_dilution_decrease
#print axioms Acemoglu.Solow.comparativeDynamics_depreciation_decrease
#print axioms Acemoglu.Solow.comparativeDynamics_population_decrease
#print axioms Acemoglu.Solow.comparativeDynamics_temporary_saving_increase
#print axioms Acemoglu.Solow.govInvestmentRate
#print axioms Acemoglu.Solow.exercise_2_5_notation_clash
#print axioms Acemoglu.Solow.exercise_2_5_resource_printed_false
#print axioms Acemoglu.Solow.exercise_2_5_2
#print axioms Acemoglu.Solow.exercise_2_5_2_full_crowding_out
#print axioms Acemoglu.Solow.exercise_2_5_3
#print axioms Acemoglu.Solow.exercise_2_5_3_converse
#print axioms Acemoglu.Solow.techEx_power_of_orbit
#print axioms Acemoglu.Solow.techEx_cobbDouglas_intensive
#print axioms Acemoglu.Solow.techEx_saving_eq
#print axioms Acemoglu.Solow.exercise_2_12_1
#print axioms Acemoglu.Solow.exercise_2_12_1_growth
#print axioms Acemoglu.Solow.exercise_2_12_2
#print axioms Acemoglu.Solow.exercise_2_13_wage_strictMono
#print axioms Acemoglu.Solow.exercise_2_13_1
#print axioms Acemoglu.Solow.exercise_2_13_1_reach
#print axioms Acemoglu.Solow.exercise_2_13_2
#print axioms Acemoglu.Solow.exercise_2_20_1
#print axioms Acemoglu.Solow.investSpecificLabour
#print axioms Acemoglu.Solow.techEx_investSpecific_labour_rpow
#print axioms Acemoglu.Solow.techEx_investSpecific_output
#print axioms Acemoglu.Solow.exercise_2_20_2
#print axioms Acemoglu.Solow.exercise_2_20_3
#print axioms Acemoglu.Solow.landEx_exp_tendsto_zero
#print axioms Acemoglu.Solow.landEx_exp_tendsto_atTop
#print axioms Acemoglu.Solow.landEx_output_per_worker
#print axioms Acemoglu.Solow.exercise_2_10_1
#print axioms Acemoglu.Solow.exercise_2_10_factor_prices
#print axioms Acemoglu.Solow.exercise_2_10_2
#print axioms Acemoglu.Solow.hurwitzExp_half_pow_floor_le
#print axioms Acemoglu.Solow.hurwitzExp_tendsto_of_bound
#print axioms Acemoglu.Solow.hurwitz_local_stability_exponential
#print axioms Acemoglu.Solow.section_B_4_local_stability_hurwitz
#print axioms Acemoglu.Solow.hurwitzExp_euclidean_tendsto
#print axioms Acemoglu.Solow.section_B_4_local_stability_hurwitz_matrix
#print axioms Acemoglu.Solow.hurwitzJordanCLM
#print axioms Acemoglu.Solow.section_B_4_local_stability_hurwitz_jordan
#print axioms Acemoglu.Solow.section_B_4_unit_constant_dissipative
#print axioms Acemoglu.Solow.section_B_4_unit_constant_fails_jordan
#print axioms Acemoglu.Solow.theorem_2_5_exponential
#print axioms Acemoglu.Solow.theorem_2_5_jacobian_exponential
