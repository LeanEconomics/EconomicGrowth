/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Solow1956.Growth.GeneralSolowExamples
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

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
