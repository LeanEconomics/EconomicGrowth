/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluTechnologyDiffusion.BenchmarkDiffusionRamsey
import AcemogluOptimalControl.LyapunovPerron

/-! # The saddle path of the non-autonomous diffusion Ramsey system, local part (Prop 18.3)

Acemoglu, *Introduction to Modern Economic Growth*, Proposition 18.3, MS pp. 709–710,
Exercise 18.8 (2), p. 745, Exercise 18.9 (3), p. 746.

The normalised system `k̇ = f(k) − c − (n + gⱼ(t) + δ)k`, `ċ/c = (f'(k) − δ − ρ)/θ − gⱼ(t)` is
non-autonomous through `gⱼ(t) = σ(1/a(t) − 1) + λ`. Since `a(t) − a* = (a(0) − a*)e^{−βt}`,
`β = σ + g − λ`, the perturbation `gⱼ(t) − g` is a smooth function `φ(q)` of
`q(t) = e^{−βt/2}` with `φ(0) = φ'(0) = 0` (`dslPhi`). So in deviations `x = k − k*`,
`y = c − c*` the triple `(q, x, y)` solves an **autonomous** system with linear part
`diag(−β/2) ⊕ [[d, −1], [b, 0]]` (`d = ρ − n − (1 − θ)g`, `b = c* f''(k*)/θ < 0`): a hyperbolic
point with a two-dimensional stable manifold, which is a graph over `(q, x)`.

* `dsl_exp_diagonal`, `dsl_dichotomy`: the exponential dichotomy of a diagonal `3 × 3` matrix,
  with coordinate projections and `K = 1`.
* `dslSmallLip`, `dslLocLip` and their calculus (`dsl_small1`, `dslSmallLip_mul`, ...):
  Lipschitz near the origin with an arbitrarily small (resp. some) constant.
* `dsl_planar_local`: asymptotically autonomous planar saddle, local stable manifold, from
  OptimalControl's `lyapunovPerron_stable` (in eigen-coordinates, with the nonlinearity clamped
  to a small box) and the intermediate value theorem along the stable directions.
* `diffusionSaddleStatement_local`: **the local saddle path of Proposition 18.3 for the
  country's own `gⱼ(·)`**: for `T ≥ T₀` and `|k(T) − k*| ≤ η`, a solution on `[T, ∞)`
  converging to `(k*, c*)` (`diffusionSaddleLocalStatement`). Needs `f''(k*) < 0` (the book's
  Assumption 1; not part of `CassPrimitives`), no condition on `a(0)`.
* `proposition_18_3_local` (= Exercise 18.8 (2), local), `exercise_18_9_3_local`;
  non-vacuity: `dsl_cobbDouglas_second_neg`, `proposition_18_3_local_instance`.

Not proved: the global statement `diffusionSaddleStatement` (from every `k(0) > 0` at date 0),
which needs a shooting argument with global continuation and continuous dependence for the
non-autonomous planar system.
-/

namespace Acemoglu.TechnologyDiffusion

open Set Filter Topology NormedSpace Matrix
open Acemoglu.DifferentialEquations Acemoglu.OptimalControl RamseyCassKoopmans AKMM.ContinuousTime
open scoped NNReal

section DiffusionSaddleLocal

/-- The exponential of a diagonal matrix acting on `ℝ³` is the diagonal of scalar
exponentials (both sides solve `ẋ = Lx`, `x(0) = v`). -/
theorem dsl_exp_diagonal (d : Fin 3 → ℝ) (t : ℝ) (v : Fin 3 → ℝ) :
    exp (t • matrixCLM (Matrix.diagonal d)) v = fun i => Real.exp (d i * t) * v i := by
  set L := matrixCLM (Matrix.diagonal d)
  have hL : ∀ w : Fin 3 → ℝ, L w = fun i => d i * w i := fun w => by
    funext i
    change (Matrix.diagonal d *ᵥ w) i = _
    rw [Matrix.mulVec_diagonal]
  have hf : ∀ s : ℝ, HasDerivAt (fun s => exp (s • L) v) (L (exp (s • L) v)) s := fun s =>
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) L s).clm_apply (hasDerivAt_const s v)
      |>.congr_deriv (by simp)
  have hg : ∀ s : ℝ, HasDerivAt (fun s => fun i => Real.exp (d i * s) * v i)
      (L (fun i => Real.exp (d i * s) * v i)) s := fun s => by
    rw [hL]
    refine hasDerivAt_pi.2 fun i => ?_
    have := (((hasDerivAt_id s).const_mul (d i)).exp).mul_const (v i)
    refine this.congr_deriv ?_
    simp only [id]
    ring
  have := ODE_solution_unique_univ (v := fun _ => L) (s := fun _ => univ) (K := ‖L‖₊)
    (f := fun s => exp (s • L) v) (g := fun s => fun i => Real.exp (d i * s) * v i) (t₀ := 0)
    (fun _ => L.lipschitzWith.lipschitzOnWith) (fun s => ⟨hf s, trivial⟩)
    (fun s => ⟨hg s, trivial⟩) (by
      simp only [zero_smul, NormedSpace.exp_zero, mul_zero, Real.exp_zero, one_mul]
      rfl)
  exact congrFun this t

theorem dsl_diag_apply (d v : Fin 3 → ℝ) :
    matrixCLM (Matrix.diagonal d) v = fun i => d i * v i := by
  funext i
  change (Matrix.diagonal d *ᵥ v) i = _
  rw [Matrix.mulVec_diagonal]

/-- A scalar bound `|c| ≤ B` on one coordinate, in the sup norm of `ℝ³`. -/
theorem dsl_coord_bound {c B : ℝ} (hc : |c| ≤ B) (v : Fin 3 → ℝ) (i : Fin 3) :
    ‖c * v i‖ ≤ B * ‖v‖ := by
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul hc (norm_le_pi_norm v i) (norm_nonneg _) ((abs_nonneg c).trans hc)

/-- The exponential dichotomy of `diag(l₀, l₁, l₂)` with `l₀, l₁ ≤ −α < 0 < α ≤ l₂`, with the
coordinate projections `P_s = diag(1, 1, 0)`, `P_u = diag(0, 0, 1)` and constant `K = 1`. -/
theorem dsl_dichotomy {l0 l1 l2 α : ℝ} (h0 : l0 ≤ -α) (h1 : l1 ≤ -α) (h2 : α ≤ l2) :
    let L := matrixCLM (Matrix.diagonal ![l0, l1, l2])
    let Ps := matrixCLM (Matrix.diagonal ![(1 : ℝ), 1, 0])
    let Pu := matrixCLM (Matrix.diagonal ![(0 : ℝ), 0, 1])
    (∀ v, Ps v + Pu v = v) ∧ (∀ v, Ps (Ps v) = Ps v) ∧ (∀ v, Pu (Pu v) = Pu v) ∧
    (∀ (t : ℝ) v, Pu (exp (t • L) v) = exp (t • L) (Pu v)) ∧
    (∀ τ, 0 ≤ τ → ∀ v, ‖exp (τ • L) (Ps v)‖ ≤ 1 * Real.exp (-α * τ) * ‖v‖) ∧
    (∀ τ, 0 ≤ τ → ∀ v, ‖exp ((-τ) • L) (Pu v)‖ ≤ 1 * Real.exp (-α * τ) * ‖v‖) := by
  intro L Ps Pu
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_, fun t v => ?_, fun τ hτ v => ?_,
    fun τ hτ v => ?_⟩
  · simp only [Ps, Pu, dsl_diag_apply]
    funext i
    fin_cases i <;> simp
  · simp only [Ps, dsl_diag_apply]
    funext i
    fin_cases i <;> simp
  · simp only [Pu, dsl_diag_apply]
    funext i
    fin_cases i <;> simp
  · simp only [L, Pu, dsl_diag_apply, dsl_exp_diagonal]
    funext i
    fin_cases i <;> simp
  · simp only [L, Ps, dsl_diag_apply, dsl_exp_diagonal]
    have hE : ∀ l, l ≤ -α → |Real.exp (l * τ)| ≤ Real.exp (-α * τ) := fun l hl => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (by nlinarith)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [one_mul]
    fin_cases i
    · simpa [mul_one] using dsl_coord_bound (hE l0 h0) v 0
    · simpa [mul_one] using dsl_coord_bound (hE l1 h1) v 1
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, mul_zero, zero_mul, norm_zero]
      positivity
  · simp only [L, Pu, dsl_diag_apply, dsl_exp_diagonal]
    have hE : |Real.exp (l2 * -τ)| ≤ Real.exp (-α * τ) := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (by nlinarith)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [one_mul]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, mul_zero, zero_mul,
        norm_zero]
      positivity
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero,
        zero_mul, norm_zero]
      positivity
    · simpa [mul_one] using dsl_coord_bound hE v 2

/-- Uniqueness for `q̇ = cq` forward in time: `q(t) = q(0)e^{ct}` for `t ≥ 0`. -/
theorem dsl_linear_unique {q : ℝ → ℝ} {c : ℝ} (hq : ∀ t, 0 ≤ t → HasDerivAt q (c * q t) t)
    {t : ℝ} (ht : 0 ≤ t) : q t = q 0 * Real.exp (c * t) := by
  set F := fun s => q s * Real.exp (-(c * s))
  have hF : ∀ s, 0 ≤ s → HasDerivAt F 0 s := fun s hs => by
    have := (hq s hs).mul ((((hasDerivAt_id s).const_mul c).neg).exp)
    refine this.congr_deriv ?_
    simp only [id]
    ring
  have hc := constant_of_has_deriv_right_zero (f := F) (a := 0) (b := t)
    (fun s hs => (hF s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hF s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simp only [F, mul_zero, neg_zero, Real.exp_zero, mul_one] at hc
  rw [← hc, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- `F(q, x, y)` is Lipschitz near the origin with an arbitrarily small constant (on a small
enough box `|q|, |x|, |y| ≤ R`, sup distance). -/
def dslSmallLip (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ε, 0 < ε → ∃ R, 0 < R ∧ ∀ q x y q' x' y' : ℝ, |q| ≤ R → |x| ≤ R → |y| ≤ R → |q'| ≤ R →
    |x'| ≤ R → |y'| ≤ R →
    |F q x y - F q' x' y'| ≤ ε * max (max |q - q'| |x - x'|) |y - y'|

/-- `F(q, x, y)` is Lipschitz on some box around the origin. -/
def dslLocLip (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ M R, 0 ≤ M ∧ 0 < R ∧ ∀ q x y q' x' y' : ℝ, |q| ≤ R → |x| ≤ R → |y| ≤ R → |q'| ≤ R →
    |x'| ≤ R → |y'| ≤ R →
    |F q x y - F q' x' y'| ≤ M * max (max |q - q'| |x - x'|) |y - y'|


/-- Eigen-coordinates of the planar saddle: `x = s + w/4`. -/
noncomputable def dslX (z : Fin 3 → ℝ) : ℝ := z 1 + z 2 / 4

/-- Eigen-coordinates of the planar saddle: `y = νs − μw/4`. -/
noncomputable def dslY (μ ν : ℝ) (z : Fin 3 → ℝ) : ℝ := ν * z 1 - μ * z 2 / 4

/-- The nonlinearity `(0, N_s, N_w)` in eigen-coordinates `z = (q, s, w)`. -/
noncomputable def dslN (F1 F2 : ℝ → ℝ → ℝ → ℝ) (μ ν : ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, (μ * F1 (z 0) (dslX z) (dslY μ ν z) + F2 (z 0) (dslX z) (dslY μ ν z)) / (μ + ν),
    4 * (ν * F1 (z 0) (dslX z) (dslY μ ν z) - F2 (z 0) (dslX z) (dslY μ ν z)) / (μ + ν)]

theorem dsl_comp_le (z : Fin 3 → ℝ) (i : Fin 3) : |z i| ≤ ‖z‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm z i

theorem dsl_coords_le {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (z : Fin 3 → ℝ) :
    |z 0| ≤ (2 + μ + ν) * ‖z‖ ∧ |dslX z| ≤ (2 + μ + ν) * ‖z‖ ∧
      |dslY μ ν z| ≤ (2 + μ + ν) * ‖z‖ := by
  have a0 := dsl_comp_le z 0
  have a1 := dsl_comp_le z 1
  have a2 := dsl_comp_le z 2
  have hz := norm_nonneg z
  refine ⟨by nlinarith, ?_, ?_⟩
  · unfold dslX
    calc |z 1 + z 2 / 4| ≤ |z 1| + |z 2 / 4| := abs_add_le _ _
      _ = |z 1| + |z 2| / 4 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ ≤ (2 + μ + ν) * ‖z‖ := by nlinarith
  · unfold dslY
    calc |ν * z 1 - μ * z 2 / 4| ≤ |ν * z 1| + |μ * z 2 / 4| := abs_sub _ _
      _ = ν * |z 1| + μ * |z 2| / 4 := by
          rw [abs_mul, abs_div, abs_mul, abs_of_pos hν, abs_of_pos hμ,
            abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ ≤ (2 + μ + ν) * ‖z‖ := by nlinarith [mul_le_mul_of_nonneg_left a1 hν.le,
          mul_le_mul_of_nonneg_left a2 hμ.le]

theorem dsl_combo {u v E p S : ℝ} (hS : 0 < S) (hp : 0 ≤ p) (hpm : p ≤ S) (hu : |u| ≤ E)
    (hv : |v| ≤ E) :
    |(p * u + v) / S| ≤ 4 * (S + 1) / S * E ∧ |4 * (p * u - v) / S| ≤ 4 * (S + 1) / S * E := by
  have hE : 0 ≤ E := (abs_nonneg u).trans hu
  have hpu : |p * u| ≤ S * E := by
    rw [abs_mul, abs_of_nonneg hp]
    exact mul_le_mul hpm hu (abs_nonneg _) hS.le
  have k1 : |p * u + v| ≤ (S + 1) * E := by
    have := abs_add_le (p * u) v
    nlinarith
  have k2 : |p * u - v| ≤ (S + 1) * E := by
    have := abs_sub (p * u) v
    nlinarith
  have e : 4 * (S + 1) / S * E = 4 * ((S + 1) * E) / S := by ring
  rw [e]
  constructor
  · rw [abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right (by nlinarith) hS.le
  · rw [abs_div, abs_of_pos hS, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact div_le_div_of_nonneg_right (by nlinarith) hS.le

/-- The nonlinearity `dslN` is Lipschitz with constant `C₃ε₀C₁` on the box where the coordinates
`(q, x, y)` stay within `R`, if `F₁, F₂` are `ε₀`-Lipschitz on the `R`-box. -/
theorem dsl_N_lipschitz {F1 F2 : ℝ → ℝ → ℝ → ℝ} {μ ν ε0 R : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (hε0 : 0 ≤ ε0)
    (hF1 : ∀ q x y q' x' y' : ℝ, |q| ≤ R → |x| ≤ R → |y| ≤ R → |q'| ≤ R → |x'| ≤ R →
      |y'| ≤ R → |F1 q x y - F1 q' x' y'| ≤ ε0 * max (max |q - q'| |x - x'|) |y - y'|)
    (hF2 : ∀ q x y q' x' y' : ℝ, |q| ≤ R → |x| ≤ R → |y| ≤ R → |q'| ≤ R → |x'| ≤ R →
      |y'| ≤ R → |F2 q x y - F2 q' x' y'| ≤ ε0 * max (max |q - q'| |x - x'|) |y - y'|)
    {z z' : Fin 3 → ℝ} (hz : (2 + μ + ν) * ‖z‖ ≤ R) (hz' : (2 + μ + ν) * ‖z'‖ ≤ R) :
    ‖dslN F1 F2 μ ν z - dslN F1 F2 μ ν z'‖ ≤
      4 * (μ + ν + 1) / (μ + ν) * (ε0 * ((2 + μ + ν) * ‖z - z'‖)) := by
  obtain ⟨a0, a1, a2⟩ := dsl_coords_le hμ hν z
  obtain ⟨b0, b1, b2⟩ := dsl_coords_le hμ hν z'
  obtain ⟨d0, d1, d2⟩ := dsl_coords_le hμ hν (z - z')
  have eX : dslX z - dslX z' = dslX (z - z') := by simp only [dslX, Pi.sub_apply]; ring
  have eY : dslY μ ν z - dslY μ ν z' = dslY μ ν (z - z') := by
    simp only [dslY, Pi.sub_apply]; ring
  have hmax : max (max |z 0 - z' 0| |dslX z - dslX z'|) |dslY μ ν z - dslY μ ν z'| ≤
      (2 + μ + ν) * ‖z - z'‖ := by
    rw [eX, eY]
    simp only [Pi.sub_apply] at d0
    exact max_le (max_le d0 d1) d2
  have k1 := (hF1 _ _ _ _ _ _ (a0.trans hz) (a1.trans hz) (a2.trans hz) (b0.trans hz')
    (b1.trans hz') (b2.trans hz')).trans (mul_le_mul_of_nonneg_left hmax hε0)
  have k2 := (hF2 _ _ _ _ _ _ (a0.trans hz) (a1.trans hz) (a2.trans hz) (b0.trans hz')
    (b1.trans hz') (b2.trans hz')).trans (mul_le_mul_of_nonneg_left hmax hε0)
  have hS : 0 < μ + ν := by linarith
  have hs1 := (dsl_combo (p := μ) hS hμ.le (by linarith) k1 k2).1
  have hs2 := (dsl_combo (p := ν) hS hν.le (by linarith) k1 k2).2
  have hE : 0 ≤ 4 * (μ + ν + 1) / (μ + ν) * (ε0 * ((2 + μ + ν) * ‖z - z'‖)) := by positivity
  refine (pi_norm_le_iff_of_nonneg hE).2 fun i => ?_
  rw [Real.norm_eq_abs]
  fin_cases i
  · simp only [dslN, Fin.zero_eta, Fin.isValue, Pi.sub_apply, Matrix.cons_val_zero, sub_self,
      abs_zero]
    exact hE
  · simp only [dslN, Fin.mk_one, Fin.isValue, Pi.sub_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [show (μ * F1 (z 0) (dslX z) (dslY μ ν z) + F2 (z 0) (dslX z) (dslY μ ν z)) / (μ + ν) -
        (μ * F1 (z' 0) (dslX z') (dslY μ ν z') + F2 (z' 0) (dslX z') (dslY μ ν z')) / (μ + ν) =
        (μ * (F1 (z 0) (dslX z) (dslY μ ν z) - F1 (z' 0) (dslX z') (dslY μ ν z')) +
          (F2 (z 0) (dslX z) (dslY μ ν z) - F2 (z' 0) (dslX z') (dslY μ ν z'))) / (μ + ν) by
        ring]
    linarith
  · simp only [dslN, Fin.reduceFinMk, Fin.isValue, Pi.sub_apply, Matrix.cons_val]
    rw [show 4 * (ν * F1 (z 0) (dslX z) (dslY μ ν z) - F2 (z 0) (dslX z) (dslY μ ν z)) /
        (μ + ν) - 4 * (ν * F1 (z' 0) (dslX z') (dslY μ ν z') -
          F2 (z' 0) (dslX z') (dslY μ ν z')) / (μ + ν) =
        4 * (ν * (F1 (z 0) (dslX z) (dslY μ ν z) - F1 (z' 0) (dslX z') (dslY μ ν z')) -
          (F2 (z 0) (dslX z) (dslY μ ν z) - F2 (z' 0) (dslX z') (dslY μ ν z'))) / (μ + ν) by
        ring]
    linarith

/-- Mean value inequality on `[−R, R]`. -/
theorem dsl_lip1_of_deriv {h h' : ℝ → ℝ} {R M : ℝ}
    (hd : ∀ x, |x| ≤ R → HasDerivAt h (h' x) x) (hb : ∀ x, |x| ≤ R → |h' x| ≤ M)
    {x x' : ℝ} (hx : |x| ≤ R) (hx' : |x'| ≤ R) : |h x - h x'| ≤ M * |x - x'| := by
  have hmem : ∀ z, |z| ≤ R → z ∈ Icc (-R) R := fun z hz => abs_le.1 hz
  have k := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := h) (f' := h') (C := M)
    (fun z hz => (hd z (abs_le.2 hz)).hasDerivWithinAt)
    (fun z hz => by rw [Real.norm_eq_abs]; exact hb z (abs_le.2 hz)) (hmem x' hx') (hmem x hx)
  simpa only [Real.norm_eq_abs] using k

/-- A function whose derivative is continuous at `0` and vanishes there is Lipschitz near `0`
with an arbitrarily small constant. -/
theorem dsl_small1 {h h' : ℝ → ℝ} {R1 : ℝ} (hR1 : 0 < R1)
    (hd : ∀ x, |x| < R1 → HasDerivAt h (h' x) x) (hc : ContinuousAt h' 0) (h0 : h' 0 = 0) :
    ∀ ε, 0 < ε → ∃ R, 0 < R ∧ ∀ x x', |x| ≤ R → |x'| ≤ R → |h x - h x'| ≤ ε * |x - x'| := by
  intro ε hε
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.1 hc ε hε
  refine ⟨min (δ / 2) (R1 / 2), by positivity, fun x x' hx hx' => ?_⟩
  have hm1 : min (δ / 2) (R1 / 2) ≤ δ / 2 := min_le_left _ _
  have hm2 : min (δ / 2) (R1 / 2) ≤ R1 / 2 := min_le_right _ _
  refine dsl_lip1_of_deriv (R := min (δ / 2) (R1 / 2)) (fun z hz => hd z (by linarith))
    (fun z hz => ?_) hx hx'
  have := hδb (x := z) (by rw [Real.dist_eq, sub_zero]; linarith)
  rw [Real.dist_eq, h0, sub_zero] at this
  exact this.le

/-- A function whose derivative is continuous at `0` is Lipschitz near `0`. -/
theorem dsl_loc1 {h h' : ℝ → ℝ} {R1 : ℝ} (hR1 : 0 < R1)
    (hd : ∀ x, |x| < R1 → HasDerivAt h (h' x) x) (hc : ContinuousAt h' 0) :
    ∃ M R, 0 ≤ M ∧ 0 < R ∧ ∀ x x', |x| ≤ R → |x'| ≤ R → |h x - h x'| ≤ M * |x - x'| := by
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
  refine ⟨|h' 0| + 1, min (δ / 2) (R1 / 2), by positivity, by positivity, fun x x' hx hx' => ?_⟩
  have hm1 : min (δ / 2) (R1 / 2) ≤ δ / 2 := min_le_left _ _
  have hm2 : min (δ / 2) (R1 / 2) ≤ R1 / 2 := min_le_right _ _
  refine dsl_lip1_of_deriv (R := min (δ / 2) (R1 / 2)) (fun z hz => hd z (by linarith))
    (fun z hz => ?_) hx hx'
  have := hδb (x := z) (by rw [Real.dist_eq, sub_zero]; linarith)
  rw [Real.dist_eq] at this
  have := abs_sub_abs_le_abs_sub (h' z) (h' 0)
  linarith

theorem dsl_max_ge1 (a b c : ℝ) : a ≤ max (max a b) c := (le_max_left _ _).trans (le_max_left _ _)
theorem dsl_max_ge2 (a b c : ℝ) : b ≤ max (max a b) c :=
  (le_max_right _ _).trans (le_max_left _ _)
theorem dsl_max_ge3 (a b c : ℝ) : c ≤ max (max a b) c := le_max_right _ _

theorem dslSmallLip_of_x {h : ℝ → ℝ}
    (hh : ∀ ε, 0 < ε → ∃ R, 0 < R ∧ ∀ x x', |x| ≤ R → |x'| ≤ R → |h x - h x'| ≤ ε * |x - x'|) :
    dslSmallLip fun _ x _ => h x := by
  intro ε hε
  obtain ⟨R, hR, hb⟩ := hh ε hε
  exact ⟨R, hR, fun q x y q' x' y' _ hx _ _ hx' _ => (hb x x' hx hx').trans
    (mul_le_mul_of_nonneg_left (dsl_max_ge2 _ _ _) hε.le)⟩

theorem dslSmallLip_of_q {h : ℝ → ℝ}
    (hh : ∀ ε, 0 < ε → ∃ R, 0 < R ∧ ∀ x x', |x| ≤ R → |x'| ≤ R → |h x - h x'| ≤ ε * |x - x'|) :
    dslSmallLip fun q _ _ => h q := by
  intro ε hε
  obtain ⟨R, hR, hb⟩ := hh ε hε
  exact ⟨R, hR, fun q x y q' x' y' hq _ _ hq' _ _ => (hb q q' hq hq').trans
    (mul_le_mul_of_nonneg_left (dsl_max_ge1 _ _ _) hε.le)⟩

theorem dslLocLip_of_x {h : ℝ → ℝ}
    (hh : ∃ M R, 0 ≤ M ∧ 0 < R ∧ ∀ x x', |x| ≤ R → |x'| ≤ R → |h x - h x'| ≤ M * |x - x'|) :
    dslLocLip fun _ x _ => h x := by
  obtain ⟨M, R, hM, hR, hb⟩ := hh
  exact ⟨M, R, hM, hR, fun q x y q' x' y' _ hx _ _ hx' _ => (hb x x' hx hx').trans
    (mul_le_mul_of_nonneg_left (dsl_max_ge2 _ _ _) hM)⟩

theorem dslLocLip_of_q {h : ℝ → ℝ}
    (hh : ∃ M R, 0 ≤ M ∧ 0 < R ∧ ∀ x x', |x| ≤ R → |x'| ≤ R → |h x - h x'| ≤ M * |x - x'|) :
    dslLocLip fun q _ _ => h q := by
  obtain ⟨M, R, hM, hR, hb⟩ := hh
  exact ⟨M, R, hM, hR, fun q x y q' x' y' hq _ _ hq' _ _ => (hb q q' hq hq').trans
    (mul_le_mul_of_nonneg_left (dsl_max_ge1 _ _ _) hM)⟩

theorem dslLocLip_x : dslLocLip fun _ x _ => x :=
  ⟨1, 1, zero_le_one, one_pos, fun q x y q' x' y' _ _ _ _ _ _ => by
    rw [one_mul]; exact dsl_max_ge2 _ _ _⟩

theorem dslLocLip_y : dslLocLip fun _ _ y => y :=
  ⟨1, 1, zero_le_one, one_pos, fun q x y q' x' y' _ _ _ _ _ _ => by
    rw [one_mul]; exact dsl_max_ge3 _ _ _⟩

theorem dslSmallLip.add {F G : ℝ → ℝ → ℝ → ℝ} (hF : dslSmallLip F) (hG : dslSmallLip G) :
    dslSmallLip fun q x y => F q x y + G q x y := by
  intro ε hε
  obtain ⟨R1, hR1, h1⟩ := hF (ε / 2) (by positivity)
  obtain ⟨R2, hR2, h2⟩ := hG (ε / 2) (by positivity)
  refine ⟨min R1 R2, lt_min hR1 hR2, fun q x y q' x' y' a b c d e f => ?_⟩
  have m1 := min_le_left R1 R2
  have m2 := min_le_right R1 R2
  have k1 := h1 q x y q' x' y' (a.trans m1) (b.trans m1) (c.trans m1) (d.trans m1) (e.trans m1)
    (f.trans m1)
  have k2 := h2 q x y q' x' y' (a.trans m2) (b.trans m2) (c.trans m2) (d.trans m2) (e.trans m2)
    (f.trans m2)
  have := abs_add_le (F q x y - F q' x' y') (G q x y - G q' x' y')
  rw [show F q x y + G q x y - (F q' x' y' + G q' x' y') =
    F q x y - F q' x' y' + (G q x y - G q' x' y') by ring]
  linarith

theorem dslSmallLip.neg {F : ℝ → ℝ → ℝ → ℝ} (hF : dslSmallLip F) :
    dslSmallLip fun q x y => -F q x y := by
  intro ε hε
  obtain ⟨R, hR, h1⟩ := hF ε hε
  refine ⟨R, hR, fun q x y q' x' y' a b c d e f => ?_⟩
  rw [show -F q x y - -F q' x' y' = -(F q x y - F q' x' y') by ring, abs_neg]
  exact h1 q x y q' x' y' a b c d e f

theorem dslSmallLip.const_mul {F : ℝ → ℝ → ℝ → ℝ} (hF : dslSmallLip F) (m : ℝ) :
    dslSmallLip fun q x y => m * F q x y := by
  intro ε hε
  obtain ⟨R, hR, h1⟩ := hF (ε / (|m| + 1)) (by positivity)
  refine ⟨R, hR, fun q x y q' x' y' a b c d e f => ?_⟩
  have k := h1 q x y q' x' y' a b c d e f
  rw [← mul_sub, abs_mul]
  have hD : 0 ≤ max (max |q - q'| |x - x'|) |y - y'| :=
    (abs_nonneg _).trans (dsl_max_ge1 _ _ _)
  have e1 : |m| * (ε / (|m| + 1) * max (max |q - q'| |x - x'|) |y - y'|) ≤
      ε * max (max |q - q'| |x - x'|) |y - y'| := by
    rw [← mul_assoc, ← mul_div_assoc, mul_comm |m| ε, mul_div_assoc]
    have : |m| / (|m| + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hε' : 0 ≤ ε * max (max |q - q'| |x - x'|) |y - y'| := by positivity
    nlinarith
  exact (mul_le_mul_of_nonneg_left k (abs_nonneg m)).trans e1

/-- The product of two functions that are Lipschitz near `0` and vanish there is Lipschitz near
`0` with an arbitrarily small constant. -/
theorem dslSmallLip_mul {F G : ℝ → ℝ → ℝ → ℝ} (hF : dslLocLip F) (hG : dslLocLip G)
    (hF0 : F 0 0 0 = 0) (hG0 : G 0 0 0 = 0) : dslSmallLip fun q x y => F q x y * G q x y := by
  obtain ⟨M1, R1, hM1, hR1, h1⟩ := hF
  obtain ⟨M2, R2, hM2, hR2, h2⟩ := hG
  intro ε hε
  set R := min (min R1 R2) (ε / (2 * (M1 + 1) * (M2 + 1)))
  have hR : 0 < R := lt_min (lt_min hR1 hR2) (by positivity)
  have m1 : R ≤ R1 := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : R ≤ R2 := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : R ≤ ε / (2 * (M1 + 1) * (M2 + 1)) := min_le_right _ _
  refine ⟨R, hR, fun q x y q' x' y' a b c d e f => ?_⟩
  have z0 : |(0 : ℝ)| ≤ R := by rw [abs_zero]; exact hR.le
  have hmax0 : ∀ u v w : ℝ, |u| ≤ R → |v| ≤ R → |w| ≤ R →
      max (max |u - 0| |v - 0|) |w - 0| ≤ R := fun u v w hu hv hw => by
    simp only [sub_zero]; exact max_le (max_le hu hv) hw
  have bF : |F q x y| ≤ M1 * R := by
    have := h1 q x y 0 0 0 (a.trans m1) (b.trans m1) (c.trans m1) (z0.trans m1) (z0.trans m1)
      (z0.trans m1)
    rw [hF0, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hmax0 q x y a b c) hM1)
  have bG : |G q' x' y'| ≤ M2 * R := by
    have := h2 q' x' y' 0 0 0 (d.trans m2) (e.trans m2) (f.trans m2) (z0.trans m2)
      (z0.trans m2) (z0.trans m2)
    rw [hG0, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hmax0 q' x' y' d e f) hM2)
  have dF := h1 q x y q' x' y' (a.trans m1) (b.trans m1) (c.trans m1) (d.trans m1)
    (e.trans m1) (f.trans m1)
  have dG := h2 q x y q' x' y' (a.trans m2) (b.trans m2) (c.trans m2) (d.trans m2)
    (e.trans m2) (f.trans m2)
  set D := max (max |q - q'| |x - x'|) |y - y'|
  have hD : 0 ≤ D := (abs_nonneg _).trans (dsl_max_ge1 _ _ _)
  rw [show F q x y * G q x y - F q' x' y' * G q' x' y' =
    F q x y * (G q x y - G q' x' y') + G q' x' y' * (F q x y - F q' x' y') by ring]
  have t1 : |F q x y * (G q x y - G q' x' y')| ≤ M1 * R * (M2 * D) := by
    rw [abs_mul]; exact mul_le_mul bF dG (abs_nonneg _) (by positivity)
  have t2 : |G q' x' y' * (F q x y - F q' x' y')| ≤ M2 * R * (M1 * D) := by
    rw [abs_mul]; exact mul_le_mul bG dF (abs_nonneg _) (by positivity)
  have hRe : R * (2 * (M1 + 1) * (M2 + 1)) ≤ ε := by
    have := mul_le_mul_of_nonneg_right m3 (by positivity : (0 : ℝ) ≤ 2 * (M1 + 1) * (M2 + 1))
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  have key : M1 * R * (M2 * D) + M2 * R * (M1 * D) ≤ ε * D := by
    have : M1 * R * (M2 * D) + M2 * R * (M1 * D) ≤ R * (2 * (M1 + 1) * (M2 + 1)) * D := by
      have hRD : 0 ≤ R * D := by positivity
      nlinarith [mul_nonneg hM1 hM2, mul_nonneg hRD hM1, mul_nonneg hRD hM2]
    exact this.trans (mul_le_mul_of_nonneg_right hRe hD)
  exact (abs_add_le _ _).trans ((add_le_add t1 t2).trans key)

theorem dslSmallLip.locLip {F : ℝ → ℝ → ℝ → ℝ} (hF : dslSmallLip F) : dslLocLip F := by
  obtain ⟨R, hR, h1⟩ := hF 1 one_pos
  exact ⟨1, R, zero_le_one, hR, h1⟩

/-- The saddle roots: for `b < 0` there are `μ, ν > 0` with `ν − μ = dd` and `μν = −b`
(the eigenvalues `−μ, ν` of `[[dd, −1], [b, 0]]`). -/
theorem dsl_saddle_roots {dd b : ℝ} (hb : b < 0) :
    ∃ μ ν : ℝ, 0 < μ ∧ 0 < ν ∧ ν - μ = dd ∧ μ * ν = -b := by
  set sq := Real.sqrt (dd ^ 2 - 4 * b)
  have hsq2 : sq ^ 2 = dd ^ 2 - 4 * b := Real.sq_sqrt (by nlinarith [sq_nonneg dd])
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hsqd : |dd| < sq := abs_lt_of_sq_lt_sq (by rw [hsq2]; nlinarith) hsq0
  obtain ⟨hsd1, hsd2⟩ := abs_lt.1 hsqd
  refine ⟨(sq - dd) / 2, (dd + sq) / 2, by linarith, by linarith, by ring, ?_⟩
  nlinarith [hsq2]

/-- The vector `(q₀, s, 0)` of the stable subspace, continuous in `s`. -/
theorem dsl_stable_vec_continuous (q0 : ℝ) :
    Continuous fun s : ℝ => (![q0, s, 0] : Fin 3 → ℝ) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const
  · exact continuous_id
  · exact continuous_const

theorem dsl_stable_vec_norm {q0 s m : ℝ} (hq : |q0| ≤ m) (hs : |s| ≤ m) :
    ‖(![q0, s, 0] : Fin 3 → ℝ)‖ ≤ m := by
  refine (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans hq)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  fin_cases i
  · simpa using hq
  · simpa using hs
  · simpa using (abs_nonneg _).trans hq

/-- Asymptotically autonomous planar saddle, local part (Lyapunov–Perron with the decaying
perturbation carried as a third, linear, state `q̇ = −(β/2)q`): let `b < 0`, so that
`ẋ = dd·x − y`, `ẏ = b·x` is a saddle, and let `F₁, F₂` vanish at the origin with arbitrarily
small local Lipschitz constants. For every `κ > 0` there is `η > 0` such that for all
`|q₀|, |x₀| ≤ η` the system `q̇ = −(β/2)q`, `ẋ = dd·x − y + F₁(q, x, y)`,
`ẏ = b·x + F₂(q, x, y)` has a solution on `[0, ∞)` with `q(0) = q₀`, `x(0) = x₀`, staying in
the box of radius `κ`, with `(x, y) → 0`. Reuses OptimalControl's `lyapunovPerron_stable` in
eigen-coordinates `x = s + w/4`, `y = νs − μw/4`; `x(0) = x₀` by the intermediate value theorem
along the stable directions. -/
theorem dsl_planar_local {β dd b : ℝ} (hβ : 0 < β) (hb : b < 0) {F1 F2 : ℝ → ℝ → ℝ → ℝ}
    (h1 : dslSmallLip F1) (h2 : dslSmallLip F2) (h10 : F1 0 0 0 = 0) (h20 : F2 0 0 0 = 0)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ η, 0 < η ∧ ∀ q0 x0 : ℝ, |q0| ≤ η → |x0| ≤ η → ∃ q x y : ℝ → ℝ, q 0 = q0 ∧ x 0 = x0 ∧
      (∀ t, 0 ≤ t → HasDerivAt q (-(β / 2) * q t) t ∧
        HasDerivAt x (dd * x t - y t + F1 (q t) (x t) (y t)) t ∧
        HasDerivAt y (b * x t + F2 (q t) (x t) (y t)) t ∧
        |q t| ≤ κ ∧ |x t| ≤ κ ∧ |y t| ≤ κ) ∧
      Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) := by
  obtain ⟨μ, ν, hμ, hν, hνμ, hμν⟩ := dsl_saddle_roots (dd := dd) hb
  have hS : 0 < μ + ν := by linarith
  obtain ⟨α, hα, hα1, hα2, hα3⟩ : ∃ α : ℝ, 0 < α ∧ α ≤ β / 2 ∧ α ≤ μ ∧ α ≤ ν :=
    ⟨min (min (β / 2) μ) ν, lt_min (lt_min (by linarith) hμ) hν,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  obtain ⟨hsum, hPs2, hPu2, hcomm, hs, hu⟩ :=
    dsl_dichotomy (l0 := -(β / 2)) (l1 := -μ) (l2 := ν) (α := α) (by linarith) (by linarith) hα3
  have hC1 : 0 < 2 + μ + ν := by linarith
  have hC3 : 0 < 4 * (μ + ν + 1) / (μ + ν) := by positivity
  set ε0 : ℝ := α / (6 * (4 * (μ + ν + 1) / (μ + ν) * (2 + μ + ν))) with hε0def
  have hε0 : 0 < ε0 := by positivity
  obtain ⟨R1, hR1, hF1⟩ := h1 ε0 hε0
  obtain ⟨R2, hR2, hF2⟩ := h2 ε0 hε0
  obtain ⟨R, hR, hRR1, hRR2, hRκ⟩ : ∃ R : ℝ, 0 < R ∧ R ≤ R1 ∧ R ≤ R2 ∧ R ≤ κ :=
    ⟨min (min R1 R2) κ, lt_min (lt_min hR1 hR2) hκ, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  have hF1R : ∀ q x y q' x' y' : ℝ, |q| ≤ R → |x| ≤ R → |y| ≤ R → |q'| ≤ R → |x'| ≤ R →
      |y'| ≤ R → |F1 q x y - F1 q' x' y'| ≤ ε0 * max (max |q - q'| |x - x'|) |y - y'| :=
    fun q x y q' x' y' a b c d e f => hF1 q x y q' x' y' (a.trans hRR1) (b.trans hRR1)
      (c.trans hRR1) (d.trans hRR1) (e.trans hRR1) (f.trans hRR1)
  have hF2R : ∀ q x y q' x' y' : ℝ, |q| ≤ R → |x| ≤ R → |y| ≤ R → |q'| ≤ R → |x'| ≤ R →
      |y'| ≤ R → |F2 q x y - F2 q' x' y'| ≤ ε0 * max (max |q - q'| |x - x'|) |y - y'| :=
    fun q x y q' x' y' a b c d e f => hF2 q x y q' x' y' (a.trans hRR2) (b.trans hRR2)
      (c.trans hRR2) (d.trans hRR2) (e.trans hRR2) (f.trans hRR2)
  set r := R / (2 + μ + ν) with hrdef
  have hr : 0 < r := by positivity
  have hrR : (2 + μ + ν) * r = R := by rw [hrdef]; field_simp
  have hball : ∀ z : Fin 3 → ℝ, ‖z‖ ≤ r → (2 + μ + ν) * ‖z‖ ≤ R := fun z hz =>
    hrR ▸ mul_le_mul_of_nonneg_left hz hC1.le
  -- the clamped nonlinearity
  obtain ⟨ρc, hρ, hρmem, hρid⟩ := existUniq_retract_pi (0 : Fin 3 → ℝ) r hr.le
  set Nt : (Fin 3 → ℝ) → Fin 3 → ℝ := fun u => dslN F1 F2 μ ν (ρc u) with hNtdef
  have hℓe : 4 * (μ + ν + 1) / (μ + ν) * (ε0 * (2 + μ + ν)) = α / 6 := by
    rw [hε0def]; field_simp
  have hNt : LipschitzWith (Real.toNNReal (α / 6)) Nt := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    have hu' := hball _ (mem_closedBall_zero_iff.1 (hρmem u))
    have hv' := hball _ (mem_closedBall_zero_iff.1 (hρmem v))
    have k := dsl_N_lipschitz hμ hν hε0.le hF1R hF2R hu' hv'
    have h2 := hρ.dist_le_mul u v
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h2
    calc ‖Nt u - Nt v‖ ≤ 4 * (μ + ν + 1) / (μ + ν) * (ε0 * ((2 + μ + ν) * ‖ρc u - ρc v‖)) := k
      _ = α / 6 * ‖ρc u - ρc v‖ := by rw [← hℓe]; ring
      _ ≤ α / 6 * ‖u - v‖ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hNt0 : Nt 0 = 0 := by
    simp only [hNtdef]
    rw [hρid 0 (Metric.mem_closedBall_self hr.le)]
    have e1 : dslX 0 = 0 := by simp [dslX]
    have e2 : dslY μ ν 0 = 0 := by simp [dslY]
    funext i
    fin_cases i <;> simp [dslN, e1, e2, h10, h20]
  have hℓ : 3 * 1 * (Real.toNNReal (α / 6) : ℝ) / α ≤ 1 / 2 := by
    rw [Real.coe_toNNReal _ (by positivity)]
    field_simp
    norm_num
  obtain ⟨h, hcont, -, hPuh, hsol⟩ := lyapunovPerron_stable _ _ _ one_pos hα hsum hPs2 hPu2
    hcomm hs hu hNt hNt0 hℓ
  -- facts about `h` and the stable vectors
  have hh01 : ∀ v, h v 0 = 0 ∧ h v 1 = 0 := fun v => by
    have := hPuh v
    rw [dsl_diag_apply] at this
    exact ⟨by simpa using (congrFun this 0).symm, by simpa using (congrFun this 1).symm⟩
  have hPse : ∀ q0 s : ℝ, matrixCLM (Matrix.diagonal ![(1 : ℝ), 1, 0]) ![q0, s, 0] =
      ![q0, s, 0] := fun q0 s => by
    rw [dsl_diag_apply]
    funext i
    fin_cases i <;> simp
  have hbd : ∀ q0 s : ℝ, |q0| ≤ r / 2 → |s| ≤ r / 2 → |h ![q0, s, 0] 2| ≤ r := by
    intro q0 s hq hs'
    obtain ⟨u, hu0, -, -, hub⟩ := hsol _ (hPse q0 s)
    have k := hub 0 le_rfl
    rw [hu0] at k
    have hn := dsl_stable_vec_norm hq hs'
    have k2 := dsl_comp_le (![q0, s, 0] + h ![q0, s, 0]) 2
    simp only [Pi.add_apply] at k2
    simp only [Fin.isValue, Matrix.cons_val, zero_add] at k2
    linarith
  refine ⟨r / 4, by positivity, fun q0 x0 hq0 hx0 => ?_⟩
  have hq2 : |q0| ≤ r / 2 := by linarith
  -- shooting along the stable directions: `ψ(s) = s + h(q₀, s, 0)₂ / 4`
  set ψ : ℝ → ℝ := fun s => s + h ![q0, s, 0] 2 / 4 with hψdef
  have hψc : Continuous ψ :=
    continuous_id.add (((continuous_apply 2).comp (hcont.comp
      (dsl_stable_vec_continuous q0))).div_const 4)
  have hψ1 : ψ (-(r / 2)) ≤ x0 := by
    have := abs_le.1 (hbd q0 (-(r / 2)) hq2 (by rw [abs_neg, abs_of_pos (by positivity)]))
    have hx := abs_le.1 hx0
    simp only [hψdef]
    linarith
  have hψ2 : x0 ≤ ψ (r / 2) := by
    have := abs_le.1 (hbd q0 (r / 2) hq2 (by rw [abs_of_pos (by positivity)]))
    have hx := abs_le.1 hx0
    simp only [hψdef]
    linarith
  obtain ⟨s0, hs0, hψs0⟩ := intermediate_value_Icc (by linarith : -(r / 2) ≤ r / 2)
    hψc.continuousOn ⟨hψ1, hψ2⟩
  have hs0' : |s0| ≤ r / 2 := abs_le.2 hs0
  obtain ⟨u, hu0, hud, hulim, hub⟩ := hsol _ (hPse q0 s0)
  have hen := dsl_stable_vec_norm hq2 hs0'
  have hur : ∀ t, 0 ≤ t → ‖u t‖ ≤ r := fun t ht => by
    have := hub t ht
    have hn := norm_nonneg (![q0, s0, 0] : Fin 3 → ℝ)
    nlinarith
  have hNtu : ∀ t, 0 ≤ t → Nt (u t) = dslN F1 F2 μ ν (u t) := fun t ht => by
    simp only [hNtdef]
    rw [hρid _ (mem_closedBall_zero_iff.2 (hur t ht))]
  set L := matrixCLM (Matrix.diagonal ![-(β / 2), -μ, ν]) with hLdef
  have hv0 : ∀ v : Fin 3 → ℝ, (L v + dslN F1 F2 μ ν v) 0 = -(β / 2) * v 0 := fun v => by
    simp [hLdef, dsl_diag_apply, dslN]
  have hv1 : ∀ v : Fin 3 → ℝ, (L v + dslN F1 F2 μ ν v) 1 = -μ * v 1 +
      (μ * F1 (v 0) (dslX v) (dslY μ ν v) + F2 (v 0) (dslX v) (dslY μ ν v)) / (μ + ν) :=
    fun v => by simp [hLdef, dsl_diag_apply, dslN]
  have hv2 : ∀ v : Fin 3 → ℝ, (L v + dslN F1 F2 μ ν v) 2 = ν * v 2 +
      4 * (ν * F1 (v 0) (dslX v) (dslY μ ν v) - F2 (v 0) (dslX v) (dslY μ ν v)) / (μ + ν) :=
    fun v => by simp [hLdef, dsl_diag_apply, dslN]
  have hdi : ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun t => u t i) ((L (u t) +
      dslN F1 F2 μ ν (u t)) i) t := fun t ht i => by
    have := hasDerivAt_pi.1 (hud t ht) i
    rwa [hNtu t ht] at this
  have hrR' : r ≤ R := by nlinarith
  refine ⟨fun t => u t 0, fun t => dslX (u t), fun t => dslY μ ν (u t), ?_, ?_,
    fun t ht => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [hu0, Pi.add_apply, (hh01 _).1]
    simp
  · rw [← hψs0]
    simp only [hu0, dslX, Pi.add_apply, (hh01 _).2, hψdef]
    simp
  · have := hdi t ht 0
    rwa [hv0] at this
  · have k := (hdi t ht 1).add ((hdi t ht 2).div_const 4)
    rw [hv1, hv2] at k
    refine k.congr_deriv ?_
    simp only [dslX, dslY]
    rw [← hνμ]
    field_simp
    ring
  · have k := ((hdi t ht 1).const_mul ν).sub (((hdi t ht 2).const_mul μ).div_const 4)
    rw [hv1, hv2] at k
    refine k.congr_deriv ?_
    simp only [dslX, dslY]
    rw [show b = -(μ * ν) by linarith]
    field_simp
    ring
  · exact ((dsl_comp_le _ 0).trans (hur t ht)).trans (hrR'.trans hRκ)
  · exact ((dsl_coords_le hμ hν (u t)).2.1.trans (hball _ (hur t ht))).trans hRκ
  · exact ((dsl_coords_le hμ hν (u t)).2.2.trans (hball _ (hur t ht))).trans hRκ
  · have := ((tendsto_pi_nhds.1 hulim 1).add ((tendsto_pi_nhds.1 hulim 2).div_const 4))
    simpa [dslX] using this
  · have := (((tendsto_pi_nhds.1 hulim 1).const_mul ν).sub
      (((tendsto_pi_nhds.1 hulim 2).const_mul μ).div_const 4))
    simpa [dslY] using this

/-- The technology-growth gap `gⱼ − g = σ(1/a − 1/a*)` with `a = a* + Dq²` (here
`q = e^{−βt/2}`, so `Dq² = (a(0) − a*)e^{−βt}`). -/
noncomputable def dslPhi (σ as D q : ℝ) : ℝ := σ * ((as + D * q ^ 2)⁻¹ - as⁻¹)

/-- The nonlinear part of `k̇` in deviations `x = k − k*`, `y = c − c*`. -/
noncomputable def dslF1 (f : ℝ → ℝ) (ks σ as D : ℝ) (q x _y : ℝ) : ℝ :=
  f (ks + x) - f ks - deriv f ks * x - ks * dslPhi σ as D q - x * dslPhi σ as D q

/-- The nonlinear part of `ċ` in deviations `x = k − k*`, `y = c − c*`. -/
noncomputable def dslF2 (f : ℝ → ℝ) (θ ks cs σ as D : ℝ) (q x y : ℝ) : ℝ :=
  cs / θ * (deriv f (ks + x) - deriv f ks - deriv (deriv f) ks * x) +
    1 / θ * (y * (deriv f (ks + x) - deriv f ks)) - cs * dslPhi σ as D q -
    y * dslPhi σ as D q

theorem dslPhi_small {σ as D : ℝ} (has : 0 < as) :
    ∀ ε, 0 < ε → ∃ R, 0 < R ∧ ∀ x x', |x| ≤ R → |x'| ≤ R →
      |dslPhi σ as D x - dslPhi σ as D x'| ≤ ε * |x - x'| := by
  set R1 := min 1 (as / (|D| + 1))
  have hR1 : 0 < R1 := lt_min one_pos (by positivity)
  have hpos : ∀ q, |q| < R1 → 0 < as + D * q ^ 2 := fun q hq => by
    have h1 : |q| < 1 := hq.trans_le (min_le_left _ _)
    have h2 : |q| < as / (|D| + 1) := hq.trans_le (min_le_right _ _)
    have hq2 : q ^ 2 ≤ |q| := by
      rw [← sq_abs]; nlinarith [abs_nonneg q]
    have h3 : |D| * |q| ≤ |D| * (as / (|D| + 1)) :=
      mul_le_mul_of_nonneg_left h2.le (abs_nonneg D)
    have h4 : |D| * (as / (|D| + 1)) < as := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    have h5 : -(D * q ^ 2) ≤ |D| * q ^ 2 := by
      have := neg_abs_le D; nlinarith [sq_nonneg q]
    nlinarith [mul_le_mul_of_nonneg_left hq2 (abs_nonneg D)]
  refine dsl_small1 (h' := fun q => σ * (-(D * (2 * q)) / (as + D * q ^ 2) ^ 2)) hR1
    (fun q hq => ?_) ?_ (by simp)
  · have h := ((((hasDerivAt_pow 2 q).const_mul D).const_add as).inv
      (hpos q hq).ne').sub_const as⁻¹ |>.const_mul σ
    refine h.congr_deriv ?_
    simp
  · refine continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
    simp [has.ne']

theorem dsl_r1_small {f : ℝ → ℝ} {ks : ℝ} (hks : 0 < ks)
    (hd : ∀ k, 0 < k → DifferentiableAt ℝ f k) (hc : ContinuousOn (deriv f) (Ioi 0)) :
    ∀ ε, 0 < ε → ∃ R, 0 < R ∧ ∀ x x', |x| ≤ R → |x'| ≤ R →
      |(f (ks + x) - f ks - deriv f ks * x) - (f (ks + x') - f ks - deriv f ks * x')| ≤
        ε * |x - x'| := by
  refine dsl_small1 (h := fun x => f (ks + x) - f ks - deriv f ks * x)
    (h' := fun x => deriv f (ks + x) - deriv f ks) hks (fun x hx => ?_) ?_ (by simp)
  · have hp : 0 < ks + x := by linarith [neg_abs_le x]
    have h := (((hd _ hp).hasDerivAt.comp_const_add ks x).sub_const (f ks)).sub
      ((hasDerivAt_id x).const_mul (deriv f ks))
    refine h.congr_deriv ?_
    simp
  · have h0 : ContinuousAt (deriv f) (ks + 0) := by
      rw [add_zero]; exact hc.continuousAt (Ioi_mem_nhds hks)
    exact (h0.comp (by fun_prop : Continuous fun x : ℝ => ks + x).continuousAt).sub
      continuousAt_const

theorem dsl_r2_small {f : ℝ → ℝ} {ks : ℝ} (hks : 0 < ks)
    (hd : ∀ k, 0 < k → DifferentiableAt ℝ (deriv f) k)
    (hc : ContinuousOn (deriv (deriv f)) (Ioi 0)) :
    ∀ ε, 0 < ε → ∃ R, 0 < R ∧ ∀ x x', |x| ≤ R → |x'| ≤ R →
      |(deriv f (ks + x) - deriv f ks - deriv (deriv f) ks * x) -
        (deriv f (ks + x') - deriv f ks - deriv (deriv f) ks * x')| ≤ ε * |x - x'| := by
  refine dsl_small1 (h := fun x => deriv f (ks + x) - deriv f ks - deriv (deriv f) ks * x)
    (h' := fun x => deriv (deriv f) (ks + x) - deriv (deriv f) ks) hks (fun x hx => ?_) ?_
    (by simp)
  · have hp : 0 < ks + x := by linarith [neg_abs_le x]
    have h := (((hd _ hp).hasDerivAt.comp_const_add ks x).sub_const (deriv f ks)).sub
      ((hasDerivAt_id x).const_mul (deriv (deriv f) ks))
    refine h.congr_deriv ?_
    simp
  · have h0 : ContinuousAt (deriv (deriv f)) (ks + 0) := by
      rw [add_zero]; exact hc.continuousAt (Ioi_mem_nhds hks)
    exact (h0.comp (by fun_prop : Continuous fun x : ℝ => ks + x).continuousAt).sub
      continuousAt_const

theorem dsl_r3_loc {f : ℝ → ℝ} {ks : ℝ} (hks : 0 < ks)
    (hd : ∀ k, 0 < k → DifferentiableAt ℝ (deriv f) k)
    (hc : ContinuousOn (deriv (deriv f)) (Ioi 0)) :
    ∃ M R, 0 ≤ M ∧ 0 < R ∧ ∀ x x', |x| ≤ R → |x'| ≤ R →
      |(deriv f (ks + x) - deriv f ks) - (deriv f (ks + x') - deriv f ks)| ≤ M * |x - x'| := by
  refine dsl_loc1 (h := fun x => deriv f (ks + x) - deriv f ks)
    (h' := fun x => deriv (deriv f) (ks + x)) hks (fun x hx => ?_) ?_
  · have hp : 0 < ks + x := by linarith [neg_abs_le x]
    exact ((hd _ hp).hasDerivAt.comp_const_add ks x).sub_const (deriv f ks)
  · have h0 : ContinuousAt (deriv (deriv f)) (ks + 0) := by
      rw [add_zero]; exact hc.continuousAt (Ioi_mem_nhds hks)
    exact h0.comp (by fun_prop : Continuous fun x : ℝ => ks + x).continuousAt

theorem dslF1_smallLip {f : ℝ → ℝ} {ks σ as D : ℝ} (hks : 0 < ks) (has : 0 < as)
    (hd : ∀ k, 0 < k → DifferentiableAt ℝ f k) (hc : ContinuousOn (deriv f) (Ioi 0)) :
    dslSmallLip (dslF1 f ks σ as D) := by
  have hφ := dslPhi_small (σ := σ) (D := D) has
  have hφ0 : dslPhi σ as D 0 = 0 := by simp [dslPhi]
  have h := ((dslSmallLip_of_x (dsl_r1_small hks hd hc)).add
    ((dslSmallLip_of_q hφ).const_mul ks).neg).add
    (dslSmallLip_mul dslLocLip_x (dslSmallLip_of_q hφ).locLip rfl hφ0).neg
  have e : dslF1 f ks σ as D = fun q x y => f (ks + x) - f ks - deriv f ks * x +
      -(ks * dslPhi σ as D q) + -(x * dslPhi σ as D q) := by
    funext q x y; simp only [dslF1]; ring
  rw [e]
  exact h

theorem dslF2_smallLip {f : ℝ → ℝ} {θ ks cs σ as D : ℝ} (hks : 0 < ks) (has : 0 < as)
    (hd : ∀ k, 0 < k → DifferentiableAt ℝ (deriv f) k)
    (hc : ContinuousOn (deriv (deriv f)) (Ioi 0)) :
    dslSmallLip (dslF2 f θ ks cs σ as D) := by
  have hφ := dslPhi_small (σ := σ) (D := D) has
  have hφ0 : dslPhi σ as D 0 = 0 := by simp [dslPhi]
  have h := ((((dslSmallLip_of_x (dsl_r2_small hks hd hc)).const_mul (cs / θ)).add
    ((dslSmallLip_mul dslLocLip_y (dslLocLip_of_x (dsl_r3_loc hks hd hc)) rfl
      (by simp)).const_mul (1 / θ))).add ((dslSmallLip_of_q hφ).const_mul cs).neg).add
    (dslSmallLip_mul dslLocLip_y (dslSmallLip_of_q hφ).locLip rfl hφ0).neg
  have e : dslF2 f θ ks cs σ as D = fun q x y =>
      cs / θ * (deriv f (ks + x) - deriv f ks - deriv (deriv f) ks * x) +
        1 / θ * (y * (deriv f (ks + x) - deriv f ks)) + -(cs * dslPhi σ as D q) +
        -(y * dslPhi σ as D q) := by
    funext q x y; simp only [dslF2]; ring
  rw [e]
  exact h

/-- Local saddle-path statement for a technology growth path `gⱼ(·)`: there are `T₀` and
`η > 0` such that from every date `T ≥ T₀` and every `k(T)` within `η` of `ks` a solution of the
normalised system on `[T, ∞)` (positive `k, c`, resource constraint, Euler equation) converges
to `(ks, cs)`. -/
def diffusionSaddleLocalStatement (f : ℝ → ℝ) (θ ρ n δ : ℝ) (gj : ℝ → ℝ) (ks cs : ℝ) : Prop :=
  ∃ T₀ η : ℝ, 0 < η ∧ ∀ T, T₀ ≤ T → ∀ kT, |kT - ks| ≤ η →
    ∃ k c : ℝ → ℝ, k T = kT ∧
      (∀ t, T ≤ t → 0 < k t ∧ 0 < c t ∧
        HasDerivAt k (f (k t) - c t - (n + gj t + δ) * k t) t ∧
        HasDerivAt c (c t * ((deriv f (k t) - δ - ρ) / θ - gj t)) t) ∧
      Tendsto k atTop (𝓝 ks) ∧ Tendsto c atTop (𝓝 cs)

/-- Acemoglu, Proposition 18.3, MS pp. 709–710, saddle path, **local part, proved**: under
the hypotheses of `proposition_18_3` and `f''(k*) < 0` (the book's Assumption 1), for the
country's own technology growth path `gⱼ(t) = σ(1/a(t) − 1) + λ` there are `T₀` and `η > 0`
such that from every date `T ≥ T₀` and every `k(T)` with `|k(T) − k*| ≤ η` there is a solution
of the non-autonomous normalised system on `[T, ∞)` (positive `k, c`, resource constraint and
Euler equation) converging to `(k*, c*)`. No condition on `a(0)` is needed: the gap
`a(t) − a* = (a(0) − a*)e^{−(σ+g−λ)t}` enters as the third state `q = e^{−(σ+g−λ)t/2}` of an
autonomous system with a hyperbolic linearisation (`dsl_planar_local`, by
`lyapunovPerron_stable`). -/
theorem diffusionSaddleStatement_local {f : ℝ → ℝ} {θ ρ n δ σ g lam : ℝ} (hσ : 0 < σ)
    (hlam : lam < g) (hθ : 0 < θ)
    (P : CassPrimitives f (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    (hf2 : deriv (deriv f) (cassSteady P) < 0) {a : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t) :
    diffusionSaddleLocalStatement f θ ρ n δ (fun t => diffusionTechGrowth σ lam (a t))
      (cassSteady P) (cassSteadyConsumption P) := by
  unfold diffusionSaddleLocalStatement
  set β := σ + g - lam with hβdef
  have hβ : 0 < β := by rw [hβdef]; linarith
  set as := diffusionGapStar σ g lam
  have has : 0 < as := diffusionGapStar_pos hσ hβ
  set D := a 0 - as
  set ks := cassSteady P
  set cs := cassSteadyConsumption P
  have hks : 0 < ks := (cassSteady_spec P).1
  have hks' : deriv f ks = ρ - n - (1 - θ) * g + (n + g + δ) := (cassSteady_spec P).2
  have hcs : 0 < cs := cassSteadyConsumption_pos P
  have hcsd : cs = f ks - (n + g + δ) * ks := rfl
  have hb : cs * deriv (deriv f) ks / θ < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hcs hf2) hθ
  obtain ⟨η, hη, hloc⟩ := dsl_planar_local (β := β) (dd := ρ - n - (1 - θ) * g) hβ hb
    (dslF1_smallLip (σ := σ) (D := D) hks has P.f_diff P.f_prime_cont)
    (dslF2_smallLip (θ := θ) (cs := cs) (σ := σ) (D := D) hks has P.f_second P.f_second_cont)
    (by simp [dslF1, dslPhi]) (by simp [dslF2, dslPhi])
    (κ := min ks cs / 2) (by positivity)
  refine ⟨-(2 / β) * Real.log η, η, hη, fun T hT kT hkT => ?_⟩
  set q0 := Real.exp (-(β / 2) * T)
  have hq0 : |q0| ≤ η := by
    rw [abs_of_pos (Real.exp_pos _)]
    calc q0 ≤ Real.exp (-(β / 2) * (-(2 / β) * Real.log η)) :=
          Real.exp_le_exp.2 (by nlinarith)
      _ = η := by
          rw [show -(β / 2) * (-(2 / β) * Real.log η) = Real.log η by field_simp,
            Real.exp_log hη]
  obtain ⟨q, x, y, hq0', hx0, hsol, hxl, hyl⟩ := hloc q0 (kT - ks) hq0 hkT
  have hqform : ∀ t, 0 ≤ t → q t = q0 * Real.exp (-(β / 2) * t) := fun t ht => by
    rw [dsl_linear_unique (fun s hs => (hsol s hs).1) ht, hq0']
  have hgj : ∀ t, T ≤ t → diffusionTechGrowth σ lam (a t) = g + dslPhi σ as D (q (t - T)) := by
    intro t ht
    have e : (q0 * Real.exp (-(β / 2) * (t - T))) ^ 2 = Real.exp (-β * t) := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have hat : a t = as + D * q (t - T) ^ 2 := by
      rw [hqform _ (by linarith), e, diffusion_gap_closed_form hβ ha t]
      unfold diffusionGapPath
      rw [hβdef]
    have k : diffusionTechGrowth σ lam (a t) - diffusionTechGrowth σ lam as =
        σ * ((a t)⁻¹ - as⁻¹) := by
      unfold diffusionTechGrowth; simp only [one_div]; ring
    have hgs : diffusionTechGrowth σ lam as = g := diffusionTechGrowth_star hσ
    rw [hat] at k ⊢
    unfold dslPhi
    linarith
  refine ⟨fun t => ks + x (t - T), fun t => cs + y (t - T), by simp only [sub_self, hx0]; ring,
    fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨-, hxd, hyd, -, hxb, hyb⟩ := hsol (t - T) (by linarith)
    have hmin1 : min ks cs ≤ ks := min_le_left _ _
    have hmin2 : min ks cs ≤ cs := min_le_right _ _
    have hxb' := abs_le.1 hxb
    have hyb' := abs_le.1 hyb
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · refine ((hxd.comp_sub_const t T).const_add ks).congr_deriv ?_
      beta_reduce
      rw [hgj t ht]
      simp only [dslF1]
      rw [hks', hcsd]
      ring
    · refine ((hyd.comp_sub_const t T).const_add cs).congr_deriv ?_
      beta_reduce
      rw [hgj t ht]
      simp only [dslF2]
      rw [hks']
      field_simp
      ring
  · have := (hxl.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)).const_add ks
    simpa [sub_eq_add_neg] using this
  · have := (hyl.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)).const_add cs
    simpa [sub_eq_add_neg] using this

/-- Acemoglu, Proposition 18.3, MS pp. 709–710 (= Exercise 18.8 (2), p. 745), with the saddle
path proved locally: the steady state, gap convergence `a → a*`, `gⱼ → g`, uniqueness of the
limit of a convergent path, and the local saddle path `diffusionSaddleLocalStatement` for the
country's own `gⱼ(·)` (under `f''(k*) < 0`). The global version from every `k(0) > 0`
(`diffusionSaddleStatement`) remains a hypothesis of `proposition_18_3`. -/
theorem proposition_18_3_local {f : ℝ → ℝ} {θ ρ n δ σ g lam : ℝ} (hσ : 0 < σ) (hlam : lam < g)
    (hθ : 0 < θ) (P : CassPrimitives f (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    (hf2 : deriv (deriv f) (cassSteady P) < 0) {a : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t) :
    (∃! k : ℝ, 0 < k ∧ deriv f k = ρ + δ + θ * g) ∧
    deriv f (cassSteady P) = ρ + δ + θ * g ∧ 0 < cassSteadyConsumption P ∧
    Tendsto a atTop (𝓝 (diffusionGapStar σ g lam)) ∧
    Tendsto (fun t => diffusionTechGrowth σ lam (a t)) atTop (𝓝 g) ∧
    (∀ k c : ℝ → ℝ, ∀ kbar cbar : ℝ,
      diffusionRamseyPath f θ ρ n δ (fun t => diffusionTechGrowth σ lam (a t)) k c →
      Tendsto k atTop (𝓝 kbar) → Tendsto c atTop (𝓝 cbar) → 0 < kbar → 0 < cbar →
      kbar = cassSteady P ∧ cbar = cassSteadyConsumption P) ∧
    diffusionSaddleLocalStatement f θ ρ n δ (fun t => diffusionTechGrowth σ lam (a t))
      (cassSteady P) (cassSteadyConsumption P) := by
  have hβ : 0 < σ + g - lam := by linarith
  obtain ⟨hex, hks, -, hcpos, -⟩ :=
    proposition_18_3_steady_state (lam := lam) (A0 := 1) hσ hβ hθ P
  exact ⟨hex, hks, hcpos, diffusion_gap_tendsto hβ ha, diffusion_growth_tendsto hσ hβ ha,
    fun k c kbar cbar hp hk hc hkb hcb =>
      proposition_18_3_limit hθ P hp (diffusion_growth_tendsto hσ hβ ha) hk hc hkb hcb,
    diffusionSaddleStatement_local hσ hlam hθ P hf2 ha⟩

/-- Acemoglu, Exercise 18.9 (3), MS p. 746, local part: with country-specific `ρⱼ, nⱼ, σⱼ, λⱼ`
and gaps `aⱼ(·)`, every country has a local saddle path to its own `(kⱼ*, cⱼ*)`
(`diffusionSaddleStatement_local` country by country). -/
theorem exercise_18_9_3_local {ι : Type*} {f : ℝ → ℝ} {θ δ g : ℝ} (ρ n σ lam : ι → ℝ)
    (hσ : ∀ j, 0 < σ j) (hlam : ∀ j, lam j < g) (hθ : 0 < θ)
    (P : ∀ j, CassPrimitives f (crraUtility θ) (ρ j - n j - (1 - θ) * g) (n j + g + δ))
    (hf2 : ∀ j, deriv (deriv f) (cassSteady (P j)) < 0) (a : ι → ℝ → ℝ)
    (ha : ∀ j t, HasDerivAt (a j) (σ j - (σ j + g - lam j) * a j t) t) (j : ι) :
    diffusionSaddleLocalStatement f θ (ρ j) (n j) δ
      (fun t => diffusionTechGrowth (σ j) (lam j) (a j t)) (cassSteady (P j))
      (cassSteadyConsumption (P j)) :=
  diffusionSaddleStatement_local (hσ j) (hlam j) hθ (P j) (hf2 j) (ha j)

/-- Non-vacuity of the extra hypothesis `f''(k*) < 0`: Cobb–Douglas `f(k) = k^α`, `0 < α < 1`,
has `f'' < 0` at every `k > 0`. -/
theorem dsl_cobbDouglas_second_neg {α k : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hk : 0 < k) :
    deriv (deriv fun x : ℝ => x ^ α) k < 0 := by
  have e : deriv (fun x : ℝ => x ^ α) = fun x => α * x ^ (α - 1) := by
    funext x; exact Real.deriv_rpow_const x α
  rw [e, deriv_const_mul _ (Real.differentiableAt_rpow_const_of_ne _ hk.ne'),
    Real.deriv_rpow_const]
  have := Real.rpow_pos_of_pos hk (α - 1 - 1)
  have h2 : α * (α - 1) < 0 := mul_neg_of_pos_of_neg hα0 (by linarith)
  nlinarith

/-- Non-vacuity of `proposition_18_3_local`: Cobb–Douglas with CRRA utility satisfies all its
hypotheses (for any solution `a` of the gap equation). -/
theorem proposition_18_3_local_instance {α θ ρ n δ σ g lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hd : ρ - n > (1 - θ) * g) (hm : 0 < n + g + δ) (hσ : 0 < σ)
    (hlam : lam < g) {a : ℝ → ℝ} (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t) :
    diffusionSaddleLocalStatement (fun k : ℝ => k ^ α) θ ρ n δ
      (fun t => diffusionTechGrowth σ lam (a t))
      (cassSteady (proposition_18_3_instance hα0 hα1 hθ hθ1 hd hm))
      (cassSteadyConsumption (proposition_18_3_instance hα0 hα1 hθ hθ1 hd hm)) :=
  diffusionSaddleStatement_local hσ hlam hθ _
    (dsl_cobbDouglas_second_neg hα0 hα1 (cassSteady_spec _).1) ha

end DiffusionSaddleLocal

end Acemoglu.TechnologyDiffusion
