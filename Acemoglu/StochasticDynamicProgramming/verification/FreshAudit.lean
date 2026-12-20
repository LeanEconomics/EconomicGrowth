import StochasticDP
import AcemogluDynamicProgramming
import DeterministicDP.EulerEquations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Topology.UnitInterval
import Mathlib.Probability.Martingale.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import LSOverview.SavingsProblem
import LSSelfInsurance.IIDDivergence
import IncompleteMarkets.SIBounded
import LSSearchUnemployment.McCall
import AcemogluDynamicProgramming.ContractionMapping
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import LSSearchUnemployment.WaitingTimes
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import AdditionalApplications.ContinuationValues
set_option autoImplicit false

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Finite Markov chains and expectations as finite sums (Acemoglu §16.1, Exercise 16.1)

Acemoglu's Chapter 16 takes the shock `z(t)` in a finite set `Z = {z₁, …, z_N}` following a
Markov chain with transition probabilities `q_{jj′} = Pr[z(t) = z_j | z(t − 1) = z_{j′}]`,
`q_{jj′} ≥ 0`, `∑_j q_{jj′} = 1` (MS p. 614). Every expectation is then a finite sum. Here
`Z = Fin N` (the states `z_j` indexed by `j`, in increasing order where an order is needed).

* `finiteChain_IsTransition q`: `q` is a transition matrix in the book's convention (columns sum
  to one); `finiteChain_E q f j′ = ∑_j q_{jj′} f(z_j)` is `E[f(z′) | z = z_{j′}]`.
* `finiteChain_histProb q z₀ t h`: the probability of the history `h = (z(1), …, z(t))` given
  `z(0) = z₀`; `finiteChain_EH q z₀ t F = ∑_h Pr(h) F(h)` is `E[F(zᵗ) | z(0)]`.
* `finiteChain_EH_succ` (last-date decomposition, the law of iterated expectations),
  `finiteChain_EH_succ_first` (first-date decomposition), `finiteChain_histProb_sum`.

**The bridge to the measure-theoretic results.** `finiteChain_kernel q` is the Markov kernel
`j′ ↦ ∑_j q_{jj′} δ_{z_j}` (`finiteChain_isMarkovKernel`). The integrals of the
Stokey–Lucas–Prescott formalisation (`StokeyLucasPrescott.StochasticDP`) against it and against
its history kernels `hist` are the book's finite sums: `finiteChain_integral_kernel`
(`∫ f dQ(z_{j′}, ·) = E[f | z_{j′}]`), `finiteChain_integral_hist` (`∫ F dμᵗ = E[F(zᵗ) | z₀]`),
`finiteChain_hist_real_singleton` (`μᵗ({h}) = Pr(h)`), and almost-sure statements are statements
about histories of positive probability (`finiteChain_ae_iff`). `finiteChain_isMonotoneTF_iff`
identifies the book's monotone chain (Assumption 16.6(iii)) with SLP's monotone transition
function.

* `exercise_16_1`: Assumption 16.6(iii) holds iff the tail sums `∑_{j ≥ j̄} q_{jj′}` are
  nondecreasing in `j′`, i.e. the conditional distributions increase in the sense of first-order
  stochastic dominance (`exercise_16_1_fosd`).
-/

namespace Acemoglu.StochasticDynamicProgramming

open MeasureTheory ProbabilityTheory Set Filter Topology
open StokeyLucasPrescott.StochasticDP

section FiniteChain

variable {N : ℕ}

/-- A metric on `Z = Fin N` inducing its (discrete) topology, `d(z_j, z_k) = |j − k|`, for the
results of SLP that are stated on metric spaces. Mathlib has no metric instance on `Fin N`; this
one is used locally in proofs (`let _ := finiteChain_metric N`), and its topology is the
existing one definitionally. -/
noncomputable abbrev finiteChain_metric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i : ℕ)) Fin.val_injective inferInstance).replaceTopology
    (by
      have h1 : @DiscreteTopology (Fin N)
          (TopologicalSpace.induced (fun i : Fin N => (i : ℕ)) inferInstance) :=
        @DiscreteTopology.of_continuous_injective _ _ (TopologicalSpace.induced _ inferInstance) _ _
          _ continuous_induced_dom Fin.val_injective
      exact (DiscreteTopology.eq_bot).trans (@DiscreteTopology.eq_bot _ _ h1).symm)

/-- Acemoglu, MS p. 614: `q_{jj′} = Pr[z(t) = z_j | z(t − 1) = z_{j′}]` is a transition matrix:
`q_{jj′} ≥ 0` and `∑_j q_{jj′} = 1` for each `j′`. -/
def finiteChain_IsTransition (q : Fin N → Fin N → ℝ) : Prop :=
  (∀ j j', 0 ≤ q j j') ∧ ∀ j', ∑ j, q j j' = 1

/-- The conditional expectation `E[f(z′) | z = z_{j′}] = ∑_j q_{jj′} f(z_j)` (MS p. 626). -/
def finiteChain_E (q : Fin N → Fin N → ℝ) (f : Fin N → ℝ) (j' : Fin N) : ℝ :=
  ∑ j, q j j' * f j

/-- The Markov kernel of the chain, `j′ ↦ ∑_j q_{jj′} δ_{z_j}`. -/
noncomputable def finiteChain_kernel (q : Fin N → Fin N → ℝ) : Kernel (Fin N) (Fin N) :=
  Kernel.ofFunOfCountable fun j' => ∑ j, ENNReal.ofReal (q j j') • Measure.dirac j

theorem finiteChain_kernel_singleton (q : Fin N → Fin N → ℝ) (j' k : Fin N) :
    finiteChain_kernel q j' {k} = ENNReal.ofReal (q k j') := by
  change (∑ j, ENNReal.ofReal (q j j') • Measure.dirac j) {k} = _
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton k),
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ k]
  simp

theorem finiteChain_isMarkovKernel {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q) :
    IsMarkovKernel (finiteChain_kernel q) := by
  refine ⟨fun j' => ⟨?_⟩⟩
  change (∑ j, ENNReal.ofReal (q j j') • Measure.dirac j) univ = 1
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hq.1 j j', hq.2 j', ENNReal.ofReal_one]

theorem finiteChain_kernel_real_singleton {q : Fin N → Fin N → ℝ}
    (hq : finiteChain_IsTransition q) (j' k : Fin N) :
    (finiteChain_kernel q j').real {k} = q k j' := by
  rw [measureReal_def, finiteChain_kernel_singleton, ENNReal.toReal_ofReal (hq.1 k j')]

/-- **The one-step bridge**: the integral against the chain's kernel is the book's finite sum,
`∫ f(z′) Q(z_{j′}, dz′) = ∑_j q_{jj′} f(z_j)`. -/
theorem finiteChain_integral_kernel {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (f : Fin N → ℝ) (j' : Fin N) :
    ∫ z, f z ∂finiteChain_kernel q j' = finiteChain_E q f j' := by
  have := finiteChain_isMarkovKernel hq
  rw [integral_fintype Integrable.of_finite]
  simp only [finiteChain_kernel_real_singleton hq, smul_eq_mul, finiteChain_E]

/-- `E[·|z]` of a function bounded by `B` is bounded by `B`. -/
theorem finiteChain_abs_E_le {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {f : Fin N → ℝ} {B : ℝ} (hB : ∀ j, |f j| ≤ B) (j' : Fin N) :
    |finiteChain_E q f j'| ≤ B := by
  unfold finiteChain_E
  calc |∑ j, q j j' * f j| ≤ ∑ j, |q j j' * f j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, q j j' * B := Finset.sum_le_sum fun j _ => by
        rw [abs_mul, abs_of_nonneg (hq.1 j j')]
        exact mul_le_mul_of_nonneg_left (hB j) (hq.1 j j')
    _ = B := by rw [← Finset.sum_mul, hq.2 j', one_mul]

theorem finiteChain_E_mono {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {f g : Fin N → ℝ} (hfg : ∀ j, f j ≤ g j) (j' : Fin N) :
    finiteChain_E q f j' ≤ finiteChain_E q g j' :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hfg j) (hq.1 j j')

theorem finiteChain_E_sub (q : Fin N → Fin N → ℝ) (f g : Fin N → ℝ) (j' : Fin N) :
    finiteChain_E q f j' - finiteChain_E q g j' = finiteChain_E q (fun j => f j - g j) j' := by
  simp only [finiteChain_E, ← Finset.sum_sub_distrib, mul_sub]

theorem finiteChain_E_const {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q) (c : ℝ)
    (j' : Fin N) : finiteChain_E q (fun _ => c) j' = c := by
  rw [finiteChain_E, ← Finset.sum_mul, hq.2 j', one_mul]

/-- The probability `Pr[z(1), …, z(t) | z(0) = z₀]` of a history, as the product of the
transition probabilities along it (recursion on the last date). -/
def finiteChain_histProb (q : Fin N → Fin N → ℝ) (z₀ : Fin N) :
    (t : ℕ) → (Fin t → Fin N) → ℝ
  | 0, _ => 1
  | t + 1, h => finiteChain_histProb q z₀ t (Fin.init h) *
      q (h (Fin.last t)) (lastState z₀ (Fin.init h))

theorem finiteChain_histProb_nonneg {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (z₀ : Fin N) (t : ℕ) (h : Fin t → Fin N) : 0 ≤ finiteChain_histProb q z₀ t h := by
  induction t with
  | zero => exact zero_le_one
  | succ t ih => exact mul_nonneg (ih _) (hq.1 _ _)

/-- `E[F(zᵗ) | z(0) = z₀] = ∑_{zᵗ} Pr(zᵗ) F(zᵗ)`. -/
def finiteChain_EH (q : Fin N → Fin N → ℝ) (z₀ : Fin N) (t : ℕ) (F : (Fin t → Fin N) → ℝ) :
    ℝ :=
  ∑ h, finiteChain_histProb q z₀ t h * F h

theorem finiteChain_EH_zero (q : Fin N → Fin N → ℝ) (z₀ : Fin N) (F : (Fin 0 → Fin N) → ℝ) :
    finiteChain_EH q z₀ 0 F = F Fin.elim0 := by
  rw [finiteChain_EH, Fintype.sum_unique]
  simp only [finiteChain_histProb, one_mul]
  exact congrArg F (Subsingleton.elim _ _)

/-- **The law of iterated expectations** (last-date decomposition):
`E[F(zᵗ⁺¹) | z₀] = E[E[F(zᵗ, z′) | z(t)] | z₀]`. -/
theorem finiteChain_EH_succ (q : Fin N → Fin N → ℝ) (z₀ : Fin N) (t : ℕ)
    (F : (Fin (t + 1) → Fin N) → ℝ) :
    finiteChain_EH q z₀ (t + 1) F =
      finiteChain_EH q z₀ t fun h =>
        finiteChain_E q (fun j => F (Fin.snoc h j)) (lastState z₀ h) := by
  unfold finiteChain_EH finiteChain_E
  rw [← (Fin.snocEquiv fun _ => Fin N).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ((Fin.snocEquiv fun _ => Fin N) (j, h)) = (Fin.snoc h j : Fin (t + 1) → Fin N) := by
    funext x; rw [Fin.snocEquiv_apply]
  rw [e]
  simp only [finiteChain_histProb, Fin.init_snoc, Fin.snoc_last]
  ring

theorem finiteChain_EH_const {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (z₀ : Fin N) (t : ℕ) (c : ℝ) : finiteChain_EH q z₀ t (fun _ => c) = c := by
  induction t with
  | zero => exact finiteChain_EH_zero q z₀ _
  | succ t ih =>
    rw [finiteChain_EH_succ]
    simp only [finiteChain_E_const hq]
    exact ih

/-- The probabilities of the histories of length `t` sum to one. -/
theorem finiteChain_histProb_sum {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (z₀ : Fin N) (t : ℕ) : ∑ h, finiteChain_histProb q z₀ t h = 1 := by
  have := finiteChain_EH_const hq z₀ t 1
  simpa [finiteChain_EH] using this

theorem finiteChain_EH_mono {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (z₀ : Fin N) (t : ℕ) {F G : (Fin t → Fin N) → ℝ} (hFG : ∀ h, F h ≤ G h) :
    finiteChain_EH q z₀ t F ≤ finiteChain_EH q z₀ t G :=
  Finset.sum_le_sum fun h _ =>
    mul_le_mul_of_nonneg_left (hFG h) (finiteChain_histProb_nonneg hq z₀ t h)

theorem finiteChain_abs_EH_le {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (z₀ : Fin N) (t : ℕ) {F : (Fin t → Fin N) → ℝ} {B : ℝ} (hB : ∀ h, |F h| ≤ B) :
    |finiteChain_EH q z₀ t F| ≤ B := by
  rw [abs_le]
  constructor
  · have := finiteChain_EH_mono hq z₀ t (F := fun _ => -B) (G := F) fun h => (abs_le.1 (hB h)).1
    rwa [finiteChain_EH_const hq] at this
  · have := finiteChain_EH_mono hq z₀ t (F := F) (G := fun _ => B) fun h => (abs_le.1 (hB h)).2
    rwa [finiteChain_EH_const hq] at this

theorem finiteChain_EH_add (q : Fin N → Fin N → ℝ) (z₀ : Fin N) (t : ℕ)
    (F G : (Fin t → Fin N) → ℝ) :
    finiteChain_EH q z₀ t (fun h => F h + G h) =
      finiteChain_EH q z₀ t F + finiteChain_EH q z₀ t G := by
  simp only [finiteChain_EH, mul_add, Finset.sum_add_distrib]

theorem finiteChain_EH_const_mul (q : Fin N → Fin N → ℝ) (z₀ : Fin N) (t : ℕ) (c : ℝ)
    (F : (Fin t → Fin N) → ℝ) :
    finiteChain_EH q z₀ t (fun h => c * F h) = c * finiteChain_EH q z₀ t F := by
  simp only [finiteChain_EH, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => by ring

/-- **The bridge for histories**: the integral against SLP's history kernel `μᵗ(z₀, ·)` of the
chain is the book's finite sum `∑_{zᵗ} Pr(zᵗ) F(zᵗ)`. -/
theorem finiteChain_integral_hist {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (t : ℕ) (z₀ : Fin N) (F : (Fin t → Fin N) → ℝ) :
    ∫ h, F h ∂hist (finiteChain_kernel q) t z₀ = finiteChain_EH q z₀ t F := by
  have := finiteChain_isMarkovKernel hq
  induction t with
  | zero => rw [integral_hist_zero, finiteChain_EH_zero]
  | succ t ih =>
    have := ex_8_8a (finiteChain_kernel q) (t + 1)
    rw [ex_8_8c_last _ t z₀ Integrable.of_finite, finiteChain_EH_succ, ← ih]
    simp only [finiteChain_integral_kernel hq]

/-- Under SLP's history kernel, the history `h` has the book's probability `Pr(h)`. -/
theorem finiteChain_hist_real_singleton {q : Fin N → Fin N → ℝ}
    (hq : finiteChain_IsTransition q) (t : ℕ) (z₀ : Fin N) (h : Fin t → Fin N) :
    (hist (finiteChain_kernel q) t z₀).real {h} = finiteChain_histProb q z₀ t h := by
  have := finiteChain_isMarkovKernel hq
  have := ex_8_8a (finiteChain_kernel q) t
  have h1 := finiteChain_integral_hist hq t z₀ fun h' => if h' = h then 1 else 0
  rw [integral_fintype Integrable.of_finite] at h1
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq' Finset.univ h,
    Finset.mem_univ, ↓reduceIte, finiteChain_EH] at h1
  exact h1

/-- **Almost surely = at every history of positive probability.** -/
theorem finiteChain_ae_iff {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (t : ℕ) (z₀ : Fin N) (P : (Fin t → Fin N) → Prop) :
    (∀ᵐ h ∂hist (finiteChain_kernel q) t z₀, P h) ↔
      ∀ h, 0 < finiteChain_histProb q z₀ t h → P h := by
  have := finiteChain_isMarkovKernel hq
  have := ex_8_8a (finiteChain_kernel q) t
  rw [ae_iff_of_countable]
  refine forall_congr' fun h => ?_
  have e : hist (finiteChain_kernel q) t z₀ {h} ≠ 0 ↔ 0 < finiteChain_histProb q z₀ t h := by
    rw [← finiteChain_hist_real_singleton hq, measureReal_def,
      ENNReal.toReal_pos_iff, ← pos_iff_ne_zero]
    exact ⟨fun hp => ⟨hp, measure_lt_top _ _⟩, fun hp => hp.1⟩
  rw [e]

/-- SLP's Markov operator on the chain is `E[f(z′) | z]`. -/
theorem finiteChain_markovOpR {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (f : Fin N → ℝ) : markovOpR (finiteChain_kernel q) f = finiteChain_E q f :=
  funext fun j' => finiteChain_integral_kernel hq f j'

/-- Acemoglu, Assumption 16.6(iii), MS p. 621: the chain is **monotone**: for every
nondecreasing `f : Z → ℝ`, `E[f(z′) | z]` is nondecreasing in `z`. -/
def assumption_16_6_iii (q : Fin N → Fin N → ℝ) : Prop :=
  ∀ f : Fin N → ℝ, Monotone f → Monotone (finiteChain_E q f)

/-- The book's monotone chain is SLP's monotone transition function (SLP p. 220). -/
theorem finiteChain_isMonotoneTF_iff {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q) :
    IsMonotoneTF (finiteChain_kernel q) ↔ assumption_16_6_iii q := by
  constructor
  · intro h f hf
    rw [← finiteChain_markovOpR hq]
    exact h f (measurable_of_countable f) ⟨∑ j, |f j|, fun z =>
      Finset.single_le_sum (f := fun j => |f j|) (fun j _ => abs_nonneg _) (Finset.mem_univ z)⟩ hf
  · intro h f _ _ hf
    rw [finiteChain_markovOpR hq]
    exact h f hf

/-- The tail sum `∑_{j ≥ j̄} q_{jj′}`, `Pr[z′ ≥ z_{j̄} | z = z_{j′}]`. -/
def finiteChain_tail (q : Fin N → Fin N → ℝ) (jbar j' : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => jbar ≤ j), q j j'

/-- Abel summation: if `D 0 = 0`, `D m = 0`, all `D n ≥ 0` and `F` is nondecreasing, then
`∑_{n < m} (D n − D (n + 1)) F n ≥ 0`. -/
theorem finiteChain_abel {D F : ℕ → ℝ} (hF : Monotone F) (hD : ∀ n, 0 ≤ D n) (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1), (D n - D (n + 1)) * F n =
      D 0 * F 0 - D (m + 1) * F m +
        ∑ n ∈ Finset.range m, D (n + 1) * (F (n + 1) - F n) ∧
    0 ≤ ∑ n ∈ Finset.range m, D (n + 1) * (F (n + 1) - F n) := by
  refine ⟨?_, Finset.sum_nonneg fun n _ =>
    mul_nonneg (hD _) (sub_nonneg.2 (hF (Nat.le_succ n)))⟩
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- **Exercise 16.1** (Acemoglu, MS p. 641; the claim on MS p. 621): with `z_j` increasing in
`j`, the chain is monotone (Assumption 16.6(iii)) if and only if for all `j̄` and `j′ ≤ j″`,
`∑_{j ≥ j̄} q_{jj″} ≥ ∑_{j ≥ j̄} q_{jj′}`. -/
theorem exercise_16_1 {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q) :
    assumption_16_6_iii q ↔
      ∀ jbar j' j'', j' ≤ j'' → finiteChain_tail q jbar j' ≤ finiteChain_tail q jbar j'' := by
  constructor
  · intro h jbar j' j'' hj
    have hmono : Monotone fun j : Fin N => if jbar ≤ j then (1 : ℝ) else 0 := by
      intro a b hab
      by_cases ha : jbar ≤ a
      · simp [ha, ha.trans hab]
      · by_cases hb : jbar ≤ b <;> simp [ha, hb]
    have := h _ hmono hj
    simpa [finiteChain_E, finiteChain_tail, Finset.sum_filter] using this
  · intro h f hf j' j'' hj
    obtain _ | M := N
    · exact j'.elim0
    -- the differences `d_n = q_{nj″} − q_{nj′}`, their tails `D`, and `f` on `ℕ`
    set d : ℕ → ℝ := fun n => if hn : n < M + 1 then q ⟨n, hn⟩ j'' - q ⟨n, hn⟩ j' else 0
    set D : ℕ → ℝ := fun n => ∑ k ∈ Finset.range (M + 1), if n ≤ k then d k else 0
    set F : ℕ → ℝ := fun n => f ⟨min n M, by omega⟩
    have hFm : Monotone F := fun a b hab => hf (Fin.mk_le_mk.2 (min_le_min_right M hab))
    have hD : ∀ n, 0 ≤ D n := by
      intro n
      by_cases hn : n < M + 1
      · have e : D n = finiteChain_tail q ⟨n, hn⟩ j'' - finiteChain_tail q ⟨n, hn⟩ j' := by
          simp only [D, finiteChain_tail, Finset.sum_filter, ← Finset.sum_sub_distrib]
          rw [← Fin.sum_univ_eq_sum_range (fun k => if n ≤ k then d k else 0)]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hnk : n ≤ k.val
          · have hk : (⟨n, hn⟩ : Fin (M + 1)) ≤ k := Fin.mk_le_mk.2 hnk
            simp only [hnk, hk, ↓reduceIte, d, k.2, ↓reduceDIte]
          · have hk : ¬ (⟨n, hn⟩ : Fin (M + 1)) ≤ k := fun hk => hnk (Fin.mk_le_mk.1 hk)
            simp only [hnk, hk, ↓reduceIte, sub_zero]
        rw [e, sub_nonneg]
        exact h _ j' j'' hj
      · refine Finset.sum_nonneg fun k hk => ?_
        have : ¬ n ≤ k := by rw [Finset.mem_range] at hk; omega
        simp [this]
    have hstep : ∀ n < M + 1, D n - D (n + 1) = d n := by
      intro n hn
      simp only [D, ← Finset.sum_sub_distrib]
      have : ∀ k, ((if n ≤ k then d k else 0) - if n + 1 ≤ k then d k else 0) =
          if n = k then d k else 0 := fun k => by
        by_cases h1 : n = k
        · subst h1; simp
        · by_cases h2 : n + 1 ≤ k
          · simp [h1, h2, show n ≤ k by omega]
          · simp [h1, h2, show ¬ n ≤ k by omega]
      simp only [this, Finset.sum_ite_eq, Finset.mem_range, hn, ↓reduceIte]
    have hD0 : D 0 = 0 := by
      simp only [D, zero_le, ↓reduceIte]
      rw [← Fin.sum_univ_eq_sum_range d]
      simp only [d, Fin.is_lt, ↓reduceDIte, Fin.eta, Finset.sum_sub_distrib, hq.2, sub_self]
    have hDM : D (M + 1) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have : ¬ M + 1 ≤ k := by rw [Finset.mem_range] at hk; omega
        simp [this]
    have hsum : finiteChain_E q f j'' - finiteChain_E q f j' =
        ∑ n ∈ Finset.range (M + 1), (D n - D (n + 1)) * F n := by
      rw [Finset.sum_congr rfl fun n hn => by rw [hstep n (Finset.mem_range.1 hn)],
        ← Fin.sum_univ_eq_sum_range (fun n => d n * F n)]
      simp only [finiteChain_E, ← Finset.sum_sub_distrib, ← sub_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [d, F, k.2, ↓reduceDIte, Fin.eta, Nat.min_eq_left (Nat.lt_succ_iff.1 k.2)]
    obtain ⟨e, hpos⟩ := finiteChain_abel hFm hD M
    have : 0 ≤ finiteChain_E q f j'' - finiteChain_E q f j' := by
      rw [hsum, e, hD0, hDM]; linarith
    linarith

/-- Exercise 16.1, second question: the tail-sum condition says that the conditional distribution
of `z′` given `z_{j″}` first-order stochastically dominates the one given `z_{j′}` (`j′ ≤ j″`):
`Pr[z′ ≥ z_{j̄} | z_{j″}] ≥ Pr[z′ ≥ z_{j̄} | z_{j′}]` for every threshold, equivalently
`Pr[z′ < z_{j̄} | z_{j″}] ≤ Pr[z′ < z_{j̄} | z_{j′}]`. -/
theorem exercise_16_1_fosd {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (hmono : assumption_16_6_iii q) (jbar : Fin N) {j' j'' : Fin N} (hj : j' ≤ j'') :
    ∑ j ∈ Finset.univ.filter (fun j => j < jbar), q j j'' ≤
      ∑ j ∈ Finset.univ.filter (fun j => j < jbar), q j j' := by
  have ht := (exercise_16_1 hq).1 hmono jbar j' j'' hj
  have hsplit : ∀ j', ∑ j ∈ Finset.univ.filter (fun j => j < jbar), q j j' =
      1 - finiteChain_tail q jbar j' := fun j' => by
    rw [← hq.2 j', finiteChain_tail, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j => j < jbar)]
    simp only [not_lt, add_sub_cancel_right]
  rw [hsplit, hsplit]
  linarith

end FiniteChain

end Acemoglu.StochasticDynamicProgramming

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Problems B1 and B2 on a finite Markov chain (Acemoglu §16.1–16.2)

The state `x ∈ X`, the shock `z ∈ Z = Fin N` with transition matrix `q`, the payoff
`U(x, y, z)`, the constraint `y ∈ G(x, z)` and the discount factor `β`. A **plan** is SLP's
`Plan X (Fin N)`: `π t h = x̃[zᵗ]` is next period's state chosen at date `t` after the history
`zᵗ = (z(0), h)`, `h = (z(1), …, z(t))`, with `x̃[z⁻¹] = x(0)` (`stochBellman_prev`). All
expectations are the finite sums of `FiniteChain`.

* `stochBellman_Phi` (the feasible plans `Φ(x(0), z(0))`, MS p. 618), `stochBellman_uN`
  (expected discounted payoffs up to date `n`), `stochBellman_Ubar` (`Ū(x, z(0))`, MS p. 621),
  `stochBellman_Vstar` (Problem B1, MS p. 617), `stochBellman_rhs`, `stochBellman_ProblemB2`
  (Problem B2, the Bellman equation (16.4)), `stochBellman_policy` (`Π(x, z)`, (16.5)).
* `example_16_1_*`, `equation_16_3`: the stochastic growth model of Example 16.1 and its
  Bellman equation (16.3).
* `assumption_16_1`, `assumption_16_1_of_bounded`: bounded payoffs give Assumption 16.1.
* The bridge to SLP's measure-theoretic plans: `stochBellman_xState`, `stochBellman_ret_eq`,
  `stochBellman_isFeasible_iff`, `stochBellman_uN_eq`, `stochBellman_rhs_eq`,
  `stochBellman_solvesFE_iff`, `stochBellman_planValue_eq`, `stochBellman_vStar_eq`.
* `lemma_16_1` (from SLP `uN_succ`), `exercise_16_2`.
* `equation_16_8`, `equation_16_9`, `equation_16_10_16_11` (the ε-characterisations).
* `stochBellman_telescope`: along any plan,
  `uₙ + βⁿ⁺¹E[V(x̃[zⁿ], z(n+1))] = V(x(0), z(0)) + ∑_{t ≤ n} βᵗ E[gap_t]`, where
  `gap_t = U + βE[V(x̃[zᵗ], z′) | z(t)] − V(x̃[zᵗ⁻¹], z(t))`. The proofs of Theorems 16.1 and 16.2
  rest on it.
* `theorem_16_1_ii`: a solution of (16.4) satisfying `βᵗE[V(x̃[zᵗ⁻¹], z(t))] → 0` along all
  feasible plans is `V*` (Assumption 16.1 only; Assumption 16.2 is not needed).
* `theorem_16_2_ae` (the corrected principle of optimality: (16.6) holds at every history of
  positive probability) and `theorem_16_2_ii_ae` (a plan satisfying (16.6) at those histories is
  optimal), for a solution `V = V*` of (16.4) with the limit condition; `theorem_16_2_ae_measure`
  is the same statement in the almost-sure form of SLP's Theorem 9.4.
* `stochBellman_unique_bounded`: (16.4) has at most one bounded solution.
-/

namespace Acemoglu.StochasticDynamicProgramming

open MeasureTheory ProbabilityTheory Set Filter Topology
open StokeyLucasPrescott.StochasticDP

section SequenceProblem

variable {X : Type*} {N : ℕ}

/-- `x̃[zᵗ⁻¹]`, the state at date `t` along a plan: `x(0)` at `t = 0`, then the choice made at
date `t − 1`. -/
def stochBellman_prev (x₀ : X) (π : Plan X (Fin N)) : (t : ℕ) → (Fin t → Fin N) → X
  | 0, _ => x₀
  | t + 1, h => π t (Fin.init h)

/-- Acemoglu, MS p. 618: the feasible plans `Φ(x(0), z(0))`, `x̃[zᵗ] ∈ G(x̃[zᵗ⁻¹], z(t))`. -/
def stochBellman_Phi (G : X × Fin N → Set X) (x₀ : X) (z₀ : Fin N) : Set (Plan X (Fin N)) :=
  {π | ∀ t h, π t h ∈ G (stochBellman_prev x₀ π t h, lastState z₀ h)}

/-- The payoff at date `t`, `U(x̃[zᵗ⁻¹], x̃[zᵗ], z(t))`. -/
def stochBellman_ret (U : X × X × Fin N → ℝ) (x₀ : X) (z₀ : Fin N) (π : Plan X (Fin N))
    (t : ℕ) (h : Fin t → Fin N) : ℝ :=
  U (stochBellman_prev x₀ π t h, π t h, lastState z₀ h)

/-- `E[∑_{t ≤ n} βᵗ U(x̃[zᵗ⁻¹], x̃[zᵗ], z(t)) | z(0)]`. -/
def stochBellman_uN (q : Fin N → Fin N → ℝ) (U : X × X × Fin N → ℝ) (β : ℝ) (x₀ : X)
    (z₀ : Fin N) (π : Plan X (Fin N)) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (n + 1), β ^ t * finiteChain_EH q z₀ t (stochBellman_ret U x₀ z₀ π t)

/-- Acemoglu, MS p. 621: `Ū(x, z(0)) = lim_n E[∑_{t ≤ n} βᵗ U(…) | z(0)]` (Assumption 16.1 makes
the limit exist). -/
noncomputable def stochBellman_Ubar (q : Fin N → Fin N → ℝ) (U : X × X × Fin N → ℝ) (β : ℝ)
    (x₀ : X) (z₀ : Fin N) (π : Plan X (Fin N)) : ℝ :=
  limUnder atTop (stochBellman_uN q U β x₀ z₀ π)

/-- Acemoglu, Problem B1, MS p. 617: `V*(x(0), z(0)) = sup_{x ∈ Φ(x(0), z(0))} Ū(x, z(0))`
(in `[−∞, +∞]`). -/
noncomputable def stochBellman_Vstar (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X)
    (U : X × X × Fin N → ℝ) (β : ℝ) (x₀ : X) (z₀ : Fin N) : EReal :=
  ⨆ π ∈ stochBellman_Phi G x₀ z₀, (stochBellman_Ubar q U β x₀ z₀ π : EReal)

/-- The right side of (16.4): `U(x, y, z) + βE[V(y, z′) | z]`. -/
def stochBellman_rhs (q : Fin N → Fin N → ℝ) (U : X × X × Fin N → ℝ) (β : ℝ)
    (V : X × Fin N → ℝ) (s : X × Fin N) (y : X) : ℝ :=
  U (s.1, y, s.2) + β * finiteChain_E q (fun j => V (y, j)) s.2

/-- Acemoglu, Problem B2 (16.4), MS p. 618:
`V(x, z) = sup_{y ∈ G(x, z)} {U(x, y, z) + βE[V(y, z′) | z]}` for all `x`, `z`. -/
def stochBellman_ProblemB2 (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X)
    (U : X × X × Fin N → ℝ) (β : ℝ) (V : X × Fin N → ℝ) : Prop :=
  ∀ s, IsLUB (stochBellman_rhs q U β V s '' G s) (V s)

/-- Acemoglu, (16.5), MS p. 618: the maximizers `Π(x, z)` of (16.4). -/
def stochBellman_policy (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X) (U : X × X × Fin N → ℝ)
    (β : ℝ) (V : X × Fin N → ℝ) (s : X × Fin N) : Set X :=
  {y | y ∈ G s ∧ V s = stochBellman_rhs q U β V s y}

/-- Acemoglu, Assumption 16.1, MS p. 619: `G` is nonempty-valued, and along every feasible plan
the limit of the expected discounted payoffs exists and is finite. -/
structure assumption_16_1 (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X) (U : X × X × Fin N → ℝ)
    (β : ℝ) : Prop where
  nonempty : ∀ s, (G s).Nonempty
  limit : ∀ x₀ z₀, ∀ π ∈ stochBellman_Phi G x₀ z₀,
    ∃ L : ℝ, Tendsto (stochBellman_uN q U β x₀ z₀ π) atTop (𝓝 L)

/-! ### Example 16.1: the stochastic growth model -/

/-- Example 16.1, MS p. 616: `U(k, k′, z) = u(f(k, z) + (1 − δ)k − k′)`. -/
def example_16_1_U (u : ℝ → ℝ) (f : ℝ → Fin N → ℝ) (δ : ℝ) (p : ℝ × ℝ × Fin N) : ℝ :=
  u (f p.1 p.2.2 + (1 - δ) * p.1 - p.2.1)

/-- Example 16.1, MS p. 616: next period's capital `k′ ∈ [0, f(k, z) + (1 − δ)k]`. -/
def example_16_1_G (f : ℝ → Fin N → ℝ) (δ : ℝ) (s : ℝ × Fin N) : Set ℝ :=
  Icc 0 (f s.1 s.2 + (1 - δ) * s.1)

/-- Example 16.1, MS p. 616: along a plan `k̃`, the payoff is the utility of consumption
`c̃[zᵗ] = f(k̃[zᵗ⁻¹], z(t)) + (1 − δ)k̃[zᵗ⁻¹] − k̃[zᵗ]` (resource constraint (16.1)), and the plan
is feasible iff consumption and capital are nonnegative. -/
theorem example_16_1 (u : ℝ → ℝ) (f : ℝ → Fin N → ℝ) (δ : ℝ) (k₀ : ℝ) (z₀ : Fin N)
    (k : Plan ℝ (Fin N)) :
    (∀ t h, stochBellman_ret (example_16_1_U u f δ) k₀ z₀ k t h =
      u (f (stochBellman_prev k₀ k t h) (lastState z₀ h) +
        (1 - δ) * stochBellman_prev k₀ k t h - k t h)) ∧
    (k ∈ stochBellman_Phi (example_16_1_G f δ) k₀ z₀ ↔ ∀ t h, 0 ≤ k t h ∧
      0 ≤ f (stochBellman_prev k₀ k t h) (lastState z₀ h) +
        (1 - δ) * stochBellman_prev k₀ k t h - k t h) := by
  refine ⟨fun t h => rfl, forall_congr' fun t => forall_congr' fun h => ?_⟩
  simp only [example_16_1_G, mem_Icc, sub_nonneg]

/-- Acemoglu, (16.3), MS p. 617: the Bellman equation of Example 16.1,
`V(k, z) = sup_{y ∈ [0, f(k, z) + (1 − δ)k]} {u(f(k, z) + (1 − δ)k − y) + βE[V(y, z′) | z]}`,
is Problem B2 for `example_16_1_U` and `example_16_1_G`. -/
theorem equation_16_3 (q : Fin N → Fin N → ℝ) (u : ℝ → ℝ) (f : ℝ → Fin N → ℝ) (δ β : ℝ)
    (V : ℝ × Fin N → ℝ) :
    stochBellman_ProblemB2 q (example_16_1_G f δ) (example_16_1_U u f δ) β V ↔
      ∀ k z, IsLUB ((fun y => u (f k z + (1 - δ) * k - y) + β * ∑ j, q j z * V (y, j)) ''
        Icc 0 (f k z + (1 - δ) * k)) (V (k, z)) :=
  ⟨fun h k z => h (k, z), fun h s => h s.1 s.2⟩

/-! ### Basic facts -/

theorem stochBellman_Ubar_eq {q : Fin N → Fin N → ℝ} {U : X × X × Fin N → ℝ} {β : ℝ} {x₀ : X}
    {z₀ : Fin N} {π : Plan X (Fin N)} {L : ℝ}
    (h : Tendsto (stochBellman_uN q U β x₀ z₀ π) atTop (𝓝 L)) :
    stochBellman_Ubar q U β x₀ z₀ π = L :=
  h.limUnder_eq

theorem stochBellman_prev_zero (x₀ : X) (π : Plan X (Fin N)) (h : Fin 0 → Fin N) :
    stochBellman_prev x₀ π 0 h = x₀ := rfl

theorem stochBellman_prev_snoc (x₀ : X) (π : Plan X (Fin N)) (t : ℕ) (h : Fin t → Fin N)
    (j : Fin N) : stochBellman_prev x₀ π (t + 1) (Fin.snoc h j) = π t h := by
  simp only [stochBellman_prev, Fin.init_snoc]

/-- The set `X_G = {(x, y, z) : y ∈ G(x, z)}` (Assumption 16.2). -/
def stochBellman_XG (G : X × Fin N → Set X) : Set (X × X × Fin N) := {p | p.2.1 ∈ G (p.1, p.2.2)}

theorem stochBellman_ret_mem {G : X × Fin N → Set X} {x₀ : X} {z₀ : Fin N} {π : Plan X (Fin N)}
    (hπ : π ∈ stochBellman_Phi G x₀ z₀) (t : ℕ) (h : Fin t → Fin N) :
    (stochBellman_prev x₀ π t h, π t h, lastState z₀ h) ∈ stochBellman_XG G :=
  hπ t h

/-- Bounded payoffs give Assumption 16.1 (MS p. 621: "Assumption 16.1 ensures that all values are
bounded"; here the converse direction used in the text). -/
theorem assumption_16_1_of_bounded {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hne : ∀ s, (G s).Nonempty) {B : ℝ} (hB : ∀ p ∈ stochBellman_XG G, |U p| ≤ B) :
    assumption_16_1 q G U β := by
  refine ⟨hne, fun x₀ z₀ π hπ => ?_⟩
  have hs : Summable fun t => β ^ t *
      finiteChain_EH q z₀ t (stochBellman_ret U x₀ z₀ π t) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ0 hβ1).mul_right B)
      fun t => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t)]
    exact mul_le_mul_of_nonneg_left (finiteChain_abs_EH_le hq z₀ t fun h =>
      hB _ (stochBellman_ret_mem hπ t h)) (pow_nonneg hβ0 t)
  exact ⟨_, hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)⟩

/-! ### The bridge to SLP's plans -/

variable [MeasurableSpace X]

theorem stochBellman_xState (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X)
    (U : X × X × Fin N → ℝ) (β : ℝ) (x₀ : X) (z₀ : Fin N) (π : Plan X (Fin N)) (t : ℕ)
    (h : Fin t → Fin N) :
    xState (Model.first (finiteChain_kernel q) G U β) (x₀, z₀) π t h =
      stochBellman_prev x₀ π t h := by
  cases t <;> rfl

theorem stochBellman_state (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X)
    (U : X × X × Fin N → ℝ) (β : ℝ) (x₀ : X) (z₀ : Fin N) (π : Plan X (Fin N)) (t : ℕ)
    (h : Fin t → Fin N) :
    state (Model.first (finiteChain_kernel q) G U β) (x₀, z₀) π t h =
      (stochBellman_prev x₀ π t h, lastState z₀ h) := by
  rw [state, stochBellman_xState]

theorem stochBellman_ret_eq (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X)
    (U : X × X × Fin N → ℝ) (β : ℝ) (x₀ : X) (z₀ : Fin N) (π : Plan X (Fin N)) (t : ℕ)
    (h : Fin t → Fin N) :
    ret (Model.first (finiteChain_kernel q) G U β) (x₀, z₀) π t h =
      stochBellman_ret U x₀ z₀ π t h := by
  simp only [ret, stochBellman_state, stochBellman_ret]

/-- Feasibility in SLP's sense (measurable and `π_t ∈ Γ(s_t)`) is the book's `Φ(x(0), z(0))`:
on finite histories every plan is measurable. -/
theorem stochBellman_isFeasible_iff (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X)
    (U : X × X × Fin N → ℝ) (β : ℝ) (x₀ : X) (z₀ : Fin N) (π : Plan X (Fin N)) :
    IsFeasible (Model.first (finiteChain_kernel q) G U β) (x₀, z₀) π ↔
      π ∈ stochBellman_Phi G x₀ z₀ := by
  constructor
  · intro h t hh
    have := h.2 t hh
    rwa [stochBellman_state] at this
  · intro h
    refine ⟨fun t => measurable_of_countable _, fun t hh => ?_⟩
    rw [stochBellman_state]
    exact h t hh

theorem stochBellman_uN_eq {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (G : X × Fin N → Set X) (U : X × X × Fin N → ℝ) (β : ℝ) (x₀ : X) (z₀ : Fin N)
    (π : Plan X (Fin N)) (n : ℕ) :
    uN (Model.first (finiteChain_kernel q) G U β) (x₀, z₀) π n =
      stochBellman_uN q U β x₀ z₀ π n := by
  simp only [uN, stochBellman_uN]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [stochBellman_ret_eq]
  rw [finiteChain_integral_hist hq]

theorem stochBellman_rhs_eq {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (G : X × Fin N → Set X) (U : X × X × Fin N → ℝ) (β : ℝ) (V : X × Fin N → ℝ)
    (s : X × Fin N) (y : X) :
    rhs (Model.first (finiteChain_kernel q) G U β) V s y = stochBellman_rhs q U β V s y := by
  simp only [rhs, expV, stochBellman_rhs]
  rw [finiteChain_integral_kernel hq (fun j => V (y, j))]

/-- SLP's functional equation for the chain's kernel is Problem B2. -/
theorem stochBellman_solvesFE_iff {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (G : X × Fin N → Set X) (U : X × X × Fin N → ℝ) (β : ℝ) (V : X × Fin N → ℝ) :
    SolvesFE (Model.first (finiteChain_kernel q) G U β) V ↔ stochBellman_ProblemB2 q G U β V := by
  have e : ∀ s, rhs (Model.first (finiteChain_kernel q) G U β) V s =
      stochBellman_rhs q U β V s := fun s => funext fun y => stochBellman_rhs_eq hq G U β V s y
  exact forall_congr' fun s => by rw [e s]

theorem stochBellman_policy_eq {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (G : X × Fin N → Set X) (U : X × X × Fin N → ℝ) (β : ℝ) (V : X × Fin N → ℝ) :
    policy (Model.first (finiteChain_kernel q) G U β) V = stochBellman_policy q G U β V := by
  funext s
  ext y
  simp only [policy, stochBellman_policy, mem_ofPred_eq, stochBellman_rhs_eq hq]

/-- Under Assumption 16.1, SLP's value of a plan is the book's `Ū`. -/
theorem stochBellman_planValue_eq {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (h161 : assumption_16_1 q G U β)
    {x₀ : X} {z₀ : Fin N} {π : Plan X (Fin N)} (hπ : π ∈ stochBellman_Phi G x₀ z₀) :
    planValue (Model.first (finiteChain_kernel q) G U β) (x₀, z₀) π =
      (stochBellman_Ubar q U β x₀ z₀ π : EReal) := by
  obtain ⟨L, hL⟩ := h161.limit x₀ z₀ π hπ
  rw [stochBellman_Ubar_eq hL]
  refine planValue_eq _ ((continuous_coe_real_ereal.tendsto _).comp ?_)
  exact hL.congr fun n => (stochBellman_uN_eq hq G U β x₀ z₀ π n).symm

/-- Under Assumption 16.1, SLP's supremum function `v*` is the book's `V*`. -/
theorem stochBellman_vStar_eq {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (h161 : assumption_16_1 q G U β)
    (x₀ : X) (z₀ : Fin N) :
    vStar (Model.first (finiteChain_kernel q) G U β) (x₀, z₀) =
      stochBellman_Vstar q G U β x₀ z₀ := by
  simp only [vStar, stochBellman_Vstar, stochBellman_isFeasible_iff]
  refine iSup_congr fun π => iSup_congr fun hπ => ?_
  exact stochBellman_planValue_eq hq h161 hπ

/-! ### Lemma 16.1 -/

/-- Acemoglu, Lemma 16.1, MS p. 622: under Assumption 16.1, for a feasible plan `x`,
`Ū(x, z(0)) = U(x(0), x̃[z⁰], z(0)) + βE[Ū({x̃[zᵗ]}_{t ≥ 0}, z(1)) | z(0)]`; the continuation
plan from `(x̃[z⁰], z(1))` is SLP's `cont`. Proved from SLP's finite recursion `uN_succ` through
the bridge. -/
theorem lemma_16_1 {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (h161 : assumption_16_1 q G U β)
    {x₀ : X} {z₀ : Fin N} {π : Plan X (Fin N)} (hπ : π ∈ stochBellman_Phi G x₀ z₀) :
    (∀ j, cont π j ∈ stochBellman_Phi G (π 0 Fin.elim0) j) ∧
    stochBellman_Ubar q U β x₀ z₀ π = U (x₀, π 0 Fin.elim0, z₀) +
      β * finiteChain_E q (fun j => stochBellman_Ubar q U β (π 0 Fin.elim0) j (cont π j)) z₀ := by
  have := finiteChain_isMarkovKernel hq
  set M := Model.first (finiteChain_kernel q) G U β
  have hfeas : IsFeasible M (x₀, z₀) π := (stochBellman_isFeasible_iff q G U β x₀ z₀ π).2 hπ
  have hcont : ∀ j, cont π j ∈ stochBellman_Phi G (π 0 Fin.elim0) j := fun j =>
    (stochBellman_isFeasible_iff q G U β _ j _).1 (hfeas.cont M j)
  refine ⟨hcont, ?_⟩
  have hrec : ∀ n, stochBellman_uN q U β x₀ z₀ π (n + 1) = U (x₀, π 0 Fin.elim0, z₀) +
      β * finiteChain_E q (fun j => stochBellman_uN q U β (π 0 Fin.elim0) j (cont π j) n) z₀ := by
    intro n
    have := ex_8_8a (finiteChain_kernel q)
    have h := uN_succ M (x₀, z₀) π (fun t => Integrable.of_finite) n
    rw [stochBellman_uN_eq hq] at h
    rw [h, ← finiteChain_integral_kernel hq]
    have e1 : ret M (x₀, z₀) π 0 Fin.elim0 = U (x₀, π 0 Fin.elim0, z₀) :=
      stochBellman_ret_eq q G U β x₀ z₀ π 0 _
    have e2 : ∀ z₁, uN M (start₁ M (x₀, z₀) π z₁) (cont π z₁) n =
        stochBellman_uN q U β (π 0 Fin.elim0) z₁ (cont π z₁) n := fun z₁ =>
      stochBellman_uN_eq hq G U β _ z₁ _ n
    simp only [e1, e2]
    rfl
  obtain ⟨L, hL⟩ := h161.limit x₀ z₀ π hπ
  have hLj : ∀ j, Tendsto (stochBellman_uN q U β (π 0 Fin.elim0) j (cont π j)) atTop
      (𝓝 (stochBellman_Ubar q U β (π 0 Fin.elim0) j (cont π j))) := fun j => by
    obtain ⟨Lj, hj⟩ := h161.limit _ j _ (hcont j)
    rw [stochBellman_Ubar_eq hj]
    exact hj
  have h1 : Tendsto (fun n => stochBellman_uN q U β x₀ z₀ π (n + 1)) atTop
      (𝓝 (U (x₀, π 0 Fin.elim0, z₀) + β * finiteChain_E q
        (fun j => stochBellman_Ubar q U β (π 0 Fin.elim0) j (cont π j)) z₀)) := by
    simp only [hrec, finiteChain_E]
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (hLj j)))
  rw [stochBellman_Ubar_eq hL]
  exact tendsto_nhds_unique (hL.comp (tendsto_add_atTop_nat 1)) h1

/-- Acemoglu, Exercise 16.2, MS p. 641: prove Lemma 16.1. -/
theorem exercise_16_2 {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (h161 : assumption_16_1 q G U β)
    {x₀ : X} {z₀ : Fin N} {π : Plan X (Fin N)} (hπ : π ∈ stochBellman_Phi G x₀ z₀) :
    stochBellman_Ubar q U β x₀ z₀ π = U (x₀, π 0 Fin.elim0, z₀) +
      β * finiteChain_E q (fun j => stochBellman_Ubar q U β (π 0 Fin.elim0) j (cont π j)) z₀ :=
  (lemma_16_1 hq h161 hπ).2

end SequenceProblem

section Characterisations

variable {X : Type*} {N : ℕ}

/-! ### The ε-characterisations (16.8)–(16.11) -/

/-- Acemoglu, (16.8), MS p. 621: `V*(x(0), z(0)) ≥ Ū(x, z(0))` for every feasible plan. -/
theorem equation_16_8 (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X) (U : X × X × Fin N → ℝ)
    (β : ℝ) {x₀ : X} {z₀ : Fin N} {π : Plan X (Fin N)} (hπ : π ∈ stochBellman_Phi G x₀ z₀) :
    (stochBellman_Ubar q U β x₀ z₀ π : EReal) ≤ stochBellman_Vstar q G U β x₀ z₀ :=
  le_iSup₂ (f := fun π (_ : π ∈ stochBellman_Phi G x₀ z₀) =>
    (stochBellman_Ubar q U β x₀ z₀ π : EReal)) π hπ

/-- Acemoglu, (16.9), MS p. 621: if `V*(x(0), z(0))` is finite, for every `ε > 0` some feasible
plan comes within `ε` of it. -/
theorem equation_16_9 (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X) (U : X × X × Fin N → ℝ)
    (β : ℝ) {x₀ : X} {z₀ : Fin N} {v : ℝ} (hv : stochBellman_Vstar q G U β x₀ z₀ = v) {ε : ℝ}
    (hε : 0 < ε) : ∃ π ∈ stochBellman_Phi G x₀ z₀, v ≤ stochBellman_Ubar q U β x₀ z₀ π + ε := by
  have hlt : ((v - ε : ℝ) : EReal) < stochBellman_Vstar q G U β x₀ z₀ := by
    rw [hv]; exact EReal.coe_lt_coe_iff.2 (by linarith)
  rw [stochBellman_Vstar, lt_biSup_iff] at hlt
  obtain ⟨π, hπ, hlt⟩ := hlt
  exact ⟨π, hπ, by have := EReal.coe_lt_coe_iff.1 hlt; linarith⟩

/-- Acemoglu, (16.10)–(16.11), MS pp. 621–622 (with `y′` in (16.11), see the corrections):
`V` solves (16.4) at `s` iff `V(s) ≥ U(x, y, z) + βE[V(y, z′) | z]` for all `y ∈ G(x, z)` and for
every `ε > 0` some `y′ ∈ G(x, z)` has `V(s) ≤ U(x, y′, z) + βE[V(y′, z′) | z] + ε`. -/
theorem equation_16_10_16_11 (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X)
    (U : X × X × Fin N → ℝ) (β : ℝ) (V : X × Fin N → ℝ) (s : X × Fin N) :
    IsLUB (stochBellman_rhs q U β V s '' G s) (V s) ↔
      (∀ y ∈ G s, stochBellman_rhs q U β V s y ≤ V s) ∧
        ∀ ε > 0, ∃ y ∈ G s, V s ≤ stochBellman_rhs q U β V s y + ε := by
  constructor
  · intro h
    refine ⟨fun y hy => h.1 ⟨y, hy, rfl⟩, fun ε hε => ?_⟩
    by_contra hcon
    push Not at hcon
    have : V s ≤ V s - ε := h.2 fun _ ⟨y, hy, hyv⟩ => by rw [← hyv]; linarith [hcon y hy]
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun _ ⟨y, hy, hyv⟩ => hyv ▸ h1 y hy, fun b hb => ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hy, hle⟩ := h2 ((V s - b) / 2) (by linarith)
    have := hb ⟨y, hy, rfl⟩
    linarith

/-! ### The telescoping identity -/

/-- The gap in (16.4) at date `t` along a plan:
`U(x̃[zᵗ⁻¹], x̃[zᵗ], z(t)) + βE[V(x̃[zᵗ], z′) | z(t)] − V(x̃[zᵗ⁻¹], z(t))`. -/
def stochBellman_gap (q : Fin N → Fin N → ℝ) (U : X × X × Fin N → ℝ) (β : ℝ)
    (V : X × Fin N → ℝ) (x₀ : X) (z₀ : Fin N) (π : Plan X (Fin N)) (t : ℕ)
    (h : Fin t → Fin N) : ℝ :=
  stochBellman_rhs q U β V (stochBellman_prev x₀ π t h, lastState z₀ h) (π t h) -
    V (stochBellman_prev x₀ π t h, lastState z₀ h)

/-- `E[V(x̃[zᵗ⁻¹], z(t)) | z(0)]`. -/
def stochBellman_EV (q : Fin N → Fin N → ℝ) (V : X × Fin N → ℝ) (x₀ : X) (z₀ : Fin N)
    (π : Plan X (Fin N)) (t : ℕ) : ℝ :=
  finiteChain_EH q z₀ t fun h => V (stochBellman_prev x₀ π t h, lastState z₀ h)

/-- One date of the recursive substitution in the proof of Theorem 16.1 (MS p. 623):
`E[U_t] + βE[V(x̃[zᵗ], z(t+1))] = E[V(x̃[zᵗ⁻¹], z(t))] + E[gap_t]`. -/
theorem stochBellman_step (q : Fin N → Fin N → ℝ) (U : X × X × Fin N → ℝ) (β : ℝ)
    (V : X × Fin N → ℝ) (x₀ : X) (z₀ : Fin N) (π : Plan X (Fin N)) (t : ℕ) :
    finiteChain_EH q z₀ t (stochBellman_ret U x₀ z₀ π t) +
        β * stochBellman_EV q V x₀ z₀ π (t + 1) =
      stochBellman_EV q V x₀ z₀ π t +
        finiteChain_EH q z₀ t (stochBellman_gap q U β V x₀ z₀ π t) := by
  rw [stochBellman_EV, finiteChain_EH_succ, ← finiteChain_EH_const_mul, ← finiteChain_EH_add,
    stochBellman_EV, ← finiteChain_EH_add]
  congr 1
  funext h
  simp only [stochBellman_prev_snoc, lastState_snoc, stochBellman_gap, stochBellman_rhs,
    stochBellman_ret]
  ring

/-- **The telescoping identity** (the recursive substitution of MS pp. 623–625, with the `βᵗ`
the text drops):
`uₙ + βⁿ⁺¹E[V(x̃[zⁿ], z(n+1))] = V(x(0), z(0)) + ∑_{t ≤ n} βᵗ E[gap_t]`. -/
theorem stochBellman_telescope (q : Fin N → Fin N → ℝ) (U : X × X × Fin N → ℝ) (β : ℝ)
    (V : X × Fin N → ℝ) (x₀ : X) (z₀ : Fin N) (π : Plan X (Fin N)) (n : ℕ) :
    stochBellman_uN q U β x₀ z₀ π n + β ^ (n + 1) * stochBellman_EV q V x₀ z₀ π (n + 1) =
      V (x₀, z₀) + ∑ t ∈ Finset.range (n + 1),
        β ^ t * finiteChain_EH q z₀ t (stochBellman_gap q U β V x₀ z₀ π t) := by
  induction n with
  | zero =>
    have h := stochBellman_step q U β V x₀ z₀ π 0
    have h0 : stochBellman_EV q V x₀ z₀ π 0 = V (x₀, z₀) := finiteChain_EH_zero q z₀ _
    simp only [stochBellman_uN, Finset.sum_range_one, pow_zero, one_mul, zero_add, pow_one]
    linarith
  | succ n ih =>
    have h := stochBellman_step q U β V x₀ z₀ π (n + 1)
    rw [stochBellman_uN, Finset.sum_range_succ, ← stochBellman_uN, Finset.sum_range_succ]
    have e : β ^ (n + 1 + 1) * stochBellman_EV q V x₀ z₀ π (n + 1 + 1) =
        β ^ (n + 1) * (β * stochBellman_EV q V x₀ z₀ π (n + 1 + 1)) := by ring
    rw [e]
    have e2 : β * stochBellman_EV q V x₀ z₀ π (n + 1 + 1) =
        stochBellman_EV q V x₀ z₀ π (n + 1) +
          finiteChain_EH q z₀ (n + 1) (stochBellman_gap q U β V x₀ z₀ π (n + 1)) -
          finiteChain_EH q z₀ (n + 1) (stochBellman_ret U x₀ z₀ π (n + 1)) := by linarith
    rw [e2]
    linarith

/-- With `V ≥ U + βE[V]` on `X_G` (the first half of (16.10)), along a feasible plan
`uₙ + βⁿ⁺¹E[V(x̃[zⁿ], z(n+1))] ≤ V(x(0), z(0))`. -/
theorem stochBellman_uN_le {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (hβ : 0 ≤ β) {V : X × Fin N → ℝ}
    (hle : ∀ s, ∀ y ∈ G s, stochBellman_rhs q U β V s y ≤ V s) {x₀ : X} {z₀ : Fin N}
    {π : Plan X (Fin N)} (hπ : π ∈ stochBellman_Phi G x₀ z₀) (n : ℕ) :
    stochBellman_uN q U β x₀ z₀ π n + β ^ (n + 1) * stochBellman_EV q V x₀ z₀ π (n + 1) ≤
      V (x₀, z₀) := by
  rw [stochBellman_telescope]
  have : ∑ t ∈ Finset.range (n + 1),
      β ^ t * finiteChain_EH q z₀ t (stochBellman_gap q U β V x₀ z₀ π t) ≤ 0 := by
    refine Finset.sum_nonpos fun t _ => mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hβ t) ?_
    have := finiteChain_EH_mono hq z₀ t (F := stochBellman_gap q U β V x₀ z₀ π t)
      (G := fun _ => 0) fun h => sub_nonpos.2 (hle _ _ (hπ t h))
    rwa [finiteChain_EH_const hq] at this
  linarith

/-- The limit condition of Theorem 16.1 along a plan: `βᵗE[V(x̃[zᵗ⁻¹], z(t)) | z(0)] → 0`. -/
def stochBellman_LimitCondition (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X) (β : ℝ)
    (V : X × Fin N → ℝ) : Prop :=
  ∀ x₀ z₀, ∀ π ∈ stochBellman_Phi G x₀ z₀,
    Tendsto (fun t => β ^ t * stochBellman_EV q V x₀ z₀ π t) atTop (𝓝 0)

/-- A bounded `V` satisfies the limit condition. -/
theorem stochBellman_limitCondition_of_bounded {q : Fin N → Fin N → ℝ}
    (hq : finiteChain_IsTransition q) (G : X × Fin N → Set X) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {V : X × Fin N → ℝ} {B : ℝ} (hB : ∀ s, |V s| ≤ B) :
    stochBellman_LimitCondition q G β V := by
  intro x₀ z₀ π _
  refine squeeze_zero_norm (a := fun t => β ^ t * B) (fun t => ?_) ?_
  · rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg hβ0, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (finiteChain_abs_EH_le hq z₀ t fun h => hB _)
      (pow_nonneg hβ0 t)
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const B

/-- Along a feasible plan, `Ū ≤ V(x(0), z(0))` when `V ≥ U + βE[V]` and the limit condition
holds. -/
theorem stochBellman_Ubar_le {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (h161 : assumption_16_1 q G U β) {V : X × Fin N → ℝ}
    (hle : ∀ s, ∀ y ∈ G s, stochBellman_rhs q U β V s y ≤ V s)
    (hlim : stochBellman_LimitCondition q G β V) {x₀ : X} {z₀ : Fin N} {π : Plan X (Fin N)}
    (hπ : π ∈ stochBellman_Phi G x₀ z₀) : stochBellman_Ubar q U β x₀ z₀ π ≤ V (x₀, z₀) := by
  obtain ⟨L, hL⟩ := h161.limit x₀ z₀ π hπ
  rw [stochBellman_Ubar_eq hL]
  have ht := hL.add ((hlim x₀ z₀ π hπ).comp (tendsto_add_atTop_nat 1))
  rw [add_zero] at ht
  exact le_of_tendsto' ht fun n => stochBellman_uN_le hq hβ hle hπ n

/-- The plan generated by a selection `g` from `(x(0), z(0))`: the state `x̃[zᵗ⁻¹]`. -/
def stochBellman_genX (x₀ : X) (z₀ : Fin N) (g : X × Fin N → X) :
    (t : ℕ) → (Fin t → Fin N) → X
  | 0, _ => x₀
  | t + 1, h => g (stochBellman_genX x₀ z₀ g t (Fin.init h), lastState z₀ (Fin.init h))

/-- The plan generated by `g`: `x̃[zᵗ] = g(x̃[zᵗ⁻¹], z(t))`. -/
def stochBellman_genPlan (x₀ : X) (z₀ : Fin N) (g : X × Fin N → X) : Plan X (Fin N) :=
  fun t h => g (stochBellman_genX x₀ z₀ g t h, lastState z₀ h)

theorem stochBellman_prev_genPlan (x₀ : X) (z₀ : Fin N) (g : X × Fin N → X) (t : ℕ)
    (h : Fin t → Fin N) :
    stochBellman_prev x₀ (stochBellman_genPlan x₀ z₀ g) t h = stochBellman_genX x₀ z₀ g t h := by
  cases t <;> rfl

theorem stochBellman_genPlan_mem {G : X × Fin N → Set X} {g : X × Fin N → X}
    (hg : ∀ s, g s ∈ G s) (x₀ : X) (z₀ : Fin N) :
    stochBellman_genPlan x₀ z₀ g ∈ stochBellman_Phi G x₀ z₀ := fun t h => by
  rw [stochBellman_prev_genPlan]
  exact hg _

theorem stochBellman_gap_genPlan (q : Fin N → Fin N → ℝ) (U : X × X × Fin N → ℝ) (β : ℝ)
    (V : X × Fin N → ℝ) (x₀ : X) (z₀ : Fin N) (g : X × Fin N → X) (t : ℕ) (h : Fin t → Fin N) :
    stochBellman_gap q U β V x₀ z₀ (stochBellman_genPlan x₀ z₀ g) t h =
      stochBellman_rhs q U β V (stochBellman_genX x₀ z₀ g t h, lastState z₀ h)
        (g (stochBellman_genX x₀ z₀ g t h, lastState z₀ h)) -
        V (stochBellman_genX x₀ z₀ g t h, lastState z₀ h) := by
  rw [stochBellman_gap, stochBellman_prev_genPlan]
  rfl

/-- A plan generated by maximizers of (16.4) (the policy `Π`) attains `V(x(0), z(0))` when the
limit condition holds along it (the plan of the proof of Theorem 16.3, MS p. 626). -/
theorem stochBellman_Ubar_genPlan {q : Fin N → Fin N → ℝ} {G : X × Fin N → Set X}
    {U : X × X × Fin N → ℝ} {β : ℝ} {V : X × Fin N → ℝ} (hlim : stochBellman_LimitCondition q G β V)
    {g : X × Fin N → X} (hg : ∀ s, g s ∈ stochBellman_policy q G U β V s) (x₀ : X) (z₀ : Fin N) :
    stochBellman_genPlan x₀ z₀ g ∈ stochBellman_Phi G x₀ z₀ ∧
      stochBellman_Ubar q U β x₀ z₀ (stochBellman_genPlan x₀ z₀ g) = V (x₀, z₀) := by
  have hmem := stochBellman_genPlan_mem (fun s => (hg s).1) x₀ z₀
  refine ⟨hmem, stochBellman_Ubar_eq ?_⟩
  have hgap : ∀ t h, stochBellman_gap q U β V x₀ z₀ (stochBellman_genPlan x₀ z₀ g) t h = 0 :=
    fun t h => by rw [stochBellman_gap_genPlan, ← (hg _).2, sub_self]
  have e : ∀ n, stochBellman_uN q U β x₀ z₀ (stochBellman_genPlan x₀ z₀ g) n =
      V (x₀, z₀) - β ^ (n + 1) * stochBellman_EV q V x₀ z₀ (stochBellman_genPlan x₀ z₀ g) (n + 1) :=
    fun n => by
      have := stochBellman_telescope q U β V x₀ z₀ (stochBellman_genPlan x₀ z₀ g) n
      simp only [hgap, finiteChain_EH, mul_zero, Finset.sum_const_zero, add_zero] at this
      linarith
  have ht := ((hlim x₀ z₀ _ hmem).comp (tendsto_add_atTop_nat 1)).const_sub (V (x₀, z₀))
  rw [sub_zero] at ht
  exact ht.congr fun n => (e n).symm

/-! ### Theorem 16.1, second part -/

/-- Acemoglu, Theorem 16.1 (equivalence of values), second part, MS p. 619: under
Assumption 16.1, a solution `V` of (16.4) with `lim βᵗE[V(x̃[zᵗ⁻¹], z(t)) | z(0)] = 0` along every
feasible plan is `V*`. (Assumption 16.2 is not needed; `0 ≤ β < 1`.) The proof is the book's,
with the `βᵗ` the text drops (MS p. 623): `V ≥ Ū` by recursive substitution of (16.10), and an
`ε(1 − β)`-maximizing plan from (16.11) comes within `ε`. -/
theorem theorem_16_1_ii {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h161 : assumption_16_1 q G U β) {V : X × Fin N → ℝ}
    (hV : stochBellman_ProblemB2 q G U β V) (hlim : stochBellman_LimitCondition q G β V)
    (x₀ : X) (z₀ : Fin N) : stochBellman_Vstar q G U β x₀ z₀ = V (x₀, z₀) := by
  have hle : ∀ s, ∀ y ∈ G s, stochBellman_rhs q U β V s y ≤ V s := fun s y hy =>
    (hV s).1 ⟨y, hy, rfl⟩
  refine le_antisymm (iSup₂_le fun π hπ =>
    EReal.coe_le_coe_iff.2 (stochBellman_Ubar_le hq hβ0 h161 hle hlim hπ)) ?_
  -- an `ε`-optimal plan for every `ε > 0`
  have hgood : ∀ ε > 0, ∃ π ∈ stochBellman_Phi G x₀ z₀,
      V (x₀, z₀) - ε ≤ stochBellman_Ubar q U β x₀ z₀ π := by
    intro ε hε
    set ε' := ε * (1 - β)
    have hε' : 0 < ε' := mul_pos hε (by linarith)
    have hsel : ∀ s, ∃ y ∈ G s, V s - ε' < stochBellman_rhs q U β V s y := fun s => by
      obtain ⟨_, ⟨y, hy, rfl⟩, hlt, -⟩ := (hV s).exists_between (by linarith : V s - ε' < V s)
      exact ⟨y, hy, hlt⟩
    choose g hgG hgv using hsel
    set π := stochBellman_genPlan x₀ z₀ g
    have hπ : π ∈ stochBellman_Phi G x₀ z₀ := stochBellman_genPlan_mem hgG x₀ z₀
    refine ⟨π, hπ, ?_⟩
    have hgap : ∀ t h, -ε' ≤ stochBellman_gap q U β V x₀ z₀ π t h := fun t h => by
      rw [stochBellman_gap_genPlan]; linarith [hgv (stochBellman_genX x₀ z₀ g t h, lastState z₀ h)]
    have hgeom : ∀ n, ∑ t ∈ Finset.range (n + 1), β ^ t * ε' ≤ ε := fun n => by
      rw [← Finset.sum_mul]
      have hs := (summable_geometric_of_lt_one hβ0 hβ1).sum_le_tsum (Finset.range (n + 1))
        fun t _ => pow_nonneg hβ0 t
      rw [tsum_geometric_of_lt_one hβ0 hβ1] at hs
      calc (∑ t ∈ Finset.range (n + 1), β ^ t) * ε' ≤ (1 - β)⁻¹ * ε' :=
            mul_le_mul_of_nonneg_right hs hε'.le
        _ = ε := by
            simp only [ε']; field_simp [show (1 - β) ≠ 0 by linarith]
    have hbound : ∀ n, V (x₀, z₀) - ε ≤ stochBellman_uN q U β x₀ z₀ π n +
        β ^ (n + 1) * stochBellman_EV q V x₀ z₀ π (n + 1) := fun n => by
      rw [stochBellman_telescope]
      have : -(∑ t ∈ Finset.range (n + 1), β ^ t * ε') ≤ ∑ t ∈ Finset.range (n + 1),
          β ^ t * finiteChain_EH q z₀ t (stochBellman_gap q U β V x₀ z₀ π t) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun t _ => ?_
        have := finiteChain_EH_mono hq z₀ t (F := fun _ => -ε')
          (G := stochBellman_gap q U β V x₀ z₀ π t) (hgap t)
        rw [finiteChain_EH_const hq] at this
        nlinarith [pow_nonneg hβ0 t]
      linarith [hgeom n]
    obtain ⟨L, hL⟩ := h161.limit x₀ z₀ π hπ
    rw [stochBellman_Ubar_eq hL]
    have ht := hL.add ((hlim x₀ z₀ π hπ).comp (tendsto_add_atTop_nat 1))
    rw [add_zero] at ht
    exact ge_of_tendsto' ht hbound
  by_contra hcon
  push Not at hcon
  obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hcon
  have hr2' : r < V (x₀, z₀) := EReal.coe_lt_coe_iff.1 hr2
  obtain ⟨π, hπ, hπv⟩ := hgood ((V (x₀, z₀) - r) / 2) (by linarith)
  have h1 := (equation_16_8 q G U β hπ).trans_lt hr1
  have h2 := EReal.coe_lt_coe_iff.1 h1
  linarith

/-! ### Theorem 16.2, corrected -/

/-- Acemoglu, Theorem 16.2 (principle of optimality), first part, **corrected** (MS p. 619): if
`V` solves (16.4), satisfies the limit condition and equals `V*`, then an optimal plan satisfies
(16.6), `V(x̃*[zᵗ⁻¹], z(t)) = U(x̃*[zᵗ⁻¹], x̃*[zᵗ], z(t)) + βE[V(x̃*[zᵗ], z(t+1)) | z(t)]`, at
every history `zᵗ` of positive probability (`0 < β`). As printed (for all histories) it is false:
`theorem_16_2_printed_false`. The proof: the gaps of (16.4) are `≤ 0`, their discounted expected
sum is `Ū − V = 0`, so each expected gap is zero, and so is each gap of positive probability. -/
theorem theorem_16_2_ae {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (hβ0 : 0 < β)
    (h161 : assumption_16_1 q G U β) {V : X × Fin N → ℝ}
    (hle : ∀ s, ∀ y ∈ G s, stochBellman_rhs q U β V s y ≤ V s)
    (hlim : stochBellman_LimitCondition q G β V) {x₀ : X} {z₀ : Fin N} {π : Plan X (Fin N)}
    (hπ : π ∈ stochBellman_Phi G x₀ z₀) (hopt : stochBellman_Ubar q U β x₀ z₀ π = V (x₀, z₀))
    (t : ℕ) (h : Fin t → Fin N) (hpos : 0 < finiteChain_histProb q z₀ t h) :
    V (stochBellman_prev x₀ π t h, lastState z₀ h) =
      stochBellman_rhs q U β V (stochBellman_prev x₀ π t h, lastState z₀ h) (π t h) := by
  set a : ℕ → ℝ := fun t => β ^ t * finiteChain_EH q z₀ t (stochBellman_gap q U β V x₀ z₀ π t)
  have hgap : ∀ t h, stochBellman_gap q U β V x₀ z₀ π t h ≤ 0 := fun t h =>
    sub_nonpos.2 (hle _ _ (hπ t h))
  have ha : ∀ t, a t ≤ 0 := fun t => by
    refine mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hβ0.le t) ?_
    have := finiteChain_EH_mono hq z₀ t (G := fun _ => 0) (hgap t)
    rwa [finiteChain_EH_const hq] at this
  set S : ℕ → ℝ := fun n => ∑ t ∈ Finset.range (n + 1), a t
  have hS : Tendsto S atTop (𝓝 0) := by
    obtain ⟨L, hL⟩ := h161.limit x₀ z₀ π hπ
    have ht := (hL.add ((hlim x₀ z₀ π hπ).comp (tendsto_add_atTop_nat 1))).sub_const (V (x₀, z₀))
    rw [add_zero, ← stochBellman_Ubar_eq hL, hopt, sub_self] at ht
    refine ht.congr fun n => ?_
    simp only [Function.comp_apply, S, a]
    rw [stochBellman_telescope]
    ring
  have hanti : Antitone S := antitone_nat_of_succ_le fun n => by
    simp only [S, Finset.sum_range_succ (n := n + 1)]
    linarith [ha (n + 1)]
  have hS0 : ∀ n, S n = 0 := fun n => le_antisymm
    (Finset.sum_nonpos fun t _ => ha t) (hanti.le_of_tendsto hS n)
  have hat : a t = 0 := by
    cases t with
    | zero => simpa [S] using hS0 0
    | succ t =>
      have := hS0 (t + 1)
      simp only [S, Finset.sum_range_succ (n := t + 1)] at this
      have h' := hS0 t
      simp only [S] at h'
      linarith
  have hE : finiteChain_EH q z₀ t (stochBellman_gap q U β V x₀ z₀ π t) = 0 := by
    rcases mul_eq_zero.1 hat with h0 | h0
    · exact absurd h0 (pow_ne_zero t hβ0.ne')
    · exact h0
  have hterm := (Finset.sum_eq_zero_iff_of_nonpos fun h' _ => mul_nonpos_of_nonneg_of_nonpos
    (finiteChain_histProb_nonneg hq z₀ t h') (hgap t h')).1 hE h (Finset.mem_univ h)
  rcases mul_eq_zero.1 hterm with h0 | h0
  · exact absurd h0 hpos.ne'
  · simp only [stochBellman_gap] at h0
    linarith

/-- Theorem 16.2 (corrected) in the measure-theoretic form of SLP's Theorem 9.4
(`StokeyLucasPrescott.StochasticDP.theorem_9_4`): the actions of an optimal plan lie in the policy
correspondence `μᵗ`-almost surely. On the finite chain this is `theorem_16_2_ae` by
`finiteChain_ae_iff`. -/
theorem theorem_16_2_ae_measure [MeasurableSpace X] {q : Fin N → Fin N → ℝ}
    (hq : finiteChain_IsTransition q) {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ}
    (hβ0 : 0 < β) (h161 : assumption_16_1 q G U β) {V : X × Fin N → ℝ}
    (hle : ∀ s, ∀ y ∈ G s, stochBellman_rhs q U β V s y ≤ V s)
    (hlim : stochBellman_LimitCondition q G β V) {x₀ : X} {z₀ : Fin N} {π : Plan X (Fin N)}
    (hπ : π ∈ stochBellman_Phi G x₀ z₀) (hopt : stochBellman_Ubar q U β x₀ z₀ π = V (x₀, z₀))
    (t : ℕ) : ∀ᵐ h ∂hist (finiteChain_kernel q) t z₀,
      π t h ∈ policy (Model.first (finiteChain_kernel q) G U β) V
        (state (Model.first (finiteChain_kernel q) G U β) (x₀, z₀) π t h) := by
  rw [finiteChain_ae_iff hq]
  intro h hpos
  rw [stochBellman_state, stochBellman_policy_eq hq]
  exact ⟨hπ t h, theorem_16_2_ae hq hβ0 h161 hle hlim hπ hopt t h hpos⟩

/-- Acemoglu, Theorem 16.2, second part, MS p. 619, in the stronger almost-sure form: if `V`
solves (16.4) and satisfies the limit condition (so `V = V*`, `theorem_16_1_ii`), a feasible plan
satisfying (16.6) at every history of positive probability attains `V(x(0), z(0))`. -/
theorem theorem_16_2_ii_ae {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} {V : X × Fin N → ℝ}
    (hlim : stochBellman_LimitCondition q G β V) {x₀ : X} {z₀ : Fin N} {π : Plan X (Fin N)}
    (hπ : π ∈ stochBellman_Phi G x₀ z₀)
    (h166 : ∀ t h, 0 < finiteChain_histProb q z₀ t h →
      V (stochBellman_prev x₀ π t h, lastState z₀ h) =
        stochBellman_rhs q U β V (stochBellman_prev x₀ π t h, lastState z₀ h) (π t h)) :
    stochBellman_Ubar q U β x₀ z₀ π = V (x₀, z₀) := by
  have hE : ∀ t, finiteChain_EH q z₀ t (stochBellman_gap q U β V x₀ z₀ π t) = 0 := fun t =>
    Finset.sum_eq_zero fun h _ => by
      rcases (finiteChain_histProb_nonneg hq z₀ t h).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]
      · rw [stochBellman_gap, ← h166 t h h0, sub_self, mul_zero]
  have e : ∀ n, stochBellman_uN q U β x₀ z₀ π n =
      V (x₀, z₀) - β ^ (n + 1) * stochBellman_EV q V x₀ z₀ π (n + 1) := fun n => by
    have := stochBellman_telescope q U β V x₀ z₀ π n
    simp only [hE, mul_zero, Finset.sum_const_zero, add_zero] at this
    linarith
  refine stochBellman_Ubar_eq ?_
  have ht := ((hlim x₀ z₀ π hπ).comp (tendsto_add_atTop_nat 1)).const_sub (V (x₀, z₀))
  rw [sub_zero] at ht
  exact ht.congr fun n => (e n).symm

/-! ### Uniqueness among bounded functions -/

/-- (16.4) has at most one bounded solution (the uniqueness of Theorem 16.3, which holds only
among bounded functions: `theorem_16_3_printed_false`). If `|W − V| ≤ C` then
`|W − V| ≤ βC`, so `|W − V| ≤ βⁿC → 0`. -/
theorem stochBellman_unique_bounded {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {V W : X × Fin N → ℝ} (hV : stochBellman_ProblemB2 q G U β V)
    (hW : stochBellman_ProblemB2 q G U β W) (hVb : ∃ B, ∀ s, |V s| ≤ B)
    (hWb : ∃ B, ∀ s, |W s| ≤ B) : W = V := by
  obtain ⟨B₁, hB₁⟩ := hVb
  obtain ⟨B₂, hB₂⟩ := hWb
  have hone : ∀ (A B : X × Fin N → ℝ), stochBellman_ProblemB2 q G U β A →
      stochBellman_ProblemB2 q G U β B → ∀ C, (∀ s, |A s - B s| ≤ C) →
        ∀ s, A s ≤ B s + β * C := by
    intro A B hA hB C hC s
    refine (hA s).2 ?_
    rintro _ ⟨y, hy, rfl⟩
    have h1 := (hB s).1 ⟨y, hy, rfl⟩
    have h2 : finiteChain_E q (fun j => A (y, j)) s.2 - finiteChain_E q (fun j => B (y, j)) s.2
        ≤ C := by
      rw [finiteChain_E_sub]
      exact (le_abs_self _).trans (finiteChain_abs_E_le hq (fun j => hC (y, j)) s.2)
    simp only [stochBellman_rhs] at h1 ⊢
    nlinarith
  have hiter : ∀ n : ℕ, ∀ s, |W s - V s| ≤ β ^ n * (B₁ + B₂) := by
    intro n
    induction n with
    | zero =>
      intro s
      simp only [pow_zero, one_mul]
      calc |W s - V s| ≤ |W s| + |V s| := abs_sub _ _
        _ ≤ B₁ + B₂ := by linarith [hB₁ s, hB₂ s]
    | succ n ih =>
      intro s
      have h1 := hone W V hW hV _ ih s
      have h2 := hone V W hV hW _ (fun s => by rw [abs_sub_comm]; exact ih s) s
      rw [abs_le, pow_succ]
      constructor <;> nlinarith
  funext s
  have ht : Tendsto (fun n : ℕ => β ^ n * (B₁ + B₂)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const (B₁ + B₂)
  have : |W s - V s| ≤ 0 := ge_of_tendsto' ht fun n => hiter n s
  have := abs_nonpos_iff.1 this
  linarith

end Characterisations

end Acemoglu.StochasticDynamicProgramming

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Theorems 16.1–16.3 under Assumption 16.2 (Acemoglu §16.1–16.2)

`X` is a compact metric space (the book's compact `X ⊂ ℝᴷ`), `Z = Fin N` with the discrete
topology. The Bellman operator (16.15) and its fixed point come from the Stokey–Lucas–Prescott
formalisation (`StokeyLucasPrescott.StochasticDP.theorem_9_6`: Blackwell's conditions `blackwell`,
`bellman_contraction`, the Theorem of the Maximum), applied to the chain's kernel
`finiteChain_kernel q`; continuity of `E[V(y, z′) | z]` is SLP's Lemma 9.5 for a discrete `Z`
(`lemma_9_5_discrete`). The fixed point is turned into the book's finite-sum statements through
the bridge of `SequenceProblem` (`stochBellman_solvesFE_iff`, `stochBellman_policy_eq`).

* `assumption_16_2`; `stochBellman_bound` (`U` is bounded on `X_G`, MS p. 625);
  `assumption_16_1_of_assumption_16_2`.
* `stochBellman_fixedPoint`: the bounded continuous solution of (16.4), unique among bounded
  functions, with nonempty `Π(x, z)`.
* `theorem_16_3` (existence; uniqueness among bounded functions; `V = V*`; optimal plans exist),
  `theorem_16_3_printed_false` (the printed "unique function" is false: an unbounded second
  solution).
* `theorem_16_1` (equivalence of values).
* `theorem_16_2` (principle of optimality, corrected to histories of positive probability; and the
  converse), `theorem_16_2_printed_false` (the printed statement fails at a history of
  probability zero).
-/

namespace Acemoglu.StochasticDynamicProgramming

open MeasureTheory ProbabilityTheory Set Filter Topology BoundedContinuousFunction
open StokeyLucasPrescott.StochasticDP

section BoundedReturns

variable {X : Type*} [MetricSpace X] {N : ℕ}

/-- Acemoglu, Assumption 16.2, MS p. 619: `X` is compact, `G` is nonempty, compact-valued and
continuous (lower and upper hemi-continuous), and `U` is continuous on
`X_G = {(x, y, z) : y ∈ G(x, z)}`. `Z` is finite, hence compact, with the discrete topology, so
continuity of `G` on `X × Z` is continuity of `G(·, z)` for each `z` (`stochBellman_isLHC_prod`,
`stochBellman_isUHC_prod`). -/
structure assumption_16_2 (G : X × Fin N → Set X) (U : X × X × Fin N → ℝ) : Prop where
  compact : CompactSpace X
  nonempty : ∀ s, (G s).Nonempty
  compact_valued : ∀ s, IsCompact (G s)
  lhc : ∀ z x, IsLHC (fun x => G (x, z)) x
  uhc : ∀ z x, IsUHC (fun x => G (x, z)) x
  cont : ContinuousOn U (stochBellman_XG G)

/-- On `X × Z` with `Z` discrete, `G` is l.h.c. if each `G(·, z)` is. -/
theorem stochBellman_isLHC_prod {Z : Type*} [MetricSpace Z] [DiscreteTopology Z]
    {G : X × Z → Set X} (h : ∀ z x, IsLHC (fun x => G (x, z)) x) (s : X × Z) : IsLHC G s := by
  obtain ⟨x, z⟩ := s
  refine ⟨(h z x).1, fun y hy xs hxs => ?_⟩
  have hz : ∀ᶠ n in atTop, (xs n).2 = z :=
    ((continuous_snd.tendsto (x, z)).comp hxs) (isOpen_discrete {z} |>.mem_nhds rfl)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hz
  obtain ⟨N₂, ys, hys, hlim⟩ := (h z x).2 y hy (fun n => (xs n).1)
    ((continuous_fst.tendsto (x, z)).comp hxs)
  refine ⟨max N₁ N₂, ys, fun n hn => ?_, hlim⟩
  have := hys n (le_of_max_le_right hn)
  rwa [show xs n = ((xs n).1, z) from Prod.ext rfl (hN₁ n (le_of_max_le_left hn))]

/-- On `X × Z` with `Z` discrete, `G` is u.h.c. if each `G(·, z)` is. -/
theorem stochBellman_isUHC_prod {Z : Type*} [MetricSpace Z] [DiscreteTopology Z]
    {G : X × Z → Set X} (h : ∀ z x, IsUHC (fun x => G (x, z)) x) (s : X × Z) : IsUHC G s := by
  obtain ⟨x, z⟩ := s
  refine ⟨(h z x).1, fun xs hxs ys hys => ?_⟩
  have hz : ∀ᶠ n in atTop, (xs n).2 = z :=
    ((continuous_snd.tendsto (x, z)).comp hxs) (isOpen_discrete {z} |>.mem_nhds rfl)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hz
  have hx' : Tendsto (fun n => (xs (n + N₁)).1) atTop (𝓝 x) :=
    ((continuous_fst.tendsto (x, z)).comp hxs).comp (tendsto_add_atTop_nat N₁)
  have hy' : ∀ n, ys (n + N₁) ∈ G ((xs (n + N₁)).1, z) := fun n => by
    have := hys (n + N₁)
    rwa [show xs (n + N₁) = ((xs (n + N₁)).1, z) from
      Prod.ext rfl (hN₁ _ (Nat.le_add_left _ _))] at this
  obtain ⟨y, hy, φ, hφ, hlim⟩ := (h z x).2 _ hx' (fun n => ys (n + N₁)) hy'
  exact ⟨y, hy, fun n => φ n + N₁, fun a b hab => Nat.add_lt_add_right (hφ hab) N₁, hlim⟩

/-- Acemoglu, MS p. 625: under Assumption 16.2, `U` is bounded on `X_G` (`X_G` is compact). -/
theorem stochBellman_bound {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ}
    (h : assumption_16_2 G U) : ∃ B, ∀ p ∈ stochBellman_XG G, |U p| ≤ B := by
  have := h.compact
  let _ := finiteChain_metric N
  have hg : IsCompact (graph G) := isCompact_graph (stochBellman_isUHC_prod h.uhc)
  have hXG : stochBellman_XG G =
      (fun p : (X × Fin N) × X => (p.1.1, p.2, p.1.2)) '' graph G := by
    ext p
    constructor
    · intro hp
      exact ⟨((p.1, p.2.2), p.2.1), hp, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact hr
  have hc : IsCompact (stochBellman_XG G) := by
    rw [hXG]
    exact hg.image (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd))
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn h.cont
  exact ⟨B, fun p hp => by simpa only [Real.norm_eq_abs] using hB p hp⟩

/-- Assumption 16.2 (with `0 ≤ β < 1`) implies Assumption 16.1. -/
theorem assumption_16_1_of_assumption_16_2 {q : Fin N → Fin N → ℝ}
    (hq : finiteChain_IsTransition q) {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h : assumption_16_2 G U) : assumption_16_1 q G U β :=
  assumption_16_1_of_bounded hq hβ0 hβ1 h.nonempty (stochBellman_bound h).choose_spec

/-- **The fixed point of (16.15)** (proof of Theorem 16.3, MS pp. 625–626), from SLP's
Theorem 9.6 for the chain's kernel: `T` is a contraction on `C(X × Z)` (Blackwell), its fixed point
`v` solves (16.4), is the only bounded solution, and `Π(x, z) ≠ ∅`. -/
theorem stochBellman_fixedPoint [MeasurableSpace X] {q : Fin N → Fin N → ℝ}
    (hq : finiteChain_IsTransition q) [IsMarkovKernel (finiteChain_kernel q)]
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (h : assumption_16_2 G U)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    let _ := finiteChain_metric N
    ∃ hB : BoundedDP (Model.first (finiteChain_kernel q) G U β), ∃ v : X × Fin N →ᵇ ℝ,
      bellman _ hB v = v ∧ stochBellman_ProblemB2 q G U β v ∧
      (∀ W : X × Fin N → ℝ, (∃ B, ∀ s, |W s| ≤ B) → stochBellman_ProblemB2 q G U β W → W = v) ∧
      ∀ s, (stochBellman_policy q G U β v s).Nonempty := by
  intro _
  obtain ⟨hB, v, hv, -, -, hpol⟩ := theorem_9_6 (finiteChain_kernel q) G U β h.nonempty
    h.compact_valued (stochBellman_isLHC_prod h.lhc) (stochBellman_isUHC_prod h.uhc) h.cont
    (stochBellman_bound h) hβ0 hβ1
    (lemma_9_5_discrete (finiteChain_kernel q))
  have hB2 : stochBellman_ProblemB2 q G U β v :=
    (stochBellman_solvesFE_iff hq G U β v).1 (solvesFE_of_fixed _ hB hv)
  refine ⟨hB, v, hv, hB2, fun W hW hW2 => ?_, fun s => ?_⟩
  · exact stochBellman_unique_bounded hq hβ0.le hβ1 hB2 hW2
      ⟨‖v‖, fun s => by rw [← Real.norm_eq_abs]; exact v.norm_coe_le_norm s⟩ hW
  · rw [← stochBellman_policy_eq hq]
    exact (hpol s).1

/-- Acemoglu, Theorem 16.3 (existence of solutions), MS p. 620: under Assumption 16.2 (which
implies Assumption 16.1) and `0 < β < 1`, (16.4) has a solution `V` that is continuous and
bounded, it is the **only bounded** solution (the printed "unique function" is false without
boundedness: `theorem_16_3_printed_false`), `V = V*`, and an optimal plan exists from every
`(x(0), z(0))` (the plan generated by a selection from `Π`). -/
theorem theorem_16_3 {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (h : assumption_16_2 G U)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ V : X × Fin N →ᵇ ℝ, stochBellman_ProblemB2 q G U β V ∧
      (∀ W : X × Fin N → ℝ, (∃ B, ∀ s, |W s| ≤ B) → stochBellman_ProblemB2 q G U β W → W = V) ∧
      (∀ x z, stochBellman_Vstar q G U β x z = V (x, z)) ∧
      ∀ x₀ z₀, ∃ π ∈ stochBellman_Phi G x₀ z₀,
        (stochBellman_Ubar q U β x₀ z₀ π : EReal) = stochBellman_Vstar q G U β x₀ z₀ := by
  let _ : MeasurableSpace X := ⊤
  have := finiteChain_isMarkovKernel hq
  obtain ⟨-, v, -, hB2, huniq, hpol⟩ := stochBellman_fixedPoint hq h hβ0 hβ1
  have h161 := assumption_16_1_of_assumption_16_2 hq hβ0.le hβ1 h
  have hlim : stochBellman_LimitCondition q G β v :=
    stochBellman_limitCondition_of_bounded hq G hβ0.le hβ1 (B := ‖v‖) fun s => by
      rw [← Real.norm_eq_abs]; exact v.norm_coe_le_norm s
  have hstar : ∀ x z, stochBellman_Vstar q G U β x z = v (x, z) :=
    theorem_16_1_ii hq hβ0.le hβ1 h161 hB2 hlim
  refine ⟨v, hB2, huniq, hstar, fun x₀ z₀ => ?_⟩
  choose g hg using hpol
  obtain ⟨hmem, hval⟩ := stochBellman_Ubar_genPlan hlim hg x₀ z₀
  exact ⟨_, hmem, by rw [hval, hstar]⟩

/-- Acemoglu, Theorem 16.1 (equivalence of values), MS p. 619: under Assumptions 16.1 and 16.2
(`0 < β < 1`), `V*` is real-valued and solves Problem B2; and any solution `V` of Problem B2 with
`lim βᵗE[V(x̃[zᵗ⁻¹], z(t))] = 0` along every feasible plan equals `V*` (this part needs only
Assumption 16.1: `theorem_16_1_ii`). -/
theorem theorem_16_1 {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (h161 : assumption_16_1 q G U β)
    (h162 : assumption_16_2 G U) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∃ V : X × Fin N → ℝ, (∀ x z, stochBellman_Vstar q G U β x z = V (x, z)) ∧
      stochBellman_ProblemB2 q G U β V) ∧
    ∀ V : X × Fin N → ℝ, stochBellman_ProblemB2 q G U β V →
      stochBellman_LimitCondition q G β V → ∀ x z, stochBellman_Vstar q G U β x z = V (x, z) := by
  obtain ⟨V, hB2, -, hstar, -⟩ := theorem_16_3 hq h162 hβ0 hβ1
  exact ⟨⟨V, hstar, hB2⟩, fun W hW hlim => theorem_16_1_ii hq hβ0.le hβ1 h161 hW hlim⟩

/-- `V*` as a real function (it is real-valued under Assumption 16.2). -/
noncomputable def stochBellman_VstarR (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X)
    (U : X × X × Fin N → ℝ) (β : ℝ) (s : X × Fin N) : ℝ :=
  (stochBellman_Vstar q G U β s.1 s.2).toReal

theorem stochBellman_VstarR_eq {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (h : assumption_16_2 G U)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ V : X × Fin N →ᵇ ℝ, stochBellman_VstarR q G U β = V ∧ stochBellman_ProblemB2 q G U β V ∧
      ∀ x z, stochBellman_Vstar q G U β x z = stochBellman_VstarR q G U β (x, z) := by
  obtain ⟨V, hB2, -, hstar, -⟩ := theorem_16_3 hq h hβ0 hβ1
  have e : stochBellman_VstarR q G U β = V := funext fun s => by
    rw [stochBellman_VstarR, hstar, EReal.toReal_coe]
  exact ⟨V, e, hB2, fun x z => by rw [e, hstar]⟩

/-- Acemoglu, Theorem 16.2 (principle of optimality), MS p. 619, **corrected**: under
Assumptions 16.1–16.2 and `0 < β < 1`, a plan attaining `V*(x(0), z(0))` satisfies (16.6),
`V*(x̃*[zᵗ⁻¹], z(t)) = U(x̃*[zᵗ⁻¹], x̃*[zᵗ], z(t)) + βE[V*(x̃*[zᵗ], z(t+1)) | z(t)]`, at every
history `zᵗ` of positive probability (as printed, for every history, it is false:
`theorem_16_2_printed_false`); conversely a feasible plan satisfying (16.6) at the histories of
positive probability (in particular at all histories, as printed) attains `V*`. -/
theorem theorem_16_2 {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (h162 : assumption_16_2 G U)
    (hβ0 : 0 < β) (hβ1 : β < 1) {x₀ : X} {z₀ : Fin N} {π : Plan X (Fin N)}
    (hπ : π ∈ stochBellman_Phi G x₀ z₀) :
    ((stochBellman_Ubar q U β x₀ z₀ π : EReal) = stochBellman_Vstar q G U β x₀ z₀ →
      ∀ t h, 0 < finiteChain_histProb q z₀ t h →
        stochBellman_VstarR q G U β (stochBellman_prev x₀ π t h, lastState z₀ h) =
          U (stochBellman_prev x₀ π t h, π t h, lastState z₀ h) +
            β * finiteChain_E q (fun j => stochBellman_VstarR q G U β (π t h, j))
              (lastState z₀ h)) ∧
    ((∀ t h, 0 < finiteChain_histProb q z₀ t h →
        stochBellman_VstarR q G U β (stochBellman_prev x₀ π t h, lastState z₀ h) =
          U (stochBellman_prev x₀ π t h, π t h, lastState z₀ h) +
            β * finiteChain_E q (fun j => stochBellman_VstarR q G U β (π t h, j))
              (lastState z₀ h)) →
      (stochBellman_Ubar q U β x₀ z₀ π : EReal) = stochBellman_Vstar q G U β x₀ z₀) := by
  obtain ⟨V, e, hB2, hstar⟩ := stochBellman_VstarR_eq hq h162 hβ0 hβ1
  have h161 := assumption_16_1_of_assumption_16_2 hq hβ0.le hβ1 h162
  have hlim : stochBellman_LimitCondition q G β (stochBellman_VstarR q G U β) := by
    rw [e]
    exact stochBellman_limitCondition_of_bounded hq G hβ0.le hβ1 (B := ‖V‖) fun s => by
      rw [← Real.norm_eq_abs]; exact V.norm_coe_le_norm s
  have hle : ∀ s, ∀ y ∈ G s, stochBellman_rhs q U β (stochBellman_VstarR q G U β) s y ≤
      stochBellman_VstarR q G U β s := fun s y hy => by
    rw [e]; exact (hB2 s).1 ⟨y, hy, rfl⟩
  constructor
  · intro hopt t h hpos
    rw [hstar, EReal.coe_eq_coe_iff] at hopt
    exact theorem_16_2_ae hq hβ0 h161 hle hlim hπ hopt t h hpos
  · intro h166
    rw [hstar, EReal.coe_eq_coe_iff]
    exact theorem_16_2_ii_ae hq hlim hπ h166

/-! ### The counterexamples -/

/-- A single-valued continuous correspondence is lower hemi-continuous. -/
theorem stochBellman_isLHC_singleton {S T : Type*} [MetricSpace S] [MetricSpace T] {f : S → T}
    (hf : Continuous f) (s : S) : IsLHC (fun s => {f s}) s := by
  refine ⟨singleton_nonempty _, fun y hy xs hxs => ⟨0, fun n => f (xs n), fun n _ => rfl, ?_⟩⟩
  rw [mem_singleton_iff] at hy
  rw [hy]
  exact (hf.tendsto s).comp hxs

/-- A single-valued continuous correspondence is upper hemi-continuous. -/
theorem stochBellman_isUHC_singleton {S T : Type*} [MetricSpace S] [MetricSpace T] {f : S → T}
    (hf : Continuous f) (s : S) : IsUHC (fun s => {f s}) s := by
  refine ⟨singleton_nonempty _, fun xs hxs ys hys => ⟨f s, rfl, id, strictMono_id, ?_⟩⟩
  have : ys = fun n => f (xs n) := funext fun n => hys n
  rw [this]
  exact (hf.tendsto s).comp hxs

/-- A constant compact correspondence is lower and upper hemi-continuous. -/
theorem stochBellman_isLHC_isUHC_const {S T : Type*} [MetricSpace S] [MetricSpace T] {K : Set T}
    (hK : K.Nonempty) (hc : IsCompact K) (s : S) :
    IsLHC (fun _ : S => K) s ∧ IsUHC (fun _ : S => K) s := by
  refine ⟨⟨hK, fun y hy xs _ => ⟨0, fun _ => y, fun _ _ => hy, tendsto_const_nhds⟩⟩,
    ⟨hK, fun xs _ ys hys => ?_⟩⟩
  obtain ⟨y, hy, φ, hφ, hlim⟩ := hc.tendsto_subseq hys
  exact ⟨y, hy, φ, hφ, hlim⟩

/-- The halving map on `[0, 1]`. -/
noncomputable def stochBellman_half (x : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨x.1 / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩

/-- The unbounded solution `W(x) = 1/x` (`W(0) = 0`) of `W(x) = ½ W(x/2)`. -/
noncomputable def stochBellman_unboundedW (s : Icc (0 : ℝ) 1 × Fin 1) : ℝ :=
  if s.1.1 = 0 then 0 else 1 / s.1.1

/-- Acemoglu, Theorem 16.3, MS p. 620: "the unique function `V` that satisfies (16.4)" is false
as printed — uniqueness holds only among bounded functions (`theorem_16_3`). With `X = [0, 1]`,
one shock state, `G(x) = {x/2}`, `U ≡ 0` and `β = 1/2`, Assumptions 16.1 and 16.2 hold and both
`V ≡ 0` and the unbounded `W(x) = 1/x` (`W(0) = 0`) solve (16.4). -/
theorem theorem_16_3_printed_false :
    ∃ (q : Fin 1 → Fin 1 → ℝ) (G : Icc (0 : ℝ) 1 × Fin 1 → Set (Icc (0 : ℝ) 1))
      (U : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Fin 1 → ℝ) (β : ℝ),
      finiteChain_IsTransition q ∧ assumption_16_1 q G U β ∧ assumption_16_2 G U ∧ 0 < β ∧
        β < 1 ∧ ¬ ∀ V W : Icc (0 : ℝ) 1 × Fin 1 → ℝ, stochBellman_ProblemB2 q G U β V →
          stochBellman_ProblemB2 q G U β W → V = W := by
  have hhalf : Continuous stochBellman_half :=
    (continuous_subtype_val.div_const 2).subtype_mk _
  have hq : finiteChain_IsTransition (fun _ _ : Fin 1 => (1 : ℝ)) :=
    ⟨fun _ _ => zero_le_one, fun _ => by simp⟩
  have h162 : assumption_16_2 (fun s : Icc (0 : ℝ) 1 × Fin 1 => {stochBellman_half s.1})
      (fun _ => (0 : ℝ)) :=
    ⟨inferInstance, fun _ => singleton_nonempty _, fun _ => isCompact_singleton,
      fun _ => stochBellman_isLHC_singleton hhalf, fun _ => stochBellman_isUHC_singleton hhalf,
      continuousOn_const⟩
  refine ⟨fun _ _ => 1, fun s => {stochBellman_half s.1}, fun _ => 0, 1 / 2, hq,
    assumption_16_1_of_assumption_16_2 hq (by norm_num) (by norm_num) h162, h162,
    by norm_num, by norm_num, fun hall => ?_⟩
  have hsol : ∀ V : Icc (0 : ℝ) 1 × Fin 1 → ℝ, (∀ s, V s = 1 / 2 * V (stochBellman_half s.1, 0)) →
      stochBellman_ProblemB2 (fun _ _ => 1) (fun s => {stochBellman_half s.1}) (fun _ => 0)
        (1 / 2) V := by
    intro V hV s
    rw [image_singleton]
    convert isLUB_singleton using 2
    simp only [stochBellman_rhs, finiteChain_E, Fin.sum_univ_one, one_mul, zero_add]
    rw [hV s]
  have h0 := hsol (fun _ => 0) fun _ => by ring
  have hW := hsol stochBellman_unboundedW fun s => by
    simp only [stochBellman_unboundedW, stochBellman_half]
    by_cases hx : s.1.1 = 0
    · simp [hx]
    · have hx2 : s.1.1 / 2 ≠ 0 := div_ne_zero hx two_ne_zero
      simp only [hx, hx2, ↓reduceIte]
      field_simp
  have := congrFun (hall _ _ h0 hW) (⟨1, by norm_num, le_rfl⟩, 0)
  simp [stochBellman_unboundedW] at this

/-- `W(x) = 1/x` is unbounded on `(0, 1]`. -/
theorem theorem_16_3_printed_false_unbounded :
    ¬ ∃ B, ∀ s, |stochBellman_unboundedW s| ≤ B := by
  rintro ⟨B, hB⟩
  set b := max B 0 + 2
  have hb : 2 ≤ b := by simp only [b]; linarith [le_max_right B 0]
  have hx : 1 / b ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_le_one (by linarith)]; linarith⟩
  have := hB (⟨1 / b, hx⟩, 0)
  have hne : (1 / b : ℝ) ≠ 0 := by positivity
  simp only [stochBellman_unboundedW, hne, ↓reduceIte, one_div_one_div] at this
  rw [abs_of_pos (by linarith)] at this
  linarith [le_max_left B 0]

/-- The identity chain: `q_{jj′} = 1` if `j = j′`. -/
theorem stochBellman_E_id {N : ℕ} (f : Fin N → ℝ) (j' : Fin N) :
    finiteChain_E (fun j j' => if j = j' then 1 else 0) f j' = f j' := by
  simp only [finiteChain_E, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- Acemoglu, Theorem 16.2, MS p. 619: as printed — (16.6) at every history — the principle of
optimality is false when some transition probabilities are zero. `X = [0, 1]`, `Z = {z₁, z₂}`
and the shock never changes (`q` the identity), `G ≡ X`, `U(x, y, z₂) = y`, `U(x, y, z₁) = 0`,
`β = 1/2`: then `V*(x, z₂) = 2`, `V*(x, z₁) = 0`, and the plan "always choose `0`" is optimal from
`(0, z₁)`, but at the probability-zero history `z(1) = z₂` it violates (16.6)
(`2 ≠ 0 + ½ · 2`). The proof's step "`q_{1j′} Ū(x̂) > q_{1j′} Ū(x*)`" (MS p. 625) needs
`q_{1j′} > 0`. Corrected: `theorem_16_2`. -/
theorem theorem_16_2_printed_false :
    ¬ ∀ (q : Fin 2 → Fin 2 → ℝ) (G : Icc (0 : ℝ) 1 × Fin 2 → Set (Icc (0 : ℝ) 1))
      (U : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Fin 2 → ℝ) (β : ℝ), finiteChain_IsTransition q →
      assumption_16_1 q G U β → assumption_16_2 G U → 0 < β → β < 1 →
      ∀ x₀ z₀, ∀ π ∈ stochBellman_Phi G x₀ z₀,
        (stochBellman_Ubar q U β x₀ z₀ π : EReal) = stochBellman_Vstar q G U β x₀ z₀ →
        ∀ t h, stochBellman_VstarR q G U β (stochBellman_prev x₀ π t h, lastState z₀ h) =
          U (stochBellman_prev x₀ π t h, π t h, lastState z₀ h) +
            β * finiteChain_E q (fun j => stochBellman_VstarR q G U β (π t h, j))
              (lastState z₀ h) := by
  intro hall
  set q : Fin 2 → Fin 2 → ℝ := fun j j' => if j = j' then 1 else 0
  set G : Icc (0 : ℝ) 1 × Fin 2 → Set (Icc (0 : ℝ) 1) := fun _ => univ
  set U : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Fin 2 → ℝ := fun p =>
    (if p.2.2 = 1 then 1 else 0) * p.2.1.1
  set V : Icc (0 : ℝ) 1 × Fin 2 → ℝ := fun s => if s.2 = 1 then 2 else 0
  set x0 : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hq : finiteChain_IsTransition q := ⟨fun j j' => by
    simp only [q]; split_ifs <;> norm_num, fun j' => by simp [q]⟩
  have hc := stochBellman_isLHC_isUHC_const (S := Icc (0 : ℝ) 1)
    (univ_nonempty (α := Icc (0 : ℝ) 1)) isCompact_univ
  have hUc : Continuous U :=
    ((continuous_of_discreteTopology (f := fun z : Fin 2 => if z = 1 then (1 : ℝ) else 0)).comp
      continuous_snd.snd).mul (continuous_subtype_val.comp continuous_snd.fst)
  have h162 : assumption_16_2 G U := ⟨inferInstance, fun _ => univ_nonempty, fun _ =>
    isCompact_univ, fun _ x => (hc x).1, fun _ x => (hc x).2, hUc.continuousOn⟩
  have h161 := assumption_16_1_of_assumption_16_2 hq (β := 1 / 2) (by norm_num) (by norm_num) h162
  have hB2 : stochBellman_ProblemB2 q G U (1 / 2) V := by
    intro s
    obtain ⟨x, z⟩ := s
    refine IsGreatest.isLUB ⟨⟨⟨1, zero_le_one, le_rfl⟩, mem_univ _, ?_⟩, ?_⟩
    · simp only [stochBellman_rhs, q, stochBellman_E_id, U, V]
      fin_cases z <;> norm_num
    · rintro _ ⟨y, -, rfl⟩
      simp only [stochBellman_rhs, q, stochBellman_E_id, U, V]
      fin_cases z
      · norm_num
      · norm_num; linarith [y.2.2]
  have hlim := stochBellman_limitCondition_of_bounded hq G (β := 1 / 2) (by norm_num)
    (by norm_num) (V := V) (B := 2) fun s => by
      simp only [V]; split_ifs <;> norm_num
  have hstar := theorem_16_1_ii hq (by norm_num) (by norm_num) h161 hB2 hlim
  have hVR : stochBellman_VstarR q G U (1 / 2) = V := funext fun s => by
    rw [stochBellman_VstarR, hstar, EReal.toReal_coe]
  -- the plan "always choose `0`"
  set π : Plan (Icc (0 : ℝ) 1) (Fin 2) := fun _ _ => x0
  have hπ : π ∈ stochBellman_Phi G x0 0 := fun _ _ => mem_univ _
  have hzero : stochBellman_Ubar q U (1 / 2) x0 0 π = 0 := by
    refine stochBellman_Ubar_eq ?_
    have : ∀ n, stochBellman_uN q U (1 / 2) x0 0 π n = 0 := fun n => by
      simp [stochBellman_uN, stochBellman_ret, U, π, x0, finiteChain_EH]
    exact tendsto_const_nhds.congr fun n => (this n).symm
  have hopt : (stochBellman_Ubar q U (1 / 2) x0 0 π : EReal) =
      stochBellman_Vstar q G U (1 / 2) x0 0 := by
    rw [hzero, hstar]
    simp [V]
  have := hall q G U (1 / 2) hq h161 h162 (by norm_num) (by norm_num) x0 0 π hπ hopt 1
    (fun _ => 1)
  rw [hVR] at this
  simp only [stochBellman_prev, lastState, π, U, V, q, stochBellman_E_id, x0] at this
  norm_num at this

/-- In `theorem_16_2_printed_false` the failing history `z(1) = z₂` has probability zero. -/
theorem theorem_16_2_printed_false_history :
    finiteChain_histProb (fun j j' : Fin 2 => if j = j' then (1 : ℝ) else 0) 0 1 (fun _ => 1) =
      0 := by
  simp [finiteChain_histProb, lastState]

end BoundedReturns

end Acemoglu.StochasticDynamicProgramming

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Properties of the value function: Theorems 16.4–16.7 (Acemoglu §16.1, Exercises 16.3–16.6)

"The unique function `V` that satisfies (16.4)" is read as the unique **bounded** solution
(`theorem_16_3`, `theorem_16_3_printed_false`): each theorem is stated for every bounded solution
`V` of (16.4). The proofs specialise the Stokey–Lucas–Prescott theorems to the chain's kernel: the
bounded solution is the fixed point of SLP's Bellman operator (`stochBellman_fixedPoint`), and
SLP's Theorems 9.7, 9.8, 9.10 and 9.11 (first formulation) give the properties of that fixed
point.

* `assumption_16_3` (concavity), `assumption_16_4` (monotonicity in `x`), `assumption_16_6`
  (monotonicity in `z`, with the monotone chain `assumption_16_6_iii`).
* `theorem_16_4` (SLP `theorem_9_8`): `V(·, z)` strictly concave; the policy `Π` is a continuous
  function `π`; the plan generated by `π` is optimal and every optimal plan follows `π` at every
  history of positive probability. `exercise_16_3`.
* `theorem_16_5` (SLP `theorem_9_7`): `V(·, z)` strictly increasing. `exercise_16_4`.
* `theorem_16_6` (SLP `theorem_9_10`): at an interior `x₀` with `π(x₀, z) ∈ int G(x₀, z)`,
  `V(·, z)` is differentiable with `D_xV(x₀, z) = D_xU(x₀, π(x₀, z), z)` (16.7);
  `assumption_16_5` (Chapter 6's `assumption_6_5` for each `z`) and `theorem_16_6_C1`: `V(·, z)`
  is continuously differentiable at `x₀` (Chapter 6's argument, `boundedDP_ball_eventually`).
  `exercise_16_5`.
* `theorem_16_7` (SLP `theorem_9_11`): `V(x, ·)` strictly increasing. `exercise_16_6`.
* `stochBellman_assumptions_instance`: an example where Assumptions 16.2, 16.3, 16.4 and 16.6
  all hold.
-/

namespace Acemoglu.StochasticDynamicProgramming

open MeasureTheory ProbabilityTheory Set Filter Topology BoundedContinuousFunction
open StokeyLucasPrescott.StochasticDP

section Monotone

variable {X : Type*} [MetricSpace X] {N : ℕ}

/-- Acemoglu, Assumption 16.4, MS p. 620: `U(·, y, z)` is strictly increasing in the state (on
`X_G`), and `x ≤ x′` implies `G(x, z) ⊆ G(x′, z)`. -/
structure assumption_16_4 [PartialOrder X] (G : X × Fin N → Set X) (U : X × X × Fin N → ℝ) :
    Prop where
  strictMono : ∀ x x' y z, x < x' → y ∈ G (x, z) → U (x, y, z) < U (x', y, z)
  mono : ∀ x x' z, x ≤ x' → G (x, z) ⊆ G (x', z)

/-- Acemoglu, Assumption 16.6, MS p. 621 (with `z_j` increasing in `j`): (i) `z ≤ z′` implies
`G(x, z) ⊆ G(x, z′)`; (ii) `U(x, y, ·)` is strictly increasing on `X_G`; (iii) the chain is
monotone. -/
structure assumption_16_6 (q : Fin N → Fin N → ℝ) (G : X × Fin N → Set X)
    (U : X × X × Fin N → ℝ) : Prop where
  mono : ∀ x z z', z ≤ z' → G (x, z) ⊆ G (x, z')
  strictMono : ∀ x y z z', z < z' → y ∈ G (x, z) → U (x, y, z) < U (x, y, z')
  chain : assumption_16_6_iii q

/-- Acemoglu, Theorem 16.5 (monotonicity of the value function I), MS p. 620: under
Assumptions 16.2 and 16.4 (16.1 follows from 16.2) and `0 < β < 1`, the bounded solution `V` of
(16.4) is strictly increasing in `x` for each `z`. From SLP `theorem_9_7`. -/
theorem theorem_16_5 [PartialOrder X] {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (h162 : assumption_16_2 G U)
    (hβ0 : 0 < β) (hβ1 : β < 1) (h164 : assumption_16_4 G U) {V : X × Fin N → ℝ}
    (hVb : ∃ B, ∀ s, |V s| ≤ B) (hV : stochBellman_ProblemB2 q G U β V) (z : Fin N) :
    StrictMono fun x => V (x, z) := by
  let _ : MeasurableSpace X := ⊤
  let _ := finiteChain_metric N
  have := finiteChain_isMarkovKernel hq
  obtain ⟨hB, v, hv, -, huniq, -⟩ := stochBellman_fixedPoint hq h162 hβ0 hβ1
  rw [huniq V hVb hV]
  exact theorem_9_7 (finiteChain_kernel q) G U β hB h164.strictMono h164.mono hv z

/-- Acemoglu, Exercise 16.4, MS p. 641: prove Theorem 16.5. -/
theorem exercise_16_4 [PartialOrder X] {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (h162 : assumption_16_2 G U)
    (hβ0 : 0 < β) (hβ1 : β < 1) (h164 : assumption_16_4 G U) {V : X × Fin N → ℝ}
    (hVb : ∃ B, ∀ s, |V s| ≤ B) (hV : stochBellman_ProblemB2 q G U β V) (z : Fin N) :
    StrictMono fun x => V (x, z) :=
  theorem_16_5 hq h162 hβ0 hβ1 h164 hVb hV z

/-- Acemoglu, Theorem 16.7 (monotonicity of the value function II), MS p. 621: under
Assumptions 16.2 and 16.6 and `0 < β < 1`, the bounded solution `V` of (16.4) is strictly
increasing in `z` for each `x`. From SLP `theorem_9_11`, with the book's monotone chain as SLP's
monotone transition function (`finiteChain_isMonotoneTF_iff`). -/
theorem theorem_16_7 {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (h162 : assumption_16_2 G U)
    (hβ0 : 0 < β) (hβ1 : β < 1) (h166 : assumption_16_6 q G U) {V : X × Fin N → ℝ}
    (hVb : ∃ B, ∀ s, |V s| ≤ B) (hV : stochBellman_ProblemB2 q G U β V) (x : X) :
    StrictMono fun z => V (x, z) := by
  let _ : MeasurableSpace X := ⊤
  let _ := finiteChain_metric N
  have := finiteChain_isMarkovKernel hq
  obtain ⟨hB, v, hv, -, huniq, -⟩ := stochBellman_fixedPoint hq h162 hβ0 hβ1
  rw [huniq V hVb hV]
  exact theorem_9_11 (finiteChain_kernel q) G U β hB h166.strictMono h166.mono
    ((finiteChain_isMonotoneTF_iff hq).2 h166.chain) hv x

/-- Acemoglu, Exercise 16.6, MS p. 641: prove Theorem 16.7. -/
theorem exercise_16_6 {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {G : X × Fin N → Set X} {U : X × X × Fin N → ℝ} {β : ℝ} (h162 : assumption_16_2 G U)
    (hβ0 : 0 < β) (hβ1 : β < 1) (h166 : assumption_16_6 q G U) {V : X × Fin N → ℝ}
    (hVb : ∃ B, ∀ s, |V s| ≤ B) (hV : stochBellman_ProblemB2 q G U β V) (x : X) :
    StrictMono fun z => V (x, z) :=
  theorem_16_7 hq h162 hβ0 hβ1 h166 hVb hV x

end Monotone

section Concave

variable {K N : ℕ} {SX : Set (Fin K → ℝ)}

/-- Acemoglu, Assumption 16.3, MS p. 620: for each `z`, `U(·, ·, z)` is concave on `X_G`,
strictly if `x ≠ x′`; and `G(·, z)` has a convex graph:
`y ∈ G(x, z)`, `y′ ∈ G(x′, z)` imply `αy + (1 − α)y′ ∈ G(αx + (1 − α)x′, z)`. (`X ⊆ ℝᴷ` convex;
`cmb` is the convex combination in `X`.) -/
structure assumption_16_3 (hX : Convex ℝ SX) (G : SX × Fin N → Set SX)
    (U : SX × SX × Fin N → ℝ) : Prop where
  concave : ∀ z x y x' y', y ∈ G (x, z) → y' ∈ G (x', z) → ∀ (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1),
    θ * U (x, y, z) + (1 - θ) * U (x', y', z) ≤
      U (cmb hX h0.le h1.le x x', cmb hX h0.le h1.le y y', z) ∧
    (x ≠ x' → θ * U (x, y, z) + (1 - θ) * U (x', y', z) <
      U (cmb hX h0.le h1.le x x', cmb hX h0.le h1.le y y', z))
  convex : ∀ z x y x' y', y ∈ G (x, z) → y' ∈ G (x', z) → ∀ (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1),
    cmb hX h0 h1 y y' ∈ G (cmb hX h0 h1 x x', z)

/-- Acemoglu, Theorem 16.4 (concavity of the value function), MS p. 620: under Assumptions
16.2 and 16.3 and `0 < β < 1`, the bounded solution `V` of (16.4) is strictly concave in `x` for
each `z`; the maximizers `Π(x, z)` are a single point `π(x, z)` with `π` continuous; the plan
`x̃*[zᵗ] = π(x̃*[zᵗ⁻¹], z(t))` is optimal, and every optimal plan has this form at every history of
positive probability (Theorem 16.2, corrected). From SLP `theorem_9_8`. -/
theorem theorem_16_4 [Nonempty SX] {hX : Convex ℝ SX} {q : Fin N → Fin N → ℝ}
    (hq : finiteChain_IsTransition q) {G : SX × Fin N → Set SX} {U : SX × SX × Fin N → ℝ}
    {β : ℝ} (h162 : assumption_16_2 G U) (hβ0 : 0 < β) (hβ1 : β < 1)
    (h163 : assumption_16_3 hX G U) :
    ∃ π : SX × Fin N → SX, Continuous π ∧
      (∀ V : SX × Fin N → ℝ, (∃ B, ∀ s, |V s| ≤ B) → stochBellman_ProblemB2 q G U β V →
        (∀ z, IsStrictConcaveS hX fun x => V (x, z)) ∧
          ∀ s, stochBellman_policy q G U β V s = {π s}) ∧
      (∀ x₀ z₀, (stochBellman_Ubar q U β x₀ z₀ (stochBellman_genPlan x₀ z₀ π) : EReal) =
        stochBellman_Vstar q G U β x₀ z₀) ∧
      ∀ x₀ z₀, ∀ p ∈ stochBellman_Phi G x₀ z₀,
        (stochBellman_Ubar q U β x₀ z₀ p : EReal) = stochBellman_Vstar q G U β x₀ z₀ →
        ∀ t h, 0 < finiteChain_histProb q z₀ t h →
          p t h = π (stochBellman_prev x₀ p t h, lastState z₀ h) := by
  let _ := finiteChain_metric N
  have := finiteChain_isMarkovKernel hq
  obtain ⟨hB, v, hv, hB2, huniq, -⟩ := stochBellman_fixedPoint hq h162 hβ0 hβ1
  obtain ⟨hconc, hpol, hcont⟩ := theorem_9_8 (finiteChain_kernel q) G U β hB h163.concave
    h163.convex hv
  set π := argmaxFn G (objG (Model.first (finiteChain_kernel q) G U β) v)
  have hpol' : ∀ s, stochBellman_policy q G U β v s = {π s} := fun s => by
    rw [← stochBellman_policy_eq hq, hpol s]
  have h161 := assumption_16_1_of_assumption_16_2 hq hβ0.le hβ1 h162
  have hlim : stochBellman_LimitCondition q G β v :=
    stochBellman_limitCondition_of_bounded hq G hβ0.le hβ1 (B := ‖v‖) fun s => by
      rw [← Real.norm_eq_abs]; exact v.norm_coe_le_norm s
  have hstar : ∀ x z, stochBellman_Vstar q G U β x z = v (x, z) :=
    theorem_16_1_ii hq hβ0.le hβ1 h161 hB2 hlim
  refine ⟨π, hcont, fun V hVb hV => ?_, fun x₀ z₀ => ?_, fun x₀ z₀ p hp hopt t h hpos => ?_⟩
  · rw [huniq V hVb hV]
    exact ⟨hconc, hpol'⟩
  · have hg : ∀ s, π s ∈ stochBellman_policy q G U β v s := fun s => by
      rw [hpol' s]; exact mem_singleton _
    rw [(stochBellman_Ubar_genPlan hlim hg x₀ z₀).2, hstar]
  · rw [hstar, EReal.coe_eq_coe_iff] at hopt
    have hle : ∀ s, ∀ y ∈ G s, stochBellman_rhs q U β v s y ≤ v s := fun s y hy =>
      (hB2 s).1 ⟨y, hy, rfl⟩
    have h166 := theorem_16_2_ae hq hβ0 h161 hle hlim hp hopt t h hpos
    have hmem : p t h ∈ stochBellman_policy q G U β v
        (stochBellman_prev x₀ p t h, lastState z₀ h) := ⟨hp t h, h166⟩
    rw [hpol'] at hmem
    exact hmem

/-- Acemoglu, Exercise 16.3, MS p. 641: prove Theorem 16.4 (strict concavity and the continuous
policy function). -/
theorem exercise_16_3 [Nonempty SX] {hX : Convex ℝ SX} {q : Fin N → Fin N → ℝ}
    (hq : finiteChain_IsTransition q) {G : SX × Fin N → Set SX} {U : SX × SX × Fin N → ℝ}
    {β : ℝ} (h162 : assumption_16_2 G U) (hβ0 : 0 < β) (hβ1 : β < 1)
    (h163 : assumption_16_3 hX G U) {V : SX × Fin N → ℝ} (hVb : ∃ B, ∀ s, |V s| ≤ B)
    (hV : stochBellman_ProblemB2 q G U β V) :
    (∀ z, IsStrictConcaveS hX fun x => V (x, z)) ∧
      ∃ π : SX × Fin N → SX, Continuous π ∧ ∀ s, stochBellman_policy q G U β V s = {π s} := by
  obtain ⟨π, hc, hV', -, -⟩ := theorem_16_4 hq h162 hβ0 hβ1 h163
  exact ⟨(hV' V hVb hV).1, π, hc, (hV' V hVb hV).2⟩

/-- Acemoglu, Theorem 16.6 (differentiability of the value function), MS p. 620: under
Assumptions 16.2 and 16.3 and `0 < β < 1`, let `V` be the bounded solution of (16.4) and `π` its
policy function. If `x₀ ∈ Int X`, `π(x₀, z) ∈ Int G(x₀, z)` and `U(·, π(x₀, z), z)` has
derivative `D_xU` at `x₀` (Assumption 16.5 at the point), then `V(·, z)` is differentiable at `x₀`
with `D_xV(x₀, z) = D_xU(x₀, π(x₀, z), z)` (16.7). (`liftS` extends a function on `X` by zero to
`ℝᴷ`, which does not matter at interior points.) From SLP `theorem_9_10` (Benveniste–Scheinkman). -/
theorem theorem_16_6 [Nonempty SX] {hX : Convex ℝ SX} {q : Fin N → Fin N → ℝ}
    (hq : finiteChain_IsTransition q) {G : SX × Fin N → Set SX} {U : SX × SX × Fin N → ℝ}
    {β : ℝ} (h162 : assumption_16_2 G U) (hβ0 : 0 < β) (hβ1 : β < 1)
    (h163 : assumption_16_3 hX G U) {V : SX × Fin N → ℝ} (hVb : ∃ B, ∀ s, |V s| ≤ B)
    (hV : stochBellman_ProblemB2 q G U β V) {π : SX × Fin N → SX}
    (hπ : ∀ s, stochBellman_policy q G U β V s = {π s}) {x₀ : SX} {z : Fin N}
    (hint : x₀.1 ∈ interior SX) (hg : (π (x₀, z)).1 ∈ interior (Subtype.val '' G (x₀, z)))
    {DU : (Fin K → ℝ) →L[ℝ] ℝ} (hU : HasFDerivAt (liftS fun x => U (x, π (x₀, z), z)) DU x₀.1) :
    HasFDerivAt (liftS fun x => V (x, z)) DU x₀.1 := by
  let _ := finiteChain_metric N
  have := finiteChain_isMarkovKernel hq
  obtain ⟨hB, v, hv, -, huniq, -⟩ := stochBellman_fixedPoint hq h162 hβ0 hβ1
  obtain ⟨-, hpol, -⟩ := theorem_9_8 (finiteChain_kernel q) G U β hB h163.concave
    h163.convex hv
  have hVv := huniq V hVb hV
  have he : argmaxFn G (objG (Model.first (finiteChain_kernel q) G U β) v) (x₀, z) = π (x₀, z) := by
    have h1 := hpol (x₀, z)
    have h2 : stochBellman_policy q G U β v (x₀, z) = {π (x₀, z)} := hVv ▸ hπ (x₀, z)
    rw [stochBellman_policy_eq hq, h2] at h1
    exact (singleton_eq_singleton_iff.1 h1).symm
  rw [hVv]
  refine theorem_9_10 (finiteChain_kernel q) G U β hB h163.concave h163.convex hv
    (mem_interior_iff_mem_nhds.1 hint) (by rw [he]; exact hg) ?_
  rw [he]
  exact hU

/-- Acemoglu, Assumption 16.5, MS p. 620: for each `z`, `U(·, ·, z)` is continuously
differentiable on the interior of `X_G(z) = {(x, y) : y ∈ G(x, z)}` (Chapter 6's Assumption 6.5,
`Acemoglu.DynamicProgramming.assumption_6_5`, for the section at `z`). -/
def assumption_16_5 (G : SX × Fin N → Set SX) (U : SX × SX × Fin N → ℝ) : Prop :=
  ∀ z, DynamicProgramming.assumption_6_5 (fun x => G (x, z)) (fun x y => U (x, y, z))

/-- Acemoglu, Theorem 16.6 (differentiability of the value function), MS p. 620, in the book's
form: under Assumptions 16.2, 16.3 and 16.5 and `0 < β < 1`, with `V` the bounded solution of
(16.4) and `π` its policy function, if `x₀ ∈ Int X` and `π(x₀, z) ∈ Int G(x₀, z)`, then `V(·, z)`
is **continuously** differentiable at `x₀` with `D_xV(x₀, z) = D_xU(x₀, π(x₀, z), z)` (16.7). The
argument is that of Chapter 6's `theorem_6_6`, with `theorem_16_6` at every point near `x₀`: by
continuity of `π` and Chapter 6's `boundedDP_ball_eventually`, `π(x, z) ∈ Int G(x, z)` for `x`
near `x₀`, so `D_xV(x, z) = D_xU(x, π(x, z), z)` there, which is continuous in `x`. -/
theorem theorem_16_6_C1 [Nonempty SX] {hX : Convex ℝ SX} {q : Fin N → Fin N → ℝ}
    (hq : finiteChain_IsTransition q) {G : SX × Fin N → Set SX} {U : SX × SX × Fin N → ℝ}
    {β : ℝ} (h162 : assumption_16_2 G U) (hβ0 : 0 < β) (hβ1 : β < 1)
    (h163 : assumption_16_3 hX G U) (h165 : assumption_16_5 G U) {V : SX × Fin N → ℝ}
    (hVb : ∃ B, ∀ s, |V s| ≤ B) (hV : stochBellman_ProblemB2 q G U β V)
    {π : SX × Fin N → SX} (hπ : ∀ s, stochBellman_policy q G U β V s = {π s}) {x₀ : SX}
    {z : Fin N} (hint : x₀.1 ∈ interior SX)
    (hg : (π (x₀, z)).1 ∈ interior (Subtype.val '' G (x₀, z))) :
    HasFDerivAt (liftS fun x => V (x, z))
        (DynamicProgramming.boundedDP_DxU (fun x y => U (x, y, z)) x₀.1 (π (x₀, z)).1) x₀.1 ∧
      ContDiffAt ℝ 1 (liftS fun x => V (x, z)) x₀.1 := by
  classical
  set Gz : SX → Set SX := fun x => G (x, z)
  set Uz : SX → SX → ℝ := fun x y => U (x, y, z)
  have h65 : DynamicProgramming.assumption_6_5 Gz Uz := h165 z
  -- `π` is the continuous policy of Theorem 16.4
  obtain ⟨π', hπ'c, hV', -, -⟩ := theorem_16_4 hq h162 hβ0 hβ1 h163
  have hππ' : π = π' := funext fun s => by
    have := (hπ s).symm.trans ((hV' V hVb hV).2 s)
    exact singleton_eq_singleton_iff.1 this
  have hπc : Continuous fun x : SX => π (x, z) := by
    rw [hππ']; exact hπ'c.comp (continuous_id.prodMk continuous_const)
  -- Chapter 6's hypotheses for the section at `z`
  have hcontz : ContinuousOn (DynamicProgramming.boundedDP_Uc Uz)
      (StokeyLucasPrescott.DeterministicDP.graph Gz) :=
    h162.cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
      fun p hp => hp
  have h62 : DynamicProgramming.assumption_6_2 Gz Uz :=
    ⟨isCompact_iff_compactSpace.2 h162.compact, fun x => h162.nonempty (x, z),
      fun x => h162.compact_valued (x, z), fun x => h162.lhc z x, fun x => h162.uhc z x, hcontz⟩
  have h48 : StokeyLucasPrescott.DeterministicDP.Assumption48 hX Gz :=
    fun x y x' y' hy hy' θ h0 h1 => h163.convex z x y x' y' hy hy' θ h0 h1
  set y₀ := (π (x₀, z)).1
  obtain ⟨ρ, hρ, hev⟩ := DynamicProgramming.boundedDP_ball_eventually h62 h48 hg
  rw [nhds_subtype, eventually_comap] at hev
  obtain ⟨O, hOsub, hOopen, hxO⟩ := mem_nhds_iff.1 (inter_mem hev (isOpen_interior.mem_nhds hint))
  have hOX : ∀ x ∈ O, x ∈ SX := fun x hx => interior_subset (hOsub hx).2
  have hOball : ∀ x (hx : x ∈ O), Metric.ball y₀ ρ ⊆ Subtype.val '' Gz ⟨x, hOX x hx⟩ :=
    fun x hx => (hOsub hx).1 ⟨x, hOX x hx⟩ rfl
  have hXG : O ×ˢ Metric.ball y₀ ρ ⊆ interior (DynamicProgramming.boundedDP_XG Gz) :=
    interior_maximal (fun p hp => by
      obtain ⟨w, hw, hwp⟩ := hOball p.1 hp.1 hp.2
      refine ⟨⟨hOX p.1 hp.1, hwp ▸ w.2⟩, ?_⟩
      convert hw using 1
      exact Subtype.ext hwp.symm) (hOopen.prod Metric.isOpen_ball)
  -- the policy at `z` as a function on `ℝᴷ`
  set P : (Fin K → ℝ) → (Fin K → ℝ) := fun x => if hx : x ∈ SX then (π (⟨x, hx⟩, z)).1 else y₀
  have hPO : ∀ x (hx : x ∈ O), P x = (π (⟨x, hOX x hx⟩, z)).1 := fun x hx => by
    simp only [P, hOX x hx, ↓reduceDIte]
  have hPc : ContinuousOn P O := by
    intro x hx
    have hXn : SX ∈ 𝓝 x := mem_of_superset (hOopen.mem_nhds hx) fun w hw => hOX w hw
    refine ContinuousAt.continuousWithinAt ?_
    have hc : ContinuousAt (fun w : SX => (π (w, z)).1) ⟨x, hOX x hx⟩ :=
      (continuous_subtype_val.comp hπc).continuousAt
    rw [ContinuousAt, ← map_nhds_subtype_coe_eq_nhds (hOX x hx) hXn, tendsto_map'_iff]
    refine (hc.tendsto.congr fun w => ?_).trans_eq ?_
    · simp only [Function.comp_apply, P, w.2, ↓reduceDIte]
    · simp only [P, hOX x hx, ↓reduceDIte]
  set O' := O ∩ P ⁻¹' Metric.ball y₀ ρ
  have hO'open : IsOpen O' := hPc.isOpen_inter_preimage hOopen Metric.isOpen_ball
  have hx₀O' : x₀.1 ∈ O' := ⟨hxO, by
    simp only [mem_preimage, P, x₀.2, ↓reduceDIte, Subtype.coe_eta, Metric.mem_ball]
    change dist y₀ y₀ < ρ
    rw [dist_self]; exact hρ⟩
  have hgraph : ∀ x ∈ O', (x, P x) ∈ interior (DynamicProgramming.boundedDP_XG Gz) :=
    fun x hx => hXG ⟨hx.1, hx.2⟩
  have hdiff : ∀ x ∈ O', HasFDerivAt (DynamicProgramming.boundedDP_liftU Uz)
      (fderiv ℝ (DynamicProgramming.boundedDP_liftU Uz) (x, P x)) (x, P x) := fun x hx =>
    ((h65.differentiableOn one_ne_zero _ (hgraph x hx)).differentiableAt
      (isOpen_interior.mem_nhds (hgraph x hx))).hasFDerivAt
  -- differentiability at every point of `O'`, by `theorem_16_6`
  have hderiv : ∀ x ∈ O', HasFDerivAt (liftS fun w => V (w, z))
      (DynamicProgramming.boundedDP_DxU Uz x (P x)) x := by
    intro x hx
    have hxX := hOX x hx.1
    set a : SX := ⟨x, hxX⟩
    have hPa : P x = (π (a, z)).1 := hPO x hx.1
    have hint' : SX ∈ 𝓝 x := mem_of_superset (hOopen.mem_nhds hx.1) fun w hw => hOX w hw
    have hga : (π (a, z)).1 ∈ interior (Subtype.val '' G (a, z)) := by
      have hb : (π (a, z)).1 ∈ Metric.ball y₀ ρ := hPa ▸ hx.2
      refine mem_interior.2 ⟨Metric.ball (π (a, z)).1 (ρ - dist (π (a, z)).1 y₀), ?_,
        Metric.isOpen_ball, Metric.mem_ball_self (by rw [Metric.mem_ball] at hb; linarith)⟩
      exact (Metric.ball_subset_ball' (by linarith)).trans (hOball x hx.1)
    have hF : HasFDerivAt (liftS fun w : SX => U (w, π (a, z), z))
        (DynamicProgramming.boundedDP_DxU Uz x (P x)) x := by
      have hl : HasFDerivAt (fun e => (e, P x))
          (ContinuousLinearMap.inl ℝ (Fin K → ℝ) (Fin K → ℝ)) x := hasFDerivAt_prodMk_left x (P x)
      have hcomp := HasFDerivAt.comp (f := fun e => (e, P x)) x (hdiff x hx) hl
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hint'] with w hw
      simp only [Function.comp_apply, liftS_of_mem _ hw]
      have hPX : (w, P x).2 ∈ SX := by rw [hPa]; exact (π (a, z)).2
      rw [DynamicProgramming.boundedDP_liftU_of_mem Uz (p := (w, P x)) ⟨hw, hPX⟩]
      simp only [Uz]
      congr 2
      exact Prod.ext (Subtype.ext hPa.symm) rfl
    exact theorem_16_6 hq h162 hβ0 hβ1 h163 hVb hV hπ (x₀ := a) (z := z)
      (mem_interior_iff_mem_nhds.2 hint') hga hF
  have hP₀ : P x₀.1 = y₀ := by simp only [P, x₀.2, ↓reduceDIte, Subtype.coe_eta]; rfl
  refine ⟨hP₀ ▸ hderiv x₀.1 hx₀O', contDiffAt_one_iff.2 ⟨fun x =>
    DynamicProgramming.boundedDP_DxU Uz x (P x), O', hO'open.mem_nhds hx₀O', ?_, hderiv⟩⟩
  have hfd : ContinuousOn (fun x => fderiv ℝ (DynamicProgramming.boundedDP_liftU Uz) (x, P x)) O' :=
    (h65.continuousOn_fderiv_of_isOpen isOpen_interior le_rfl).comp
      (continuousOn_id.prodMk (hPc.mono inter_subset_left)) fun x hx => hgraph x hx
  exact hfd.clm_comp continuousOn_const

/-- Acemoglu, Exercise 16.5, MS p. 641: prove Theorem 16.6. -/
theorem exercise_16_5 [Nonempty SX] {hX : Convex ℝ SX} {q : Fin N → Fin N → ℝ}
    (hq : finiteChain_IsTransition q) {G : SX × Fin N → Set SX} {U : SX × SX × Fin N → ℝ}
    {β : ℝ} (h162 : assumption_16_2 G U) (hβ0 : 0 < β) (hβ1 : β < 1)
    (h163 : assumption_16_3 hX G U) (h165 : assumption_16_5 G U) {V : SX × Fin N → ℝ}
    (hVb : ∃ B, ∀ s, |V s| ≤ B) (hV : stochBellman_ProblemB2 q G U β V)
    {π : SX × Fin N → SX} (hπ : ∀ s, stochBellman_policy q G U β V s = {π s}) {x₀ : SX}
    {z : Fin N} (hint : x₀.1 ∈ interior SX)
    (hg : (π (x₀, z)).1 ∈ interior (Subtype.val '' G (x₀, z))) :
    HasFDerivAt (liftS fun x => V (x, z))
        (DynamicProgramming.boundedDP_DxU (fun x y => U (x, y, z)) x₀.1 (π (x₀, z)).1) x₀.1 ∧
      ContDiffAt ℝ 1 (liftS fun x => V (x, z)) x₀.1 :=
  theorem_16_6_C1 hq h162 hβ0 hβ1 h163 h165 hVb hV hπ hint hg

end Concave

section Instance

/-- The example's state space `X = [0, 1] ⊂ ℝ¹`. -/
def stochBellman_exSX : Set (Fin 1 → ℝ) := Set.pi univ fun _ => Icc 0 1

/-- The example's payoff `U(x, y, z_j) = x − x²/2 + j` (independent of `y`). -/
noncomputable def stochBellman_exU (p : stochBellman_exSX × stochBellman_exSX × Fin 2) : ℝ :=
  p.1.1 0 - p.1.1 0 ^ 2 / 2 + ((p.2.2 : ℕ) : ℝ)

/-- **Non-vacuity of Assumptions 16.2, 16.3, 16.4 and 16.6.** With `X = [0, 1]`, two shock
states that never change (`q` the identity, a monotone chain), `G ≡ X` and
`U(x, y, z_j) = x − x²/2 + j`, all of them hold. -/
theorem stochBellman_assumptions_instance :
    ∃ hX : Convex ℝ stochBellman_exSX,
      finiteChain_IsTransition (fun j j' : Fin 2 => if j = j' then (1 : ℝ) else 0) ∧
      assumption_16_2 (fun _ : stochBellman_exSX × Fin 2 => univ) stochBellman_exU ∧
      assumption_16_3 hX (fun _ : stochBellman_exSX × Fin 2 => univ) stochBellman_exU ∧
      assumption_16_4 (fun _ : stochBellman_exSX × Fin 2 => univ) stochBellman_exU ∧
      assumption_16_6 (fun j j' : Fin 2 => if j = j' then (1 : ℝ) else 0)
        (fun _ : stochBellman_exSX × Fin 2 => univ) stochBellman_exU := by
  have hX : Convex ℝ stochBellman_exSX := convex_pi fun _ _ => convex_Icc 0 1
  have hcpt : CompactSpace stochBellman_exSX :=
    isCompact_iff_compactSpace.1 (isCompact_univ_pi fun _ => isCompact_Icc)
  have hne : (univ : Set stochBellman_exSX).Nonempty :=
    ⟨⟨fun _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩, mem_univ _⟩
  have hc := stochBellman_isLHC_isUHC_const (S := stochBellman_exSX) hne isCompact_univ
  have h0 : Continuous fun x : stochBellman_exSX => x.1 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  have hUc : Continuous stochBellman_exU :=
    ((h0.comp continuous_fst).sub ((h0.comp continuous_fst).pow 2 |>.div_const 2)).add
      ((continuous_of_discreteTopology (f := fun z : Fin 2 => ((z : ℕ) : ℝ))).comp
        continuous_snd.snd)
  have hext : ∀ x x' : stochBellman_exSX, x.1 0 = x'.1 0 → x = x' := fun x x' h =>
    Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
  refine ⟨hX, ⟨fun j j' => by simp only; split_ifs <;> norm_num, fun j' => by simp⟩,
    ⟨hcpt, fun _ => hne, fun _ => isCompact_univ, fun _ x => (hc x).1, fun _ x => (hc x).2,
      hUc.continuousOn⟩, ⟨fun z x y x' y' _ _ θ h0 h1 => ?_, fun _ _ _ _ _ _ _ _ _ _ => mem_univ _⟩,
    ⟨fun x x' y z hlt _ => ?_, fun _ _ _ _ => subset_rfl⟩,
    ⟨fun _ _ _ _ => subset_rfl, fun x y z z' hzz _ => ?_, fun f hf a b hab => ?_⟩⟩
  · have hc0 : (cmb hX h0.le h1.le x x').1 0 = θ * x.1 0 + (1 - θ) * x'.1 0 := by
      simp [cmb]
    simp only [stochBellman_exU, hc0]
    refine ⟨by nlinarith [mul_pos h0 (sub_pos.2 h1), sq_nonneg (x.1 0 - x'.1 0)], fun hne => ?_⟩
    have hab : x.1 0 ≠ x'.1 0 := fun h => hne (hext x x' h)
    nlinarith [mul_pos (mul_pos h0 (sub_pos.2 h1)) (sq_pos_of_ne_zero (sub_ne_zero.2 hab))]
  · have hle : x.1 0 ≤ x'.1 0 := hlt.le 0
    have hab : x.1 0 < x'.1 0 := lt_of_le_of_ne hle fun h => hlt.ne (hext x x' h)
    have h1 : x'.1 0 ≤ 1 := (x'.2 0 (mem_univ _)).2
    simp only [stochBellman_exU]
    nlinarith
  · simp only [stochBellman_exU]
    have : ((z : ℕ) : ℝ) < ((z' : ℕ) : ℝ) := Nat.cast_lt.2 hzz
    linarith
  · simp only [stochBellman_E_id]
    exact hf hab

/-- **Non-vacuity of Assumption 16.5**: in the example of `stochBellman_assumptions_instance`,
`U(·, ·, z)` is `C¹` on the interior of `X_G(z)` (it is a polynomial there). -/
theorem assumption_16_5_instance :
    assumption_16_5 (fun _ : stochBellman_exSX × Fin 2 => univ) stochBellman_exU := by
  intro z
  have hpoly : ContDiff ℝ 1 fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) =>
      p.1 0 - p.1 0 ^ 2 / 2 + ((z : ℕ) : ℝ) := by
    have h0 : ContDiff ℝ 1 fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => p.1 0 :=
      (contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_fst
    exact (h0.sub ((h0.pow 2).div_const 2)).add contDiff_const
  refine hpoly.contDiffOn.congr fun p hp => ?_
  obtain ⟨hmem, -⟩ := interior_subset hp
  rw [DynamicProgramming.boundedDP_liftU_of_mem _ hmem]
  rfl

end Instance

end Acemoglu.StochasticDynamicProgramming

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Stochastic Euler equations (Acemoglu §16.3)

The shock `z` follows a Markov chain on a finite set `Z` with transition kernel `Q`
(`Q z {z'} = q_{z'z}`). Plans are SLP's history-indexed plans `x̃[zᵗ]`
(`StokeyLucasPrescott.StochasticDP.Plan`): `π t h` is the choice `x(t+1)` after the history
`h = (z(1), …, z(t))` (with `z(0)` given), and the book's Problem B1 is
`Model.first Q G U β` with expected values `uN`, `planValue` and the supremum `vStar`
(expectations are integrals against SLP's history measures `hist Q t z₀`; for a finite chain
they are finite sums). `D_xU` and `D_yU` are `Fx D` and `Fy D` of the derivative `D` of
`U(·, ·, z)` (SLP `DeterministicDP`).

* `equation_16_16`: the first-order condition (16.16) at an interior maximizer of the Bellman
  objective, differentiating under the (finite) expectation.
* `equation_16_18`: (16.16) and the envelope condition (16.17) give the canonical stochastic
  Euler equation; the envelope condition (16.17) is `equation_16_17` (from `theorem_16_13`) in
  the module `GeneralMarkov`.
* `theorem_16_8`: **Euler equations (16.18) and the transversality condition (16.19) are
  sufficient** for optimality in Problem B1, when `X ⊂ ℝᴷ₊` (corrected).
* `theorem_16_8_printed_false`: without `X ⊂ ℝᴷ₊` the theorem is false, even with all of
  Assumptions 16.1–16.5: a deterministic (one-state) cake-eating problem on `X = [−1, 1]` with a
  strictly concave, strictly increasing, bounded, `C¹` payoff has an interior plan satisfying
  (16.18) and (16.19) that a feasible plan going into negative states beats.
-/

namespace Acemoglu.StochasticDynamicProgramming

open MeasureTheory ProbabilityTheory Filter Topology Set
open StokeyLucasPrescott.StochasticDP StokeyLucasPrescott.DeterministicDP

section StochasticEuler

variable {Z : Type*} [MeasurableSpace Z] [Finite Z] [MeasurableSingletonClass Z]

/-- **Acemoglu, (16.16), MS p. 627.** Let `Z` be finite and `y*` maximize
`y ↦ U(x, y, z) + βE[V(y, z′) | z]` over `G(x, z)`, with `G(x, z)` a neighbourhood of `y*`.
If `U(x, ·, z)` has derivative `D_yU` and each `V(·, z′)` has derivative `D_xV(y*, z′)` at
`y*`, then `D_yU(x, y*, z) + βE[D_xV(y*, z′) | z] = 0`. -/
theorem equation_16_16 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Kernel Z Z) [IsMarkovKernel Q] {β : ℝ} {U : E → ℝ} {V : E × Z → ℝ} {z : Z}
    {ystar : E} {Gxz : Set E} (hint : Gxz ∈ 𝓝 ystar)
    (hmax : ∀ y ∈ Gxz, U y + β * ∫ z', V (y, z') ∂Q z ≤ U ystar + β * ∫ z', V (ystar, z') ∂Q z)
    {DyU : E →L[ℝ] ℝ} (hU : HasFDerivAt U DyU ystar) {DV : Z → E →L[ℝ] ℝ}
    (hV : ∀ z', HasFDerivAt (fun y => V (y, z')) (DV z') ystar) (v : E) :
    DyU v + β * ∫ z', DV z' v ∂Q z = 0 := by
  have : Fintype Z := Fintype.ofFinite Z
  have hsum : ∀ y : E, ∫ z', V (y, z') ∂Q z = ∑ z', (Q z).real {z'} * V (y, z') := fun y => by
    rw [integral_fintype Integrable.of_finite]
    rfl
  have hD : HasFDerivAt (fun y => U y + β * ∑ z', (Q z).real {z'} * V (y, z'))
      (DyU + β • ∑ z', (Q z).real {z'} • DV z') ystar := by
    refine hU.add ?_
    refine HasFDerivAt.const_mul (HasFDerivAt.fun_sum fun z' _ => ?_) β
    exact (hV z').const_mul _
  have hloc : IsLocalMax (fun y => U y + β * ∑ z', (Q z).real {z'} * V (y, z')) ystar :=
    Filter.mem_of_superset hint fun y hy => by
      simp only [mem_ofPred_eq, ← hsum]
      exact hmax y hy
  have h0 := congrArg (fun L : E →L[ℝ] ℝ => L v) (hloc.hasFDerivAt_eq_zero hD)
  simp only [add_apply, smul_apply,
    FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
    zero_apply] at h0
  rw [integral_fintype Integrable.of_finite]
  simpa only [smul_eq_mul] using h0

omit [Finite Z] [MeasurableSingletonClass Z] in
/-- **Acemoglu, (16.16)–(16.18), MS p. 627.** If the policy `π` satisfies the first-order
condition (16.16) `D_yU(x, π(x, z), z) + βE[D_xV(π(x, z), z′) | z] = 0` and the envelope condition
(16.17) `D_xV(x, z) = D_xU(x, π(x, z), z)` (Theorem 16.6), then the canonical stochastic Euler
equation `D_yU(x, π(x, z), z) + βE[D_xU(π(x, z), π(π(x, z), z′), z′) | z] = 0` holds. Here
`DU s` is the derivative of `U(·, ·, z)` at `(x, π(x, z))`, `s = (x, z)`. -/
theorem equation_16_18 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Kernel Z Z) {β : ℝ} {pol : E × Z → E} {DU : E × Z → E × E →L[ℝ] ℝ}
    {DV : E × Z → E →L[ℝ] ℝ}
    (hfoc : ∀ s v, Fy (DU s) v + β * ∫ z', DV (pol s, z') v ∂Q s.2 = 0)
    (henv : ∀ s v, DV s v = Fx (DU s) v) (s : E × Z) (v : E) :
    Fy (DU s) v + β * ∫ z', Fx (DU (pol s, z')) v ∂Q s.2 = 0 := by
  simp only [← henv]
  exact hfoc s v

variable {K : ℕ}

/-- The finite-horizon bound behind Theorem 16.8: with supergradients `D t h` along `x*` and
the Euler equations (16.18), every feasible plan `x` satisfies
`∑_{t<T} βᵗE[U(x)] − ∑_{t<T} βᵗE[U(x*)] ≤ −βᵀE[D_xU(x*_T) · (x_T − x*_T)]`. -/
theorem stochEuler_bound (Q : Kernel Z Z) [IsMarkovKernel Q]
    (G : (Fin K → ℝ) × Z → Set (Fin K → ℝ)) (U : (Fin K → ℝ) × (Fin K → ℝ) × Z → ℝ) {β : ℝ}
    (hβ : 0 ≤ β) (s₀ : (Fin K → ℝ) × Z) (xs π : Plan (Fin K → ℝ) Z)
    (D : (t : ℕ) → (Fin t → Z) → (Fin K → ℝ) × (Fin K → ℝ) →L[ℝ] ℝ)
    (hsup : ∀ t h, ret (Model.first Q G U β) s₀ π t h ≤ ret (Model.first Q G U β) s₀ xs t h +
      D t h (xState (Model.first Q G U β) s₀ π t h - xState (Model.first Q G U β) s₀ xs t h,
        π t h - xs t h))
    (heuler : ∀ t (h : Fin t → Z) v,
      Fy (D t h) v + β * ∫ z', Fx (D (t + 1) (Fin.snoc h z')) v ∂Q (lastState s₀.2 h) = 0)
    (T : ℕ) :
    ∑ t ∈ Finset.range T, β ^ t * ∫ h, ret (Model.first Q G U β) s₀ π t h ∂hist Q t s₀.2 -
      ∑ t ∈ Finset.range T, β ^ t * ∫ h, ret (Model.first Q G U β) s₀ xs t h ∂hist Q t s₀.2 ≤
      -(β ^ T * ∫ h, Fx (D T h) (xState (Model.first Q G U β) s₀ π T h -
        xState (Model.first Q G U β) s₀ xs T h) ∂hist Q T s₀.2) := by
  set M := Model.first Q G U β
  induction T with
  | zero =>
    have h0 : ∀ h : Fin 0 → Z, xState M s₀ π 0 h - xState M s₀ xs 0 h = 0 := fun h => by
      simp [xState]
    simp [h0, Fx, Prod.mk_zero_zero]
  | succ T ih =>
    have := ex_8_8a Q T
    have := ex_8_8a Q (T + 1)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    set dT : (Fin T → Z) → ℝ := fun h => Fx (D T h) (xState M s₀ π T h - xState M s₀ xs T h)
    set eT : (Fin T → Z) → ℝ := fun h => Fy (D T h) (π T h - xs T h)
    -- integrate the supergradient inequality
    have hstep : ∫ h, ret M s₀ π T h ∂hist Q T s₀.2 - ∫ h, ret M s₀ xs T h ∂hist Q T s₀.2 ≤
        ∫ h, dT h ∂hist Q T s₀.2 + ∫ h, eT h ∂hist Q T s₀.2 := by
      rw [← integral_sub Integrable.of_finite Integrable.of_finite,
        ← integral_add Integrable.of_finite Integrable.of_finite]
      refine integral_mono Integrable.of_finite Integrable.of_finite fun h => ?_
      have := hsup T h
      rw [apply_eq_Fx_add_Fy] at this
      simp only [dT, eT]
      linarith
    -- the Euler equation and the last-date decomposition
    have heul : ∫ h, eT h ∂hist Q T s₀.2 =
        -(β * ∫ h, Fx (D (T + 1) h) (xState M s₀ π (T + 1) h - xState M s₀ xs (T + 1) h)
          ∂hist Q (T + 1) s₀.2) := by
      rw [ex_8_8c_last Q T s₀.2 Integrable.of_finite, ← integral_const_mul, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun h => ?_)
      have := heuler T h (π T h - xs T h)
      simp only [eT]
      have hx : ∀ (ρ : Plan (Fin K → ℝ) Z) (z' : Z),
          xState M s₀ ρ (T + 1) (Fin.snoc h z') = ρ T h := fun ρ z' => by
        simp [M, xState, Fin.init_snoc]
      simp only [hx]
      linarith
    have hb : 0 ≤ β ^ T := pow_nonneg hβ T
    have h1 := mul_le_mul_of_nonneg_left hstep hb
    rw [heul] at h1
    rw [pow_succ]
    nlinarith

/-- **Acemoglu, Theorem 16.8 (Euler equations and the transversality condition), MS p. 628,
corrected.** Let `Z` be finite, `X ⊂ ℝᴷ₊` (all choices `G(x, z)` and `x(0)` nonnegative: the
corrected hypothesis), `U(·, ·, z)` concave on the graph of `G(·, z)` (Assumption 16.3),
differentiable along the feasible plan `x*` with derivative `D t h` at
`(x̃*[zᵗ⁻¹], x̃*[zᵗ], z(t))` (Assumption 16.5) and `D_xU ≥ 0` (Assumption 16.4). If `x*`
satisfies the stochastic Euler equations (16.18) after every history and the transversality
condition (16.19) from `z(0)`, then no feasible plan is eventually ahead of `x*` by more than
any `ε > 0`; if every feasible plan has a finite expected value (Assumption 16.1), `x*` is
optimal: its value is the supremum `V*(x(0), z(0))` of Problem B1. (Interiority
`x̃*[zᵗ] ∈ Int G` is not needed for sufficiency.) -/
theorem theorem_16_8 (Q : Kernel Z Z) [IsMarkovKernel Q]
    (G : (Fin K → ℝ) × Z → Set (Fin K → ℝ)) (U : (Fin K → ℝ) × (Fin K → ℝ) × Z → ℝ) {β : ℝ}
    (hβ : 0 ≤ β) (s₀ : (Fin K → ℝ) × Z) (hX0 : 0 ≤ s₀.1) (hX : ∀ s, ∀ y ∈ G s, 0 ≤ y)
    (hconc : ∀ z, ConcaveOn ℝ {p : (Fin K → ℝ) × (Fin K → ℝ) | p.2 ∈ G (p.1, z)}
      fun p => U (p.1, p.2, z))
    {xs : Plan (Fin K → ℝ) Z} (hxs : IsFeasible (Model.first Q G U β) s₀ xs)
    (D : (t : ℕ) → (Fin t → Z) → (Fin K → ℝ) × (Fin K → ℝ) →L[ℝ] ℝ)
    (hd : ∀ t h, HasFDerivAt (fun p : (Fin K → ℝ) × (Fin K → ℝ) =>
      U (p.1, p.2, lastState s₀.2 h)) (D t h) (xState (Model.first Q G U β) s₀ xs t h, xs t h))
    (hFx : ∀ t h v, 0 ≤ v → 0 ≤ Fx (D t h) v)
    (heuler : ∀ t (h : Fin t → Z) v,
      Fy (D t h) v + β * ∫ z', Fx (D (t + 1) (Fin.snoc h z')) v ∂Q (lastState s₀.2 h) = 0)
    (htvc : Tendsto (fun t => β ^ t * ∫ h, Fx (D t h) (xState (Model.first Q G U β) s₀ xs t h)
      ∂hist Q t s₀.2) atTop (𝓝 0)) :
    (∀ π, IsFeasible (Model.first Q G U β) s₀ π → ∀ ε > 0, ∀ᶠ n in atTop,
      uN (Model.first Q G U β) s₀ π n ≤ uN (Model.first Q G U β) s₀ xs n + ε) ∧
    ((∀ π, IsFeasible (Model.first Q G U β) s₀ π →
        ∃ L : ℝ, Tendsto (uN (Model.first Q G U β) s₀ π) atTop (𝓝 L)) →
      (∀ π, IsFeasible (Model.first Q G U β) s₀ π →
        planValue (Model.first Q G U β) s₀ π ≤ planValue (Model.first Q G U β) s₀ xs) ∧
      vStar (Model.first Q G U β) s₀ = planValue (Model.first Q G U β) s₀ xs) := by
  set M := Model.first Q G U β
  -- states of feasible plans are nonnegative
  have hpos : ∀ π, IsFeasible M s₀ π → ∀ t h, 0 ≤ xState M s₀ π t h := fun π hπ t h => by
    rcases t with _ | t
    · exact hX0
    · exact hX _ _ (hπ.2 t (Fin.init h))
  -- the bound `S(x, T) ≤ S(x*, T) + βᵀE[D_xU(x*_T) · x*_T]`
  have hbound : ∀ π, IsFeasible M s₀ π → ∀ T,
      ∑ t ∈ Finset.range T, β ^ t * ∫ h, ret M s₀ π t h ∂hist Q t s₀.2 ≤
        ∑ t ∈ Finset.range T, β ^ t * ∫ h, ret M s₀ xs t h ∂hist Q t s₀.2 +
          β ^ T * ∫ h, Fx (D T h) (xState M s₀ xs T h) ∂hist Q T s₀.2 := fun π hπ T => by
    have := ex_8_8a Q T
    have hsup : ∀ t h, ret M s₀ π t h ≤ ret M s₀ xs t h +
        D t h (xState M s₀ π t h - xState M s₀ xs t h, π t h - xs t h) := fun t h => by
      have hmem : ∀ ρ : Plan (Fin K → ℝ) Z, IsFeasible M s₀ ρ →
          (xState M s₀ ρ t h, ρ t h) ∈
            {p : (Fin K → ℝ) × (Fin K → ℝ) | p.2 ∈ G (p.1, lastState s₀.2 h)} :=
        fun ρ hρ => hρ.2 t h
      have := concave_le_fderiv (hconc (lastState s₀.2 h)) (hmem xs hxs) (hmem π hπ) (hd t h)
      simpa [ret, state, M] using this
    have h1 := stochEuler_bound Q G U hβ s₀ xs π D hsup heuler T
    have h2 : 0 ≤ β ^ T * ∫ h, Fx (D T h) (xState M s₀ π T h) ∂hist Q T s₀.2 :=
      mul_nonneg (pow_nonneg hβ T) (integral_nonneg fun h => hFx T h _ (hpos π hπ T h))
    have h3 : ∫ h, Fx (D T h) (xState M s₀ π T h - xState M s₀ xs T h) ∂hist Q T s₀.2 =
        ∫ h, Fx (D T h) (xState M s₀ π T h) ∂hist Q T s₀.2 -
          ∫ h, Fx (D T h) (xState M s₀ xs T h) ∂hist Q T s₀.2 := by
      rw [← integral_sub Integrable.of_finite Integrable.of_finite]
      refine integral_congr_ae (Eventually.of_forall fun h => ?_)
      simp [Fx, ← map_sub]
    rw [h3, mul_sub] at h1
    linarith
  have hcatch : ∀ π, IsFeasible M s₀ π → ∀ ε > 0, ∀ᶠ n in atTop,
      uN M s₀ π n ≤ uN M s₀ xs n + ε := fun π hπ ε hε => by
    have ht := (htvc.comp (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds hε)
    filter_upwards [ht] with n hn
    simp only [Function.comp_apply] at hn
    have := hbound π hπ (n + 1)
    simp only [uN, M] at this ⊢
    linarith
  refine ⟨hcatch, fun hconv => ?_⟩
  have hle : ∀ π, IsFeasible M s₀ π → planValue M s₀ π ≤ planValue M s₀ xs := fun π hπ => by
    obtain ⟨L, hL⟩ := hconv π hπ
    obtain ⟨L', hL'⟩ := hconv xs hxs
    rw [planValue_eq M ((continuous_coe_real_ereal.tendsto _).comp hL),
      planValue_eq M ((continuous_coe_real_ereal.tendsto _).comp hL')]
    refine EReal.coe_le_coe_iff.2 (le_of_forall_pos_le_add fun ε hε => ?_)
    exact le_of_tendsto_of_tendsto hL (hL'.add_const ε) (hcatch π hπ ε hε)
  refine ⟨hle, le_antisymm (iSup₂_le hle) ?_⟩
  exact le_iSup₂ (f := fun π (_ : IsFeasible M s₀ π) => planValue M s₀ π) xs hxs

end StochasticEuler

section StochasticEulerCounterexample

/-- The payoff of the counterexample to the printed Theorem 16.8:
`U(x, y) = 4√(x − y) − (x − y)²/20 − (21/80)x²` (consumption `c = x − y` out of a cake `x`). -/
noncomputable def stochEuler_U (x y : ℝ) : ℝ :=
  4 * √(x - y) - (x - y) ^ 2 / 20 - 21 / 80 * x ^ 2

/-- `D_xU(x, y) = 2/√(x − y) − (x − y)/10 − (21/40)x`. -/
noncomputable def stochEuler_Ux (x y : ℝ) : ℝ := 2 / √(x - y) - (x - y) / 10 - 21 / 40 * x

/-- `D_yU(x, y) = −2/√(x − y) + (x − y)/10`. -/
noncomputable def stochEuler_Uy (x y : ℝ) : ℝ := -(2 / √(x - y)) + (x - y) / 10

/-- The Euler path `x*(t) = (1/3)(1/4)ᵗ`, consuming `c*(t) = (1/4)ᵗ⁺¹`. -/
noncomputable def stochEuler_xstar (t : ℕ) : ℝ := 1 / 3 * (1 / 4) ^ t

/-- The better plan: consume `3/4` more at date `0`, then follow `x*` shifted down by `3/4`. -/
noncomputable def stochEuler_xhat : ℕ → ℝ
  | 0 => 1 / 3
  | t + 1 => stochEuler_xstar (t + 1) - 3 / 4

theorem stochEuler_xstar_pow (t : ℕ) :
    stochEuler_xstar t = 1 / 3 * ((1 / 2 : ℝ) ^ t) ^ 2 := by
  have h4 : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
  rw [stochEuler_xstar, h4, ← pow_mul, ← pow_mul, mul_comm 2 t]

theorem stochEuler_cons (t : ℕ) :
    stochEuler_xstar t - stochEuler_xstar (t + 1) = ((1 / 2 : ℝ) ^ t / 2) ^ 2 := by
  rw [stochEuler_xstar_pow, stochEuler_xstar_pow, pow_succ]
  ring

theorem stochEuler_sqrt_cons (t : ℕ) :
    √(stochEuler_xstar t - stochEuler_xstar (t + 1)) = (1 / 2 : ℝ) ^ t / 2 := by
  rw [stochEuler_cons, Real.sqrt_sq (by positivity)]

theorem stochEuler_xstar_nonneg (t : ℕ) : 0 ≤ stochEuler_xstar t := by
  unfold stochEuler_xstar; positivity

theorem stochEuler_xstar_le (t : ℕ) : stochEuler_xstar t ≤ 1 / 3 := by
  unfold stochEuler_xstar
  have : (1 / 4 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem stochEuler_xstar_succ_lt (t : ℕ) : stochEuler_xstar (t + 1) < stochEuler_xstar t := by
  have h := stochEuler_cons t
  have : 0 < ((1 / 2 : ℝ) ^ t / 2) ^ 2 := by positivity
  linarith

/-- `√c ≤ 3/2` for `0 ≤ c ≤ 2`. -/
theorem stochEuler_sqrt_le {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 2) : √c ≤ 3 / 2 := by
  nlinarith [Real.sq_sqrt hc0, Real.sqrt_nonneg c]

/-- The partial derivatives of `U` where `x > y`. -/
theorem stochEuler_hasDerivAt {x y : ℝ} (hxy : y < x) :
    HasDerivAt (fun x' => stochEuler_U x' y) (stochEuler_Ux x y) x ∧
      HasDerivAt (fun y' => stochEuler_U x y') (stochEuler_Uy x y) y := by
  have hc : x - y ≠ 0 := by linarith
  have hs : √(x - y) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  constructor
  · have h1 : HasDerivAt (fun x' => x' - y) 1 x := (hasDerivAt_id x).sub_const y
    have h2 := (Real.hasDerivAt_sqrt hc).comp x h1
    have h3 := (h2.const_mul 4).sub ((h1.pow 2).div_const 20) |>.sub
      ((hasDerivAt_pow 2 x).const_mul (21 / 80))
    convert h3 using 1
    · funext x'; rfl
    · simp only [stochEuler_Ux]
      field_simp
      ring
  · have h1 : HasDerivAt (fun y' => x - y') (-1) y := by
      simpa using (hasDerivAt_id y).const_sub x
    have h2 := (Real.hasDerivAt_sqrt hc).comp y h1
    have h3 := ((h2.const_mul 4).sub ((h1.pow 2).div_const 20)).sub_const (21 / 80 * x ^ 2)
    convert h3 using 1
    · funext y'; rfl
    · simp only [stochEuler_Uy]
      field_simp
      ring

/-- `D_xU > 0` on the interior of the graph: `U` is strictly increasing in `x`. -/
theorem stochEuler_Ux_pos {x y : ℝ} (hxy : y < x) (hx : x ≤ 1) (hy : -1 ≤ y) :
    0 < stochEuler_Ux x y := by
  have hc : 0 < x - y := by linarith
  have hs := stochEuler_sqrt_le hc.le (by linarith)
  have hs0 : 0 < √(x - y) := Real.sqrt_pos.2 hc
  have h43 : 4 / 3 ≤ 2 / √(x - y) := by
    rw [div_le_div_iff₀ (by norm_num) hs0]; linarith
  unfold stochEuler_Ux
  nlinarith

/-- The book's strict concavity (Assumption 16.3) for `U` on all `x ≥ y`. -/
theorem stochEuler_concave {x y x' y' α : ℝ} (hxy : y ≤ x) (hxy' : y' ≤ x') (hα0 : 0 < α)
    (hα1 : α < 1) :
    α * stochEuler_U x y + (1 - α) * stochEuler_U x' y' ≤
        stochEuler_U (α * x + (1 - α) * x') (α * y + (1 - α) * y') ∧
      (x ≠ x' → α * stochEuler_U x y + (1 - α) * stochEuler_U x' y' <
        stochEuler_U (α * x + (1 - α) * x') (α * y + (1 - α) * y')) := by
  have hsq := Real.strictConcaveOn_sqrt.concaveOn.2 (Set.mem_Ici.2 (sub_nonneg.2 hxy))
    (Set.mem_Ici.2 (sub_nonneg.2 hxy')) hα0.le (by linarith : (0 : ℝ) ≤ 1 - α) (by ring)
  simp only [smul_eq_mul] at hsq
  have he : α * (x - y) + (1 - α) * (x' - y') = α * x + (1 - α) * x' - (α * y + (1 - α) * y') :=
    by ring
  rw [he] at hsq
  have hc : α * (x - y) ^ 2 + (1 - α) * (x' - y') ^ 2 -
      (α * x + (1 - α) * x' - (α * y + (1 - α) * y')) ^ 2 =
      α * (1 - α) * ((x - y) - (x' - y')) ^ 2 := by ring
  have hk : α * x ^ 2 + (1 - α) * x' ^ 2 - (α * x + (1 - α) * x') ^ 2 =
      α * (1 - α) * (x - x') ^ 2 := by ring
  have hαα : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
  have h1 : 0 ≤ α * (1 - α) * ((x - y) - (x' - y')) ^ 2 := by positivity
  unfold stochEuler_U
  refine ⟨?_, fun hne => ?_⟩
  · have h2 : 0 ≤ α * (1 - α) * (x - x') ^ 2 := by positivity
    nlinarith
  · have h2 : 0 < α * (1 - α) * (x - x') ^ 2 :=
      mul_pos hαα (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hne))))
    nlinarith

/-- `|U| ≤ 7` on the graph of `G(x) = [−1, x]` over `X = [−1, 1]`. -/
theorem stochEuler_U_bound {x y : ℝ} (hx : x ≤ 1) (hy : -1 ≤ y) (hxy : y ≤ x) :
    |stochEuler_U x y| ≤ 7 := by
  have hc0 : 0 ≤ x - y := by linarith
  have hs := stochEuler_sqrt_le hc0 (by linarith)
  have hs0 := Real.sqrt_nonneg (x - y)
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hc2 : (x - y) ^ 2 ≤ 4 := by nlinarith
  unfold stochEuler_U
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x - y)]

/-- Every plan in `[−1, 1]` has a summable discounted payoff (Assumption 16.1). -/
theorem stochEuler_summable {x : ℕ → ℝ} (hX : ∀ t, x t ∈ Icc (-1 : ℝ) 1)
    (hG : ∀ t, x (t + 1) ≤ x t) :
    Summable fun t => (1 / 2 : ℝ) ^ t * stochEuler_U (x t) (x (t + 1)) := by
  refine Summable.of_norm_bounded ((summable_geometric_two).mul_left 7) fun t => ?_
  rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    mul_comm 7]
  exact mul_le_mul_of_nonneg_left (stochEuler_U_bound (hX t).2 (hX (t + 1)).1 (hG t))
    (by positivity)

theorem stochEuler_xhat_mem (t : ℕ) : stochEuler_xhat t ∈ Icc (-1 : ℝ) 1 := by
  rcases t with _ | t
  · simp only [stochEuler_xhat]; constructor <;> norm_num
  · simp only [stochEuler_xhat]
    have := stochEuler_xstar_nonneg (t + 1)
    have := stochEuler_xstar_le (t + 1)
    constructor <;> linarith

theorem stochEuler_xhat_succ_le (t : ℕ) : stochEuler_xhat (t + 1) ≤ stochEuler_xhat t := by
  rcases t with _ | t
  · simp only [stochEuler_xhat]
    have := stochEuler_xstar_le 1
    linarith
  · simp only [stochEuler_xhat]
    have := stochEuler_xstar_succ_lt (t + 1)
    linarith

theorem stochEuler_xstar_mem (t : ℕ) : stochEuler_xstar t ∈ Icc (-1 : ℝ) 1 := by
  have := stochEuler_xstar_nonneg t
  have := stochEuler_xstar_le t
  constructor <;> linarith

/-- The Euler equation (16.18) along `x*` with `β = 1/2`. -/
theorem stochEuler_euler (t : ℕ) :
    stochEuler_Uy (stochEuler_xstar t) (stochEuler_xstar (t + 1)) +
      1 / 2 * stochEuler_Ux (stochEuler_xstar (t + 1)) (stochEuler_xstar (t + 2)) = 0 := by
  have h1 := stochEuler_sqrt_cons t
  have h2 := stochEuler_sqrt_cons (t + 1)
  have hc1 := stochEuler_cons t
  have hc2 := stochEuler_cons (t + 1)
  have hx := stochEuler_xstar_pow (t + 1)
  unfold stochEuler_Uy stochEuler_Ux
  rw [h1, h2, hc1, hc2, hx]
  have ha : (0 : ℝ) < (1 / 2) ^ t := by positivity
  rw [pow_succ]
  field_simp
  ring

/-- The transversality condition (16.19) along `x*`. -/
theorem stochEuler_tvc :
    Tendsto (fun t : ℕ => (1 / 2 : ℝ) ^ t *
      stochEuler_Ux (stochEuler_xstar t) (stochEuler_xstar (t + 1)) * stochEuler_xstar t)
      atTop (𝓝 0) := by
  have ha : Tendsto (fun t : ℕ => (1 / 2 : ℝ) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hf : Tendsto (fun a : ℝ => 4 / 3 * a ^ 2 - a ^ 5 / 15) (𝓝 0) (𝓝 0) := by
    have : Continuous fun a : ℝ => 4 / 3 * a ^ 2 - a ^ 5 / 15 := by fun_prop
    simpa using this.tendsto 0
  refine (hf.comp ha).congr fun t => ?_
  have h1 := stochEuler_sqrt_cons t
  have hc1 := stochEuler_cons t
  have hx := stochEuler_xstar_pow t
  simp only [Function.comp_apply]
  unfold stochEuler_Ux
  rw [h1, hc1, hx]
  have ha0 : (0 : ℝ) < (1 / 2) ^ t := by positivity
  field_simp
  ring

/-- The plan `x̂` does strictly better than `x*`. -/
theorem stochEuler_better :
    ∑' t, (1 / 2 : ℝ) ^ t * stochEuler_U (stochEuler_xstar t) (stochEuler_xstar (t + 1)) <
      ∑' t, (1 / 2 : ℝ) ^ t * stochEuler_U (stochEuler_xhat t) (stochEuler_xhat (t + 1)) := by
  have hs1 := stochEuler_summable stochEuler_xstar_mem fun t => (stochEuler_xstar_succ_lt t).le
  have hs2 := stochEuler_summable stochEuler_xhat_mem stochEuler_xhat_succ_le
  rw [← sub_pos, ← hs2.tsum_sub hs1, (hs2.sub hs1).tsum_eq_zero_add]
  -- date 0
  have h0 : stochEuler_U (stochEuler_xhat 0) (stochEuler_xhat 1) -
      stochEuler_U (stochEuler_xstar 0) (stochEuler_xstar 1) = 125 / 64 := by
    have e1 : stochEuler_xhat 0 - stochEuler_xhat 1 = 1 := by
      simp only [stochEuler_xhat, stochEuler_xstar]; norm_num
    have e2 : stochEuler_xstar 0 - stochEuler_xstar 1 = 1 / 4 := by
      simp only [stochEuler_xstar]; norm_num
    have e3 : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    unfold stochEuler_U
    rw [e1, e2, e3, Real.sqrt_one]
    simp only [stochEuler_xhat, stochEuler_xstar]
    norm_num
  -- later dates
  have hlater : ∀ t : ℕ, -(189 / 1280) * (1 / 2 : ℝ) ^ (t + 1) ≤
      (1 / 2 : ℝ) ^ (t + 1) * stochEuler_U (stochEuler_xhat (t + 1)) (stochEuler_xhat (t + 1 + 1)) -
        (1 / 2 : ℝ) ^ (t + 1) *
          stochEuler_U (stochEuler_xstar (t + 1)) (stochEuler_xstar (t + 1 + 1)) := fun t => by
    have hx := stochEuler_xstar_nonneg (t + 1)
    have e : stochEuler_xhat (t + 1) - stochEuler_xhat (t + 1 + 1) =
        stochEuler_xstar (t + 1) - stochEuler_xstar (t + 1 + 1) := by
      simp only [stochEuler_xhat]; ring
    have hd : stochEuler_U (stochEuler_xhat (t + 1)) (stochEuler_xhat (t + 1 + 1)) -
        stochEuler_U (stochEuler_xstar (t + 1)) (stochEuler_xstar (t + 1 + 1)) =
        -(21 / 80) * (9 / 16 - 3 / 2 * stochEuler_xstar (t + 1)) := by
      unfold stochEuler_U
      rw [e]
      simp only [stochEuler_xhat]
      ring
    have hp : (0 : ℝ) < (1 / 2) ^ (t + 1) := by positivity
    rw [← mul_sub, hd]
    nlinarith
  have hsg : Summable fun t : ℕ => -(189 / 1280) * (1 / 2 : ℝ) ^ (t + 1) :=
    ((summable_geometric_two).mul_left (1 / 2)).mul_left (-(189 / 1280)) |>.congr fun t => by
      ring
  have hle := Summable.tsum_le_tsum hlater hsg ((summable_nat_add_iff 1).2 (hs2.sub hs1))
  have hg : ∑' t : ℕ, -(189 / 1280) * (1 / 2 : ℝ) ^ (t + 1) = -(189 / 1280) := by
    rw [tsum_mul_left]
    have : ∑' t : ℕ, (1 / 2 : ℝ) ^ (t + 1) = 1 := by
      simp only [pow_succ, tsum_mul_right, tsum_geometric_two]; norm_num
    rw [this]; ring
  rw [hg] at hle
  simp only [pow_zero, one_mul, zero_add] at hle ⊢
  rw [h0]
  linarith

/-- **Acemoglu, Theorem 16.8, MS p. 628, printed with `X ⊂ ℝᴷ`: false.** Take one shock state
(a deterministic problem, a special case of a finite Markov chain), `K = 1` (`ℝ¹ = ℝ`),
`β = 1/2`, `X = [−1, 1]`, `G(x) = [−1, x]` and
`U(x, y) = 4√(x − y) − (x − y)²/20 − (21/80)x²`. All of Assumptions 16.1–16.5 hold: `X` and
each `G(x)` are compact and nonempty, `G` has a convex graph and is monotone, `U` is continuous
and bounded (`|U| ≤ 7`) on the graph so every feasible plan has a finite value, `U` is strictly
concave in the book's sense, strictly increasing in `x`, and has partial derivatives (16.18)'s
`D_xU`, `D_yU` (continuous) wherever `x > y`. The plan `x*(t) = (1/3)(1/4)ᵗ` is feasible and
interior, satisfies the Euler equation (16.18) and the transversality condition (16.19), but the
feasible plan `x̂` (which uses the negative states) has a strictly larger value. The proof of the
book breaks where it signs `βᵀD_xU · x̃[zᵀ]` using `x ≥ 0`. -/
theorem theorem_16_8_printed_false :
    let X : Set ℝ := Icc (-1) 1
    let G : ℝ → Set ℝ := fun x => Icc (-1) x
    IsCompact X ∧ (∀ x ∈ X, (G x).Nonempty ∧ IsCompact (G x) ∧ G x ⊆ X) ∧
    (∀ x x' y y' α : ℝ, 0 ≤ α → α ≤ 1 → y ∈ G x → y' ∈ G x' →
      α * y + (1 - α) * y' ∈ G (α * x + (1 - α) * x')) ∧
    (∀ x x' : ℝ, x ≤ x' → G x ⊆ G x') ∧
    Continuous (fun p : ℝ × ℝ => stochEuler_U p.1 p.2) ∧
    (∀ x ∈ X, ∀ y ∈ G x, |stochEuler_U x y| ≤ 7) ∧
    (∀ x y x' y' α : ℝ, y ≤ x → y' ≤ x' → 0 < α → α < 1 → x ≠ x' →
      α * stochEuler_U x y + (1 - α) * stochEuler_U x' y' <
        stochEuler_U (α * x + (1 - α) * x') (α * y + (1 - α) * y')) ∧
    (∀ y ∈ X, StrictMonoOn (fun x => stochEuler_U x y) {x | x ∈ X ∧ y ∈ G x}) ∧
    (∀ x y : ℝ, y < x → HasDerivAt (fun x' => stochEuler_U x' y) (stochEuler_Ux x y) x ∧
      HasDerivAt (fun y' => stochEuler_U x y') (stochEuler_Uy x y) y) ∧
    ContinuousOn (fun p : ℝ × ℝ => (stochEuler_Ux p.1 p.2, stochEuler_Uy p.1 p.2))
      {p | p.2 < p.1} ∧
    (∀ x : ℕ → ℝ, (∀ t, x t ∈ X) → (∀ t, x (t + 1) ∈ G (x t)) →
      Summable fun t => (1 / 2 : ℝ) ^ t * stochEuler_U (x t) (x (t + 1))) ∧
    (∀ t, stochEuler_xstar t ∈ X ∧
      stochEuler_xstar (t + 1) ∈ interior (G (stochEuler_xstar t))) ∧
    (∀ t, stochEuler_Uy (stochEuler_xstar t) (stochEuler_xstar (t + 1)) +
      1 / 2 * stochEuler_Ux (stochEuler_xstar (t + 1)) (stochEuler_xstar (t + 2)) = 0) ∧
    Tendsto (fun t : ℕ => (1 / 2 : ℝ) ^ t *
      stochEuler_Ux (stochEuler_xstar t) (stochEuler_xstar (t + 1)) * stochEuler_xstar t)
      atTop (𝓝 0) ∧
    stochEuler_xhat 0 = stochEuler_xstar 0 ∧
    (∀ t, stochEuler_xhat t ∈ X ∧ stochEuler_xhat (t + 1) ∈ G (stochEuler_xhat t)) ∧
    ∑' t, (1 / 2 : ℝ) ^ t * stochEuler_U (stochEuler_xstar t) (stochEuler_xstar (t + 1)) <
      ∑' t, (1 / 2 : ℝ) ^ t * stochEuler_U (stochEuler_xhat t) (stochEuler_xhat (t + 1)) := by
  intro X G
  refine ⟨isCompact_Icc, fun x hx => ⟨⟨-1, ⟨le_rfl, hx.1⟩⟩, isCompact_Icc,
    fun y hy => ⟨hy.1, hy.2.trans hx.2⟩⟩, fun x x' y y' α h0 h1 hy hy' => ⟨?_, ?_⟩,
    fun x x' hxx y hy => ⟨hy.1, hy.2.trans hxx⟩, ?_, fun x hx y hy => ?_,
    fun x y x' y' α hxy hxy' h0 h1 hne => (stochEuler_concave hxy hxy' h0 h1).2 hne,
    fun y hy => ?_, fun x y hxy => stochEuler_hasDerivAt hxy, ?_,
    fun x hX hG => stochEuler_summable hX fun t => (hG t).2, fun t => ⟨stochEuler_xstar_mem t, ?_⟩,
    stochEuler_euler, stochEuler_tvc, by simp [stochEuler_xhat, stochEuler_xstar],
    fun t => ⟨stochEuler_xhat_mem t,
      (stochEuler_xhat_mem (t + 1)).1, stochEuler_xhat_succ_le t⟩, stochEuler_better⟩
  · have := hy.1; have := hy'.1; nlinarith
  · have := hy.2; have := hy'.2; nlinarith
  · unfold stochEuler_U; fun_prop
  · exact stochEuler_U_bound hx.2 hy.1 hy.2
  · have hD : {x | x ∈ X ∧ y ∈ G x} = Icc y 1 := by
      ext x
      simp only [X, G, mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨⟨_, h2⟩, _, h4⟩; exact ⟨h4, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨hy.1.trans h1, h2⟩, hy.1, h1⟩
    rw [hD]
    refine strictMonoOn_of_deriv_pos (convex_Icc y 1) ?_ fun x hx => ?_
    · have : Continuous fun x => stochEuler_U x y := by unfold stochEuler_U; fun_prop
      exact this.continuousOn
    · rw [interior_Icc] at hx
      rw [(stochEuler_hasDerivAt hx.1).1.deriv]
      exact stochEuler_Ux_pos hx.1 hx.2.le hy.1
  · unfold stochEuler_Ux stochEuler_Uy
    refine ContinuousOn.prodMk ?_ ?_ <;>
    · intro p hp
      have hs : √(p.1 - p.2) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hp)).ne'
      fun_prop (disch := exact hs)
  · simp only [G, interior_Icc]
    have := stochEuler_xstar_nonneg (t + 1)
    exact ⟨by linarith, stochEuler_xstar_succ_lt t⟩

end StochasticEulerCounterexample

end Acemoglu.StochasticDynamicProgramming

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Generalization to Markov processes (Acemoglu §16.4)

The book states Theorems 16.9–16.13 without proof for a general Markov process `z` on a compact
`Z`, with the assumptions of §16.1 "with a `*`" (measurability). They are SLP's Theorems 9.2 and
9.6–9.10 (first formulation, `x(t+1) = π_t`), which the DP repository proves for an arbitrary
stochastic kernel `Q` (`StokeyLucasPrescott.StochasticDP`). Problem B1 is `Model.first Q G U β`,
its value `vStar`; Problem B2 is `SolvesFE` and the Bellman operator `bellman`.

* `theorem_16_9` (corrected): a solution of (16.4) satisfying the limit condition of Theorem 16.1
  is `V*`, and plans generated by measurable selections from `Π` attain it.
  `theorem_16_9_printed_false`: "any solution `V` … coincides with `V*`" is false: with
  `G(x) = {x/2}`, `U ≡ 0`, `β = 1/2`, `V(x) = 1/x` solves (16.4) but `V* = 0`.
* `theorem_16_10` (corrected, with the **Feller property** of `Q` on compact `Z`): (16.4) has a
  unique bounded continuous solution, it is `V*`, and optimal plans exist.
  `theorem_16_10_printed_false`: without the Feller property the solution of (16.4) need not be
  continuous (a non-Feller kernel on `Z = [0, 1]`, all other hypotheses holding).
* `theorem_16_11`, `theorem_16_12`, `theorem_16_13`: strict concavity and a continuous policy,
  strict monotonicity, and the envelope condition (16.20) (SLP Theorems 9.8, 9.7, 9.10).
-/

namespace Acemoglu.StochasticDynamicProgramming

open MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open StokeyLucasPrescott.StochasticDP

section GeneralMarkov

/-- **Acemoglu, Theorem 16.9 (Existence of Solutions), MS p. 630, corrected.** Let `V` solve the
Bellman equation (16.4) for a general Markov process `Q`, with all expected returns and
continuation values integrable and all expected values well defined (`hconv`). If `V` satisfies
the limit condition `βᵗE[V(x(t), z(t))] → 0` along every feasible plan (as in Theorem 16.1;
the printed statement omits it, see `theorem_16_9_printed_false`), then `V = V*`, and the plan
generated by measurable selections `π` from `Π` attains `V*(x(0), z(0))`. -/
theorem theorem_16_9 {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (Q : Kernel Z Z) [IsMarkovKernel Q] (G : X × Z → Set X) (U : X × X × Z → ℝ) {β : ℝ}
    (hβ : 0 ≤ β) {V : X × Z → ℝ} (hFE : SolvesFE (Model.first Q G U β) V) (s₀ : X × Z)
    (hint : ∀ π, IsFeasible (Model.first Q G U β) s₀ π → ∀ t,
      Integrable (ret (Model.first Q G U β) s₀ π t) (hist Q t s₀.2) ∧
      Integrable (fun h => V (state (Model.first Q G U β) s₀ π t h)) (hist Q t s₀.2))
    (hconv : ∀ π, IsFeasible (Model.first Q G U β) s₀ π →
      ∃ L, Tendsto (fun n => (uN (Model.first Q G U β) s₀ π n : EReal)) atTop (𝓝 L))
    (hlim : ∀ π, IsFeasible (Model.first Q G U β) s₀ π →
      Tendsto (fun t => β ^ t * ∫ h, V (state (Model.first Q G U β) s₀ π t h) ∂hist Q t s₀.2)
        atTop (𝓝 0))
    {g : ℕ → X × Z → X} (hg : ∀ t, Measurable (g t))
    (hgG : ∀ t s, g t s ∈ policy (Model.first Q G U β) V s) :
    (∀ π, IsFeasible (Model.first Q G U β) s₀ π → planValue (Model.first Q G U β) s₀ π ≤ V s₀) ∧
      planValue (Model.first Q G U β) s₀ (genPlan (Model.first Q G U β) s₀ g) = V s₀ ∧
      vStar (Model.first Q G U β) s₀ = V s₀ :=
  theorem_9_2 Q G U hβ hFE s₀ hint hconv hlim hg hgG

/-- The model of `theorem_16_9_printed_false`: one shock state, `G(x) = {x/2}`, `U ≡ 0`,
`β = 1/2`. -/
noncomputable def generalMarkov_halving : Model ℝ ℝ Unit :=
  Model.first (Kernel.const Unit (Measure.dirac ())) (fun s => {s.1 / 2}) (fun _ => 0) (1 / 2)

/-- **Acemoglu, Theorem 16.9, MS p. 630, as printed: false.** The printed theorem asserts that,
when feasible plans exist and have well-defined finite values, *any* solution `V` of (16.4)
coincides with `V*`. In the deterministic model `G(x) = {x/2}`, `U ≡ 0`, `β = 1/2` (a special
case of a Markov process), every state has a feasible plan, every plan has expected value `0`,
and `V(x) = 1/x` (with `V(0) = 0`) solves (16.4), yet `V(1) = 1 ≠ 0 = V*(1)`. (The same
example shows the uniqueness claim of Theorem 16.3 needs boundedness.) -/
theorem theorem_16_9_printed_false :
    (∀ s₀ : ℝ × Unit, ∃ π, IsFeasible generalMarkov_halving s₀ π) ∧
    (∀ s₀ π (n : ℕ), uN generalMarkov_halving s₀ π n = 0) ∧
    SolvesFE generalMarkov_halving (fun s => s.1⁻¹) ∧
    ((fun s : ℝ × Unit => s.1⁻¹) ((1 : ℝ), ()) : EReal) ≠ vStar generalMarkov_halving (1, ()) := by
  have huN : ∀ s₀ π (n : ℕ), uN generalMarkov_halving s₀ π n = 0 := fun s₀ π n => by
    simp [uN, ret, generalMarkov_halving]
  refine ⟨fun s₀ => ⟨fun t _ => (1 / 2 : ℝ) ^ (t + 1) * s₀.1, fun t => measurable_const,
    fun t h => ?_⟩, huN, fun s => ?_, ?_⟩
  · rcases t with _ | t
    · simp [generalMarkov_halving, state, xState]; ring
    · simp only [generalMarkov_halving, state, xState, mem_singleton_iff]; ring
  · have : rhs generalMarkov_halving (fun s => s.1⁻¹) s (s.1 / 2) = s.1⁻¹ := by
      simp only [rhs, expV, generalMarkov_halving, Kernel.const_apply, integral_dirac]
      rw [inv_div]; ring
    simp only [generalMarkov_halving, image_singleton] at this ⊢
    rw [← this]
    exact isLUB_singleton
  · have hle : vStar generalMarkov_halving (1, ()) ≤ 0 := iSup₂_le fun π _ => by
      rw [planValue_eq generalMarkov_halving (L := 0)]
      simp only [huN, EReal.coe_zero]
      exact tendsto_const_nhds
    intro h
    simp only [inv_one, EReal.coe_one] at h
    rw [← h] at hle
    exact absurd hle (by norm_num)

variable {X Z : Type*} [MetricSpace X] [MetricSpace Z] [MeasurableSpace X] [MeasurableSpace Z]
  [OpensMeasurableSpace Z]

/-- **Acemoglu, Theorem 16.10 (Continuity of Value Functions), MS p. 630, corrected.** Let `Z` be
compact, `G` nonempty, compact-valued and continuous, `U` continuous and bounded on the graph,
`0 < β < 1`, and let the transition `Q` have the **Feller property** (`E[f(z′) | z]` continuous
in `z` for bounded continuous `f`; omitted in the book, see `theorem_16_10_printed_false`). Then
(16.4) has a unique bounded continuous solution `V`, the policy correspondence `Π` is nonempty
and compact-valued, and every plan generated by measurable selections from `Π` is optimal, with
value `V(x(0), z(0)) = V*(x(0), z(0))`. -/
theorem theorem_16_10 [CompactSpace Z] [OpensMeasurableSpace (X × Z)] (Q : Kernel Z Z)
    [IsMarkovKernel Q] (G : X × Z → Set X) (U : X × X × Z → ℝ) (β : ℝ)
    (hGne : ∀ s, (G s).Nonempty) (hGc : ∀ s, IsCompact (G s)) (hGl : ∀ s, IsLHC G s)
    (hGu : ∀ s, IsUHC G s) (hU : ContinuousOn U (graphA (Model.first Q G U β)))
    (hUb : ∃ B, ∀ p ∈ graphA (Model.first Q G U β), |U p| ≤ B) (hUm : Measurable U)
    (hβ : 0 < β) (hβ1 : β < 1) (hQ : IsFeller Q) :
    ∃ h : BoundedDP (Model.first Q G U β), ∃ V : X × Z →ᵇ ℝ,
      bellman (Model.first Q G U β) h V = V ∧
      (∀ W, bellman (Model.first Q G U β) h W = W → W = V) ∧
      SolvesFE (Model.first Q G U β) V ∧
      (∀ s, (policy (Model.first Q G U β) V s).Nonempty ∧
        IsCompact (policy (Model.first Q G U β) V s)) ∧
      ∀ g : ℕ → X × Z → X, (∀ t, Measurable (g t)) →
        (∀ t s, g t s ∈ policy (Model.first Q G U β) V s) → ∀ s₀ : X × Z,
        (∀ π, IsFeasible (Model.first Q G U β) s₀ π →
          planValue (Model.first Q G U β) s₀ π ≤ V s₀) ∧
        planValue (Model.first Q G U β) s₀ (genPlan (Model.first Q G U β) s₀ g) = V s₀ ∧
        vStar (Model.first Q G U β) s₀ = V s₀ := by
  obtain ⟨h, V, hV, huniq, -, hpol⟩ :=
    theorem_9_6 Q G U β hGne hGc hGl hGu hU hUb hβ hβ1 (lemma_9_5_compact Q hQ)
  refine ⟨h, V, hV, huniq, solvesFE_of_fixed _ h hV, fun s => ⟨(hpol s).1, (hpol s).2.1⟩,
    fun g hg hgG s₀ => ?_⟩
  have : IsMarkovKernel (Model.first Q G U β).Q := ‹_›
  exact bounded_vStar (Model.first Q G U β) h measurable_snd.fst hUm hV hg hgG s₀

/-- A jump of size `1` at `z = 1/2` makes a function on `[0, 1]` discontinuous. -/
theorem generalMarkov_jump_not_continuous (a : ℝ) :
    ¬ Continuous fun z : unitInterval => a * (z : ℝ) + if (z : ℝ) ≤ 1 / 2 then 0 else 1 := by
  intro hc
  set f : unitInterval → ℝ := fun z => a * (z : ℝ) + if (z : ℝ) ≤ 1 / 2 then 0 else 1
  have hg : Continuous fun t : ℝ => f (projIcc 0 1 zero_le_one t) :=
    hc.comp continuous_projIcc
  have h1 : Tendsto (fun t : ℝ => f (projIcc 0 1 zero_le_one t)) (𝓝[>] (1 / 2))
      (𝓝 (f (projIcc 0 1 zero_le_one (1 / 2)))) :=
    (hg.tendsto _).mono_left nhdsWithin_le_nhds
  have hhalf : f (projIcc 0 1 zero_le_one (1 / 2)) = a / 2 := by
    simp only [f, projIcc_of_mem zero_le_one (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)]
    norm_num; ring
  have heq : (fun t : ℝ => a * t + 1) =ᶠ[𝓝[>] (1 / 2)]
      fun t => f (projIcc 0 1 zero_le_one t) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
    simp only [f, projIcc_of_mem zero_le_one (⟨by linarith [ht.1], ht.2.le⟩ : t ∈ Icc (0 : ℝ) 1)]
    rw [ite_eq_right_iff.2 fun h => absurd h (not_le.2 ht.1)]
  have h2 : Tendsto (fun t : ℝ => a * t + 1) (𝓝[>] (1 / 2)) (𝓝 (a * (1 / 2) + 1)) :=
    ((continuous_const.mul continuous_id).add continuous_const |>.tendsto _).mono_left
      nhdsWithin_le_nhds
  have := tendsto_nhds_unique (h2.congr' heq) h1
  rw [hhalf] at this
  linarith

/-- The non-Feller kernel of `theorem_16_10_printed_false`: from `z ≤ 1/2` the shock moves to
`0`, from `z > 1/2` to `1`. -/
noncomputable def generalMarkov_jumpKernel : Kernel unitInterval unitInterval :=
  Kernel.piecewise (s := {z : unitInterval | (z : ℝ) ≤ 1 / 2})
    (measurableSet_le measurable_subtype_coe measurable_const)
    (Kernel.const _ (Measure.dirac 0)) (Kernel.const _ (Measure.dirac 1))

/-- The model of `theorem_16_10_printed_false`: `X` a point, `U(x, y, z) = z`, `β = 1/2`. -/
noncomputable def generalMarkov_jumpModel : Model Unit Unit unitInterval :=
  Model.first generalMarkov_jumpKernel (fun _ => {()}) (fun p => (p.2.2 : ℝ)) (1 / 2)

/-- The solution `V(z) = z + 𝟙{z > 1/2}` of (16.4) in `generalMarkov_jumpModel`. -/
noncomputable def generalMarkov_jumpV (s : Unit × unitInterval) : ℝ :=
  1 * (s.2 : ℝ) + if (s.2 : ℝ) ≤ 1 / 2 then 0 else 1

/-- **Acemoglu, Theorem 16.10, MS p. 630, as printed: false.** Without the Feller property the
solution of (16.4) need not be continuous. On `Z = [0, 1]` let `z′ = 0` if `z ≤ 1/2` and `z′ = 1`
otherwise; let `X` be a point, `U(x, y, z) = z` (continuous, `|U| ≤ 1`) and `β = 1/2`, so that
all of Assumption 16.2* and the hypotheses of Theorem 16.9 hold. Then
`V(z) = z + 𝟙{z > 1/2}` is a bounded solution of (16.4) (the only one, by Theorem 16.9) and it is
discontinuous at `z = 1/2`; so there is no continuous function that is the unique solution of
(16.4). The transition fails the Feller property: `E[z′ | z] = 𝟙{z > 1/2}` is discontinuous. -/
theorem theorem_16_10_printed_false :
    Continuous (fun p : Unit × Unit × unitInterval => (p.2.2 : ℝ)) ∧
    (∀ p : Unit × Unit × unitInterval, |(p.2.2 : ℝ)| ≤ 1) ∧
    SolvesFE generalMarkov_jumpModel generalMarkov_jumpV ∧
    (∀ s, |generalMarkov_jumpV s| ≤ 2) ∧
    ¬ Continuous generalMarkov_jumpV ∧
    ¬ IsFeller generalMarkov_jumpKernel ∧
    ¬ ∃ V : Unit × unitInterval → ℝ, SolvesFE generalMarkov_jumpModel V ∧ Continuous V ∧
      ∀ W, SolvesFE generalMarkov_jumpModel W → W = V := by
  have hK : ∀ z : unitInterval, generalMarkov_jumpKernel z =
      if (z : ℝ) ≤ 1 / 2 then Measure.dirac 0 else Measure.dirac 1 := fun z => by
    simp only [generalMarkov_jumpKernel, Kernel.piecewise_apply, mem_ofPred_eq, Kernel.const_apply]
  have hFE : SolvesFE generalMarkov_jumpModel generalMarkov_jumpV := fun s => by
    have : rhs generalMarkov_jumpModel generalMarkov_jumpV s () = generalMarkov_jumpV s := by
      simp only [rhs, expV, generalMarkov_jumpModel, hK]
      split_ifs with h
      · simp [integral_dirac, generalMarkov_jumpV]; linarith
      · simp only [integral_dirac, generalMarkov_jumpV, h]; norm_num
    simp only [generalMarkov_jumpModel, image_singleton] at this ⊢
    rw [← this]
    exact isLUB_singleton
  have hdisc : ¬ Continuous generalMarkov_jumpV := fun hc =>
    generalMarkov_jump_not_continuous 1
      (hc.comp ((continuous_const (y := ())).prodMk continuous_id))
  refine ⟨by fun_prop, fun p => ?_, hFE, fun s => ?_, hdisc, fun hF => ?_, ?_⟩
  · rw [abs_le]; exact ⟨by linarith [p.2.2.2.1], p.2.2.2.2⟩
  · have h0 := s.2.2.1; have h1 := s.2.2.2
    unfold generalMarkov_jumpV
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  · have hc := hF (fun z => (z : ℝ)) continuous_subtype_val ⟨1, fun z => by
      rw [abs_le]; exact ⟨by linarith [z.2.1], z.2.2⟩⟩
    refine generalMarkov_jump_not_continuous 0 (hc.congr fun z => ?_)
    simp only [markovOpR, hK]
    split_ifs <;> simp [integral_dirac]
  · rintro ⟨V, -, hV, huniq⟩
    exact hdisc (huniq _ hFE ▸ hV)

/-- The conclusion of Theorem 16.10 produces the hypotheses `BoundedDP` used below. -/
theorem generalMarkov_boundedDP_nonempty [CompactSpace Z] (Q : Kernel Z Z) [IsMarkovKernel Q]
    (G : X × Z → Set X) (U : X × X × Z → ℝ) (β : ℝ) (hGne : ∀ s, (G s).Nonempty)
    (hGc : ∀ s, IsCompact (G s)) (hGl : ∀ s, IsLHC G s) (hGu : ∀ s, IsUHC G s)
    (hU : ContinuousOn U (graphA (Model.first Q G U β)))
    (hUb : ∃ B, ∀ p ∈ graphA (Model.first Q G U β), |U p| ≤ B) (hβ : 0 < β) (hβ1 : β < 1)
    (hQ : IsFeller Q) : Nonempty (BoundedDP (Model.first Q G U β)) :=
  ⟨(theorem_9_6 Q G U β hGne hGc hGl hGu hU hUb hβ hβ1 (lemma_9_5_compact Q hQ)).choose⟩

/-- **Acemoglu, Theorem 16.12 (Monotonicity of Value Functions), MS p. 630.** Under the
hypotheses of Theorem 16.10 (`BoundedDP`, from `theorem_16_10` with the Feller property) and
Assumption 16.4* (`U(·, y, z)` strictly increasing, `G(·, z)` monotone), the solution `V` of
(16.4) is strictly increasing in `x` for each `z`. -/
theorem theorem_16_12 [PartialOrder X] (Q : Kernel Z Z) [IsMarkovKernel Q] (G : X × Z → Set X)
    (U : X × X × Z → ℝ) (β : ℝ) (h : BoundedDP (Model.first Q G U β))
    (hU : ∀ x x' y z, x < x' → y ∈ G (x, z) → U (x, y, z) < U (x', y, z))
    (hG : ∀ x x' z, x ≤ x' → G (x, z) ⊆ G (x', z)) {V : X × Z →ᵇ ℝ}
    (hV : bellman (Model.first Q G U β) h V = V) (z : Z) : StrictMono fun x => V (x, z) :=
  theorem_9_7 Q G U β h hU hG hV z

variable {l : ℕ} {SX : Set (Fin l → ℝ)} {hX : Convex ℝ SX}

/-- **Acemoglu, Theorem 16.11 (Concavity of Value Functions), MS p. 630.** With `X ⊂ ℝˡ` convex,
under the hypotheses of Theorem 16.10 (`BoundedDP`) and Assumption 16.3* (`U` strictly concave in
the book's sense, `G` with convex graph), the solution `V` of (16.4) is strictly concave in `x`
for each `z`, and the policy correspondence is a single-valued continuous policy function `π`. -/
theorem theorem_16_11 [Nonempty SX] (Q : Kernel Z Z) [IsMarkovKernel Q] (G : SX × Z → Set SX)
    (U : SX × SX × Z → ℝ) (β : ℝ) (h : BoundedDP (Model.first Q G U β))
    (h163 : Assumption910 hX hX (Model.first Q G U β))
    (h163' : Assumption911 hX hX (Model.first Q G U β)) {V : SX × Z →ᵇ ℝ}
    (hV : bellman (Model.first Q G U β) h V = V) :
    (∀ z, IsStrictConcaveS hX fun x => V (x, z)) ∧
      (∀ s, policy (Model.first Q G U β) V s =
        {argmaxFn G (objG (Model.first Q G U β) V) s}) ∧
      Continuous (argmaxFn G (objG (Model.first Q G U β) V)) :=
  theorem_9_8 Q G U β h h163 h163' hV

/-- **Acemoglu, Theorem 16.13 (Differentiability of Value Functions), (16.20), MS p. 630.**
Under the hypotheses of Theorem 16.11, if `x₀ ∈ Int X`, `π(x₀, z) ∈ Int G(x₀, z)` and
`U(·, π(x₀, z), z)` is differentiable at `x₀` with derivative `D_xU`, then `V(·, z)` is
differentiable at `x₀` with `D_xV(x₀, z) = D_xU(x₀, π(x₀, z), z)`. This is also the envelope
condition (16.17) of §16.3 (`equation_16_17`). -/
theorem theorem_16_13 [Nonempty SX] (Q : Kernel Z Z) [IsMarkovKernel Q] (G : SX × Z → Set SX)
    (U : SX × SX × Z → ℝ) (β : ℝ) (h : BoundedDP (Model.first Q G U β))
    (h163 : Assumption910 hX hX (Model.first Q G U β))
    (h163' : Assumption911 hX hX (Model.first Q G U β)) {V : SX × Z →ᵇ ℝ}
    (hV : bellman (Model.first Q G U β) h V = V) {x₀ : SX} {z : Z} (hint : SX ∈ 𝓝 x₀.1)
    (hπ : (argmaxFn G (objG (Model.first Q G U β) V) (x₀, z)).1 ∈
      interior (Subtype.val '' G (x₀, z)))
    {DxU : (Fin l → ℝ) →L[ℝ] ℝ}
    (hU : HasFDerivAt (liftS fun x => U (x, argmaxFn G (objG (Model.first Q G U β) V) (x₀, z), z))
      DxU x₀.1) :
    HasFDerivAt (liftS fun x => V (x, z)) DxU x₀.1 :=
  theorem_9_10 Q G U β h h163 h163' hV hint hπ hU

/-- **Acemoglu, (16.17), MS p. 627.** The envelope condition `D_xV(x, z) = D_xU(x, π(x, z), z)`
(Theorem 16.6; for a general Markov process Theorem 16.13). -/
theorem equation_16_17 [Nonempty SX] (Q : Kernel Z Z) [IsMarkovKernel Q] (G : SX × Z → Set SX)
    (U : SX × SX × Z → ℝ) (β : ℝ) (h : BoundedDP (Model.first Q G U β))
    (h163 : Assumption910 hX hX (Model.first Q G U β))
    (h163' : Assumption911 hX hX (Model.first Q G U β)) {V : SX × Z →ᵇ ℝ}
    (hV : bellman (Model.first Q G U β) h V = V) {x₀ : SX} {z : Z} (hint : SX ∈ 𝓝 x₀.1)
    (hπ : (argmaxFn G (objG (Model.first Q G U β) V) (x₀, z)).1 ∈
      interior (Subtype.val '' G (x₀, z)))
    {DxU : (Fin l → ℝ) →L[ℝ] ℝ}
    (hU : HasFDerivAt (liftS fun x => U (x, argmaxFn G (objG (Model.first Q G U β) V) (x₀, z), z))
      DxU x₀.1) :
    fderiv ℝ (liftS fun x => V (x, z)) x₀.1 = DxU :=
  (theorem_16_13 Q G U β h h163 h163' hV hint hπ hU).fderiv

end GeneralMarkov

end Acemoglu.StochasticDynamicProgramming

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The permanent-income hypothesis (Acemoglu §16.5.1, Exercises 16.7–16.10)

A consumer with assets `a`, i.i.d. labour income `w ∈ {w₁, …, w_N}` (probabilities `q_j`) and
interest rate `r > 0` has the flow budget `a′ = (1 + r)(a + w − c)` and maximizes
`E₀ ∑ βᵗ u(c(t))`.

* `pih_b1_eq_tsum`, `pih_endogenous_borrowing_limit`, `pih_borrowing_limit_sustainable`,
  `pih_min_income_prob_pos` (MS p. 632): the **endogenous borrowing limit**
  `a ≥ −b₁ = −∑ₛ w₁/(1 + r)ˢ = −(1 + r)w₁/r`: below it, a run of minimum incomes (which has
  positive probability for every finite length) drives the discounted debt away from zero even
  with zero consumption; at `−b₁` zero consumption is sustainable.
* `equation_16_23` (first-order condition), `equation_16_24` (the stochastic Euler equation
  `u′(c(t)) = β(1 + r)E_t u′(c(t+1))`), `equation_16_25` (Hall: with `u(c) = φc − c²/2`,
  `c(t) = (1 − κ)φ + κE_t c(t+1)`, `κ = β(1 + r)`), `pih_martingale`, `pih_martingale_process`
  (`β(1 + r) = 1`: consumption is a martingale, via LS `eq_1_3_4_martingale`), `pih_drift`
  (sub/supermartingale by the sign of `κ − 1`).
* `exercise_16_7`: with CRRA (log) utility the Euler equation holds for every two-point
  consumption-growth distribution `{s, s/(2s − 1)}`, but expected growth `(s − 1)²/(2s − 1)`
  depends on the risk `s`: excess-sensitivity tests can reject although (16.24) holds.
* `exercise_16_8_1`, `exercise_16_8_2`: Euler equations with a deterministic `r(t)` and with an
  i.i.d. random `r`; `pih_forecast_error_orthogonal`: Euler residuals are orthogonal to current
  information, which is what excess-sensitivity tests use.
* `exercise_16_9`: with Markov income (16.24) still holds, and with quadratic utility a
  regression of consumption growth on any information of the (less informed) econometrician
  has zero coefficient.
* `exercise_16_10_1`: consumption cannot converge (uniformly over income histories) to a
  constant.
* `exercise_16_10_2`: CRRA, `β(1 + r) < 1`, the restriction `a ≥ 0` of p. 633: assets stay
  bounded (from Miao's Lemma 8.3.3, Schechtman–Escudero).
* `pih_handToMouth_optimal`, `exercise_16_10_3_printed_false`: an explicit model with
  `β(1 + r) < 1` and non-degenerate income whose optimal plan (hand-to-mouth) keeps assets
  bounded and consumption bounded: printed (3)–(4) are false for `β(1 + r) < 1`.
* `exercise_16_10_3`, `exercise_16_10_4` (corrected to `β(1 + r) ≥ 1`): `u′(c(t))` is a
  supermartingale and converges a.s.; if consumption diverges, assets are unbounded;
  `exercise_16_10_4_eq`: at `β(1 + r) = 1`, `c(t) → ∞` a.s. (LS `iid_divergence`).
  `exercise_16_10_4_printed_false`: for `β(1 + r) < 1`, (16.24) gives
  `u′(c(t)) < E_t u′(c(t+1))`, not the printed `≥`. The a.s. divergence for `β(1 + r) > 1` is
  deferred: `pih_ConsumptionDiverges` with instance `pih_consumptionDiverges_instance`.
-/

namespace Acemoglu.StochasticDynamicProgramming

open MeasureTheory ProbabilityTheory Filter Topology Set

section PermanentIncome

/-- The endogenous borrowing limit `b₁ = (1 + r)w₁/r` (MS p. 632). -/
noncomputable def pih_b1 (r w₁ : ℝ) : ℝ := (1 + r) * w₁ / r

/-- **Acemoglu, MS p. 632.** `b₁ = ∑_{s ≥ 0} w₁/(1 + r)ˢ = (1 + r)w₁/r`. -/
theorem pih_b1_eq_tsum {r : ℝ} (hr : 0 < r) (w₁ : ℝ) :
    ∑' s : ℕ, w₁ / (1 + r) ^ s = pih_b1 r w₁ := by
  have h1 : 1 / (1 + r) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hg := tsum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / (1 + r)) h1
  have e : ∀ s : ℕ, w₁ / (1 + r) ^ s = w₁ * (1 / (1 + r)) ^ s := fun s => by
    rw [one_div_pow, mul_one_div]
  have hr0 : r ≠ 0 := hr.ne'
  have hr1 : 1 + r ≠ 0 := by linarith
  simp only [e, tsum_mul_left, hg, pih_b1]
  rw [show (1 : ℝ) - 1 / (1 + r) = r / (1 + r) by field_simp; ring, inv_div]
  field_simp

/-- **Acemoglu, MS p. 632: the endogenous borrowing limit.** Let `r > 0`, `w₁ ≥ 0` be the lowest
income and suppose income stays at `w₁` from date `t` on, with `c ≥ 0` and the flow budget. If
`a(t) < −b₁`, then the discounted assets `a(t + k)/(1 + r)ᵏ` stay below `a(t) + b₁ < 0` for every
`k`; so the lifetime budget constraint (16.21) (equivalently the no-Ponzi condition
`liminf a(t + k)/(1 + r)ᵏ ≥ 0`) fails along this income path. -/
theorem pih_endogenous_borrowing_limit {r w₁ : ℝ} (hr : 0 < r) (hw : 0 ≤ w₁) {a c : ℕ → ℝ}
    {t : ℕ} (hc : ∀ s, 0 ≤ c s) (hbud : ∀ s, t ≤ s → a (s + 1) = (1 + r) * (a s + w₁ - c s))
    (ha : a t < -pih_b1 r w₁) :
    (∀ k : ℕ, a (t + k) / (1 + r) ^ k ≤ a t + pih_b1 r w₁) ∧
      ¬ ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, -ε ≤ a (t + k) / (1 + r) ^ k := by
  have hb0 : 0 ≤ pih_b1 r w₁ := by unfold pih_b1; positivity
  have hr1 : (0 : ℝ) < 1 + r := by linarith
  have hd : ∀ k : ℕ, a (t + k) + pih_b1 r w₁ ≤ (1 + r) ^ k * (a t + pih_b1 r w₁) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hbud (t + k) (Nat.le_add_right t k)
      have hid : a (t + k + 1) + pih_b1 r w₁ = (1 + r) * (a (t + k) + pih_b1 r w₁ - c (t + k)) := by
        rw [hk]; unfold pih_b1; field_simp; ring
      rw [← add_assoc, hid, pow_succ]
      have := hc (t + k)
      nlinarith
  have hbound : ∀ k : ℕ, a (t + k) / (1 + r) ^ k ≤ a t + pih_b1 r w₁ := fun k => by
    have hp : (0 : ℝ) < (1 + r) ^ k := pow_pos hr1 k
    rw [div_le_iff₀ hp]
    have := hd k
    have h1 : 1 ≤ (1 + r) ^ k := one_le_pow₀ (by linarith)
    nlinarith
  refine ⟨hbound, fun h => ?_⟩
  obtain ⟨K, hK⟩ := h (-(a t + pih_b1 r w₁) / 2) (by linarith)
  have := hK K le_rfl
  have := hbound K
  linarith

/-- **Acemoglu, MS p. 632.** At the limit `a = −b₁`, zero consumption with the minimum income
keeps assets at `−b₁` forever: the limit can be sustained. -/
theorem pih_borrowing_limit_sustainable {r : ℝ} (hr : 0 < r) (w₁ : ℝ) :
    (1 + r) * (-pih_b1 r w₁ + w₁ - 0) = -pih_b1 r w₁ := by
  unfold pih_b1; field_simp; ring

/-- **Acemoglu, MS p. 632.** With `q₁ > 0`, a run of `T` minimum incomes has probability
`q₁ᵀ > 0` for every finite `T`. -/
theorem pih_min_income_prob_pos {q₁ : ℝ} (hq : 0 < q₁) (T : ℕ) : 0 < q₁ ^ T := pow_pos hq T

variable {ι : Type*} [Fintype ι]

/-- **Acemoglu, (16.23), MS p. 633.** If `a*` is an interior maximizer of
`a′ ↦ u(a + w − a′/(1 + r)) + βE V(a′, w′)` (i.i.d. income `w_j` with probabilities `q_j`), `u`
has derivative `u′(c)` at `c = a + w − a*/(1 + r)` and each `V(·, w_j)` derivative `V_a(a*, w_j)`,
then `u′(c)/(1 + r) = βE[V_a(a*, w′)]`. -/
theorem equation_16_23 {r β a w astar : ℝ} (hr : 0 < r) {u : ℝ → ℝ} {V : ℝ → ι → ℝ}
    {q : ι → ℝ} {S : Set ℝ} (hint : S ∈ 𝓝 astar)
    (hmax : ∀ a' ∈ S, u (a + w - a' / (1 + r)) + β * ∑ j, q j * V a' j ≤
      u (a + w - astar / (1 + r)) + β * ∑ j, q j * V astar j)
    {du : ℝ} (hu : HasDerivAt u du (a + w - astar / (1 + r))) {dV : ι → ℝ}
    (hV : ∀ j, HasDerivAt (fun a' => V a' j) (dV j) astar) :
    du / (1 + r) = β * ∑ j, q j * dV j := by
  have hc : HasDerivAt (fun a' => a + w - a' / (1 + r)) (-(1 / (1 + r))) astar := by
    simpa using ((hasDerivAt_id astar).div_const (1 + r)).const_sub (a + w)
  have hD : HasDerivAt (fun a' => u (a + w - a' / (1 + r)) + β * ∑ j, q j * V a' j)
      (du * -(1 / (1 + r)) + β * ∑ j, q j * dV j) astar :=
    (hu.comp astar hc).add ((HasDerivAt.fun_sum fun j _ => (hV j).const_mul (q j)).const_mul β)
  have hloc : IsLocalMax (fun a' => u (a + w - a' / (1 + r)) + β * ∑ j, q j * V a' j) astar :=
    Filter.mem_of_superset hint fun a' ha' => hmax a' ha'
  have := hloc.hasDerivAt_eq_zero hD
  have hr1 : (1 + r) ≠ 0 := by linarith
  field_simp at this ⊢
  linarith

/-- **Acemoglu, (16.24), MS p. 633: the stochastic Euler equation of the permanent-income
hypothesis.** If the consumption policy `c(a, w)` (with `a′ = (1 + r)(a + w − c(a, w))`)
satisfies the first-order condition (16.23) and the envelope condition `V_a(a, w) = u′(c(a, w))`
(Theorem 16.6), then `u′(c(a, w)) = β(1 + r)E u′(c(a′, w′))`. -/
theorem equation_16_24 {r β : ℝ} (hr : 0 < r) {du : ℝ → ℝ} {dV : ℝ → ι → ℝ} {q : ι → ℝ}
    {w : ι → ℝ} {cpol : ℝ → ι → ℝ}
    (hfoc : ∀ a i, du (cpol a i) / (1 + r) =
      β * ∑ j, q j * dV ((1 + r) * (a + w i - cpol a i)) j)
    (henv : ∀ a j, dV a j = du (cpol a j)) (a : ℝ) (i : ι) :
    du (cpol a i) =
      β * (1 + r) * ∑ j, q j * du (cpol ((1 + r) * (a + w i - cpol a i)) j) := by
  have h := hfoc a i
  simp only [henv] at h
  have hr1 : (1 + r) ≠ 0 := by linarith
  field_simp at h
  linarith

/-- **Acemoglu, (16.25), MS p. 634: Hall's equation.** With `u(c) = φc − c²/2` (`u′ = φ − c`),
the Euler equation `u′(c) = κE u′(c′)` (`κ = β(1 + r)`, probabilities summing to one) is
`c = (1 − κ)φ + κE c′`. -/
theorem equation_16_25 {φ κ c : ℝ} {q c' : ι → ℝ} (hq : ∑ j, q j = 1)
    (heul : φ - c = κ * ∑ j, q j * (φ - c' j)) :
    c = (1 - κ) * φ + κ * ∑ j, q j * c' j := by
  have : ∑ j, q j * (φ - c' j) = φ - ∑ j, q j * c' j := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq, one_mul]
  rw [this] at heul
  linarith

/-- **Acemoglu, MS p. 634: the martingale property.** With `β = (1 + r)⁻¹` (`κ = 1`), Hall's
equation is `c = E c′`. -/
theorem pih_martingale {φ c : ℝ} {q c' : ι → ℝ} (hq : ∑ j, q j = 1)
    (heul : φ - c = 1 * ∑ j, q j * (φ - c' j)) : c = ∑ j, q j * c' j := by
  have := equation_16_25 hq heul
  linarith

/-- **Acemoglu, MS p. 634: sub- and supermartingales.** Below the bliss point (`c < φ`), Hall's
equation gives `E c′ > c` when `κ > 1` and `E c′ < c` when `0 < κ < 1`: whether consumption is a
sub- or supermartingale depends on `β(1 + r)`. -/
theorem pih_drift {φ κ c : ℝ} {q c' : ι → ℝ} (hq : ∑ j, q j = 1)
    (heul : φ - c = κ * ∑ j, q j * (φ - c' j)) (hc : c < φ) (hκ : 0 < κ) :
    (1 < κ → c < ∑ j, q j * c' j) ∧ (κ < 1 → ∑ j, q j * c' j < c) := by
  have h := equation_16_25 hq heul
  have hE : ∑ j, q j * c' j = (c - (1 - κ) * φ) / κ := by
    field_simp; linarith
  rw [hE]
  constructor
  · intro h1; rw [lt_div_iff₀ hκ]; nlinarith
  · intro h1; rw [div_lt_iff₀ hκ]; nlinarith

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Acemoglu, MS p. 634, on a filtered probability space.** With `u′(c) = φ − c`,
`β(1 + r) = 1` and the Euler equation `φ − c(t) = E[β(1 + r)(φ − c(t+1)) | ℱ_t]`, adapted and
integrable consumption is a martingale (LS `eq_1_3_4_martingale`). -/
theorem pih_martingale_process [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {β r φ : ℝ}
    (hκ : β * (1 + r) = 1) (c : ℕ → Ω → ℝ) (hadp : StronglyAdapted ℱ c)
    (hint : ∀ t, Integrable (c t) μ)
    (heul : ∀ t, μ[fun ω => β * (1 + r) * (φ - c (t + 1) ω) | ℱ t] =ᵐ[μ]
      fun ω => φ - c t ω) :
    Martingale c ℱ μ := by
  refine LS.Overview.eq_1_3_4_martingale β (1 + r) φ hκ c hadp hint fun t => ?_
  have hfun : (fun ω => β * (1 + r) * (-2 * (c (t + 1) ω - φ))) =
      (2 : ℝ) • fun ω => β * (1 + r) * (φ - c (t + 1) ω) := by
    funext ω; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hfun]
  filter_upwards [condExp_smul (μ := μ) (2 : ℝ) (fun ω => β * (1 + r) * (φ - c (t + 1) ω)) (ℱ t),
    heul t] with ω h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  ring

/-- **Acemoglu, Exercise 16.7, MS p. 641.** With CRRA utility (here `θ = 1`, `u′(c) = 1/c`) and
`β(1 + r) = 1`, the Euler equation (16.24) `u′(c) = E u′(c′)` holds for each two-point
consumption-growth distribution `g ∈ {s, s/(2s − 1)}` (`s > 1/2`, equal probabilities), but the
expected growth `E g − 1 = (s − 1)²/(2s − 1)` depends on the risk `s`, and is `0` only when
`s = 1` (no risk). So if income (or anything correlated with it) predicts consumption risk,
consumption growth is predictable from income although (16.24) holds: excess-sensitivity tests
would reject. (The explanation is not formalised.) -/
theorem exercise_16_7 {s : ℝ} (hs : 1 / 2 < s) :
    1 = 1 / 2 * (1 / s) + 1 / 2 * (1 / (s / (2 * s - 1))) ∧
      1 / 2 * s + 1 / 2 * (s / (2 * s - 1)) - 1 = (s - 1) ^ 2 / (2 * s - 1) ∧
      (s ≠ 1 → 0 < 1 / 2 * s + 1 / 2 * (s / (2 * s - 1)) - 1) := by
  have h1 : 0 < 2 * s - 1 := by linarith
  have h0 : 0 < s := by linarith
  have e : 1 / 2 * s + 1 / 2 * (s / (2 * s - 1)) - 1 = (s - 1) ^ 2 / (2 * s - 1) := by
    field_simp; ring
  refine ⟨by field_simp; ring, e, fun hne => ?_⟩
  rw [e]
  exact div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hne)))) h1

/-- The forecast error of `Y` given `m` is orthogonal to every bounded `m`-measurable `X`:
`E[(Y − E[Y | m]) X] = 0`. This is the moment condition behind excess-sensitivity tests (a
regression of the Euler residual on current information has zero coefficient). -/
theorem pih_forecast_error_orthogonal [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m0)
    {Y X : Ω → ℝ} (hY : Integrable Y μ) (hX : StronglyMeasurable[m] X) {C : ℝ}
    (hXC : ∀ ω, ‖X ω‖ ≤ C) :
    ∫ ω, (Y ω - μ[Y | m] ω) * X ω ∂μ = 0 := by
  have hXm : AEStronglyMeasurable[m0] X μ := (hX.mono hm).aestronglyMeasurable
  have hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ C := Eventually.of_forall hXC
  have hi1 : Integrable (fun ω => X ω * Y ω) μ := hY.bdd_mul hXm hXb
  have hi2 : Integrable (fun ω => X ω * μ[Y | m] ω) μ := integrable_condExp.bdd_mul hXm hXb
  have hpull : μ[X * Y | m] =ᵐ[μ] X * μ[Y | m] :=
    condExp_mul_of_stronglyMeasurable_left hX hi1 hY
  have h1 : ∫ ω, X ω * Y ω ∂μ = ∫ ω, X ω * μ[Y | m] ω ∂μ := by
    rw [← integral_condExp hm (f := fun ω => X ω * Y ω)]
    exact integral_congr_ae hpull
  have e : (fun ω => (Y ω - μ[Y | m] ω) * X ω) = fun ω => X ω * Y ω - X ω * μ[Y | m] ω := by
    funext ω; ring
  rw [e, integral_sub hi1 hi2, h1, sub_self]

/-- **Acemoglu, Exercise 16.8 (1), MS p. 641.** With a deterministic, time-varying interest rate
`r(t)` (`a(t+1) = (1 + r(t))(a(t) + w(t) − c(t))`), the first-order and envelope conditions give
`u′(c(t)) = β(1 + r(t))E_t u′(c(t+1))`; with quadratic utility
`c(t) = (1 − κ_t)φ + κ_t E_t c(t+1)`, `κ_t = β(1 + r(t))` known at `t`, so
`c(t+1) − (c(t) − (1 − κ_t)φ)/κ_t` is a forecast error, orthogonal to date-`t` information
(`pih_forecast_error_orthogonal`): excess-sensitivity tests apply. -/
theorem exercise_16_8_1 {β rt φ : ℝ} (hr : 0 < rt) (hβ : 0 < β) {du : ℝ → ℝ} {q c' : ι → ℝ}
    {c : ℝ} {dV : ι → ℝ} (hq : ∑ j, q j = 1)
    (hfoc : du c / (1 + rt) = β * ∑ j, q j * dV j) (henv : ∀ j, dV j = du (c' j))
    (hquad : du c = φ - c) (hquad' : ∀ j, du (c' j) = φ - c' j) :
    du c = β * (1 + rt) * ∑ j, q j * du (c' j) ∧
      ∑ j, q j * c' j = (c - (1 - β * (1 + rt)) * φ) / (β * (1 + rt)) := by
  have hr1 : (1 + rt) ≠ 0 := by linarith
  have h1 : du c = β * (1 + rt) * ∑ j, q j * du (c' j) := by
    simp only [henv] at hfoc
    field_simp at hfoc
    linarith
  refine ⟨h1, ?_⟩
  have h2 := equation_16_25 hq (by rw [← hquad]; simpa [hquad'] using h1)
  have hκ : β * (1 + rt) ≠ 0 := mul_ne_zero hβ.ne' hr1
  field_simp
  linarith

/-- **Acemoglu, Exercise 16.8 (2), MS p. 641.** With an i.i.d. interest rate `r_k` (probability
`p_k`) realized next period, savings `s` give `a′ = (1 + r′)s`. At an interior optimal `s*`
of `s ↦ u(a + w − s) + βE V((1 + r′)s, w′)` (with `V_a(a, w) = u′(c(a, w))`), the Euler
equation is `u′(c(t)) = βE_t[(1 + r(t+1))u′(c(t+1))]`. Its residual is orthogonal to date-`t`
information (`pih_forecast_error_orthogonal`), so excess-sensitivity tests apply. -/
theorem exercise_16_8_2 {κι : Type*} [Fintype κι] {β a w sstar : ℝ} {u : ℝ → ℝ}
    {V : ℝ → ι → ℝ} {p : κι → ℝ} {rk : κι → ℝ} {q : ι → ℝ} {S : Set ℝ} (hint : S ∈ 𝓝 sstar)
    (hmax : ∀ s ∈ S, u (a + w - s) + β * ∑ k, p k * ∑ j, q j * V ((1 + rk k) * s) j ≤
      u (a + w - sstar) + β * ∑ k, p k * ∑ j, q j * V ((1 + rk k) * sstar) j)
    {du : ℝ} (hu : HasDerivAt u du (a + w - sstar)) {dV : κι → ι → ℝ}
    (hV : ∀ k j, HasDerivAt (fun x => V x j) (dV k j) ((1 + rk k) * sstar))
    {du' : κι → ι → ℝ} (henv : ∀ k j, dV k j = du' k j) :
    du = β * ∑ k, p k * ((1 + rk k) * ∑ j, q j * du' k j) := by
  have hc : HasDerivAt (fun s => a + w - s) (-1) sstar := by
    simpa using (hasDerivAt_id sstar).const_sub (a + w)
  have hD : HasDerivAt
      (fun s => u (a + w - s) + β * ∑ k, p k * ∑ j, q j * V ((1 + rk k) * s) j)
      (du * -1 + β * ∑ k, p k * ∑ j, q j * (dV k j * (1 + rk k))) sstar := by
    refine (hu.comp sstar hc).add (HasDerivAt.const_mul β (HasDerivAt.fun_sum fun k _ => ?_))
    refine HasDerivAt.const_mul (p k) (HasDerivAt.fun_sum fun j _ => ?_)
    refine HasDerivAt.const_mul (q j) ?_
    exact (hV k j).comp sstar ((hasDerivAt_id sstar).const_mul (1 + rk k) |>.congr_deriv
      (by ring))
  have hloc : IsLocalMax
      (fun s => u (a + w - s) + β * ∑ k, p k * ∑ j, q j * V ((1 + rk k) * s) j) sstar :=
    Filter.mem_of_superset hint fun s hs => hmax s hs
  have h0 := hloc.hasDerivAt_eq_zero hD
  have e : ∑ k, p k * ∑ j, q j * (dV k j * (1 + rk k)) =
      ∑ k, p k * ((1 + rk k) * ∑ j, q j * du' k j) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [henv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e] at h0
  linarith

/-- **Acemoglu, Exercise 16.9, MS p. 641.** (1) With Markov income (transition `q(w, w′)`), the
first-order and envelope conditions still give (16.24),
`u′(c(a, w)) = β(1 + r)E[u′(c(a′, w′)) | w]`. (2) With quadratic utility and `β(1 + r) = 1`,
consumption is a martingale for the consumer's information `ℱ_t`; for an econometrician whose
information `m′` is coarser (`m′ ≤ ℱ_t`, e.g. past incomes), a regression of consumption growth
`c(t+1) − c(t)` on any bounded `m′`-measurable regressor has zero coefficient. -/
theorem exercise_16_9 [IsFiniteMeasure μ] {r β : ℝ} (hr : 0 < r) {du : ℝ → ℝ}
    {dV : ℝ → ι → ℝ} {qM : ι → ι → ℝ} {w : ι → ℝ} {cpol : ℝ → ι → ℝ}
    (hfoc : ∀ a i, du (cpol a i) / (1 + r) =
      β * ∑ j, qM i j * dV ((1 + r) * (a + w i - cpol a i)) j)
    (henv : ∀ a j, dV a j = du (cpol a j))
    {ℱ : Filtration ℕ m0} (c : ℕ → Ω → ℝ) (t : ℕ) (hint : Integrable (c (t + 1)) μ)
    (hmart : μ[c (t + 1) | ℱ t] =ᵐ[μ] c t) {m' : MeasurableSpace Ω} (hm' : m' ≤ ℱ t)
    {X : Ω → ℝ} (hX : StronglyMeasurable[m'] X) {C : ℝ} (hXC : ∀ ω, ‖X ω‖ ≤ C) :
    (∀ a i, du (cpol a i) =
      β * (1 + r) * ∑ j, qM i j * du (cpol ((1 + r) * (a + w i - cpol a i)) j)) ∧
    ∫ ω, (c (t + 1) ω - c t ω) * X ω ∂μ = 0 := by
  refine ⟨fun a i => ?_, ?_⟩
  · have h := hfoc a i
    simp only [henv] at h
    have hr1 : (1 + r) ≠ 0 := by linarith
    field_simp at h
    linarith
  · have h := pih_forecast_error_orthogonal (μ := μ) (ℱ.le t) hint (hX.mono hm') hXC
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [hmart] with ω hω
    rw [hω]

/-- **Acemoglu, Exercise 16.10 (1), MS p. 641.** Consumption cannot converge to a constant level.
Let income paths `ω` take two values `w_lo < w_hi` (each history has positive probability),
assets `a(t)` depend only on income before `t`, satisfy the flow budget
`a(t+1) = (1 + r)(a(t) + w(t) − c(t))` along every income path and be bounded (as in the
compact state space of the recursive problem). Then `c(t)` does not converge to any `c̄`
uniformly over income paths: comparing two paths that agree before `t` and then have `w_lo`
respectively `w_hi` forever, the asset gap would grow without bound. -/
theorem exercise_16_10_1 {r : ℝ} (hr : 0 < r) {wlo whi : ℝ} (hw : wlo < whi)
    (a c : ℕ → (ℕ → ℝ) → ℝ)
    (hadapt : ∀ t (ω ω' : ℕ → ℝ), (∀ i < t, ω i = ω' i) → a t ω = a t ω')
    (hbud : ∀ t ω, a (t + 1) ω = (1 + r) * (a t ω + ω t - c t ω))
    {A : ℝ} (hbdd : ∀ t ω, |a t ω| ≤ A) (cbar : ℝ) :
    ¬ ∀ ε > 0, ∃ T, ∀ t ≥ T, ∀ ω : ℕ → ℝ, (∀ i, ω i = wlo ∨ ω i = whi) →
      |c t ω - cbar| < ε := by
  intro hconv
  set δ := (whi - wlo) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨T, hT⟩ := hconv ((whi - wlo) / 4) (by linarith)
  set ω₁ : ℕ → ℝ := fun _ => wlo
  set ω₂ : ℕ → ℝ := fun i => if i < T then wlo else whi
  have h₁ : ∀ i, ω₁ i = wlo ∨ ω₁ i = whi := fun _ => Or.inl rfl
  have h₂ : ∀ i, ω₂ i = wlo ∨ ω₂ i = whi := fun i => by
    simp only [ω₂]; split_ifs <;> simp
  set D : ℕ → ℝ := fun k => a (T + k) ω₂ - a (T + k) ω₁
  have hD0 : D 0 = 0 := by
    simp only [D, add_zero, sub_eq_zero]
    exact hadapt T ω₂ ω₁ fun i hi => by simp [ω₂, ω₁, hi]
  have hDk : ∀ k : ℕ, (k : ℝ) * δ ≤ D k := by
    intro k
    induction k with
    | zero => simp [hD0]
    | succ k ih =>
      have hc1 := hT (T + k) (Nat.le_add_right T k) ω₁ h₁
      have hc2 := hT (T + k) (Nat.le_add_right T k) ω₂ h₂
      have hw2 : ω₂ (T + k) = whi := by simp [ω₂]
      have e : D (k + 1) = (1 + r) * (D k + (whi - wlo) - (c (T + k) ω₂ - c (T + k) ω₁)) := by
        simp only [D, ← add_assoc, hbud, hw2]
        ring
      rw [abs_lt] at hc1 hc2
      have hk : 0 ≤ (k : ℝ) * δ := by positivity
      have hstep : D k + δ ≤ D k + (whi - wlo) - (c (T + k) ω₂ - c (T + k) ω₁) := by
        rw [hδ]; linarith
      push_cast
      nlinarith
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * A / δ)
  have h1 := hDk k
  have h2 : D k ≤ 2 * A := by
    have := hbdd (T + k) ω₂; have := hbdd (T + k) ω₁
    simp only [D]; rw [abs_le] at *; linarith
  rw [div_lt_iff₀ hδ0] at hk
  linarith

open Miao.IncompleteMarkets in
/-- **Acemoglu, Exercise 16.10 (2), MS p. 642.** With CRRA marginal utility `u′(c) = c^{−θ}`,
`β(1 + r) < 1` and the restriction `a ≥ 0` the book imposes on p. 633 (Miao's model with
borrowing limit `b = 0`, cash on hand `x = a + w`, `x′ = (1 + r)(x − c) + w′`), there is `x̄`
such that, along every path with incomes in `[w_min, w_max]`, cash on hand and hence assets
stay bounded: `x(t) ≤ max(x(0), x̄)` (from Miao's Lemma 8.3.3, Schechtman–Escudero). -/
theorem exercise_16_10_2 {M : SIModel} (S : M.Solution) (hb : M.b = 0) (hβR : M.β * M.R < 1)
    {θ : ℝ} (hθ : 0 < θ) (hcrra : ∀ c, 0 < c → M.du c = c ^ (-θ)) :
    ∃ xbar, ∀ x y : ℕ → ℝ, M.xmin ≤ x 0 → (∀ t, y t ∈ Icc M.ymin M.ymax) →
      (∀ t, x (t + 1) = M.next (S.sav (x t)) (y (t + 1))) →
      ∀ t, M.xmin ≤ x t ∧ x t ≤ max (x 0) xbar ∧ M.R * S.sav (x t) ≤ M.R * max (x 0) xbar := by
  have hddu : ∀ c, 0 < c → HasDerivAt M.du (-θ * c ^ (-θ - 1)) c := fun c hc => by
    have h := Real.hasDerivAt_rpow_const (x := c) (p := -θ) (Or.inl hc.ne')
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hc] with x hx using hcrra x hx
  have hγ : ∀ᶠ c in atTop, -c * (-θ * c ^ (-θ - 1)) / M.du c < θ + 1 := by
    filter_upwards [eventually_gt_atTop 0] with c hc
    rw [hcrra c hc, Real.rpow_sub_one hc.ne']
    have : 0 < c ^ (-θ) := Real.rpow_pos_of_pos hc _
    field_simp
    linarith
  obtain ⟨xs, -, hxs⟩ := S.lemma_8_3_3_all hβR hddu (by linarith) hγ
  refine ⟨M.R * xs + M.ymax, fun x y hx0 hy hx t => ?_⟩
  have hR := M.R_pos
  have hmain : ∀ t, M.xmin ≤ x t ∧ x t ≤ max (x 0) (M.R * xs + M.ymax) := by
    intro t
    induction t with
    | zero => exact ⟨hx0, le_max_left _ _⟩
    | succ t ih =>
      have hsav := S.sav_mem (x t) ih.1
      refine ⟨hx t ▸ M.next_ge hsav.1 (hy (t + 1)).1, ?_⟩
      rw [hx t]
      by_cases hgt : xs < x t
      · exact (hxs (x t) hgt (y (t + 1)) (hy (t + 1)).2).le.trans ih.2
      · refine le_max_of_le_right ?_
        simp only [SIModel.next, hb, mul_zero, sub_zero]
        have := (hy (t + 1)).2
        nlinarith [hsav.2]
  refine ⟨(hmain t).1, (hmain t).2, ?_⟩
  exact mul_le_mul_of_nonneg_left ((S.sav_mem (x t) (hmain t).1).2.trans (hmain t).2) hR.le

/-- **Acemoglu, Exercise 16.10 (4), MS p. 642, corrected to `β(1 + r) ≥ 1`.** If marginal utility
`m(t) = u′(c(t)) ≥ 0` is adapted, integrable and satisfies the Euler equation (16.24)
`m(t) = κE[m(t+1) | ℱ_t]` with `κ = β(1 + r) ≥ 1`, then it is a (nonnegative)
**supermartingale** (printed "subermartingale") and converges almost surely (Doob; LS
`overview_marginal_utility_converges`). -/
theorem exercise_16_10_4 [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {κ : ℝ} (hκ : 1 ≤ κ)
    (m : ℕ → Ω → ℝ) (hadp : StronglyAdapted ℱ m) (hint : ∀ t, Integrable (m t) μ)
    (hnn : ∀ t ω, 0 ≤ m t ω) (heul : ∀ t, m t =ᵐ[μ] fun ω => κ * μ[m (t + 1) | ℱ t] ω) :
    Supermartingale m ℱ μ ∧ ∀ᵐ ω ∂μ, ∃ L, Tendsto (fun t => m t ω) atTop (𝓝 L) := by
  have hsup : Supermartingale m ℱ μ := by
    refine supermartingale_nat hadp hint fun t => ?_
    filter_upwards [heul t, condExp_nonneg (m := ℱ t) (Eventually.of_forall (hnn (t + 1)))]
      with ω h1 h2
    simp only [Pi.zero_apply] at h2
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_right hκ h2]
  exact ⟨hsup, LS.Overview.overview_marginal_utility_converges m hsup hnn⟩

/-- **Acemoglu, Exercise 16.10 (4), MS p. 642, as printed: false for `β(1 + r) < 1`.** The hint
claims that for `β ≤ (1 + r)⁻¹` the Euler equation (16.24) implies
`u′(c(t)) ≥ E u′(c(t+1))`. If `0 < κ = β(1 + r) < 1` and `m(t) = u′(c(t)) > 0`, the Euler
equation `m(t) = κE[m(t+1) | ℱ_t]` instead gives `E[m(t+1) | ℱ_t] > m(t)` almost surely, so the
printed inequality fails (and `u′(c)` is not a supermartingale). -/
theorem exercise_16_10_4_printed_false [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {κ : ℝ}
    (hκ0 : 0 < κ) (hκ : κ < 1) (m : ℕ → Ω → ℝ) (hpos : ∀ t ω, 0 < m t ω) (t : ℕ)
    (heul : m t =ᵐ[μ] fun ω => κ * μ[m (t + 1) | ℱ t] ω) :
    (∀ᵐ ω ∂μ, m t ω < μ[m (t + 1) | ℱ t] ω) ∧ ¬ μ[m (t + 1) | ℱ t] ≤ᵐ[μ] m t := by
  have hlt : ∀ᵐ ω ∂μ, m t ω < μ[m (t + 1) | ℱ t] ω := by
    filter_upwards [heul] with ω h1
    have := hpos t ω
    rw [h1] at this ⊢
    have hE : 0 < μ[m (t + 1) | ℱ t] ω := by
      by_contra hne; push Not at hne; nlinarith
    nlinarith
  refine ⟨hlt, fun hle => ?_⟩
  have : ∀ᵐ ω ∂μ, False := by
    filter_upwards [hlt, hle] with ω h1 h2
    linarith
  rw [ae_iff] at this
  simp at this

/-- The almost-sure divergence of consumption, `c(t) → ∞` a.s. (Acemoglu, Exercise 16.10 (4),
corrected, for `β(1 + r) > 1`): **deferred** (Chamberlain–Wilson; beyond the chapter). -/
def pih_ConsumptionDiverges {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (c : ℕ → Ω → ℝ) :
    Prop :=
  ∀ᵐ ω ∂μ, Tendsto (fun t => c t ω) atTop atTop

/-- `pih_ConsumptionDiverges` is satisfiable: consumption `c(t) = t` on a one-point space. -/
theorem pih_consumptionDiverges_instance :
    pih_ConsumptionDiverges (Measure.dirac ()) (fun t (_ : Unit) => (t : ℝ)) :=
  Eventually.of_forall fun _ => tendsto_natCast_atTop_atTop

/-- **Acemoglu, Exercise 16.10 (3), MS p. 642, corrected to `β(1 + r) ≥ 1`.** Along any path
with flow budget `c(t) = a(t) + w(t) − a(t+1)/(1 + r)`, the borrowing limit `a(t+1) ≥ −b₁` and
income `w(t) ≤ w_N`, divergent consumption forces assets to diverge; so where consumption
diverges almost surely (`pih_ConsumptionDiverges`; proved at `β(1 + r) = 1` in
`exercise_16_10_4_eq`), no bound `ā` on assets exists. -/
theorem exercise_16_10_3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r b₁ wN : ℝ}
    (hr : 0 < r) {a c w : ℕ → Ω → ℝ}
    (hbud : ∀ t ω, c t ω = a t ω + w t ω - a (t + 1) ω / (1 + r))
    (hlim : ∀ t ω, -b₁ ≤ a (t + 1) ω) (hw : ∀ t ω, w t ω ≤ wN)
    (hdiv : pih_ConsumptionDiverges μ c) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => a t ω) atTop atTop ∧ ¬ ∃ abar, ∀ t, a t ω < abar := by
  filter_upwards [hdiv] with ω hω
  have hr1 : (0 : ℝ) < 1 + r := by linarith
  have hlow : ∀ t, c t ω - wN - b₁ / (1 + r) ≤ a t ω := fun t => by
    have h1 := hbud t ω
    have h2 := hlim t ω
    have h3 := hw t ω
    have h4 : -b₁ / (1 + r) ≤ a (t + 1) ω / (1 + r) := div_le_div_of_nonneg_right h2 hr1.le
    rw [neg_div] at h4
    linarith
  have ha : Tendsto (fun t => a t ω) atTop atTop :=
    tendsto_atTop_mono hlow ((tendsto_atTop_add_const_right _ (-wN - b₁ / (1 + r)) hω).congr
      fun t => by ring)
  refine ⟨ha, fun ⟨abar, habar⟩ => ?_⟩
  obtain ⟨t, ht⟩ := (ha.eventually_ge_atTop abar).exists
  exact absurd (habar t) (not_lt.2 ht)

open Miao.IncompleteMarkets LS.SelfInsurance in
/-- **Acemoglu, Exercise 16.10 (3)–(4), MS p. 642, at `β(1 + r) = 1`.** In the model with the
restriction `a ≥ 0` (Miao's model; LS §17.5), i.i.d. income with the model's law that is
non-degenerate (mass near both ends of `[w_min, w_max]`), and `β(1 + r) = 1`: almost surely cash
on hand (so assets) and consumption diverge and `u′(c(t)) → 0` (LS `iid_divergence`). -/
theorem exercise_16_10_4_eq {M : SIModel} (S : M.Solution) [IsProbabilityMeasure μ]
    (hβR : M.β * M.R = 1) (Y : ℕ → Ω → ℝ) (hY : ∀ t, Measurable (Y t)) (hind : iIndepFun Y μ)
    (hlaw : ∀ t, μ.map (Y t) = M.law) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : 2 * δ < M.ymax - M.ymin)
    (hlow : 0 < M.law (Iic (M.ymin + δ))) (hhigh : 0 < M.law (Ici (M.ymax - δ))) :
    pih_ConsumptionDiverges μ (fun t ω => S.cons (iidPath S Y t ω)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun t => iidPath S Y t ω) atTop atTop ∧
        Tendsto (fun t => S.dV (iidPath S Y t ω)) atTop (𝓝 0) := by
  have h := iid_divergence S hβR Y hY hind hlaw hδ0 hδ hlow hhigh
  exact ⟨h.mono fun _ h => h.2.1, h.mono fun _ h => ⟨h.1, h.2.2⟩⟩

end PermanentIncome

section PermanentIncomeHandToMouth

open StokeyLucasPrescott.StochasticDP
open scoped ENNReal

/-- Income in the hand-to-mouth example: `w = 4` in state `true`, `w = 1` in state `false`. -/
noncomputable def pih_htm_w (z : Bool) : ℝ := if z then 4 else 1

/-- The i.i.d. income law: each state with probability `1/2`. -/
noncomputable def pih_htm_nu : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

theorem pih_htm_nu_prob : IsProbabilityMeasure pih_htm_nu :=
  ⟨by simp [pih_htm_nu, ENNReal.inv_two_add_inv_two]⟩

/-- The permanent-income problem in cash on hand `x = a + w` with `a ≥ 0` (p. 633), `R = 1 + r = 2`,
`β = 1/8` (so `β(1 + r) = 1/4 < 1`), `u(c) = √c`, i.i.d. income `pih_htm_w`: choose savings
`s ∈ [0, x]`, consume `x − s`, next cash on hand `x′ = 2s + w′` (SLP's second formulation). -/
noncomputable def pih_htm_model : Model ℝ ℝ Bool where
  Q := Kernel.const Bool pih_htm_nu
  Γ := fun s => Icc 0 s.1
  φ := fun p => 2 * p.2.1 + pih_htm_w p.2.2
  F := fun p => √(p.1 - p.2.1)
  β := 1 / 8

/-- The hand-to-mouth plan: never save. -/
def pih_htm_plan : Plan ℝ Bool := fun _ _ => 0

theorem pih_htm_markov : IsMarkovKernel pih_htm_model.Q := by
  have := pih_htm_nu_prob
  exact (inferInstance : IsMarkovKernel (Kernel.const Bool pih_htm_nu))

theorem pih_htm_w_bounds (z : Bool) : 1 ≤ pih_htm_w z ∧ pih_htm_w z ≤ 4 := by
  unfold pih_htm_w; split_ifs <;> norm_num

/-- Cash on hand along any plan: `x(0) = w(z₀)`, `x(t+1) = 2s(t) + w(z(t+1))`. -/
theorem pih_htm_xState (z₀ : Bool) (π : Plan ℝ Bool) (t : ℕ) (h : Fin t → Bool) :
    xState pih_htm_model (pih_htm_w z₀, z₀) π t h =
      (match t, h with
        | 0, _ => 0
        | t + 1, h => 2 * π t (Fin.init h)) + pih_htm_w (lastState z₀ h) := by
  cases t with
  | zero => simp [xState, lastState]
  | succ t => simp [xState, pih_htm_model, lastState]

/-- `√c ≤ √w + (c − w)/(2√w)` (tangent line of the concave `√`). -/
theorem pih_htm_sqrt_tangent {c w : ℝ} (hc : 0 ≤ c) (hw : 0 < w) :
    √c ≤ √w + (c - w) * (1 / (2 * √w)) := by
  have hs : 0 < √w := Real.sqrt_pos.2 hw
  have h1 := Real.sq_sqrt hc
  have h2 := Real.sq_sqrt hw.le
  rw [show √w + (c - w) * (1 / (2 * √w)) = (c + w) / (2 * √w) by field_simp; nlinarith]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (√c - √w), Real.sqrt_nonneg c]

/-- **Hand-to-mouth is optimal** in `pih_htm_model` from zero initial assets: for every feasible
plan, expected utility up to every date `n` is at most that of never saving; hence the
hand-to-mouth plan attains `V*`. (Proof: tangent lines of `u` at `c = w` and the Euler
inequality `u′(w) ≥ 1/4 ≥ β(1 + r) max u′ = 1/8`.) -/
theorem pih_handToMouth_optimal (z₀ : Bool) :
    IsFeasible pih_htm_model (pih_htm_w z₀, z₀) pih_htm_plan ∧
    (∀ π, IsFeasible pih_htm_model (pih_htm_w z₀, z₀) π → ∀ n,
      uN pih_htm_model (pih_htm_w z₀, z₀) π n ≤
        uN pih_htm_model (pih_htm_w z₀, z₀) pih_htm_plan n) ∧
    (∀ π, IsFeasible pih_htm_model (pih_htm_w z₀, z₀) π →
      planValue pih_htm_model (pih_htm_w z₀, z₀) π ≤
        planValue pih_htm_model (pih_htm_w z₀, z₀) pih_htm_plan) ∧
    vStar pih_htm_model (pih_htm_w z₀, z₀) =
      planValue pih_htm_model (pih_htm_w z₀, z₀) pih_htm_plan := by
  set M := pih_htm_model
  set s₀ : ℝ × Bool := (pih_htm_w z₀, z₀)
  have := pih_htm_markov
  have hfeas : IsFeasible M s₀ pih_htm_plan := ⟨fun _ => measurable_const, fun t h => by
    refine ⟨le_rfl, ?_⟩
    change (0 : ℝ) ≤ xState M s₀ pih_htm_plan t h
    rw [pih_htm_xState]
    have := (pih_htm_w_bounds (lastState z₀ h)).1
    cases t <;> simp [pih_htm_plan] <;> linarith⟩
  -- the derivative weight `u′(w(z_t)) ∈ [1/4, 1/2]`
  set dd : (t : ℕ) → (Fin t → Bool) → ℝ := fun _ h => 1 / (2 * √(pih_htm_w (lastState z₀ h)))
  have hdd : ∀ t h, 1 / 4 ≤ dd t h ∧ dd t h ≤ 1 / 2 := fun t h => by
    have hb := pih_htm_w_bounds (lastState z₀ h)
    have h1 : 1 ≤ √(pih_htm_w (lastState z₀ h)) := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hb.1
    have h2 : √(pih_htm_w (lastState z₀ h)) ≤ 2 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hb.2
    simp only [dd]
    constructor
    · rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set prev : Plan ℝ Bool → (t : ℕ) → (Fin t → Bool) → ℝ := fun π t h =>
    match t, h with
    | 0, _ => 0
    | t + 1, h => π t (Fin.init h)
  have hret : ∀ π t h, ret M s₀ π t h = √(xState M s₀ π t h - π t h) := fun _ _ _ => rfl
  have hret0 : ∀ t h, ret M s₀ pih_htm_plan t h = √(pih_htm_w (lastState z₀ h)) := fun t h => by
    rw [hret, pih_htm_xState]
    cases t <;> simp [pih_htm_plan]
  have hsup : ∀ π, IsFeasible M s₀ π → ∀ t h,
      ret M s₀ π t h ≤ ret M s₀ pih_htm_plan t h + dd t h * (2 * prev π t h - π t h) :=
    fun π hπ t h => by
    rw [hret0]
    have hmem : π t h ∈ Icc 0 (xState M s₀ π t h) := hπ.2 t h
    have hx := pih_htm_xState z₀ π t h
    have hb := pih_htm_w_bounds (lastState z₀ h)
    have key := pih_htm_sqrt_tangent (sub_nonneg.2 hmem.2) (by linarith : 0 < pih_htm_w
      (lastState z₀ h))
    rw [hret]
    refine key.trans (le_of_eq ?_)
    simp only [dd]
    rw [hx]
    cases t <;> simp [prev] <;> ring
  have hint : ∀ (t : ℕ) (f : (Fin t → Bool) → ℝ), Integrable f (hist M.Q t z₀) := fun t f => by
    have := ex_8_8a M.Q t
    exact Integrable.of_finite
  have hpos : ∀ π, IsFeasible M s₀ π → ∀ t h, 0 ≤ π t h := fun π hπ t h => (hπ.2 t h).1
  -- the weighted savings terms are nonpositive
  have hneg : ∀ π, IsFeasible M s₀ π → ∀ n,
      ∑ t ∈ Finset.range (n + 1), (1 / 8 : ℝ) ^ t *
        ∫ h, dd t h * (2 * prev π t h - π t h) ∂hist M.Q t z₀ ≤
        -((1 / 8 : ℝ) ^ n / 4 * ∫ h, π n h ∂hist M.Q n z₀) := fun π hπ n => by
    have := ex_8_8a M.Q
    induction n with
    | zero =>
      simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul]
      have : ∫ h, dd 0 h * (2 * prev π 0 h - π 0 h) ∂hist M.Q 0 z₀ ≤
          ∫ h, -(1 / 4 * π 0 h) ∂hist M.Q 0 z₀ :=
        integral_mono (hint _ _) (hint _ _) fun h => by
          have := hdd 0 h; have := hpos π hπ 0 h; simp only [prev]; nlinarith
      rw [integral_neg, integral_const_mul] at this
      linarith
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hS : ∫ h, dd (n + 1) h * (2 * prev π (n + 1) h - π (n + 1) h) ∂hist M.Q (n + 1) z₀ ≤
          ∫ h, (π n (Fin.init h) - 1 / 4 * π (n + 1) h) ∂hist M.Q (n + 1) z₀ :=
        integral_mono (hint _ _) (hint _ _) fun h => by
          have := hdd (n + 1) h; have := hpos π hπ (n + 1) h; have := hpos π hπ n (Fin.init h)
          simp only [prev]; nlinarith
      rw [integral_sub (hint _ _) (hint _ _), integral_const_mul,
        integral_init M.Q n z₀ (hint _ _).aestronglyMeasurable] at hS
      have h0 : 0 ≤ ∫ h, π n h ∂hist M.Q n z₀ := integral_nonneg (hpos π hπ n)
      have hp : 0 ≤ (1 / 8 : ℝ) ^ n := by positivity
      have h1 := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ (1 / 8) ^ (n + 1))
      rw [pow_succ] at h1 ⊢
      nlinarith
  have hβ : M.β = 1 / 8 := rfl
  have hle : ∀ π, IsFeasible M s₀ π → ∀ n, uN M s₀ π n ≤ uN M s₀ pih_htm_plan n :=
    fun π hπ n => by
    have := ex_8_8a M.Q
    have h1 : uN M s₀ π n ≤ uN M s₀ pih_htm_plan n + ∑ t ∈ Finset.range (n + 1),
        (1 / 8 : ℝ) ^ t * ∫ h, dd t h * (2 * prev π t h - π t h) ∂hist M.Q t z₀ := by
      simp only [uN, hβ]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [← mul_add, ← integral_add (hint _ _) (hint _ _)]
      exact mul_le_mul_of_nonneg_left (integral_mono (hint _ _) (hint _ _) (hsup π hπ t))
        (by positivity)
    have h2 := hneg π hπ n
    have h3 : 0 ≤ (1 / 8 : ℝ) ^ n / 4 * ∫ h, π n h ∂hist M.Q n z₀ :=
      mul_nonneg (by positivity) (integral_nonneg (hpos π hπ n))
    linarith
  -- values: `uN` is nondecreasing (returns are nonnegative)
  have hmono : ∀ π, Monotone fun n => (uN M s₀ π n : EReal) := fun π =>
    monotone_nat_of_le_succ fun n => by
      have := ex_8_8a M.Q (n + 1)
      refine EReal.coe_le_coe_iff.2 ?_
      simp only [uN, Finset.sum_range_succ (n := n + 1)]
      have : 0 ≤ ∫ h, ret M s₀ π (n + 1) h ∂hist M.Q (n + 1) z₀ :=
        integral_nonneg fun h => Real.sqrt_nonneg _
      have := mul_nonneg (by rw [hβ]; positivity : (0 : ℝ) ≤ M.β ^ (n + 1)) this
      linarith
  have hval : ∀ π, planValue M s₀ π = ⨆ n, (uN M s₀ π n : EReal) := fun π =>
    planValue_eq M (tendsto_atTop_iSup (hmono π))
  have hpv : ∀ π, IsFeasible M s₀ π → planValue M s₀ π ≤ planValue M s₀ pih_htm_plan :=
    fun π hπ => by
    rw [hval, hval]
    exact iSup_mono fun n => EReal.coe_le_coe_iff.2 (hle π hπ n)
  refine ⟨hfeas, hle, hpv, le_antisymm (iSup₂_le hpv) ?_⟩
  exact le_iSup₂ (f := fun π (_ : IsFeasible M s₀ π) => planValue M s₀ π) _ hfeas

/-- **Acemoglu, Exercise 16.10 (3)–(4), MS p. 642, as printed: false for `β(1 + r) < 1`.**
The printed parts claim that for `β ≤ (1 + r)⁻¹` (with non-degenerate income) assets admit no
bound `ā < ∞` and consumption converges to infinity. In `pih_htm_model` — `u = √`, `r = 1`,
`β = 1/8` (`β(1 + r) = 1/4 < 1`), the restriction `a ≥ 0` of p. 633, i.i.d. income `1` or `4`
with probability `1/2` each — the hand-to-mouth plan is optimal from zero initial assets
(`pih_handToMouth_optimal`), its assets `a(t+1) = (1 + r)s(t) = 0` stay in `[0, 1)` (the
printed `(0, ā)` read as "bounded", correction 5) and its consumption `c(t) = w(t) ≤ 4` does not
diverge. -/
theorem exercise_16_10_3_printed_false (z₀ : Bool) :
    pih_htm_model.β * 2 < 1 ∧ pih_htm_w true ≠ pih_htm_w false ∧
    pih_htm_nu {true} = 1 / 2 ∧ pih_htm_nu {false} = 1 / 2 ∧
    vStar pih_htm_model (pih_htm_w z₀, z₀) =
      planValue pih_htm_model (pih_htm_w z₀, z₀) pih_htm_plan ∧
    IsFeasible pih_htm_model (pih_htm_w z₀, z₀) pih_htm_plan ∧
    (∀ t h, 2 * pih_htm_plan t h ∈ Ico (0 : ℝ) 1) ∧
    (∀ t h, xState pih_htm_model (pih_htm_w z₀, z₀) pih_htm_plan t h - pih_htm_plan t h ≤ 4) ∧
    ¬ ∀ h : ℕ → Bool, Tendsto (fun t => xState pih_htm_model (pih_htm_w z₀, z₀) pih_htm_plan t
      (fun i => h i) - pih_htm_plan t (fun i => h i)) atTop atTop := by
  obtain ⟨hfeas, -, -, hv⟩ := pih_handToMouth_optimal z₀
  have hc : ∀ t h, xState pih_htm_model (pih_htm_w z₀, z₀) pih_htm_plan t h -
      pih_htm_plan t h ≤ 4 := fun t h => by
    rw [pih_htm_xState]
    have := (pih_htm_w_bounds (lastState z₀ h)).2
    cases t <;> simp [pih_htm_plan] <;> linarith
  refine ⟨by norm_num [pih_htm_model], by norm_num [pih_htm_w], by simp [pih_htm_nu],
    by simp [pih_htm_nu], hv, hfeas, fun t h => by simp [pih_htm_plan], hc, fun hdiv => ?_⟩
  obtain ⟨t, ht⟩ := ((hdiv fun _ => true).eventually_gt_atTop 4).exists
  exact absurd (hc t _) (not_le.2 ht)

end PermanentIncomeHandToMouth

end Acemoglu.StochasticDynamicProgramming

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Search for ideas (Acemoglu §16.5.2)

A risk-neutral entrepreneur draws techniques `a` from a distribution `H` on `[0, ā]` (a
probability measure on `ℝ` carried by `[0, ā]`, with no density assumed), and either produces
forever with the current technique (value `a/(1 − β)`) or searches once more. The Bellman operator
(16.28) acts on `C([0, ā])`, the bounded continuous functions on `Icc 0 ā` with the sup metric;
the expectation (16.27) integrates `V` against `H` after projecting `ℝ` onto `[0, ā]`.

* (16.26)–(16.28): `ideaSearch_EV`, `ideaSearch_T`; Blackwell's conditions
  (`ideaSearch_T_mono`, `ideaSearch_T_discount`) make `T` a contraction (Theorem 6.9,
  `equation_16_28_contraction`); its unique fixed point (Theorem 6.7, `equation_16_28_unique`) is
  `V(a) = max{a, R}/(1 − β)` (`ideaSearch_V`, `equation_16_28`, `equation_16_26`), with
  `R = ideaSearch_R` the McCall reservation wage at zero income (Ljungqvist–Sargent, reused).
* The digression: by Theorem 6.8 every fixed point is nondecreasing and of the form
  `max{a/(1 − β), k}` (`ideaSearch_fixedPoint_theorem_6_8`); flat on `[0, R]`, then linear with
  slope `1/(1 − β)` (`equation_16_28_flat_linear`, `ideaSearch_V_strictMonoOn`).
* The cutoff rule (`ideaSearch_cutoff_rule`, `ideaSearch_reject_iff`).
* (16.29) `equation_16_29`; (16.30) `equation_16_30_split`, `equation_16_30`,
  `equation_16_30_R` (`R = β/(1 − βH(R)) ∫_{a > R} a dH`); (16.31) `equation_16_31`,
  `equation_16_31_setIntegral`, the unique root `equation_16_31_unique`.
* `γ(R) = β/(1 − β) ∫ (a − R)⁺ dH` (`ideaSearch_gamma`): `γ′(R) = −β(1 − H(R))/(1 − β)`
  wherever `H` is continuous (`ideaSearch_gamma_deriv`), negative when `H(R) < 1`
  (`ideaSearch_gamma_deriv_neg`); `γ` is nonincreasing (`ideaSearch_gamma_antitone`). As printed
  (`γ′ < 0` throughout) it fails at the top of the support: `γ′(1) = 0` for `H` uniform on
  `[0, 1]` (`equation_16_31_gamma_printed_false`).
* `R` is nondecreasing in `β` (`ideaSearch_R_mono_beta`), strictly when `∫ a dH > 0`
  (`ideaSearch_R_strictMono_beta`); for `H = δ₀` it is `0` for every `β`
  (`ideaSearch_R_dirac_zero`).
-/

namespace Acemoglu.StochasticDynamicProgramming

open MeasureTheory Set Filter Topology BoundedContinuousFunction
open Acemoglu.DynamicProgramming (definition_6_1 definition_6_2 theorem_6_7 theorem_6_8
  theorem_6_9_continuous)
open LS.SearchUnemployment (lsCdf lsCdf_le_one lsCdf_nonneg mcVal mcH eq_6_3_3 mc_hstar_eq
  mc_eq_6_3_3_iff mc_h_antitone mc_h_deriv mc_integrable_posPart)
open SargentStachurski.AdditionalApplications (hstar wstar integrable_max_wage)

section SearchForIdeas

variable {H : Measure ℝ} [IsProbabilityMeasure H] {abar β : ℝ}

/-- A distribution on `[0, ā]` has an integrable mean. -/
theorem ideaSearch_integrable_id (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar) : Integrable id H := by
  refine Integrable.mono' (integrable_const abar) aemeasurable_id.aestronglyMeasurable ?_
  filter_upwards [hsupp] with a ha
  rw [Real.norm_eq_abs, id, abs_of_nonneg ha.1]
  exact ha.2

/-- Acemoglu, (16.27), MS p. 636: the expected continuation value `EV = ∫₀^ā V(a) dH(a)` of a
continuous `V` on `[0, ā]` (extended to `ℝ` by projecting onto `[0, ā]`). -/
noncomputable def ideaSearch_EV (H : Measure ℝ) (hā : 0 ≤ abar) (V : Icc 0 abar →ᵇ ℝ) : ℝ :=
  ∫ x, V (projIcc 0 abar hā x) ∂H

theorem ideaSearch_integrable (hā : 0 ≤ abar) (V : Icc 0 abar →ᵇ ℝ) :
    Integrable (fun x => V (projIcc 0 abar hā x)) H :=
  (V.compContinuous ⟨projIcc 0 abar hā, continuous_projIcc⟩).integrable H

/-- Acemoglu, (16.28), MS p. 637: the Bellman operator `TV(a) = max{a/(1 − β), β∫V dH}` on
`C([0, ā])`. -/
noncomputable def ideaSearch_T (H : Measure ℝ) (hā : 0 ≤ abar) (β : ℝ) (V : Icc 0 abar →ᵇ ℝ) :
    Icc 0 abar →ᵇ ℝ :=
  mkOfCompact ⟨fun a => max (a.1 / (1 - β)) (β * ideaSearch_EV H hā V),
    (continuous_subtype_val.div_const _).max continuous_const⟩

omit [IsProbabilityMeasure H] in
theorem ideaSearch_T_apply (hā : 0 ≤ abar) (V : Icc 0 abar →ᵇ ℝ) (a : Icc 0 abar) :
    ideaSearch_T H hā β V a = max (a.1 / (1 - β)) (β * ideaSearch_EV H hā V) := rfl

theorem ideaSearch_EV_mono (hā : 0 ≤ abar) {f g : Icc 0 abar →ᵇ ℝ} (hfg : f ≤ g) :
    ideaSearch_EV H hā f ≤ ideaSearch_EV H hā g :=
  integral_mono (ideaSearch_integrable hā f) (ideaSearch_integrable hā g) fun _ => hfg _

theorem ideaSearch_EV_add_const (hā : 0 ≤ abar) (f : Icc 0 abar →ᵇ ℝ) (c : ℝ) :
    ideaSearch_EV H hā (f + const _ c) = ideaSearch_EV H hā f + c := by
  unfold ideaSearch_EV
  simp only [coe_add, Pi.add_apply, const_apply]
  rw [integral_add (ideaSearch_integrable hā f) (integrable_const c), integral_const]
  simp

/-- Blackwell's monotonicity for (16.28) (MS p. 637). -/
theorem ideaSearch_T_mono (hā : 0 ≤ abar) (hβ0 : 0 ≤ β) {f g : Icc 0 abar →ᵇ ℝ} (hfg : f ≤ g) :
    ideaSearch_T H hā β f ≤ ideaSearch_T H hā β g := fun _ =>
  max_le_max le_rfl (mul_le_mul_of_nonneg_left (ideaSearch_EV_mono hā hfg) hβ0)

/-- Blackwell's discounting for (16.28) (MS p. 637). -/
theorem ideaSearch_T_discount (hā : 0 ≤ abar) (hβ0 : 0 ≤ β) (f : Icc 0 abar →ᵇ ℝ) {c : ℝ}
    (hc : 0 ≤ c) :
    ideaSearch_T H hā β (f + const _ c) ≤ ideaSearch_T H hā β f + const _ (β * c) := fun a => by
  change max _ _ ≤ max _ _ + β * c
  rw [ideaSearch_EV_add_const]
  have := mul_nonneg hβ0 hc
  exact max_le ((le_max_left _ _).trans (le_add_of_nonneg_right this))
    (by nlinarith [le_max_right (a.1 / (1 - β)) (β * ideaSearch_EV H hā f)])

/-- Acemoglu, MS p. 637: by Blackwell's sufficient conditions (Theorem 6.9), `T` in (16.28) is a
contraction of modulus `β` on `C([0, ā])`. -/
theorem equation_16_28_contraction (hā : 0 ≤ abar) (hβ0 : 0 < β) (hβ1 : β < 1) :
    definition_6_1 (ideaSearch_T H hā β) β :=
  theorem_6_9_continuous hβ0 hβ1 (fun _ _ hfg => ideaSearch_T_mono hā hβ0.le hfg)
    (fun f _ hc => ideaSearch_T_discount hā hβ0.le f hc)

/-- Acemoglu, MS p. 637: by the contraction mapping theorem (Theorem 6.7), (16.28) has a unique
solution in `C([0, ā])`. -/
theorem equation_16_28_unique (hā : 0 ≤ abar) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃! V, ideaSearch_T H hā β V = V :=
  theorem_6_7 (equation_16_28_contraction hā hβ0 hβ1)

/-- The cutoff `R`: the McCall reservation wage with zero unemployment income. -/
noncomputable def ideaSearch_R (H : Measure ℝ) [IsProbabilityMeasure H] (hi : Integrable id H)
    (hβ0 : 0 < β) (hβ1 : β < 1) : ℝ :=
  wstar H hi 0 hβ0.le hβ1

/-- The solution `V(a) = max{a, R}/(1 − β)` of (16.28), as an element of `C([0, ā])`. -/
noncomputable def ideaSearch_V (H : Measure ℝ) [IsProbabilityMeasure H] (abar : ℝ)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) : Icc 0 abar →ᵇ ℝ :=
  mkOfCompact ⟨fun a => mcVal H hi 0 hβ0.le hβ1 a.1,
    (continuous_subtype_val.div_const _).max continuous_const⟩

theorem ideaSearch_hstar (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    hstar H hi 0 hβ0.le hβ1 = ideaSearch_R H hi hβ0 hβ1 / (1 - β) := by
  rw [ideaSearch_R, wstar, mul_div_cancel_left₀ _ (sub_pos.2 hβ1).ne']

theorem ideaSearch_V_apply (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1)
    (a : Icc 0 abar) :
    ideaSearch_V H abar hi hβ0 hβ1 a =
      max (a.1 / (1 - β)) (ideaSearch_R H hi hβ0 hβ1 / (1 - β)) := by
  change mcVal H hi 0 hβ0.le hβ1 a.1 = _
  rw [mcVal, ideaSearch_hstar]

/-- `EV` of the solution is `∫ max{a, R}/(1 − β) dH`. -/
theorem ideaSearch_EV_V (hā : 0 ≤ abar) (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ideaSearch_EV H hā (ideaSearch_V H abar hi hβ0 hβ1) = ∫ x, mcVal H hi 0 hβ0.le hβ1 x ∂H := by
  refine integral_congr_ae ?_
  filter_upwards [hsupp] with x hx
  rw [projIcc_of_mem hā hx]
  rfl

/-- Acemoglu, (16.29), MS p. 637: at the cutoff the entrepreneur is indifferent,
`R/(1 − β) = β ∫ V dH`. -/
theorem equation_16_29 (hā : 0 ≤ abar) (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ideaSearch_R H hi hβ0 hβ1 / (1 - β) =
      β * ideaSearch_EV H hā (ideaSearch_V H abar hi hβ0 hβ1) := by
  rw [ideaSearch_EV_V hā hsupp, ← ideaSearch_hstar hi hβ0 hβ1, mc_hstar_eq hi 0 hβ0.le hβ1,
    zero_add]
  rfl

/-- Acemoglu, (16.28), MS p. 637: `V(a) = max{a, R}/(1 − β)` solves the Bellman equation, and it is
the only solution in `C([0, ā])`. -/
theorem equation_16_28 (hā : 0 ≤ abar) (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ideaSearch_T H hā β (ideaSearch_V H abar hi hβ0 hβ1) = ideaSearch_V H abar hi hβ0 hβ1 ∧
      ∀ W, ideaSearch_T H hā β W = W → W = ideaSearch_V H abar hi hβ0 hβ1 := by
  have hfix : ideaSearch_T H hā β (ideaSearch_V H abar hi hβ0 hβ1) =
      ideaSearch_V H abar hi hβ0 hβ1 := by
    ext a
    rw [ideaSearch_T_apply, ← equation_16_29 hā hsupp, ideaSearch_V_apply]
  refine ⟨hfix, fun W hW => ?_⟩
  obtain ⟨V, -, hV⟩ := equation_16_28_unique (H := H) hā hβ0 hβ1
  exact (hV W hW).trans (hV _ hfix).symm

/-- Acemoglu, (16.26), MS p. 636: the value function satisfies `V(a) = max{a/(1 − β), βEV}`. -/
theorem equation_16_26 (hā : 0 ≤ abar) (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) (a : Icc 0 abar) :
    ideaSearch_V H abar hi hβ0 hβ1 a =
      max (a.1 / (1 - β)) (β * ideaSearch_EV H hā (ideaSearch_V H abar hi hβ0 hβ1)) := by
  conv_lhs => rw [← (equation_16_28 hā hsupp hi hβ0 hβ1).1]
  rfl

/-- Acemoglu, the digression of MS p. 637 (Theorem 6.8): with `S′` the nondecreasing functions in
`C([0, ā])` (a closed set) and `S″ ⊆ S′` the functions `max{a/(1 − β), k}` (flat, then linear),
`T(S′) ⊆ S″`, so a fixed point of (16.28) is nondecreasing and flat-then-linear. -/
theorem ideaSearch_fixedPoint_theorem_6_8 (hā : 0 ≤ abar) (hβ0 : 0 < β) (hβ1 : β < 1)
    {V : Icc 0 abar →ᵇ ℝ} (hV : ideaSearch_T H hā β V = V) :
    Monotone V ∧ ∃ k, ∀ a, V a = max (a.1 / (1 - β)) k := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  set S' : Set (Icc 0 abar →ᵇ ℝ) := {W | ∀ a b : Icc 0 abar, a ≤ b → W a ≤ W b} with hS'
  set S'' : Set (Icc 0 abar →ᵇ ℝ) := {W | ∃ k, ∀ a, W a = max (a.1 / (1 - β)) k}
  have hcl : IsClosed S' := by
    simp only [hS', Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le (lipschitz_eval_const a).continuous (lipschitz_eval_const b).continuous
  have hne : S'.Nonempty := ⟨const _ 0, fun _ _ _ => le_rfl⟩
  have hmaps : MapsTo (ideaSearch_T H hā β) S' S'' := fun W _ =>
    ⟨β * ideaSearch_EV H hā W, fun _ => rfl⟩
  have hsub : S'' ⊆ S' := by
    rintro W ⟨k, hk⟩ a b hab
    rw [hk, hk]
    exact max_le_max (div_le_div_of_nonneg_right (Subtype.coe_le_coe.2 hab) hp.le) le_rfl
  have h := theorem_6_8 (S'' := S'') (equation_16_28_contraction hā hβ0 hβ1) hV hne hcl
    (fun W hW => hsub (hmaps hW))
  exact ⟨fun a b hab => h.1 a b hab, h.2 hmaps hsub⟩

/-- Acemoglu, MS p. 637: `V` is flat at `R/(1 − β)` on `[0, R]` and equals `a/(1 − β)` (slope
`1/(1 − β)`) on `[R, ā]`. -/
theorem equation_16_28_flat_linear (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∀ a : Icc 0 abar, a.1 ≤ ideaSearch_R H hi hβ0 hβ1 →
      ideaSearch_V H abar hi hβ0 hβ1 a = ideaSearch_R H hi hβ0 hβ1 / (1 - β)) ∧
    ∀ a : Icc 0 abar, ideaSearch_R H hi hβ0 hβ1 ≤ a.1 →
      ideaSearch_V H abar hi hβ0 hβ1 a = a.1 / (1 - β) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [ideaSearch_V_apply]
    exact max_eq_right (div_le_div_of_nonneg_right ha hp.le)
  · rw [ideaSearch_V_apply]
    exact max_eq_left (div_le_div_of_nonneg_right ha hp.le)

/-- Acemoglu, MS p. 637: after its flat portion `V` is strictly increasing. -/
theorem ideaSearch_V_strictMonoOn (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    StrictMonoOn (ideaSearch_V H abar hi hβ0 hβ1) {a | ideaSearch_R H hi hβ0 hβ1 ≤ a.1} := by
  intro a ha b hb hab
  rw [(equation_16_28_flat_linear hi hβ0 hβ1).2 a ha,
    (equation_16_28_flat_linear hi hβ0 hβ1).2 b hb]
  exact div_lt_div_of_pos_right (Subtype.coe_lt_coe.2 hab) (sub_pos.2 hβ1)

/-- Acemoglu, MS p. 637: the cutoff rule; accepting `a` is optimal (`a/(1 − β) ≥ βEV`) iff
`a ≥ R`. -/
theorem ideaSearch_cutoff_rule (hā : 0 ≤ abar) (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) (a : ℝ) :
    β * ideaSearch_EV H hā (ideaSearch_V H abar hi hβ0 hβ1) ≤ a / (1 - β) ↔
      ideaSearch_R H hi hβ0 hβ1 ≤ a := by
  rw [← equation_16_29 hā hsupp, div_le_div_iff_of_pos_right (sub_pos.2 hβ1)]

/-- Acemoglu, MS p. 637: techniques `a < R` are turned down (searching is strictly better). -/
theorem ideaSearch_reject_iff (hā : 0 ≤ abar) (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) (a : ℝ) :
    a / (1 - β) < β * ideaSearch_EV H hā (ideaSearch_V H abar hi hβ0 hβ1) ↔
      a < ideaSearch_R H hi hβ0 hβ1 := by
  rw [← not_le, ← not_le, ideaSearch_cutoff_rule hā hsupp]

/-- The split behind (16.30), MS p. 638: `∫ V dH = R H(R)/(1 − β) + ∫_{a > R} a/(1 − β) dH`. -/
theorem equation_16_30_split (hā : 0 ≤ abar) (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ideaSearch_EV H hā (ideaSearch_V H abar hi hβ0 hβ1) =
      ideaSearch_R H hi hβ0 hβ1 * lsCdf H (ideaSearch_R H hi hβ0 hβ1) / (1 - β) +
        ∫ x in Ioi (ideaSearch_R H hi hβ0 hβ1), x / (1 - β) ∂H := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  set R := ideaSearch_R H hi hβ0 hβ1
  rw [ideaSearch_EV_V hā hsupp hi hβ0 hβ1]
  have hI : Integrable (fun x => mcVal H hi 0 hβ0.le hβ1 x) H := integrable_max_wage hi _ _
  rw [← integral_add_compl (measurableSet_Iic (a := R)) hI, compl_Iic]
  have h1 : ∫ x in Iic R, mcVal H hi 0 hβ0.le hβ1 x ∂H = ∫ _ in Iic R, R / (1 - β) ∂H := by
    refine setIntegral_congr_fun measurableSet_Iic fun x hx => ?_
    rw [mcVal, ideaSearch_hstar hi hβ0 hβ1]
    exact max_eq_right (div_le_div_of_nonneg_right hx hp.le)
  have h2 : ∫ x in Ioi R, mcVal H hi 0 hβ0.le hβ1 x ∂H = ∫ x in Ioi R, x / (1 - β) ∂H := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [mcVal, ideaSearch_hstar hi hβ0 hβ1]
    exact max_eq_left (div_le_div_of_nonneg_right (le_of_lt hx) hp.le)
  rw [h1, h2, setIntegral_const, smul_eq_mul, lsCdf]
  ring

/-- Acemoglu, (16.30), MS p. 638: `R/(1 − β) = β[R H(R)/(1 − β) + ∫_{a > R} a/(1 − β) dH]`. -/
theorem equation_16_30 (hā : 0 ≤ abar) (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ideaSearch_R H hi hβ0 hβ1 / (1 - β) =
      β * (ideaSearch_R H hi hβ0 hβ1 * lsCdf H (ideaSearch_R H hi hβ0 hβ1) / (1 - β) +
        ∫ x in Ioi (ideaSearch_R H hi hβ0 hβ1), x / (1 - β) ∂H) := by
  rw [equation_16_29 hā hsupp hi hβ0 hβ1, equation_16_30_split hā hsupp]

/-- Acemoglu, MS p. 638: `R = β/(1 − βH(R)) ∫_{a > R} a dH`. -/
theorem equation_16_30_R (hā : 0 ≤ abar) (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ideaSearch_R H hi hβ0 hβ1 = β / (1 - β * lsCdf H (ideaSearch_R H hi hβ0 hβ1)) *
      ∫ x in Ioi (ideaSearch_R H hi hβ0 hβ1), x ∂H := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have h := equation_16_30 hā hsupp hi hβ0 hβ1
  set R := ideaSearch_R H hi hβ0 hβ1
  set F := lsCdf H R
  have hF : β * F < 1 := by
    have := mul_le_mul_of_nonneg_left (lsCdf_le_one H R) hβ0.le
    linarith
  rw [integral_div] at h
  set I := ∫ x in Ioi R, x ∂H
  have hq : 0 < 1 - β * F := sub_pos.2 hF
  field_simp at h
  rw [div_mul_eq_mul_div, eq_div_iff hq.ne']
  linear_combination h

/-- Acemoglu, (16.31), MS p. 638: `R = β/(1 − β) ∫ (a − R)⁺ dH`. -/
theorem equation_16_31 (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ideaSearch_R H hi hβ0 hβ1 =
      β / (1 - β) * ∫ x, max (x - ideaSearch_R H hi hβ0 hβ1) 0 ∂H := by
  have := eq_6_3_3 hi 0 hβ0.le hβ1
  rwa [sub_zero] at this

omit [IsProbabilityMeasure H] in
/-- `∫ (a − r)⁺ dH = ∫_{a > r} (a − r) dH`, the form `∫_R^ā (a − R) dH` of (16.31). -/
theorem ideaSearch_posPart_integral (r : ℝ) :
    ∫ x, max (x - r) 0 ∂H = ∫ x in Ioi r, (x - r) ∂H := by
  rw [← integral_indicator measurableSet_Ioi]
  congr 1
  funext x
  by_cases h : r < x
  · rw [indicator_of_mem (mem_Ioi.2 h), max_eq_left (by linarith)]
  · rw [indicator_of_notMem (by simpa using h), max_eq_right (by linarith [not_lt.1 h])]

/-- Acemoglu, (16.31), MS p. 638, as printed: `R = β/(1 − β) ∫_R^ā (a − R) dH`. -/
theorem equation_16_31_setIntegral (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ideaSearch_R H hi hβ0 hβ1 =
      β / (1 - β) * ∫ x in Ioi (ideaSearch_R H hi hβ0 hβ1), (x - ideaSearch_R H hi hβ0 hβ1) ∂H := by
  rw [← ideaSearch_posPart_integral]
  exact equation_16_31 hi hβ0 hβ1

/-- Acemoglu, MS p. 639: (16.31) has a unique solution, the cutoff `R`. -/
theorem equation_16_31_unique (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) (r : ℝ) :
    r = β / (1 - β) * ∫ x, max (x - r) 0 ∂H ↔ r = ideaSearch_R H hi hβ0 hβ1 := by
  have := mc_eq_6_3_3_iff hi 0 hβ0.le hβ1 r
  rwa [sub_zero] at this

/-- Acemoglu, MS p. 638: the expected benefit of one more search,
`γ(R) = β/(1 − β) ∫_R^ā (a − R) dH`. -/
noncomputable def ideaSearch_gamma (H : Measure ℝ) (β r : ℝ) : ℝ :=
  β / (1 - β) * ∫ x, max (x - r) 0 ∂H

/-- `γ` is nonincreasing (with or without a density). -/
theorem ideaSearch_gamma_antitone (hi : Integrable id H) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Antitone (ideaSearch_gamma H β) :=
  mc_h_antitone hi hβ0 hβ1

/-- Acemoglu, MS p. 638: `γ′(R) = −β/(1 − β) [1 − H(R)]` at every `R > 0` where the distribution
function `H` is continuous (in particular everywhere when `H` has a density). -/
theorem ideaSearch_gamma_deriv (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar) {r : ℝ} (hr : 0 < r)
    (hF : ContinuousAt (lsCdf H) r) :
    HasDerivAt (ideaSearch_gamma H β) (-(β / (1 - β)) * (1 - lsCdf H r)) r :=
  mc_h_deriv (ideaSearch_integrable_id hsupp) (by filter_upwards [hsupp] with x hx using hx.1)
    hr hF

omit [IsProbabilityMeasure H] in
/-- Acemoglu, MS p. 638: `γ′(R) < 0` where moreover `H(R) < 1`. -/
theorem ideaSearch_gamma_deriv_neg (hβ0 : 0 < β) (hβ1 : β < 1) {r : ℝ} (hlt : lsCdf H r < 1) :
    -(β / (1 - β)) * (1 - lsCdf H r) < 0 := by
  have : 0 < β / (1 - β) := div_pos hβ0 (sub_pos.2 hβ1)
  nlinarith

/-- The uniform distribution on `[0, 1]`. -/
theorem ideaSearch_uniform_isProb : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by simp [Measure.restrict_apply, Real.volume_Icc]⟩

/-- Its distribution function is `H(x) = min{x, 1}` for `x ≥ 0`. -/
theorem ideaSearch_uniform_cdf {x : ℝ} (hx : 0 ≤ x) :
    lsCdf (volume.restrict (Icc (0 : ℝ) 1)) x = min x 1 := by
  have e : Iic x ∩ Icc 0 1 = Icc 0 (min x 1) := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
    tauto
  rw [lsCdf, measureReal_restrict_apply measurableSet_Iic, e,
    Real.volume_real_Icc_of_le (le_min hx zero_le_one), sub_zero]

/-- Acemoglu, MS p. 638, **as printed** "`γ′(R) = −β(1 − H(R))/(1 − β) < 0`" fails at the top of
the support: for `H` uniform on `[0, ā] = [0, 1]` (a continuous density), `γ′(1) = 0`. The sign
holds where `H(R) < 1` (`ideaSearch_gamma_deriv_neg`), which is all that uniqueness of the root of
(16.31) needs. -/
theorem equation_16_31_gamma_printed_false {β : ℝ} :
    HasDerivAt (ideaSearch_gamma (volume.restrict (Icc (0 : ℝ) 1)) β) 0 1 := by
  have := ideaSearch_uniform_isProb
  have hsupp : ∀ᵐ a ∂(volume.restrict (Icc (0 : ℝ) 1)), a ∈ Icc 0 1 :=
    ae_restrict_mem measurableSet_Icc
  have hF : ContinuousAt (lsCdf (volume.restrict (Icc (0 : ℝ) 1))) 1 := by
    have heq : (fun x => min x 1) =ᶠ[𝓝 (1 : ℝ)] lsCdf (volume.restrict (Icc (0 : ℝ) 1)) :=
      eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun x hx =>
        (ideaSearch_uniform_cdf (le_of_lt hx)).symm
    exact (continuous_id.min continuous_const).continuousAt.congr heq
  have h := ideaSearch_gamma_deriv (β := β) hsupp zero_lt_one hF
  rwa [ideaSearch_uniform_cdf zero_le_one, min_self, sub_self, mul_zero] at h

theorem ideaSearch_R_nonneg (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 ≤ ideaSearch_R H hi hβ0 hβ1 := by
  rw [equation_16_31 hi hβ0 hβ1]
  exact mul_nonneg (div_nonneg hβ0.le (sub_pos.2 hβ1).le)
    (integral_nonneg fun _ => le_max_right _ _)

/-- `R(1 − β) = β ∫ (a − R)⁺ dH`, the form of (16.31) used for comparative statics. -/
theorem ideaSearch_R_mul (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ideaSearch_R H hi hβ0 hβ1 * (1 - β) =
      β * ∫ x, max (x - ideaSearch_R H hi hβ0 hβ1) 0 ∂H := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  conv_lhs => rw [equation_16_31 hi hβ0 hβ1]
  field_simp

theorem ideaSearch_posPart_antitone (hi : Integrable id H) {r s : ℝ} (hrs : r ≤ s) :
    ∫ x, max (x - s) 0 ∂H ≤ ∫ x, max (x - r) 0 ∂H :=
  integral_mono (mc_integrable_posPart hi s) (mc_integrable_posPart hi r) fun _ =>
    max_le_max (by linarith) le_rfl

/-- Acemoglu, MS p. 639: a more patient entrepreneur has a (weakly) higher cutoff. -/
theorem ideaSearch_R_mono_beta (hi : Integrable id H) {β₁ β₂ : ℝ} (h₁0 : 0 < β₁) (h₁1 : β₁ < 1)
    (h₂0 : 0 < β₂) (h₂1 : β₂ < 1) (hβ : β₁ ≤ β₂) :
    ideaSearch_R H hi h₁0 h₁1 ≤ ideaSearch_R H hi h₂0 h₂1 := by
  set R₁ := ideaSearch_R H hi h₁0 h₁1
  set R₂ := ideaSearch_R H hi h₂0 h₂1
  have e₁ := ideaSearch_R_mul hi h₁0 h₁1
  have e₂ := ideaSearch_R_mul hi h₂0 h₂1
  have hR₂ := ideaSearch_R_nonneg hi h₂0 h₂1
  by_contra hlt
  have hlt : R₂ < R₁ := not_le.1 hlt
  have hJ := ideaSearch_posPart_antitone hi hlt.le
  have hJ0 : 0 ≤ ∫ x, max (x - R₁) 0 ∂H := integral_nonneg fun _ => le_max_right _ _
  nlinarith [mul_le_mul_of_nonneg_left hJ h₂0.le, mul_le_mul_of_nonneg_right hβ hJ0]

/-- Acemoglu, MS p. 639: the cutoff is strictly increasing in `β` when `H` is not concentrated at
`0` (`∫ a dH > 0`). -/
theorem ideaSearch_R_strictMono_beta (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar) (hi : Integrable id H)
    (hmean : 0 < ∫ x, x ∂H) {β₁ β₂ : ℝ} (h₁0 : 0 < β₁) (h₁1 : β₁ < 1) (h₂0 : 0 < β₂)
    (h₂1 : β₂ < 1) (hβ : β₁ < β₂) :
    ideaSearch_R H hi h₁0 h₁1 < ideaSearch_R H hi h₂0 h₂1 := by
  set R₁ := ideaSearch_R H hi h₁0 h₁1
  set R₂ := ideaSearch_R H hi h₂0 h₂1
  have e₁ := ideaSearch_R_mul hi h₁0 h₁1
  have e₂ := ideaSearch_R_mul hi h₂0 h₂1
  have hR₂ := ideaSearch_R_nonneg hi h₂0 h₂1
  have hR₁ : 0 < R₁ := by
    rcases (ideaSearch_R_nonneg hi h₁0 h₁1).lt_or_eq with h | h
    · exact h
    · exfalso
      have h' : R₁ = 0 := h.symm
      have h0 : ∫ x, max (x - R₁) 0 ∂H = ∫ x, x ∂H := by
        rw [h']
        refine integral_congr_ae ?_
        filter_upwards [hsupp] with x hx
        simp [hx.1]
      rw [h0, ← h, zero_mul] at e₁
      nlinarith
  by_contra hle
  have hle : R₂ ≤ R₁ := not_lt.1 hle
  have hJ := ideaSearch_posPart_antitone hi hle
  have hJ0 : 0 ≤ ∫ x, max (x - R₁) 0 ∂H := integral_nonneg fun _ => le_max_right _ _
  nlinarith [mul_le_mul_of_nonneg_left hJ h₂0.le, mul_le_mul_of_nonneg_right hβ.le hJ0]

/-- Acemoglu, MS p. 639: the strict increase in `β` needs a nondegenerate `H`; for `H = δ₀` the
cutoff is `0` for every `β`. -/
theorem ideaSearch_R_dirac_zero (hi : Integrable id (Measure.dirac (0 : ℝ))) (hβ0 : 0 < β)
    (hβ1 : β < 1) : ideaSearch_R (Measure.dirac 0) hi hβ0 hβ1 = 0 := by
  have h := equation_16_31 hi hβ0 hβ1
  have h0 := ideaSearch_R_nonneg hi hβ0 hβ1
  rw [integral_dirac, zero_sub, max_eq_right (by linarith), mul_zero] at h
  exact h

end SearchForIdeas

end Acemoglu.StochasticDynamicProgramming

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Search for ideas with recall and quitting (Acemoglu, Exercise 16.11)

In Exercise 16.11 the entrepreneur may produce with any technique found so far and may stop
producing to search again. Since producing with a technique below the best one `m` found so far
gives less today and leaves the same options tomorrow, the state is the best technique `m`, and
the Bellman equation is
`W(m) = max{m + βW(m), β∫W(max{m, a′}) dH(a′)}` (produce now and keep the option, or search).
`ideaSearch_recallT` is this operator on `C([0, ā])`.

* `exercise_16_11_contraction`: Blackwell's conditions make it a contraction of modulus `β`.
* `exercise_16_11_3`: its unique fixed point is the text's `V(m) = max{m, R}/(1 − β)`, so the
  problem with recall and quitting has the same value as the text's formulation (16.26).
* `exercise_16_11_1`: a technique `a′ < R` (one the entrepreneur turned down) is never worth
  producing with later: `a′ + βW(m) < W(m)` in every state `m ≥ a′`; `exercise_16_11_1_tie`:
  at `a′ = R` rejecting and accepting are both optimal, so "never" holds only up to ties.
* `exercise_16_11_2`: once producing with `m ≥ R`, continuing attains `W(m)`, and for `m > R`
  quitting to search is strictly worse.
* `exercise_16_11_4`: with income `b` while searching, `V(a) = max{a/(1 − β), b + β∫V dH}`,
  `R − b = β/(1 − β)∫(a − R)⁺ dH`, and `R` is strictly increasing in `b` (Ljungqvist–Sargent
  McCall results, reused).
-/

namespace Acemoglu.StochasticDynamicProgramming

open MeasureTheory Set Filter Topology BoundedContinuousFunction
open Acemoglu.DynamicProgramming (definition_6_1 theorem_6_7 theorem_6_9_continuous)
open LS.SearchUnemployment (mcVal eq_6_3_1 eq_6_3_3 mc_bellman_unique mc_wstar_strictMono
  mc_integrable_posPart)
open SargentStachurski.AdditionalApplications (wstar)

section SearchIdeasRecall

variable {H : Measure ℝ} [IsProbabilityMeasure H] {abar β : ℝ}

/-- The value of searching from best technique `m`: `∫ W(max{m, a′}) dH(a′)`. -/
noncomputable def ideaSearch_recallEV (H : Measure ℝ) (hā : 0 ≤ abar) (W : Icc 0 abar →ᵇ ℝ)
    (m : Icc 0 abar) : ℝ :=
  ∫ x, W (projIcc 0 abar hā (max m.1 x)) ∂H

theorem ideaSearch_recall_integrable (hā : 0 ≤ abar) (W : Icc 0 abar →ᵇ ℝ) (m : Icc 0 abar) :
    Integrable (fun x => W (projIcc 0 abar hā (max m.1 x))) H :=
  (W.compContinuous ⟨fun x => projIcc 0 abar hā (max m.1 x),
    continuous_projIcc.comp (continuous_const.max continuous_id)⟩).integrable H

theorem ideaSearch_recallEV_continuous (hā : 0 ≤ abar) (W : Icc 0 abar →ᵇ ℝ) :
    Continuous (ideaSearch_recallEV H hā W) := by
  refine continuous_of_dominated (bound := fun _ => ‖W‖) (fun m => ?_) (fun m => ?_)
    (integrable_const _) (Eventually.of_forall fun x => ?_)
  · exact (W.continuous.comp (continuous_projIcc.comp
      (continuous_const.max continuous_id))).aestronglyMeasurable
  · exact Eventually.of_forall fun x => W.norm_coe_le_norm _
  · exact W.continuous.comp
      (continuous_projIcc.comp (continuous_subtype_val.max continuous_const))

/-- Exercise 16.11, MS p. 642: the Bellman operator with recall and quitting,
`TW(m) = max{m + βW(m), β∫W(max{m, a′}) dH}`. -/
noncomputable def ideaSearch_recallT (H : Measure ℝ) [IsProbabilityMeasure H] (hā : 0 ≤ abar)
    (β : ℝ) (W : Icc 0 abar →ᵇ ℝ) : Icc 0 abar →ᵇ ℝ :=
  mkOfCompact ⟨fun m => max (m.1 + β * W m) (β * ideaSearch_recallEV H hā W m),
    (continuous_subtype_val.add (continuous_const.mul W.continuous)).max
      (continuous_const.mul (ideaSearch_recallEV_continuous hā W))⟩

theorem ideaSearch_recallT_apply (hā : 0 ≤ abar) (W : Icc 0 abar →ᵇ ℝ) (m : Icc 0 abar) :
    ideaSearch_recallT H hā β W m = max (m.1 + β * W m) (β * ideaSearch_recallEV H hā W m) :=
  rfl

theorem ideaSearch_recallEV_add_const (hā : 0 ≤ abar) (W : Icc 0 abar →ᵇ ℝ) (c : ℝ)
    (m : Icc 0 abar) :
    ideaSearch_recallEV H hā (W + const _ c) m = ideaSearch_recallEV H hā W m + c := by
  unfold ideaSearch_recallEV
  simp only [coe_add, Pi.add_apply, const_apply]
  rw [integral_add (ideaSearch_recall_integrable hā W m) (integrable_const c), integral_const]
  simp

/-- Exercise 16.11: Blackwell's conditions hold, so the operator with recall and quitting is a
contraction of modulus `β` on `C([0, ā])` (Theorem 6.9). -/
theorem exercise_16_11_contraction (hā : 0 ≤ abar) (hβ0 : 0 < β) (hβ1 : β < 1) :
    definition_6_1 (ideaSearch_recallT H hā β) β := by
  refine theorem_6_9_continuous hβ0 hβ1 (fun f g hfg m => ?_) (fun f c hc m => ?_)
  · exact max_le_max (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hfg m) hβ0.le))
      (mul_le_mul_of_nonneg_left (integral_mono (ideaSearch_recall_integrable hā f m)
        (ideaSearch_recall_integrable hā g m) fun _ => hfg _) hβ0.le)
  · change max _ _ ≤ max _ _ + β * c
    rw [ideaSearch_recallEV_add_const]
    simp only [coe_add, Pi.add_apply, const_apply]
    rw [mul_add, mul_add, ← add_assoc, max_add_add_right]

/-- With `M = max{m, R}`: `∫ V(max{m, a′}) dH(a′) = (M + ∫ (a′ − M)⁺ dH)/(1 − β)`. -/
theorem ideaSearch_recallEV_V (hā : 0 ≤ abar) (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) (m : Icc 0 abar) :
    ideaSearch_recallEV H hā (ideaSearch_V H abar hi hβ0 hβ1) m =
      (max m.1 (ideaSearch_R H hi hβ0 hβ1) +
        ∫ x, max (x - max m.1 (ideaSearch_R H hi hβ0 hβ1)) 0 ∂H) / (1 - β) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  set M := max m.1 (ideaSearch_R H hi hβ0 hβ1)
  have hpt : ∀ x : ℝ, max x M = M + max (x - M) 0 := fun x => by
    rcases le_total x M with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_left (by linarith)]
      ring
  have hae : ideaSearch_recallEV H hā (ideaSearch_V H abar hi hβ0 hβ1) m =
      ∫ x, (M + max (x - M) 0) / (1 - β) ∂H := by
    refine integral_congr_ae ?_
    filter_upwards [hsupp] with x hx
    have hmx : max m.1 x ∈ Icc 0 abar := ⟨le_max_of_le_right hx.1, max_le m.2.2 hx.2⟩
    rw [projIcc_of_mem hā hmx, ideaSearch_V_apply, max_div_div_right hp.le, ← hpt]
    congr 1
    simp only [M]
    ac_rfl
  rw [hae, integral_div, integral_add (integrable_const _) (mc_integrable_posPart hi M),
    integral_const]
  simp

theorem ideaSearch_V_eq_max (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1)
    (m : Icc 0 abar) :
    ideaSearch_V H abar hi hβ0 hβ1 m = max m.1 (ideaSearch_R H hi hβ0 hβ1) / (1 - β) := by
  rw [ideaSearch_V_apply, max_div_div_right (sub_pos.2 hβ1).le]

/-- `β ∫ (a − M)⁺ dH ≤ (1 − β)M` for `M ≥ R`, with equality at `M = R` ((16.31)). -/
theorem ideaSearch_posPart_le (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) {M : ℝ}
    (hM : ideaSearch_R H hi hβ0 hβ1 ≤ M) :
    β * ∫ x, max (x - M) 0 ∂H ≤ (1 - β) * ideaSearch_R H hi hβ0 hβ1 := by
  have e := ideaSearch_R_mul hi hβ0 hβ1
  have := mul_le_mul_of_nonneg_left (ideaSearch_posPart_antitone hi hM) hβ0.le
  linarith

/-- Exercise 16.11(3), MS p. 642: the problem with recall and quitting has the unique solution
`W(m) = max{m, R}/(1 − β)` in `C([0, ā])`, the text's value function; so the formulation
(16.26) loses no generality. -/
theorem exercise_16_11_3 (hā : 0 ≤ abar) (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ideaSearch_recallT H hā β (ideaSearch_V H abar hi hβ0 hβ1) = ideaSearch_V H abar hi hβ0 hβ1 ∧
      ∀ W, ideaSearch_recallT H hā β W = W → W = ideaSearch_V H abar hi hβ0 hβ1 := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hR0 := ideaSearch_R_nonneg hi hβ0 hβ1
  have hfix : ideaSearch_recallT H hā β (ideaSearch_V H abar hi hβ0 hβ1) =
      ideaSearch_V H abar hi hβ0 hβ1 := by
    ext m
    rw [ideaSearch_recallT_apply, ideaSearch_recallEV_V hā hsupp, ideaSearch_V_eq_max]
    set R := ideaSearch_R H hi hβ0 hβ1
    rcases le_total R m.1 with hm | hm
    · rw [max_eq_left hm]
      have hJ := ideaSearch_posPart_le hi hβ0 hβ1 hm
      have e1 : m.1 + β * (m.1 / (1 - β)) = m.1 / (1 - β) := by
        field_simp
        ring
      rw [e1]
      refine max_eq_left ?_
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hp]
      nlinarith
    · rw [max_eq_right hm]
      have e := ideaSearch_R_mul hi hβ0 hβ1
      have e2 : β * ((R + ∫ x, max (x - R) 0 ∂H) / (1 - β)) = R / (1 - β) := by
        rw [eq_div_iff hp.ne']
        field_simp
        linarith
      rw [e2]
      refine max_eq_right ?_
      rw [le_div_iff₀ hp]
      field_simp
      nlinarith
  refine ⟨hfix, fun W hW => ?_⟩
  obtain ⟨V, -, hV⟩ := theorem_6_7 (exercise_16_11_contraction (H := H) hā hβ0 hβ1)
  exact (hV W hW).trans (hV _ hfix).symm

/-- Exercise 16.11(1), MS p. 642: a turned-down technique `a′ < R` is never used later; in every
state `m ≥ a′`, producing with `a′` (value `a′ + βW(m)`) is strictly worse than `W(m)`. -/
theorem exercise_16_11_1 (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) {a' : ℝ}
    (ha' : a' < ideaSearch_R H hi hβ0 hβ1) (m : Icc 0 abar) :
    a' + β * ideaSearch_V H abar hi hβ0 hβ1 m < ideaSearch_V H abar hi hβ0 hβ1 m := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  rw [ideaSearch_V_eq_max]
  have : a' < max m.1 (ideaSearch_R H hi hβ0 hβ1) := lt_max_of_lt_right ha'
  rw [← sub_pos]
  have e : max m.1 (ideaSearch_R H hi hβ0 hβ1) / (1 - β) -
      (a' + β * (max m.1 (ideaSearch_R H hi hβ0 hβ1) / (1 - β))) =
      max m.1 (ideaSearch_R H hi hβ0 hβ1) - a' := by
    field_simp
    ring
  rw [e]
  linarith

/-- Exercise 16.11(1) at a tie: at `a′ = m = R` both rejecting (searching) and producing attain
`W(R)`, so a technique turned down at `R` may be accepted later; "never" holds up to ties. -/
theorem exercise_16_11_1_tie (hā : 0 ≤ abar) (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) (m : Icc 0 abar)
    (hm : m.1 = ideaSearch_R H hi hβ0 hβ1) :
    m.1 + β * ideaSearch_V H abar hi hβ0 hβ1 m = ideaSearch_V H abar hi hβ0 hβ1 m ∧
      β * ideaSearch_recallEV H hā (ideaSearch_V H abar hi hβ0 hβ1) m =
        ideaSearch_V H abar hi hβ0 hβ1 m := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have e := ideaSearch_R_mul hi hβ0 hβ1
  rw [ideaSearch_recallEV_V hā hsupp, ideaSearch_V_eq_max, hm, max_self]
  constructor
  · field_simp
    ring
  · rw [eq_div_iff hp.ne']
    field_simp
    linarith

/-- Exercise 16.11(2), MS p. 642: a technique `m ≥ R` in use is kept: producing again attains
`W(m)`, and for `m > R` stopping to search is strictly worse. -/
theorem exercise_16_11_2 (hā : 0 ≤ abar) (hsupp : ∀ᵐ a ∂H, a ∈ Icc 0 abar)
    (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) (m : Icc 0 abar)
    (hm : ideaSearch_R H hi hβ0 hβ1 ≤ m.1) :
    m.1 + β * ideaSearch_V H abar hi hβ0 hβ1 m = ideaSearch_V H abar hi hβ0 hβ1 m ∧
      (ideaSearch_R H hi hβ0 hβ1 < m.1 →
        β * ideaSearch_recallEV H hā (ideaSearch_V H abar hi hβ0 hβ1) m <
          ideaSearch_V H abar hi hβ0 hβ1 m) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  rw [ideaSearch_recallEV_V hā hsupp, ideaSearch_V_eq_max, max_eq_left hm]
  refine ⟨by field_simp; ring, fun hlt => ?_⟩
  have hJ := ideaSearch_posPart_le hi hβ0 hβ1 hm
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hp]
  nlinarith

/-- Exercise 16.11(4), MS p. 642: with income `b` while searching, the Bellman equation is
`V(a) = max{a/(1 − β), b + β∫V dH}` (solved by `V = max{a/(1 − β), R/(1 − β)}` with `R` the
reservation level, its only solution), `R − b = β/(1 − β)∫(a − R)⁺ dH`, and `R` is strictly
increasing in `b`. -/
theorem exercise_16_11_4 (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∀ b a, mcVal H hi b hβ0.le hβ1 a =
      max (a / (1 - β)) (b + β * ∫ x, mcVal H hi b hβ0.le hβ1 x ∂H)) ∧
    (∀ b (v : ℝ → ℝ), (∀ a, v a = max (a / (1 - β)) (b + β * ∫ x, v x ∂H)) →
      v = mcVal H hi b hβ0.le hβ1) ∧
    (∀ b, wstar H hi b hβ0.le hβ1 - b =
      β / (1 - β) * ∫ x, max (x - wstar H hi b hβ0.le hβ1) 0 ∂H) ∧
    StrictMono fun b => wstar H hi b hβ0.le hβ1 :=
  ⟨fun b a => eq_6_3_1 hi b hβ0.le hβ1 a, fun b _ hv => mc_bellman_unique hi b hβ0.le hβ1 hv,
    fun b => eq_6_3_3 hi b hβ0.le hβ1, mc_wstar_strictMono hi hβ0.le hβ1⟩

/-- With `b = 0`, Exercise 16.11(4)'s reservation level is the text's cutoff `R`. -/
theorem exercise_16_11_4_zero (hi : Integrable id H) (hβ0 : 0 < β) (hβ1 : β < 1) :
    wstar H hi 0 hβ0.le hβ1 = ideaSearch_R H hi hβ0 hβ1 := rfl

end SearchIdeasRecall

end Acemoglu.StochasticDynamicProgramming

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The McCall search model (Acemoglu, Exercise 16.12)

An unemployed worker samples wages from a stationary distribution `H` (a probability measure on
`ℝ` with integrable mean), receives `b` while unemployed (the exercise has `b = 0`), and
maximises the expected discounted income. The results are Ljungqvist–Sargent's McCall theorems
(`LSSearchUnemployment`), restated in the exercise's terms.

* (1) `exercise_16_12_1`: `V(w) = max{w/(1 − β), b + β∫V dH}` is solved by `V = mcVal`, its only
  solution.
* (2) `exercise_16_12_2`: allowing the worker to quit (employed value
  `E(w) = max{w + βE(w), U}`, unemployed value `U = b + β∫max{E, U} dH`), the system has exactly
  one solution, `E = V`, `U = R/(1 − β)`; at an accepted wage `w ≥ R` working on attains `E(w)`
  (`mcCall_quit_scalar` is the pointwise step).
* (3) `exercise_16_12_3`: the reservation wage `R`: accepting `w` is optimal iff `w ≥ R`.
* (4) `exercise_16_12_4`: with rejection of offers `w ≤ R`, the probability that the first
  acceptance is the `(n + 1)`-st draw is `H(R)ⁿ(1 − H(R))`, and the expected duration of
  unemployment is `1/(1 − H(R))` (when `H(R) < 1`).
* (5) `exercise_16_12_5`: a firm with productivity `y > R` that knows workers accept exactly the
  wages `w ≥ R` earns strictly less at any wage `w ≠ R`; `exercise_16_12_5_ae`: if every offered
  wage is profit-maximising, `H`-almost every offer is `R`; `exercise_16_12_5_diamond`: if all
  offers equal one wage `w₀` that is the reservation wage, then `w₀ = b` (and `w₀ = b` is
  consistent), the Diamond paradox. The interpretation is not formalised.
-/

namespace Acemoglu.StochasticDynamicProgramming

open MeasureTheory Set
open LS.SearchUnemployment (lsCdf mcVal eq_6_3_1 eq_6_3_2 eq_6_3_3 mc_bellman_unique
  mc_eq_6_3_3_iff mc_hstar_eq wait_prob_first_accept wait_mean)
open SargentStachurski.AdditionalApplications (gfun hstar wstar hstar_unique)

section McCallSearch

variable {H : Measure ℝ} [IsProbabilityMeasure H] {β : ℝ}

/-- Acemoglu, Exercise 16.12(1), MS p. 642: the recursive form of the worker's problem (no
quitting), `V(w) = max{w/(1 − β), b + β∫V dH}`, and its uniqueness. -/
theorem exercise_16_12_1 (hi : Integrable id H) (b : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∀ w, mcVal H hi b hβ0 hβ1 w = max (w / (1 - β)) (b + β * ∫ x, mcVal H hi b hβ0 hβ1 x ∂H)) ∧
    ∀ v : ℝ → ℝ, (∀ w, v w = max (w / (1 - β)) (b + β * ∫ x, v x ∂H)) →
      v = mcVal H hi b hβ0 hβ1 :=
  ⟨eq_6_3_1 hi b hβ0 hβ1, fun _ hv => mc_bellman_unique hi b hβ0 hβ1 hv⟩

/-- The pointwise step of Exercise 16.12(2):
`E = max{w + βE, U}` (with `β < 1`) iff `E = max{w/(1 − β), U}`. -/
theorem mcCall_quit_scalar (hβ1 : β < 1) (w U E : ℝ) :
    E = max (w + β * E) U ↔ E = max (w / (1 - β)) U := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  constructor
  · intro h
    rcases le_total (w + β * E) U with hle | hle
    · rw [max_eq_right hle] at h
      subst h
      refine (max_eq_right ?_).symm
      rw [div_le_iff₀ hp]
      linarith
    · rw [max_eq_left hle] at h
      have hE : E = w / (1 - β) := by
        rw [eq_div_iff hp.ne']
        linarith
      rw [← hE]
      exact (max_eq_left (by linarith)).symm
  · intro h
    rcases le_total (w / (1 - β)) U with hle | hle
    · rw [max_eq_right hle] at h
      subst h
      refine (max_eq_right ?_).symm
      rw [div_le_iff₀ hp] at hle
      nlinarith
    · rw [max_eq_left hle] at h
      subst h
      have e : w + β * (w / (1 - β)) = w / (1 - β) := by
        field_simp
        ring
      rw [e, max_eq_left hle]

/-- Acemoglu, Exercise 16.12(2), MS p. 642: the worker never quits. With quitting allowed, the
employed value `E` and unemployed value `U` solve `E(w) = max{w + βE(w), U}` and
`U = b + β∫max{E, U} dH`; the no-quit values `E = V`, `U = R/(1 − β)` solve this system, it is
the only solution, and at any wage `w ≥ R` working on attains `E(w)`. -/
theorem exercise_16_12_2 (hi : Integrable id H) (b : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ((∀ w, mcVal H hi b hβ0 hβ1 w = max (w + β * mcVal H hi b hβ0 hβ1 w) (hstar H hi b hβ0 hβ1)) ∧
      hstar H hi b hβ0 hβ1 =
        b + β * ∫ x, max (mcVal H hi b hβ0 hβ1 x) (hstar H hi b hβ0 hβ1) ∂H) ∧
    (∀ (E : ℝ → ℝ) (U : ℝ), (∀ w, E w = max (w + β * E w) U) →
      U = b + β * ∫ x, max (E x) U ∂H → E = mcVal H hi b hβ0 hβ1 ∧ U = hstar H hi b hβ0 hβ1) ∧
    ∀ w, wstar H hi b hβ0 hβ1 ≤ w → w + β * mcVal H hi b hβ0 hβ1 w = mcVal H hi b hβ0 hβ1 w := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hmaxU : ∀ x, max (mcVal H hi b hβ0 hβ1 x) (hstar H hi b hβ0 hβ1) = mcVal H hi b hβ0 hβ1 x :=
    fun x => max_eq_left (le_max_right _ _)
  refine ⟨⟨fun w => (mcCall_quit_scalar hβ1 w _ _).2 rfl, ?_⟩, fun E U hE hU => ?_,
    fun w hw => ?_⟩
  · simp_rw [hmaxU]
    exact mc_hstar_eq hi b hβ0 hβ1
  · have hE' : ∀ w, E w = max (w / (1 - β)) U := fun w => (mcCall_quit_scalar hβ1 w U _).1
      (hE w)
    have hmax : ∀ x, max (E x) U = max (x / (1 - β)) U := fun x => by
      rw [hE' x, max_assoc, max_self]
    have hfix : gfun H id b β U = U := by
      rw [gfun]
      simp_rw [hmax] at hU
      exact hU.symm
    have hUs := hstar_unique H hi b hβ0 hβ1 hfix
    refine ⟨funext fun w => ?_, hUs⟩
    rw [hE', hUs]
    rfl
  · have := (eq_6_3_2 hi b hβ0 hβ1).2 w hw
    rw [this]
    field_simp
    ring

/-- Acemoglu, Exercise 16.12(3), MS p. 642: the worker uses the reservation wage `R`: accepting
`w` is optimal (`w/(1 − β) ≥ U`) iff `w ≥ R`, and `V` is flat below `R`, linear above. -/
theorem exercise_16_12_3 (hi : Integrable id H) (b : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∀ w, hstar H hi b hβ0 hβ1 ≤ w / (1 - β) ↔ wstar H hi b hβ0 hβ1 ≤ w) ∧
    (∀ w ≤ wstar H hi b hβ0 hβ1, mcVal H hi b hβ0 hβ1 w = wstar H hi b hβ0 hβ1 / (1 - β)) ∧
    ∀ w ≥ wstar H hi b hβ0 hβ1, mcVal H hi b hβ0 hβ1 w = w / (1 - β) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hw : hstar H hi b hβ0 hβ1 = wstar H hi b hβ0 hβ1 / (1 - β) := by
    rw [wstar, mul_div_cancel_left₀ _ hp.ne']
  refine ⟨fun w => ?_, fun w h => ((eq_6_3_2 hi b hβ0 hβ1).1 w h).1, (eq_6_3_2 hi b hβ0 hβ1).2⟩
  rw [hw, div_le_div_iff_of_pos_right hp]

/-- Acemoglu, Exercise 16.12(4), MS p. 642: rejecting offers `w ≤ R`, the probability that the
first acceptance comes at draw `n + 1` is `H(R)ⁿ(1 − H(R))` (draws i.i.d. under the product
measure), and the expected duration of unemployment is `∑ (n + 1)H(R)ⁿ(1 − H(R)) =
1/(1 − H(R))`, provided `H(R) < 1`. -/
theorem exercise_16_12_4 (hi : Integrable id H) (b : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hlt : lsCdf H (wstar H hi b hβ0 hβ1) < 1) :
    (∀ n : ℕ, (Measure.infinitePi fun _ : ℕ => H).real
      ((↑(Finset.range (n + 1)) : Set ℕ).pi fun i => if i < n then Iic (wstar H hi b hβ0 hβ1)
        else Ioi (wstar H hi b hβ0 hβ1)) =
      lsCdf H (wstar H hi b hβ0 hβ1) ^ n * (1 - lsCdf H (wstar H hi b hβ0 hβ1))) ∧
    HasSum (fun n : ℕ => ((n : ℝ) + 1) *
      (lsCdf H (wstar H hi b hβ0 hβ1) ^ n * (1 - lsCdf H (wstar H hi b hβ0 hβ1))))
      (1 - lsCdf H (wstar H hi b hβ0 hβ1))⁻¹ := by
  refine ⟨fun n => wait_prob_first_accept H _ n, ?_⟩
  have := wait_mean (LS.SearchUnemployment.lsCdf_nonneg H (wstar H hi b hβ0 hβ1)) hlt
  simp_rw [mul_comm (lsCdf H (wstar H hi b hβ0 hβ1) ^ _)]
  exact this

/-- The profit of a firm with productivity `y` offering `w` when workers accept exactly the
wages `w ≥ R`. -/
noncomputable def mcCall_profit (R y w : ℝ) : ℝ := if R ≤ w then y - w else 0

/-- Acemoglu, Exercise 16.12(5), MS p. 643: for `y > R`, every wage `w ≠ R` earns strictly less
than `R`. -/
theorem exercise_16_12_5 {R y : ℝ} (hy : R < y) {w : ℝ} (hw : w ≠ R) :
    mcCall_profit R y w < mcCall_profit R y R := by
  have hR : mcCall_profit R y R = y - R := by simp [mcCall_profit]
  rw [hR]
  unfold mcCall_profit
  split_ifs with h
  · exact sub_lt_sub_left (lt_of_le_of_ne h (Ne.symm hw)) y
  · linarith

omit [IsProbabilityMeasure H] in
/-- Acemoglu, Exercise 16.12(5): if `H`-almost every offered wage is profit-maximising (for firms
with productivity `y > R`), then `H`-almost every offer equals `R`. -/
theorem exercise_16_12_5_ae {R y : ℝ} (hy : R < y)
    (hmax : ∀ᵐ w ∂H, ∀ w', mcCall_profit R y w' ≤ mcCall_profit R y w) : ∀ᵐ w ∂H, w = R := by
  filter_upwards [hmax] with w hw
  by_contra hne
  exact absurd (hw R) (not_le.2 (exercise_16_12_5 hy hne))

/-- A point mass has an integrable mean. -/
theorem mcCall_integrable_dirac {w₀ : ℝ} (h0 : 0 ≤ w₀) : Integrable id (Measure.dirac w₀) :=
  ideaSearch_integrable_id (abar := w₀) ((ae_dirac_iff measurableSet_Icc).2 ⟨h0, le_rfl⟩)

/-- Acemoglu, Exercise 16.12(5) (the Diamond paradox): if every firm offers the same wage `w₀`
and `w₀` is the workers' reservation wage, then `w₀ = b`; conversely `w₀ = b` is the reservation
wage of the point mass at `b`. -/
theorem exercise_16_12_5_diamond (hβ0 : 0 ≤ β) (hβ1 : β < 1) (b w₀ : ℝ)
    (hi : Integrable id (Measure.dirac w₀)) :
    (wstar (Measure.dirac w₀) hi b hβ0 hβ1 = w₀ → w₀ = b) ∧
      (w₀ = b → wstar (Measure.dirac w₀) hi b hβ0 hβ1 = w₀) := by
  have hroot : w₀ - b = β / (1 - β) * ∫ x, max (x - w₀) 0 ∂(Measure.dirac w₀) ↔ w₀ = b := by
    rw [integral_dirac, sub_self, max_self, mul_zero, sub_eq_zero]
  constructor
  · intro h
    have := eq_6_3_3 hi b hβ0 hβ1
    rw [h] at this
    exact hroot.1 this
  · intro h
    exact ((mc_eq_6_3_3_iff hi b hβ0 hβ1 w₀).1 (hroot.2 h)).symm

end McCallSearch

end Acemoglu.StochasticDynamicProgramming

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The Lucas tree on a finite Markov chain (Acemoglu, Exercise 16.13)

The dividend `z` follows a Markov chain on a finite set `ι` (values `z i`, transition `Q i j`,
nonnegative with rows summing to one); a tree costs `p i` in state `i`.

* (1) `exercise_16_13_1`: selling `x − y` trees and consuming at most dividends plus sales is the
  flow budget `c + p y ≤ (z + p)x`.
* (2) `exercise_16_13_2`: with `p > 0`, `c ≥ 0` and `y ≥ 0` (at equality in the budget) iff
  `y ∈ [0, (z + p)x/p]`, the choice set of the recursive form.
* (4) The stochastic Euler equation `p(z)u′(c) = βE[(z′ + p(z′))u′(c′) | z]`
  (`exercise_16_13_4`), from the first-order condition (`lucasTree_foc`) and the envelope
  condition `V_x = (z + p)u′(c)` (`lucasTree_envelope`), each proved from a value function that
  bounds every feasible choice and is attained at the policy, differentiable at the points used;
  `exercise_16_13_4_instance`: a concrete case (linear utility, `V(x) = 2x`) satisfying them all.
* (5) `exercise_16_13_5`: with the budget at equality and `p > 0`, the tree market clears
  (`x = y = 1`) iff the goods market clears (`c = z`) given `x = 1`.
* (6) `exercise_16_13_6`: the equilibrium price system
  `p(zᵢ)u′(zᵢ) = β∑ⱼ Qᵢⱼ u′(zⱼ)(zⱼ + p(zⱼ))` has exactly one solution, and it is nonnegative; in
  the i.i.d. case `p(zᵢ) = βE[u′(z)z]/((1 − β)u′(zᵢ))` (`lucasTree_price_iid`). The linear map
  `q ↦ βQ(u′z + q)` is a contraction of modulus `β` in the sup norm (`lucasTree_markov_dist`,
  `lucasTree_contracting`).

Not formalised: (3), the existence, monotonicity, concavity and differentiability of `V` from
Theorems 16.3–16.6. Those results assume a compact state space and a bounded return, while here
the holdings `x` range over `[0, ∞)`.
-/

namespace Acemoglu.StochasticDynamicProgramming

open Filter Topology

section LucasTree

variable {ι : Type*} [Fintype ι]

/-- Acemoglu, Exercise 16.13(1), MS p. 643: consuming at most the dividends `zx` plus the
proceeds `p(x − y)` of selling `x − y` trees is the flow budget `c + py ≤ (z + p)x`. -/
theorem exercise_16_13_1 (c p z x y : ℝ) : c ≤ z * x + p * (x - y) ↔ c + p * y ≤ (z + p) * x := by
  constructor <;> intro h <;> linarith

/-- Acemoglu, Exercise 16.13(2), MS p. 643: with the budget at equality,
`c = (z + p)x − py`, the constraints `c ≥ 0`, `y ≥ 0` are `y ∈ [0, (z + p)x/p]`. -/
theorem exercise_16_13_2 {p : ℝ} (hp : 0 < p) (z x y : ℝ) :
    (0 ≤ y ∧ 0 ≤ (z + p) * x - p * y) ↔ y ∈ Set.Icc 0 ((z + p) * x / p) := by
  rw [Set.mem_Icc, le_div_iff₀ hp]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- The envelope condition of Exercise 16.13(3)–(4): if `V(x′) ≥ u((z + p)x′ − py) + K` for every
`x′` at which `y` is feasible, with equality at `x` where consumption is positive, then
`V′(x) = (z + p)u′(c)`. -/
theorem lucasTree_envelope {u V : ℝ → ℝ} {z p x y K du Vx : ℝ}
    (hc : 0 < (z + p) * x - p * y) (hu : HasDerivAt u du ((z + p) * x - p * y))
    (hV : HasDerivAt V Vx x)
    (hge : ∀ x', 0 ≤ (z + p) * x' - p * y → u ((z + p) * x' - p * y) + K ≤ V x')
    (heq : V x = u ((z + p) * x - p * y) + K) : Vx = (z + p) * du := by
  have hW : HasDerivAt (fun x' => u ((z + p) * x' - p * y) + K) (du * (z + p)) x := by
    have hin : HasDerivAt (fun x' => (z + p) * x' - p * y) (z + p) x := by
      simpa using ((hasDerivAt_id x).const_mul (z + p)).sub_const (p * y)
    exact (hu.comp x hin).add_const K
  have hmin : IsLocalMin (fun x' => V x' - (u ((z + p) * x' - p * y) + K)) x := by
    have hcont : Continuous fun x' : ℝ => (z + p) * x' - p * y := by fun_prop
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hc)] with x' hx'
    rw [heq, sub_self]
    exact sub_nonneg.2 (hge x' hx'.le)
  have := hmin.hasDerivAt_eq_zero (hV.sub hW)
  linarith

/-- The first-order condition of Exercise 16.13(4): if `y` maximises
`u((z + p)x − py′) + G(y′)` over feasible `y′`, at an interior point (`y > 0`, `c > 0`), then
`p u′(c) = G′(y)`. -/
theorem lucasTree_foc {u G : ℝ → ℝ} {z p x y du dG M : ℝ} (hy : 0 < y)
    (hc : 0 < (z + p) * x - p * y) (hu : HasDerivAt u du ((z + p) * x - p * y))
    (hG : HasDerivAt G dG y)
    (hle : ∀ y', 0 ≤ y' → 0 ≤ (z + p) * x - p * y' → u ((z + p) * x - p * y') + G y' ≤ M)
    (heq : M = u ((z + p) * x - p * y) + G y) : p * du = dG := by
  have hin : HasDerivAt (fun y' => (z + p) * x - p * y') (-p) y := by
    simpa using ((hasDerivAt_id y).const_mul p).const_sub ((z + p) * x)
  have hF := (hu.comp y hin).add hG
  have hmax : IsLocalMax (fun y' => u ((z + p) * x - p * y') + G y') y := by
    have hcont : Continuous fun y' : ℝ => (z + p) * x - p * y' := by fun_prop
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hc), lt_mem_nhds hy] with y' h1 h2
    rw [← heq]
    exact hle y' h2.le h1.le
  have := hmax.hasDerivAt_eq_zero hF
  linarith

/-- Acemoglu, Exercise 16.13(4), MS p. 643: the stochastic Euler equation
`p(zᵢ)u′(cᵢ) = β∑ⱼ Qᵢⱼ (zⱼ + p(zⱼ))u′(c′ⱼ)`. Hypotheses: `V(·, i)` bounds the value of every
feasible choice and is attained at the policy `g`; the choices are interior; `V(·, j)` is
differentiable at the chosen holdings `y = g(x, i)` for every `j`; holdings are nonnegative. -/
theorem exercise_16_13_4 {u du : ℝ → ℝ} (hu : ∀ c, HasDerivAt u (du c) c) {β : ℝ}
    (Q : ι → ι → ℝ) (z p : ι → ℝ) (V g : ℝ → ι → ℝ) (Vx : ι → ℝ)
    (hge : ∀ i x y, 0 ≤ y → 0 ≤ (z i + p i) * x - p i * y →
      u ((z i + p i) * x - p i * y) + β * ∑ j, Q i j * V y j ≤ V x i)
    (heq : ∀ i x, V x i = u ((z i + p i) * x - p i * g x i) + β * ∑ j, Q i j * V (g x i) j)
    (hg0 : ∀ x i, 0 ≤ g x i) (i : ι) (x : ℝ) (hy : 0 < g x i)
    (hc : 0 < (z i + p i) * x - p i * g x i)
    (hc' : ∀ j, 0 < (z j + p j) * g x i - p j * g (g x i) j)
    (hV : ∀ j, HasDerivAt (fun x' => V x' j) (Vx j) (g x i)) :
    p i * du ((z i + p i) * x - p i * g x i) =
      β * ∑ j, Q i j * ((z j + p j) * du ((z j + p j) * g x i - p j * g (g x i) j)) := by
  have hG : HasDerivAt (fun y => β * ∑ j, Q i j * V y j) (β * ∑ j, Q i j * Vx j) (g x i) :=
    (HasDerivAt.fun_sum fun j _ => (hV j).const_mul (Q i j)).const_mul β
  have hfoc := lucasTree_foc hy hc (hu _) hG (hge i x) (heq i x)
  have henv : ∀ j, Vx j = (z j + p j) * du ((z j + p j) * g x i - p j * g (g x i) j) := fun j =>
    lucasTree_envelope (hc' j) (hu _) (hV j) (fun x' hx' => hge j x' _ (hg0 _ _) hx')
      (heq j (g x i))
  rw [hfoc]
  simp_rw [henv]

/-- Acemoglu, Exercise 16.13(5), MS p. 643: with the budget at equality and `p > 0`, tree-market
clearing `x = y = 1` gives goods-market clearing `c = z`, and conversely `x = 1`, `c = z` force
`y = 1`. (With a unit measure of identical households, per-capita holdings equal aggregate
holdings, so `x = 1` is the tree market clearing condition.) -/
theorem exercise_16_13_5 {c p z x y : ℝ} (hp : 0 < p) (hb : c + p * y = (z + p) * x) :
    (x = 1 ∧ y = 1 → c = z) ∧ (x = 1 → c = z → y = 1) := by
  refine ⟨fun ⟨hx, hy⟩ => ?_, fun hx hcz => ?_⟩
  · subst hx hy
    linarith
  · subst hx hcz
    have : p * y = p * 1 := by linarith
    exact mul_left_cancel₀ hp.ne' this

/-- A Markov expectation is `1`-Lipschitz in the sup distance:
`|∑ⱼ Qᵢⱼ fⱼ − ∑ⱼ Qᵢⱼ gⱼ| ≤ ‖f − g‖`. -/
theorem lucasTree_markov_dist {Q : ι → ι → ℝ} (hQ0 : ∀ i j, 0 ≤ Q i j)
    (hQ1 : ∀ i, ∑ j, Q i j = 1) (f g : ι → ℝ) (i : ι) :
    |∑ j, Q i j * f j - ∑ j, Q i j * g j| ≤ dist f g := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ j, (Q i j * f j - Q i j * g j)| ≤ ∑ j, |Q i j * f j - Q i j * g j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, Q i j * dist (f j) (g j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (hQ0 i j), Real.dist_eq]
    _ ≤ ∑ j, Q i j * dist f g :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (dist_le_pi_dist f g j) (hQ0 i j)
    _ = dist f g := by rw [← Finset.sum_mul, hQ1, one_mul]

/-- The map `q ↦ βQ(u′z + q)` of the price system, in the variables `qᵢ = p(zᵢ)u′(zᵢ)`. -/
noncomputable def lucasTree_priceMap (Q : ι → ι → ℝ) (β : ℝ) (d z : ι → ℝ) (q : ι → ℝ) :
    ι → ℝ :=
  fun i => β * ∑ j, Q i j * (d j * z j + q j)

/-- The price map is a contraction of modulus `β` in the sup distance. -/
theorem lucasTree_contracting {Q : ι → ι → ℝ} (hQ0 : ∀ i j, 0 ≤ Q i j)
    (hQ1 : ∀ i, ∑ j, Q i j = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (d z : ι → ℝ) :
    ContractingWith (Real.toNNReal β) (lucasTree_priceMap Q β d z) := by
  refine ⟨Real.toNNReal_lt_one.2 hβ1, LipschitzWith.of_dist_le' fun q q' => ?_⟩
  refine (dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)).2 fun i => ?_
  have h := lucasTree_markov_dist hQ0 hQ1 (fun j => d j * z j + q j) (fun j => d j * z j + q' j) i
  have hd : dist (fun j => d j * z j + q j) (fun j => d j * z j + q' j) = dist q q' :=
    dist_add_left (fun j => d j * z j) q q'
  rw [hd] at h
  rw [Real.dist_eq, lucasTree_priceMap, lucasTree_priceMap, ← mul_sub, abs_mul, abs_of_nonneg hβ0]
  exact mul_le_mul_of_nonneg_left h hβ0

/-- A solution `p` of the price system gives the fixed point `qᵢ = p(zᵢ)u′(zᵢ)`. -/
theorem lucasTree_price_iff {Q : ι → ι → ℝ} {β : ℝ} {d z p : ι → ℝ} :
    (∀ i, p i * d i = β * ∑ j, Q i j * (d j * (z j + p j))) ↔
      lucasTree_priceMap Q β d z (fun i => p i * d i) = fun i => p i * d i := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [lucasTree_priceMap, eq_comm]
  have : ∀ j, d j * (z j + p j) = d j * z j + p j * d j := fun j => by ring
  simp_rw [this]

/-- Acemoglu, Exercise 16.13(6), MS p. 643: under market clearing (`c = z`) the Euler equation
gives the price system `p(zᵢ)u′(zᵢ) = β∑ⱼ Qᵢⱼ u′(zⱼ)(zⱼ + p(zⱼ))`, a finite linear system with
exactly one solution when `u′ > 0`; the solution is nonnegative when `z ≥ 0`. -/
theorem exercise_16_13_6 {Q : ι → ι → ℝ} (hQ0 : ∀ i j, 0 ≤ Q i j) (hQ1 : ∀ i, ∑ j, Q i j = 1)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (du : ℝ → ℝ) (z : ι → ℝ) (hd : ∀ i, 0 < du (z i)) :
    (∃! p : ι → ℝ, ∀ i, p i * du (z i) = β * ∑ j, Q i j * (du (z j) * (z j + p j))) ∧
    ∀ p : ι → ℝ, (∀ i, p i * du (z i) = β * ∑ j, Q i j * (du (z j) * (z j + p j))) →
      (∀ i, 0 ≤ z i) → ∀ i, 0 ≤ p i := by
  set d : ι → ℝ := fun i => du (z i)
  have hC := lucasTree_contracting hQ0 hQ1 hβ0 hβ1 d z
  set q := ContractingWith.fixedPoint _ hC
  have hq : lucasTree_priceMap Q β d z q = q := ContractingWith.fixedPoint_isFixedPt hC
  refine ⟨⟨fun i => q i / d i, ?_, fun p hp => ?_⟩, fun p hp hz i => ?_⟩
  · refine lucasTree_price_iff.2 ?_
    have e : (fun i => q i / d i * d i) = q := funext fun i => div_mul_cancel₀ _ (hd i).ne'
    rw [e]
    exact hq
  · have hfix := lucasTree_price_iff.1 hp
    have : (fun i => p i * d i) = q := ContractingWith.fixedPoint_unique hC hfix
    funext i
    have hi : p i * d i = q i := congrFun this i
    rw [← hi]
    exact (mul_div_cancel_right₀ _ (hd i).ne').symm
  · have hfix := lucasTree_price_iff.1 hp
    set r : ι → ℝ := fun i => p i * d i
    obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ r ⟨i, Finset.mem_univ i⟩
    have hrk : r k = β * ∑ j, Q k j * (d j * z j + r j) := (congrFun hfix k).symm
    have hlow : β * r k ≤ r k := by
      have hs : ∑ j, Q k j * r k ≤ ∑ j, Q k j * (d j * z j + r j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (by nlinarith [hk j (Finset.mem_univ j), hz j, (hd j).le]) (hQ0 k j)
      rw [← Finset.sum_mul, hQ1, one_mul] at hs
      nlinarith
    have hk0 : 0 ≤ r k := by nlinarith
    have hri : 0 ≤ r i := hk0.trans (hk i (Finset.mem_univ i))
    exact nonneg_of_mul_nonneg_left hri (hd i)

/-- Exercise 16.13(6) in the i.i.d. case `Qᵢⱼ = πⱼ`: `p(zᵢ) = βE[u′(z)z]/((1 − β)u′(zᵢ))`. -/
theorem lucasTree_price_iid {π : ι → ℝ} (hπ0 : ∀ j, 0 ≤ π j) (hπ1 : ∑ j, π j = 1) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (du : ℝ → ℝ) (z : ι → ℝ) (hd : ∀ i, 0 < du (z i))
    (p : ι → ℝ) (hp : ∀ i, p i * du (z i) = β * ∑ j, π j * (du (z j) * (z j + p j))) (i : ι) :
    p i = β * (∑ j, π j * (du (z j) * z j)) / ((1 - β) * du (z i)) := by
  have hpos : 0 < 1 - β := sub_pos.2 hβ1
  set S := ∑ j, π j * (du (z j) * z j)
  set p' : ι → ℝ := fun i => β * S / ((1 - β) * du (z i))
  have hp' : ∀ i, p' i * du (z i) = β * ∑ j, π j * (du (z j) * (z j + p' j)) := fun i => by
    have e : ∀ j, p' j * du (z j) = β * S / (1 - β) := fun j => by
      simp only [p']
      field_simp [(hd j).ne']
    have e2 : ∑ j, π j * (du (z j) * (z j + p' j)) = S + β * S / (1 - β) := by
      have : ∀ j, π j * (du (z j) * (z j + p' j)) =
          π j * (du (z j) * z j) + π j * (β * S / (1 - β)) := fun j => by
        rw [← e j]
        ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hπ1, one_mul]
    rw [e, e2]
    field_simp
    ring
  obtain ⟨_, -, huniq⟩ := (exercise_16_13_6 (Q := fun _ j => π j) (fun _ j => hπ0 j)
    (fun _ => hπ1) hβ0 hβ1 du z hd).1
  have := (huniq p hp).trans (huniq p' hp').symm
  rw [this]

/-- A non-vacuous instance of the hypotheses of `exercise_16_13_4`: one state, dividend `z = 1`,
linear utility `u(c) = c`, `β = 1/2` and price `p = βz/(1 − β) = 1`. Then `V(x) = 2x` satisfies
the Bellman bound for every feasible `y` (with equality, so the policy `g(x) = |x|` attains it),
the choices at `x = 1` are interior, `V` is differentiable, and the Euler equation
`p u′(c) = β(z + p)u′(c′)`, i.e. `1 = (1/2)·2`, holds. -/
theorem exercise_16_13_4_instance :
    (∀ c : ℝ, HasDerivAt (fun c : ℝ => c) 1 c) ∧
    (∀ (_ : Unit) (x y : ℝ), 0 ≤ y → 0 ≤ (1 + 1) * x - 1 * y →
      ((1 + 1) * x - 1 * y) + 1 / 2 * ∑ _j : Unit, (1 : ℝ) * (2 * y) ≤ 2 * x) ∧
    (∀ (_ : Unit) (x : ℝ), 2 * x = ((1 + 1) * x - 1 * |x|) +
      1 / 2 * ∑ _j : Unit, (1 : ℝ) * (2 * |x|)) ∧
    (∀ x : ℝ, 0 ≤ |x|) ∧ (0 : ℝ) < |1| ∧ (0 : ℝ) < (1 + 1) * 1 - 1 * |1| ∧
    (0 : ℝ) < (1 + 1) * |1| - 1 * |(|1| : ℝ)| ∧
    HasDerivAt (fun x : ℝ => 2 * x) 2 |1| ∧
    (1 : ℝ) * 1 = 1 / 2 * ∑ _j : Unit, (1 : ℝ) * ((1 + 1) * 1) := by
  have hu : ∀ c : ℝ, HasDerivAt (fun c : ℝ => c) 1 c := fun c => hasDerivAt_id' c
  have hge : ∀ (_ : Unit) (x y : ℝ), 0 ≤ y → 0 ≤ (1 + 1) * x - 1 * y →
      ((1 + 1) * x - 1 * y) + 1 / 2 * ∑ _j : Unit, (1 : ℝ) * (2 * y) ≤ 2 * x := fun _ x y _ _ => by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    linarith
  have heq : ∀ (_ : Unit) (x : ℝ), 2 * x = ((1 + 1) * x - 1 * |x|) +
      1 / 2 * ∑ _j : Unit, (1 : ℝ) * (2 * |x|) := fun _ x => by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    ring
  have hV : HasDerivAt (fun x : ℝ => 2 * x) 2 |1| := by
    simpa using (hasDerivAt_id' (|1| : ℝ)).const_mul (2 : ℝ)
  have heuler := exercise_16_13_4 (u := fun c => c) (du := fun _ => 1) hu (β := 1 / 2)
    (fun _ _ : Unit => (1 : ℝ)) (fun _ => 1) (fun _ => 1) (fun x _ => 2 * x) (fun x _ => |x|)
    (fun _ => 2) hge heq (fun x _ => abs_nonneg x) () 1 (by norm_num) (by norm_num)
    (fun _ => by norm_num) (fun _ => hV)
  exact ⟨hu, hge, heq, abs_nonneg, by norm_num, by norm_num, by norm_num, hV, heuler⟩

end LucasTree

end Acemoglu.StochasticDynamicProgramming

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Investment with adjustment costs under uncertainty (Acemoglu, Exercise 16.14)

A discrete, stochastic version of the q-theory of §7.8: the firm earns
`f(k, z) − i − φ(i)`, capital moves by `k′ = (1 − δ)k + i`, the discount factor is `(1 + r)⁻¹`,
and `z` is a Markov chain on a finite set (transition `Q`).

* (2) `stochInvest_rhs`: the Bellman right side
  `f(k, z) − i − φ(i) + (1 + r)⁻¹∑_{z′} Q(z, z′)V((1 − δ)k + i, z′)`.
* (4) `exercise_16_14_4`: the stochastic Euler equation
  `1 + φ′(iₜ) = (1 + r)⁻¹E[f_k(kₜ₊₁, zₜ₊₁) + (1 − δ)(1 + φ′(iₜ₊₁)) | zₜ]`, from the first-order
  condition (`stochInvest_foc`) and the envelope condition `V_k = f_k + (1 − δ)(1 + φ′(i))`
  (`stochInvest_envelope`), for a value function that bounds every choice, is attained at the
  policy and is differentiable at next period's capital.
* Comparison with §7.8 (`exercise_16_14_4_compare`): with `q = 1 + φ′(i)` (cf. (7.62)) the
  deterministic Euler equation reads `f_k = (r + δ)qₜ − (1 − δ)(qₜ₊₁ − qₜ)`, the discrete
  analogue of `f′(k) = (r + δ)q − q̇` behind (7.64).
* `stochInvest_example`: a linear–quadratic instance (`f = k`, `φ(i) = i²/2`, `δ = 1/2`, `r = 1`,
  one state) whose value function `V(k) = 4k/3 + 1/9` and policy `i = −1/3` satisfy every
  hypothesis of `exercise_16_14_4`.

Not formalised: parts (1) and (3), the sequence formulation and its equivalence with the
recursive one (Theorems 16.1–16.2 for this problem).
-/

namespace Acemoglu.StochasticDynamicProgramming

open Filter Topology

section StochasticInvestment

variable {ι : Type*} [Fintype ι]

/-- Acemoglu, Exercise 16.14(2), MS p. 644: the right side of the Bellman equation,
`f(k, z) − i − φ(i) + (1 + r)⁻¹ E[V((1 − δ)k + i, z′) | z]`. -/
noncomputable def stochInvest_rhs (f : ℝ → ι → ℝ) (φ : ℝ → ℝ) (δ r : ℝ) (Q : ι → ι → ℝ)
    (V : ℝ → ι → ℝ) (k : ℝ) (s : ι) (inv : ℝ) : ℝ :=
  f k s - inv - φ inv + (1 + r)⁻¹ * ∑ t, Q s t * V ((1 - δ) * k + inv) t

/-- The envelope condition of Exercise 16.14(4): if `V(k′) ≥ F(k′) − i(k′) − Φ(i(k′)) + K` with
`i(k′) = i + (1 − δ)(k − k′)` (the investment that reaches the same capital tomorrow), with
equality at `k`, then `V′(k) = F′(k) + (1 − δ)(1 + Φ′(i))`. -/
theorem stochInvest_envelope {F Φ V : ℝ → ℝ} {δ k inv K dF dΦ Vk : ℝ} (hF : HasDerivAt F dF k)
    (hΦ : HasDerivAt Φ dΦ inv) (hV : HasDerivAt V Vk k)
    (hge : ∀ k', F k' - (inv + (1 - δ) * (k - k')) - Φ (inv + (1 - δ) * (k - k')) + K ≤ V k')
    (heq : V k = F k - inv - Φ inv + K) : Vk = dF + (1 - δ) * (1 + dΦ) := by
  have hin : HasDerivAt (fun k' => inv + (1 - δ) * (k - k')) (-(1 - δ)) k := by
    have e : (fun k' => inv + (1 - δ) * (k - k')) = fun k' => (inv + (1 - δ) * k) +
        (-(1 - δ)) * k' := by
      funext k'
      ring
    rw [e]
    simpa using ((hasDerivAt_id k).const_mul (-(1 - δ))).const_add (inv + (1 - δ) * k)
  have hΦ' : HasDerivAt (fun k' => Φ (inv + (1 - δ) * (k - k'))) (dΦ * (-(1 - δ))) k := by
    have h := hΦ
    rw [show inv = inv + (1 - δ) * (k - k) by ring] at h
    exact h.comp k hin
  have hW := ((hF.sub hin).sub hΦ').add_const K
  have hmin : IsLocalMin (fun k' => V k' -
      (F k' - (inv + (1 - δ) * (k - k')) - Φ (inv + (1 - δ) * (k - k')) + K)) k := by
    refine Eventually.of_forall fun k' => ?_
    have h0 : V k - (F k - (inv + (1 - δ) * (k - k)) - Φ (inv + (1 - δ) * (k - k)) + K) = 0 := by
      rw [heq, sub_self, mul_zero, add_zero]
      ring
    simp only
    rw [h0]
    exact sub_nonneg.2 (hge k')
  have := hmin.hasDerivAt_eq_zero (hV.sub hW)
  linarith

/-- The first-order condition of Exercise 16.14(4): if `inv` maximises `c − i − Φ(i) + G(i)`
over all `i`, then `1 + Φ′(inv) = G′(inv)`. -/
theorem stochInvest_foc {Φ G : ℝ → ℝ} {inv dΦ dG M c : ℝ} (hΦ : HasDerivAt Φ dΦ inv)
    (hG : HasDerivAt G dG inv) (hle : ∀ i', c - i' - Φ i' + G i' ≤ M)
    (heq : M = c - inv - Φ inv + G inv) : 1 + dΦ = dG := by
  have hF := (((hasDerivAt_id inv).const_sub c).sub hΦ).add hG
  have hmax : IsLocalMax (fun i' => c - id i' - Φ i' + G i') inv :=
    Eventually.of_forall fun i' => by
      simp only [id]
      rw [← heq]
      exact hle i'
  have := hmax.hasDerivAt_eq_zero hF
  linarith

/-- Acemoglu, Exercise 16.14(4), MS p. 644: the stochastic Euler equation for investment,
`1 + φ′(iₜ) = (1 + r)⁻¹∑_{z′} Q(z, z′)[f_k(kₜ₊₁, z′) + (1 − δ)(1 + φ′(iₜ₊₁))]`. Hypotheses: `V`
bounds the Bellman right side for every investment and is attained at the policy `g`, and
`V(·, z′)` is differentiable at `kₜ₊₁ = (1 − δ)k + g(k, z)`. -/
theorem exercise_16_14_4 {f fk : ℝ → ι → ℝ} {φ dφ : ℝ → ℝ} {δ r : ℝ} (Q : ι → ι → ℝ)
    (V g : ℝ → ι → ℝ) (Vk : ι → ℝ)
    (hf : ∀ k s, HasDerivAt (fun k => f k s) (fk k s) k) (hφ : ∀ x, HasDerivAt φ (dφ x) x)
    (hge : ∀ s k inv, stochInvest_rhs f φ δ r Q V k s inv ≤ V k s)
    (heq : ∀ s k, V k s = stochInvest_rhs f φ δ r Q V k s (g k s)) (s : ι) (k : ℝ)
    (hV : ∀ t, HasDerivAt (fun k' => V k' t) (Vk t) ((1 - δ) * k + g k s)) :
    1 + dφ (g k s) = (1 + r)⁻¹ * ∑ t, Q s t * (fk ((1 - δ) * k + g k s) t +
      (1 - δ) * (1 + dφ (g ((1 - δ) * k + g k s) t))) := by
  set k' := (1 - δ) * k + g k s
  have hG : HasDerivAt (fun x => (1 + r)⁻¹ * ∑ t, Q s t * V ((1 - δ) * k + x) t)
      ((1 + r)⁻¹ * ∑ t, Q s t * Vk t) (g k s) := by
    refine (HasDerivAt.fun_sum fun t _ => ?_).const_mul _
    have hsh : HasDerivAt (fun x => (1 - δ) * k + x) 1 (g k s) := by
      simpa using (hasDerivAt_id (g k s)).const_add ((1 - δ) * k)
    have h := (hV t).comp (g k s) hsh
    rw [mul_one] at h
    exact h.const_mul (Q s t)
  have hfoc := stochInvest_foc (c := f k s) (hφ (g k s)) hG (fun x => hge s k x) (heq s k)
  have henv : ∀ t, Vk t = fk k' t + (1 - δ) * (1 + dφ (g k' t)) := fun t => by
    refine stochInvest_envelope (F := fun x => f x t) (K := (1 + r)⁻¹ *
      ∑ u, Q t u * V ((1 - δ) * k' + g k' t) u) (hf k' t) (hφ (g k' t)) (hV t)
      (fun x => ?_) (heq t k')
    have h := hge t x (g k' t + (1 - δ) * (k' - x))
    have e : (1 - δ) * x + (g k' t + (1 - δ) * (k' - x)) = (1 - δ) * k' + g k' t := by ring
    rw [stochInvest_rhs, e] at h
    exact h
  rw [hfoc]
  simp_rw [henv]

/-- Exercise 16.14(4), comparison with §7.8: writing `q = 1 + φ′(i)` (as in (7.62)), the
deterministic Euler equation `qₜ = (1 + r)⁻¹(f_k + (1 − δ)qₜ₊₁)` is
`f_k = (r + δ)qₜ − (1 − δ)(qₜ₊₁ − qₜ)`, the discrete form of `f′(k) = (r + δ)q − q̇`. -/
theorem exercise_16_14_4_compare {r δ fk q q' : ℝ} (hr : 0 < 1 + r)
    (h : q = (1 + r)⁻¹ * (fk + (1 - δ) * q')) : fk = (r + δ) * q - (1 - δ) * (q' - q) := by
  rw [inv_mul_eq_div, eq_div_iff hr.ne'] at h
  linarith

/-- A linear–quadratic instance of Exercise 16.14: one state, `f(k) = k`, `φ(i) = i²/2`,
`δ = 1/2`, `r = 1`; `V(k) = 4k/3 + 1/9` and `i = −1/3` satisfy the Bellman bound and attain it,
so the hypotheses of `exercise_16_14_4` hold, and so does its Euler equation. -/
theorem stochInvest_example :
    (∀ s k inv, stochInvest_rhs (fun k (_ : Unit) => k) (fun x => x ^ 2 / 2) (1 / 2) 1
      (fun _ _ => 1) (fun k _ => 4 / 3 * k + 1 / 9) k s inv ≤ 4 / 3 * k + 1 / 9) ∧
    (∀ s k, 4 / 3 * k + 1 / 9 = stochInvest_rhs (fun k (_ : Unit) => k) (fun x => x ^ 2 / 2)
      (1 / 2) 1 (fun _ _ => 1) (fun k _ => 4 / 3 * k + 1 / 9) k s (-1 / 3)) ∧
    (1 : ℝ) + (-1 / 3) = (1 + 1)⁻¹ * (1 + (1 - 1 / 2) * (1 + (-1 / 3))) := by
  refine ⟨fun s k inv => ?_, fun s k => ?_, by norm_num⟩
  · simp only [stochInvest_rhs, Finset.univ_unique, Finset.sum_singleton]
    nlinarith [sq_nonneg (inv + 1 / 3)]
  · simp only [stochInvest_rhs, Finset.univ_unique, Finset.sum_singleton]
    ring

end StochasticInvestment

end Acemoglu.StochasticDynamicProgramming

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# A general stopping problem (Acemoglu, Exercise 16.15)

The individual maximises `E∑βᵗu(yₜ)` with `yₜ = 0` before stopping and `yₜ = z(s)` from the
stopping date `s` on, so stopping at `z` is worth `u(z)/(1 − β)` and continuing gives `u(0)` now.

Part (1), `z` a Markov chain on a finite set `ι` (values `z i`, transition `Q`):
* `stopping_T`: the Bellman operator `TV(i) = max{u(zᵢ)/(1 − β), u(0) + β∑ⱼQᵢⱼVⱼ}`, a contraction
  (`stopping_contracting`), so the Bellman equation has exactly one solution
  (`exercise_16_15_1_bellman`).
* `exercise_16_15_1`: when the draws are i.i.d. (`Qᵢⱼ = πⱼ`) and `u` is nondecreasing, there is a
  threshold `R*` with "stopping is optimal at `i` iff `zᵢ ≥ R*`".
* `exercise_16_15_1_printed_false`: for a genuinely Markov chain the threshold need not exist (a
  three-state chain where stopping is optimal at `z = 1` and `z = 10` but not at `z = 2`).
* `exercise_16_15_1_monotone_needed`: the threshold also needs `u` nondecreasing (`u(y) = −y`).

Part (2), `z ∼ H(· | ζ)` with `ζ` a Markov chain on `ι`:
* The continuation values `C(ζ) = u(0) + β∑_{ζ′}Q(ζ, ζ′)∫max{u(z′)/(1 − β), C(ζ′)} dH(z′|ζ′)` are
  the unique fixed point of a contraction (`stopping_Cmap`, `stopping_Cmap_contracting`);
  `exercise_16_15_2`: `W(z, ζ) = max{u(z)/(1 − β), C(ζ)}` solves the Bellman equation, is its only
  solution, and for `u` continuous, strictly increasing and onto (limits `±∞`) there is
  `R* : ι → ℝ` with "stop at `(z, ζ)` iff `z ≥ R*(ζ)`".
* `exercise_16_15_2_not_constant`: with two absorbing states and offers `1` and `2` the
  thresholds differ (`1/2` and `1` for `β = 1/2`), so the rule is not constant. The economic
  interpretation (recessions) is not formalised.
-/

namespace Acemoglu.StochasticDynamicProgramming

open MeasureTheory Filter Topology
open SargentStachurski.AdditionalApplications (integrable_max_wage)

section OptimalStopping

variable {ι : Type*} [Fintype ι]

/-- Exercise 16.15(1), MS p. 644: the Bellman operator of the stopping problem on a finite
chain, `TV(i) = max{u(zᵢ)/(1 − β), u(0) + β∑ⱼQᵢⱼVⱼ}`. -/
noncomputable def stopping_T (Q : ι → ι → ℝ) (β : ℝ) (u : ℝ → ℝ) (z : ι → ℝ) (V : ι → ℝ) :
    ι → ℝ :=
  fun i => max (u (z i) / (1 - β)) (u 0 + β * ∑ j, Q i j * V j)

theorem stopping_contracting {Q : ι → ι → ℝ} (hQ0 : ∀ i j, 0 ≤ Q i j)
    (hQ1 : ∀ i, ∑ j, Q i j = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (u : ℝ → ℝ) (z : ι → ℝ) :
    ContractingWith (Real.toNNReal β) (stopping_T Q β u z) := by
  refine ⟨Real.toNNReal_lt_one.2 hβ1, LipschitzWith.of_dist_le' fun V W => ?_⟩
  refine (dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)).2 fun i => ?_
  rw [Real.dist_eq, stopping_T, stopping_T, max_comm (u (z i) / (1 - β)),
    max_comm (u (z i) / (1 - β))]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ0]
  exact mul_le_mul_of_nonneg_left (lucasTree_markov_dist hQ0 hQ1 V W i) hβ0

/-- Acemoglu, Exercise 16.15(1), MS p. 644: the Bellman equation of the stopping problem has
exactly one solution. -/
theorem exercise_16_15_1_bellman {Q : ι → ι → ℝ} (hQ0 : ∀ i j, 0 ≤ Q i j)
    (hQ1 : ∀ i, ∑ j, Q i j = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (u : ℝ → ℝ) (z : ι → ℝ) :
    ∃! V : ι → ℝ, ∀ i, V i = max (u (z i) / (1 - β)) (u 0 + β * ∑ j, Q i j * V j) := by
  have hC := stopping_contracting hQ0 hQ1 hβ0 hβ1 u z
  refine ⟨ContractingWith.fixedPoint _ hC, fun i => ?_, fun V hV => ?_⟩
  · exact (congrFun (ContractingWith.fixedPoint_isFixedPt hC) i).symm
  · exact ContractingWith.fixedPoint_unique hC (funext fun i => (hV i).symm)

/-- Acemoglu, Exercise 16.15(1), MS p. 644, i.i.d. case: if `Qᵢⱼ = πⱼ` and `u` is nondecreasing,
then for any continuation value function `V` there is a threshold `R*`: stopping is optimal at `i`
(`u(0) + β∑πⱼVⱼ ≤ u(zᵢ)/(1 − β)`) iff `zᵢ ≥ R*`. -/
theorem exercise_16_15_1 (π : ι → ℝ) {β : ℝ} (hβ1 : β < 1) {u : ℝ → ℝ} (hu : Monotone u)
    (z V : ι → ℝ) :
    ∃ R : ℝ, ∀ i, u 0 + β * ∑ j, π j * V j ≤ u (z i) / (1 - β) ↔ R ≤ z i := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  classical
  set C := u 0 + β * ∑ j, π j * V j
  set S := Finset.univ.filter fun i => C ≤ u (z i) / (1 - β)
  by_cases hS : S.Nonempty
  · obtain ⟨k, hkS, hk⟩ := Finset.exists_min_image S z hS
    refine ⟨z k, fun i => ⟨fun hi => hk i (by simp [S, hi]), fun hi => ?_⟩⟩
    have hkC : C ≤ u (z k) / (1 - β) := (Finset.mem_filter.1 hkS).2
    exact hkC.trans (div_le_div_of_nonneg_right (hu hi) hp.le)
  · refine ⟨1 + ∑ j, |z j|, fun i => ⟨fun hi => absurd ⟨i, by simp [S, hi]⟩ hS, fun hi => ?_⟩⟩
    have : z i ≤ ∑ j, |z j| := (le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (z j)) (Finset.mem_univ i))
    linarith

/-- The three-state chain of `exercise_16_15_1_printed_false`: `0 ↦ 0`, `1 ↦ 2`, `2 ↦ 2`. -/
def stopping_exQ (i j : Fin 3) : ℝ := if j = (if i = 0 then 0 else 2) then 1 else 0

/-- Acemoglu, Exercise 16.15(1) **as printed** (with a Markov chain) is false: for `z = (1, 2, 10)`,
`u = id`, `β = 1/2` and the chain `0 ↦ 0`, `1 ↦ 2`, `2 ↦ 2`, the Bellman solution is
`V = (2, 10, 20)`; stopping is optimal at `z = 1` and `z = 10` but not at `z = 2`, so no threshold
`R*` exists. -/
theorem exercise_16_15_1_printed_false :
    ¬ ∀ (Q : Fin 3 → Fin 3 → ℝ), (∀ i j, 0 ≤ Q i j) → (∀ i, ∑ j, Q i j = 1) →
      ∀ (z V : Fin 3 → ℝ),
        (∀ i, V i = max (z i / (1 - 1 / 2)) (0 + 1 / 2 * ∑ j, Q i j * V j)) →
        ∃ R : ℝ, ∀ i, 0 + 1 / 2 * ∑ j, Q i j * V j ≤ z i / (1 - 1 / 2) ↔ R ≤ z i := by
  intro h
  have hQ0 : ∀ i j, 0 ≤ stopping_exQ i j := fun i j => by
    unfold stopping_exQ
    split_ifs <;> norm_num
  have hQ1 : ∀ i, ∑ j, stopping_exQ i j = 1 := fun i => by
    fin_cases i <;> simp [stopping_exQ]
  obtain ⟨R, hR⟩ := h stopping_exQ hQ0 hQ1 ![1, 2, 10] ![2, 10, 20] (fun i => by
    fin_cases i <;> norm_num [stopping_exQ, Fin.sum_univ_three])
  have h0 := (hR 0).1 (by norm_num [stopping_exQ, Fin.sum_univ_three])
  have h1 := (hR 1).2 (by simp at h0 ⊢; linarith)
  norm_num [stopping_exQ, Fin.sum_univ_three] at h1

/-- Exercise 16.15(1) also needs `u` nondecreasing: with `u(y) = −y`, i.i.d. draws `0`, `1`
(probability `1/2` each) and `β = 1/2`, `V = (0, 0)` solves the Bellman equation and stopping is
optimal at `z = 0` but not at `z = 1`. -/
theorem exercise_16_15_1_monotone_needed :
    (∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i = max (-(![0, 1] : Fin 2 → ℝ) i / (1 - 1 / 2))
      (-(0 : ℝ) + 1 / 2 * ∑ j, 1 / 2 * (![0, 0] : Fin 2 → ℝ) j)) ∧
    ¬ ∃ R : ℝ, ∀ i : Fin 2, -(0 : ℝ) + 1 / 2 * ∑ j, 1 / 2 * (![0, 0] : Fin 2 → ℝ) j ≤
      -(![0, 1] : Fin 2 → ℝ) i / (1 - 1 / 2) ↔ R ≤ (![0, 1] : Fin 2 → ℝ) i := by
  refine ⟨fun i => by fin_cases i <;> norm_num, fun ⟨R, hR⟩ => ?_⟩
  have h0 := (hR 0).1 (by norm_num)
  have h1 := (hR 1).2 (by simp at h0 ⊢; linarith)
  norm_num at h1

/-- Exercise 16.15(2), MS p. 644: the map of continuation values,
`C(ζ) ↦ u(0) + β∑_{ζ′}Q(ζ, ζ′)∫max{u(z′)/(1 − β), C(ζ′)} dH(z′|ζ′)`. -/
noncomputable def stopping_Cmap (Q : ι → ι → ℝ) (H : ι → Measure ℝ) (β : ℝ) (u : ℝ → ℝ)
    (C : ι → ℝ) : ι → ℝ :=
  fun i => u 0 + β * ∑ j, Q i j * ∫ x, max (u x / (1 - β)) (C j) ∂H j

theorem stopping_integral_max_lipschitz {μ : Measure ℝ} [IsProbabilityMeasure μ] {u : ℝ → ℝ}
    (hu : Integrable u μ) (β c c' : ℝ) :
    |∫ x, max (u x / (1 - β)) c ∂μ - ∫ x, max (u x / (1 - β)) c' ∂μ| ≤ |c - c'| := by
  have key : ∀ a b, ∫ x, max (u x / (1 - β)) a ∂μ ≤ ∫ x, max (u x / (1 - β)) b ∂μ + |a - b| :=
    fun a b => by
      have hg : Integrable (fun x => max (u x / (1 - β)) b + |a - b|) μ :=
        (integrable_max_wage hu β b).add (integrable_const |a - b|)
      have h := integral_mono (integrable_max_wage hu β a) hg fun x => by
          have := abs_max_sub_max_le_abs a b (u x / (1 - β))
          rw [max_comm a, max_comm b] at this
          change max (u x / (1 - β)) a ≤ max (u x / (1 - β)) b + |a - b|
          linarith [le_abs_self (max (u x / (1 - β)) a - max (u x / (1 - β)) b)]
      rwa [integral_add (integrable_max_wage hu β b) (integrable_const _), integral_const,
        probReal_univ, one_smul] at h
  rw [abs_sub_le_iff]
  constructor
  · linarith [key c c']
  · linarith [key c' c, abs_sub_comm c c']

theorem stopping_Cmap_contracting {Q : ι → ι → ℝ} (hQ0 : ∀ i j, 0 ≤ Q i j)
    (hQ1 : ∀ i, ∑ j, Q i j = 1) {H : ι → Measure ℝ} (hH : ∀ i, IsProbabilityMeasure (H i))
    {u : ℝ → ℝ} (hu : ∀ i, Integrable u (H i)) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ContractingWith (Real.toNNReal β) (stopping_Cmap Q H β u) := by
  refine ⟨Real.toNNReal_lt_one.2 hβ1, LipschitzWith.of_dist_le' fun C C' => ?_⟩
  refine (dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)).2 fun i => ?_
  set I : (ι → ℝ) → ι → ℝ := fun C j => ∫ x, max (u x / (1 - β)) (C j) ∂H j
  have hI : dist (I C) (I C') ≤ dist C C' := (dist_pi_le_iff dist_nonneg).2 fun j => by
    have := hH j
    rw [Real.dist_eq]
    exact (stopping_integral_max_lipschitz (hu j) β (C j) (C' j)).trans
      (by rw [← Real.dist_eq]; exact dist_le_pi_dist C C' j)
  rw [Real.dist_eq, stopping_Cmap, stopping_Cmap, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_nonneg hβ0]
  exact mul_le_mul_of_nonneg_left ((lucasTree_markov_dist hQ0 hQ1 (I C) (I C') i).trans hI) hβ0

/-- Acemoglu, Exercise 16.15(2), MS p. 644: with `z ∼ H(·|ζ)` and `ζ` Markov, let `C` be the
unique fixed point of `stopping_Cmap`. Then `W(z, ζ) = max{u(z)/(1 − β), C(ζ)}` solves the Bellman
equation `W(z, ζ) = max{u(z)/(1 − β), u(0) + β∑Q(ζ, ζ′)∫W(·, ζ′) dH(·|ζ′)}`; any solution is of
this form; and if `u` is continuous, strictly increasing with limits `±∞`, there is
`R* : ι → ℝ` with: stopping at `(z, ζ)` is optimal iff `z ≥ R*(ζ)`. -/
theorem exercise_16_15_2 {Q : ι → ι → ℝ} (hQ0 : ∀ i j, 0 ≤ Q i j) (hQ1 : ∀ i, ∑ j, Q i j = 1)
    {H : ι → Measure ℝ} (hH : ∀ i, IsProbabilityMeasure (H i)) {u : ℝ → ℝ}
    (hu : ∀ i, Integrable u (H i)) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ C : ι → ℝ, stopping_Cmap Q H β u C = C ∧
      (∀ i z, max (u z / (1 - β)) (C i) = max (u z / (1 - β))
        (u 0 + β * ∑ j, Q i j * ∫ x, max (u x / (1 - β)) (C j) ∂H j)) ∧
      (∀ W : ℝ → ι → ℝ, (∀ j, Integrable (fun x => W x j) (H j)) →
        (∀ i z, W z i = max (u z / (1 - β)) (u 0 + β * ∑ j, Q i j * ∫ x, W x j ∂H j)) →
        ∀ i z, W z i = max (u z / (1 - β)) (C i)) ∧
      (Continuous u → StrictMono u → Tendsto u atTop atTop → Tendsto u atBot atBot →
        ∃ R : ι → ℝ, ∀ i z, C i ≤ u z / (1 - β) ↔ R i ≤ z) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hC := stopping_Cmap_contracting hQ0 hQ1 hH hu hβ0 hβ1
  set C := ContractingWith.fixedPoint _ hC
  have hfix : stopping_Cmap Q H β u C = C := ContractingWith.fixedPoint_isFixedPt hC
  refine ⟨C, hfix, fun i z => ?_, fun W hWi hW i z => ?_, fun hc hmono htop hbot => ?_⟩
  · rw [← congrFun hfix i]
    rfl
  · set D : ι → ℝ := fun i => u 0 + β * ∑ j, Q i j * ∫ x, W x j ∂H j
    have hWD : ∀ i z, W z i = max (u z / (1 - β)) (D i) := hW
    have hD : stopping_Cmap Q H β u D = D := funext fun i => by
      simp only [stopping_Cmap, D]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun x => (hWD j x).symm)
    have := ContractingWith.fixedPoint_unique hC hD
    rw [hWD, this]
  · have hsurj : Function.Surjective u := hc.surjective htop hbot
    choose R hR using fun i => hsurj ((1 - β) * C i)
    refine ⟨R, fun i z => ?_⟩
    rw [le_div_iff₀ hp, ← hmono.le_iff_le (a := R i), hR i, mul_comm (C i)]

/-- Acemoglu, Exercise 16.15(2): the threshold depends on `ζ`. With two absorbing states (`Q` the
identity), offers `H(·|0) = δ₁`, `H(·|1) = δ₂`, `u = id`, `β = 1/2`, the continuation values are
`C = (1, 2)`, and the stopping thresholds are `1/2` and `1`: any threshold function must take
different values in the two states. -/
theorem exercise_16_15_2_not_constant :
    stopping_Cmap (fun i j : Fin 2 => if i = j then 1 else 0)
        (fun i => Measure.dirac ((i : ℝ) + 1)) (1 / 2) id ![1, 2] = ![1, 2] ∧
    ∀ R : Fin 2 → ℝ, (∀ i z, (![1, 2] : Fin 2 → ℝ) i ≤ id z / (1 - 1 / 2) ↔ R i ≤ z) →
      R 0 = 1 / 2 ∧ R 1 = 1 := by
  refine ⟨funext fun i => ?_, fun R hR => ?_⟩
  · fin_cases i <;> norm_num [stopping_Cmap, Fin.sum_univ_two]
  · have key : ∀ i : Fin 2, R i = (![1, 2] : Fin 2 → ℝ) i / 2 := fun i => by
      have h1 := (hR i ((![1, 2] : Fin 2 → ℝ) i / 2)).1 (le_of_eq (by simp only [id]; ring))
      have h2 : ∀ z, R i ≤ z → (![1, 2] : Fin 2 → ℝ) i / 2 ≤ z := fun z hz => by
        have := (hR i z).2 hz
        norm_num at this
        linarith
      exact le_antisymm h1 (h2 _ le_rfl)
    refine ⟨?_, ?_⟩
    · rw [key 0]
      norm_num
    · rw [key 1]
      norm_num

end OptimalStopping

end Acemoglu.StochasticDynamicProgramming

set_option linter.style.longLine false
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_metric
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_IsTransition
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_E
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_kernel
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_kernel_singleton
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_isMarkovKernel
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_kernel_real_singleton
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_integral_kernel
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_abs_E_le
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_E_mono
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_E_sub
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_E_const
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_histProb
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_histProb_nonneg
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_EH
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_EH_zero
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_EH_succ
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_EH_const
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_histProb_sum
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_EH_mono
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_abs_EH_le
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_EH_add
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_EH_const_mul
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_integral_hist
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_hist_real_singleton
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_ae_iff
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_markovOpR
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_6_iii
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_isMonotoneTF_iff
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_tail
#print axioms Acemoglu.StochasticDynamicProgramming.finiteChain_abel
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_1
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_1_fosd
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_prev
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_Phi
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_ret
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_uN
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_Ubar
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_Vstar
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_rhs
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_ProblemB2
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_policy
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_1
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_1.mk
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_1.nonempty
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_1.limit
#print axioms Acemoglu.StochasticDynamicProgramming.example_16_1_U
#print axioms Acemoglu.StochasticDynamicProgramming.example_16_1_G
#print axioms Acemoglu.StochasticDynamicProgramming.example_16_1
#print axioms Acemoglu.StochasticDynamicProgramming.equation_16_3
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_Ubar_eq
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_prev_zero
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_prev_snoc
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_XG
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_ret_mem
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_1_of_bounded
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_xState
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_state
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_ret_eq
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_isFeasible_iff
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_uN_eq
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_rhs_eq
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_solvesFE_iff
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_policy_eq
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_planValue_eq
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_vStar_eq
#print axioms Acemoglu.StochasticDynamicProgramming.lemma_16_1
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_2
#print axioms Acemoglu.StochasticDynamicProgramming.equation_16_8
#print axioms Acemoglu.StochasticDynamicProgramming.equation_16_9
#print axioms Acemoglu.StochasticDynamicProgramming.equation_16_10_16_11
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_gap
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_EV
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_step
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_telescope
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_uN_le
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_LimitCondition
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_limitCondition_of_bounded
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_Ubar_le
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_genX
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_genPlan
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_prev_genPlan
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_genPlan_mem
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_gap_genPlan
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_Ubar_genPlan
#print axioms Acemoglu.StochasticDynamicProgramming.theorem_16_1_ii
#print axioms Acemoglu.StochasticDynamicProgramming.theorem_16_2_ae
#print axioms Acemoglu.StochasticDynamicProgramming.theorem_16_2_ae_measure
#print axioms Acemoglu.StochasticDynamicProgramming.theorem_16_2_ii_ae
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_unique_bounded
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_2
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_2.mk
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_2.compact
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_2.nonempty
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_2.compact_valued
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_2.lhc
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_2.uhc
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_2.cont
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_isLHC_prod
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_isUHC_prod
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_bound
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_1_of_assumption_16_2
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_fixedPoint
#print axioms Acemoglu.StochasticDynamicProgramming.theorem_16_3
#print axioms Acemoglu.StochasticDynamicProgramming.theorem_16_1
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_VstarR
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_VstarR_eq
#print axioms Acemoglu.StochasticDynamicProgramming.theorem_16_2
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_isLHC_singleton
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_isUHC_singleton
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_isLHC_isUHC_const
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_half
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_unboundedW
#print axioms Acemoglu.StochasticDynamicProgramming.theorem_16_3_printed_false
#print axioms Acemoglu.StochasticDynamicProgramming.theorem_16_3_printed_false_unbounded
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_E_id
#print axioms Acemoglu.StochasticDynamicProgramming.theorem_16_2_printed_false
#print axioms Acemoglu.StochasticDynamicProgramming.theorem_16_2_printed_false_history
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_4
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_4.mk
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_4.strictMono
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_4.mono
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_6
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_6.mk
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_6.mono
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_6.strictMono
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_6.chain
#print axioms Acemoglu.StochasticDynamicProgramming.theorem_16_5
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_4
#print axioms Acemoglu.StochasticDynamicProgramming.theorem_16_7
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_6
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_3
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_3.mk
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_3.concave
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_3.convex
#print axioms Acemoglu.StochasticDynamicProgramming.theorem_16_4
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_3
#print axioms Acemoglu.StochasticDynamicProgramming.theorem_16_6
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_5
#print axioms Acemoglu.StochasticDynamicProgramming.theorem_16_6_C1
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_5
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_exSX
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_exU
#print axioms Acemoglu.StochasticDynamicProgramming.stochBellman_assumptions_instance
#print axioms Acemoglu.StochasticDynamicProgramming.assumption_16_5_instance
#print axioms Acemoglu.StochasticDynamicProgramming.equation_16_16
#print axioms Acemoglu.StochasticDynamicProgramming.equation_16_18
#print axioms Acemoglu.StochasticDynamicProgramming.stochEuler_bound
#print axioms Acemoglu.StochasticDynamicProgramming.theorem_16_8
#print axioms Acemoglu.StochasticDynamicProgramming.stochEuler_U
#print axioms Acemoglu.StochasticDynamicProgramming.stochEuler_Ux
#print axioms Acemoglu.StochasticDynamicProgramming.stochEuler_Uy
#print axioms Acemoglu.StochasticDynamicProgramming.stochEuler_xstar
#print axioms Acemoglu.StochasticDynamicProgramming.stochEuler_xhat
#print axioms Acemoglu.StochasticDynamicProgramming.stochEuler_xstar_pow
#print axioms Acemoglu.StochasticDynamicProgramming.stochEuler_cons
#print axioms Acemoglu.StochasticDynamicProgramming.stochEuler_sqrt_cons
#print axioms Acemoglu.StochasticDynamicProgramming.stochEuler_xstar_nonneg
#print axioms Acemoglu.StochasticDynamicProgramming.stochEuler_xstar_le
#print axioms Acemoglu.StochasticDynamicProgramming.stochEuler_xstar_succ_lt
#print axioms Acemoglu.StochasticDynamicProgramming.stochEuler_sqrt_le
#print axioms Acemoglu.StochasticDynamicProgramming.stochEuler_hasDerivAt
#print axioms Acemoglu.StochasticDynamicProgramming.stochEuler_Ux_pos
#print axioms Acemoglu.StochasticDynamicProgramming.stochEuler_concave
#print axioms Acemoglu.StochasticDynamicProgramming.stochEuler_U_bound
#print axioms Acemoglu.StochasticDynamicProgramming.stochEuler_summable
#print axioms Acemoglu.StochasticDynamicProgramming.stochEuler_xhat_mem
#print axioms Acemoglu.StochasticDynamicProgramming.stochEuler_xhat_succ_le
#print axioms Acemoglu.StochasticDynamicProgramming.stochEuler_xstar_mem
#print axioms Acemoglu.StochasticDynamicProgramming.stochEuler_euler
#print axioms Acemoglu.StochasticDynamicProgramming.stochEuler_tvc
#print axioms Acemoglu.StochasticDynamicProgramming.stochEuler_better
#print axioms Acemoglu.StochasticDynamicProgramming.theorem_16_8_printed_false
#print axioms Acemoglu.StochasticDynamicProgramming.theorem_16_9
#print axioms Acemoglu.StochasticDynamicProgramming.generalMarkov_halving
#print axioms Acemoglu.StochasticDynamicProgramming.theorem_16_9_printed_false
#print axioms Acemoglu.StochasticDynamicProgramming.theorem_16_10
#print axioms Acemoglu.StochasticDynamicProgramming.generalMarkov_jump_not_continuous
#print axioms Acemoglu.StochasticDynamicProgramming.generalMarkov_jumpKernel
#print axioms Acemoglu.StochasticDynamicProgramming.generalMarkov_jumpModel
#print axioms Acemoglu.StochasticDynamicProgramming.generalMarkov_jumpV
#print axioms Acemoglu.StochasticDynamicProgramming.theorem_16_10_printed_false
#print axioms Acemoglu.StochasticDynamicProgramming.generalMarkov_boundedDP_nonempty
#print axioms Acemoglu.StochasticDynamicProgramming.theorem_16_12
#print axioms Acemoglu.StochasticDynamicProgramming.theorem_16_11
#print axioms Acemoglu.StochasticDynamicProgramming.theorem_16_13
#print axioms Acemoglu.StochasticDynamicProgramming.equation_16_17
#print axioms Acemoglu.StochasticDynamicProgramming.pih_b1
#print axioms Acemoglu.StochasticDynamicProgramming.pih_b1_eq_tsum
#print axioms Acemoglu.StochasticDynamicProgramming.pih_endogenous_borrowing_limit
#print axioms Acemoglu.StochasticDynamicProgramming.pih_borrowing_limit_sustainable
#print axioms Acemoglu.StochasticDynamicProgramming.pih_min_income_prob_pos
#print axioms Acemoglu.StochasticDynamicProgramming.equation_16_23
#print axioms Acemoglu.StochasticDynamicProgramming.equation_16_24
#print axioms Acemoglu.StochasticDynamicProgramming.equation_16_25
#print axioms Acemoglu.StochasticDynamicProgramming.pih_martingale
#print axioms Acemoglu.StochasticDynamicProgramming.pih_drift
#print axioms Acemoglu.StochasticDynamicProgramming.pih_martingale_process
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_7
#print axioms Acemoglu.StochasticDynamicProgramming.pih_forecast_error_orthogonal
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_8_1
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_8_2
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_9
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_10_1
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_10_2
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_10_4
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_10_4_printed_false
#print axioms Acemoglu.StochasticDynamicProgramming.pih_ConsumptionDiverges
#print axioms Acemoglu.StochasticDynamicProgramming.pih_consumptionDiverges_instance
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_10_3
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_10_4_eq
#print axioms Acemoglu.StochasticDynamicProgramming.pih_htm_w
#print axioms Acemoglu.StochasticDynamicProgramming.pih_htm_nu
#print axioms Acemoglu.StochasticDynamicProgramming.pih_htm_nu_prob
#print axioms Acemoglu.StochasticDynamicProgramming.pih_htm_model
#print axioms Acemoglu.StochasticDynamicProgramming.pih_htm_plan
#print axioms Acemoglu.StochasticDynamicProgramming.pih_htm_markov
#print axioms Acemoglu.StochasticDynamicProgramming.pih_htm_w_bounds
#print axioms Acemoglu.StochasticDynamicProgramming.pih_htm_xState
#print axioms Acemoglu.StochasticDynamicProgramming.pih_htm_sqrt_tangent
#print axioms Acemoglu.StochasticDynamicProgramming.pih_handToMouth_optimal
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_10_3_printed_false
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_integrable_id
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_EV
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_integrable
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_T
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_T_apply
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_EV_mono
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_EV_add_const
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_T_mono
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_T_discount
#print axioms Acemoglu.StochasticDynamicProgramming.equation_16_28_contraction
#print axioms Acemoglu.StochasticDynamicProgramming.equation_16_28_unique
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_R
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_V
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_hstar
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_V_apply
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_EV_V
#print axioms Acemoglu.StochasticDynamicProgramming.equation_16_29
#print axioms Acemoglu.StochasticDynamicProgramming.equation_16_28
#print axioms Acemoglu.StochasticDynamicProgramming.equation_16_26
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_fixedPoint_theorem_6_8
#print axioms Acemoglu.StochasticDynamicProgramming.equation_16_28_flat_linear
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_V_strictMonoOn
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_cutoff_rule
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_reject_iff
#print axioms Acemoglu.StochasticDynamicProgramming.equation_16_30_split
#print axioms Acemoglu.StochasticDynamicProgramming.equation_16_30
#print axioms Acemoglu.StochasticDynamicProgramming.equation_16_30_R
#print axioms Acemoglu.StochasticDynamicProgramming.equation_16_31
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_posPart_integral
#print axioms Acemoglu.StochasticDynamicProgramming.equation_16_31_setIntegral
#print axioms Acemoglu.StochasticDynamicProgramming.equation_16_31_unique
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_gamma
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_gamma_antitone
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_gamma_deriv
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_gamma_deriv_neg
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_uniform_isProb
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_uniform_cdf
#print axioms Acemoglu.StochasticDynamicProgramming.equation_16_31_gamma_printed_false
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_R_nonneg
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_R_mul
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_posPart_antitone
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_R_mono_beta
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_R_strictMono_beta
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_R_dirac_zero
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_recallEV
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_recall_integrable
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_recallEV_continuous
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_recallT
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_recallT_apply
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_recallEV_add_const
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_11_contraction
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_recallEV_V
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_V_eq_max
#print axioms Acemoglu.StochasticDynamicProgramming.ideaSearch_posPart_le
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_11_3
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_11_1
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_11_1_tie
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_11_2
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_11_4
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_11_4_zero
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_12_1
#print axioms Acemoglu.StochasticDynamicProgramming.mcCall_quit_scalar
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_12_2
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_12_3
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_12_4
#print axioms Acemoglu.StochasticDynamicProgramming.mcCall_profit
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_12_5
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_12_5_ae
#print axioms Acemoglu.StochasticDynamicProgramming.mcCall_integrable_dirac
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_12_5_diamond
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_13_1
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_13_2
#print axioms Acemoglu.StochasticDynamicProgramming.lucasTree_envelope
#print axioms Acemoglu.StochasticDynamicProgramming.lucasTree_foc
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_13_4
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_13_5
#print axioms Acemoglu.StochasticDynamicProgramming.lucasTree_markov_dist
#print axioms Acemoglu.StochasticDynamicProgramming.lucasTree_priceMap
#print axioms Acemoglu.StochasticDynamicProgramming.lucasTree_contracting
#print axioms Acemoglu.StochasticDynamicProgramming.lucasTree_price_iff
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_13_6
#print axioms Acemoglu.StochasticDynamicProgramming.lucasTree_price_iid
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_13_4_instance
#print axioms Acemoglu.StochasticDynamicProgramming.stochInvest_rhs
#print axioms Acemoglu.StochasticDynamicProgramming.stochInvest_envelope
#print axioms Acemoglu.StochasticDynamicProgramming.stochInvest_foc
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_14_4
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_14_4_compare
#print axioms Acemoglu.StochasticDynamicProgramming.stochInvest_example
#print axioms Acemoglu.StochasticDynamicProgramming.stopping_T
#print axioms Acemoglu.StochasticDynamicProgramming.stopping_contracting
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_15_1_bellman
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_15_1
#print axioms Acemoglu.StochasticDynamicProgramming.stopping_exQ
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_15_1_printed_false
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_15_1_monotone_needed
#print axioms Acemoglu.StochasticDynamicProgramming.stopping_Cmap
#print axioms Acemoglu.StochasticDynamicProgramming.stopping_integral_max_lipschitz
#print axioms Acemoglu.StochasticDynamicProgramming.stopping_Cmap_contracting
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_15_2
#print axioms Acemoglu.StochasticDynamicProgramming.exercise_16_15_2_not_constant
