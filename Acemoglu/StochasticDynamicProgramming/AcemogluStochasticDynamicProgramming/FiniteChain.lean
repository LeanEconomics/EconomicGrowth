/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import StochasticDP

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
