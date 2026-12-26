/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluSolow

/-! # The augmented Solow model with human capital: steady states (Acemoglu, §3.3)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 3, MS pp. 98–104 (the section on
the Solow model with human capital) and Exercise 3.7.

The production function is `F(K, H, X)` with `X = AL` effective labour (book (3.13)); per
effective worker `f(k, h) = F(k, h, 1)`. We write `a = δ_k + g + n` and `b = δ_h + g + n`.

* Assumption 1′ and Assumption 2′: `assumption_1_prime`, `assumption_2_prime`.
* `AugmentedMonotoneCRS`: the only properties of `F` the steady-state and stability arguments
  use (strictly increasing in each argument on the open orthant, positive there, constant
  returns); `assumption_1_prime.monotoneCRS` derives it from Assumption 1′, and it is
  invariant under swapping `K` and `H` (`AugmentedMonotoneCRS.swap`).
* Key comparison lemmas (`augmented_ratio_upper`, `augmented_ratio_lower`): if `k/k* ≥ h/h*`
  then `f(k, h)/k ≤ F(k*, h*, k*/k)/k*`, and the reverse inequality when `k/k* ≤ h/h*`.
* Cobb–Douglas and sums of two Cobb–Douglas terms (`augmentedTwoCD`) satisfy Assumptions 1′–2′:
  `augmentedTwoCD_assumption_1_prime`, `augmentedTwoCD_assumption_2_prime`, and for the
  Cobb–Douglas of Example 3.2 `example_3_2_assumption_1_prime`, `example_3_2_assumption_2_prime`.
* The laws of motion `k̇ = s_k f(k, h) − (δ_k + g + n) k`, `ḣ = s_h f(k, h) − (δ_h + g + n) h`
  from those of `K, H, A, L`: `augmented_law_of_motion`, `augmented_law_of_motion_h`.
* (3.14)–(3.15): `equation_3_14`, `equation_3_15`. Every steady state lies on the ray
  `h = (s_h a)/(s_k b) k` (`augmented_steady_ratio`).
* Proposition 3.1. Uniqueness holds under Assumption 1′ alone: `proposition_3_1_unique`.
  Existence holds iff `s_k F(1, ρ, X) = a` has a root `X > 0` (`proposition_3_1_exists_iff`),
  and under the extra conditions `F(K, H, 0) = 0` and `F(1, ρ, X) → ∞` (`proposition_3_1`).
  As printed (existence under Assumptions 1′–2′ alone) it is false:
  `proposition_3_1_printed_false`, with `F = K^{1/3}H^{1/3}X^{1/3} + K^{1/2}H^{1/2}`.
* Euler's theorem in three variables (`augmented_euler`) and the slopes (3.16)–(3.17) of the
  two loci with their comparison (`equation_3_16_3_17`), which follows from Euler's theorem
  (`f > f_k k + f_h h` because `F_X > 0`), not from joint concavity.
* Exercise 3.7 (comparative statics): `exercise_3_7_monotone`, `exercise_3_7_strict`, and the
  book's three cases `exercise_3_7_sk`, `exercise_3_7_sh`, `exercise_3_7_n`.
-/

namespace Acemoglu.SolowData

open Set Filter Topology

section AugmentedSolow

/-! ### Assumptions 1′ and 2′ -/

/-- Acemoglu, Assumption 1′, MS p. 99: `F : ℝ³₊ → ℝ₊`, `F(K, H, X)` with `X = AL`, is twice
continuously differentiable (on the open orthant; continuous on the closed one), has positive
and diminishing marginal products in each argument, and constant returns to scale in its three
arguments. (The book differentiates in `L`; with `A > 0` the signs are those of `∂/∂X`.) -/
structure assumption_1_prime (F : ℝ → ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ K H X, 0 ≤ K → 0 ≤ H → 0 ≤ X → 0 ≤ F K H X
  continuous : ContinuousOn (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) (Ici 0 ×ˢ Ici 0 ×ˢ Ici 0)
  smooth : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ Ioi 0 ×ˢ Ioi 0)
  FK_pos : ∀ K H X, 0 < K → 0 < H → 0 < X → 0 < deriv (fun K' => F K' H X) K
  FH_pos : ∀ K H X, 0 < K → 0 < H → 0 < X → 0 < deriv (fun H' => F K H' X) H
  FX_pos : ∀ K H X, 0 < K → 0 < H → 0 < X → 0 < deriv (fun X' => F K H X') X
  FKK_neg : ∀ K H X, 0 < K → 0 < H → 0 < X → deriv (deriv fun K' => F K' H X) K < 0
  FHH_neg : ∀ K H X, 0 < K → 0 < H → 0 < X → deriv (deriv fun H' => F K H' X) H < 0
  FXX_neg : ∀ K H X, 0 < K → 0 < H → 0 < X → deriv (deriv fun X' => F K H X') X < 0
  crs : ∀ l K H X, 0 < l → 0 ≤ K → 0 ≤ H → 0 ≤ X → F (l * K) (l * H) (l * X) = l * F K H X

/-- Acemoglu, Assumption 2′ (Inada conditions), MS p. 99: each marginal product tends to `∞` as
its own argument tends to `0` and to `0` as it tends to `∞`, the other two being positive. -/
structure assumption_2_prime (F : ℝ → ℝ → ℝ → ℝ) : Prop where
  inada_K_zero : ∀ H X, 0 < H → 0 < X → Tendsto (deriv fun K => F K H X) (𝓝[>] 0) atTop
  inada_K_top : ∀ H X, 0 < H → 0 < X → Tendsto (deriv fun K => F K H X) atTop (𝓝 0)
  inada_H_zero : ∀ K X, 0 < K → 0 < X → Tendsto (deriv fun H => F K H X) (𝓝[>] 0) atTop
  inada_H_top : ∀ K X, 0 < K → 0 < X → Tendsto (deriv fun H => F K H X) atTop (𝓝 0)
  inada_X_zero : ∀ K H, 0 < K → 0 < H → Tendsto (deriv fun X => F K H X) (𝓝[>] 0) atTop
  inada_X_top : ∀ K H, 0 < K → 0 < H → Tendsto (deriv fun X => F K H X) atTop (𝓝 0)

/-- The properties of `F` used by the steady-state and stability arguments of §3.3: strictly
increasing in each argument on the open orthant, positive there, constant returns. Derived from
Assumption 1′ in `assumption_1_prime.monotoneCRS`. -/
structure AugmentedMonotoneCRS (F : ℝ → ℝ → ℝ → ℝ) : Prop where
  monoK : ∀ H X, 0 < H → 0 < X → StrictMonoOn (fun K => F K H X) (Ioi 0)
  monoH : ∀ K X, 0 < K → 0 < X → StrictMonoOn (fun H => F K H X) (Ioi 0)
  monoX : ∀ K H, 0 < K → 0 < H → StrictMonoOn (fun X => F K H X) (Ioi 0)
  pos : ∀ K H X, 0 < K → 0 < H → 0 < X → 0 < F K H X
  crs : ∀ l K H X, 0 < l → 0 < K → 0 < H → 0 < X → F (l * K) (l * H) (l * X) = l * F K H X

/-- A function with positive derivative on `(0, ∞)` is strictly increasing there. -/
theorem augmented_strictMonoOn_of_deriv_pos {φ : ℝ → ℝ} (h : ∀ x, 0 < x → 0 < deriv φ x) :
    StrictMonoOn φ (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun x hx => ?_) (fun x hx => ?_)
  · exact (differentiableAt_of_deriv_ne_zero (h x hx).ne').continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hx
    exact h x hx

/-- Assumption 1′ gives `AugmentedMonotoneCRS`. -/
theorem assumption_1_prime.monotoneCRS {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1_prime F) :
    AugmentedMonotoneCRS F := by
  have hX : ∀ K H, 0 < K → 0 < H → StrictMonoOn (fun X => F K H X) (Ioi 0) := fun K H hK hH =>
    augmented_strictMonoOn_of_deriv_pos fun X hX => h1.FX_pos K H X hK hH hX
  refine ⟨fun H X hH hX => augmented_strictMonoOn_of_deriv_pos fun K hK => h1.FK_pos K H X hK hH hX,
    fun K X hK hX => augmented_strictMonoOn_of_deriv_pos fun H hH => h1.FH_pos K H X hK hH hX, hX,
    fun K H X hK hH hXp => ?_, fun l K H X hl hK hH hX => h1.crs l K H X hl hK.le hH.le hX.le⟩
  have h2 : F K H (X / 2) < F K H X :=
    hX K H hK hH (show (0 : ℝ) < X / 2 by positivity) hXp (by linarith)
  exact lt_of_le_of_lt (h1.nonneg K H (X / 2) hK.le hH.le (by positivity)) h2

/-- `AugmentedMonotoneCRS` is symmetric in `K` and `H`. -/
theorem AugmentedMonotoneCRS.swap {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F) :
    AugmentedMonotoneCRS (fun K H X => F H K X) :=
  ⟨fun H X hH hX => hF.monoH H X hH hX, fun K X hK hX => hF.monoK K X hK hX,
    fun K H hK hH => hF.monoX H K hH hK, fun K H X hK hH hX => hF.pos H K X hH hK hX,
    fun l K H X hl hK hH hX => hF.crs l H K X hl hH hK hX⟩

/-! ### The comparison lemmas behind uniqueness, stability and comparative statics -/

/-- If `k/k* ≥ h/h*` then `f(k, h)/k ≤ F(k*, h*, k*/k)/k*`: raise `h` to `(k/k*) h*` and scale
the point `(k*, h*, k*/k)` up by `k/k*` (constant returns). -/
theorem augmented_ratio_upper {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {k h ks hs : ℝ} (hk : 0 < k) (hh : 0 < h) (hks : 0 < ks) (hhs : 0 < hs)
    (hle : h / hs ≤ k / ks) : F k h 1 / k ≤ F ks hs (ks / k) / ks := by
  set u := k / ks with hu
  have hu0 : 0 < u := div_pos hk hks
  have hhu : h ≤ u * hs := by rwa [div_le_iff₀ hhs] at hle
  have h1 : F k h 1 ≤ F k (u * hs) 1 :=
    (hF.monoH k 1 hk one_pos).monotoneOn hh (mul_pos hu0 hhs) hhu
  have h2 : F k (u * hs) 1 = u * F ks hs (ks / k) := by
    have := hF.crs u ks hs (ks / k) hu0 hks hhs (div_pos hks hk)
    rwa [show u * ks = k by rw [hu]; field_simp, show u * (ks / k) = 1 by rw [hu]; field_simp]
      at this
  rw [div_le_div_iff₀ hk hks]
  calc F k h 1 * ks ≤ u * F ks hs (ks / k) * ks := by rw [← h2]; nlinarith
    _ = F ks hs (ks / k) * k := by rw [hu]; field_simp

/-- If `k/k* ≤ h/h*` then `F(k*, h*, k*/k)/k* ≤ f(k, h)/k`. -/
theorem augmented_ratio_lower {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {k h ks hs : ℝ} (hk : 0 < k) (hh : 0 < h) (hks : 0 < ks) (hhs : 0 < hs)
    (hle : k / ks ≤ h / hs) : F ks hs (ks / k) / ks ≤ F k h 1 / k := by
  set u := k / ks with hu
  have hu0 : 0 < u := div_pos hk hks
  have hhu : u * hs ≤ h := by rwa [le_div_iff₀ hhs] at hle
  have h1 : F k (u * hs) 1 ≤ F k h 1 :=
    (hF.monoH k 1 hk one_pos).monotoneOn (mul_pos hu0 hhs) hh hhu
  have h2 : F k (u * hs) 1 = u * F ks hs (ks / k) := by
    have := hF.crs u ks hs (ks / k) hu0 hks hhs (div_pos hks hk)
    rwa [show u * ks = k by rw [hu]; field_simp, show u * (ks / k) = 1 by rw [hu]; field_simp]
      at this
  rw [div_le_div_iff₀ hks hk]
  calc F ks hs (ks / k) * k = u * F ks hs (ks / k) * ks := by rw [hu]; field_simp
    _ ≤ F k h 1 * ks := by rw [← h2]; nlinarith

/-! ### Cobb–Douglas and sums of two Cobb–Douglas terms -/

/-- The calculus facts behind Assumptions 1′–2′ for power functions: for
`φ(y) = c₁ y^p + c₂ y^q` with `c₁ > 0`, `c₂ ≥ 0`, `0 < p < 1`, `0 ≤ q < 1`: `φ' > 0`,
`φ'' < 0` on `(0, ∞)`, `φ' → ∞` at `0⁺` and `φ' → 0` at `∞`. -/
theorem augmented_twoPower {c1 c2 p q : ℝ} (hc1 : 0 < c1) (hc2 : 0 ≤ c2) (hp0 : 0 < p)
    (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∀ x, 0 < x → 0 < deriv (fun y => c1 * y ^ p + c2 * y ^ q) x) ∧
      (∀ x, 0 < x → deriv (deriv fun y => c1 * y ^ p + c2 * y ^ q) x < 0) ∧
      Tendsto (deriv fun y => c1 * y ^ p + c2 * y ^ q) (𝓝[>] 0) atTop ∧
      Tendsto (deriv fun y => c1 * y ^ p + c2 * y ^ q) atTop (𝓝 0) := by
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun y => c1 * y ^ p + c2 * y ^ q)
      (c1 * (p * x ^ (p - 1)) + c2 * (q * x ^ (q - 1))) x := fun x hx =>
    ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).const_mul c1).add
      ((Real.hasDerivAt_rpow_const (p := q) (Or.inl hx.ne')).const_mul c2)
  have heq : ∀ x : ℝ, 0 < x → (deriv fun y => c1 * y ^ p + c2 * y ^ q) =ᶠ[𝓝 x]
      fun y => c1 * (p * y ^ (p - 1)) + c2 * (q * y ^ (q - 1)) := fun x hx => by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact (hd y hy).deriv
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [(hd x hx).deriv]
    have h1 : 0 < c1 * (p * x ^ (p - 1)) := by positivity
    have h2 : 0 ≤ c2 * (q * x ^ (q - 1)) := by positivity
    linarith
  · have hd2 : HasDerivAt (fun y => c1 * (p * y ^ (p - 1)) + c2 * (q * y ^ (q - 1)))
        (c1 * (p * ((p - 1) * x ^ (p - 1 - 1))) + c2 * (q * ((q - 1) * x ^ (q - 1 - 1)))) x :=
      (((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hx.ne')).const_mul p).const_mul
        c1).add (((Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hx.ne')).const_mul q).const_mul
        c2)
    rw [(heq x hx).deriv_eq, hd2.deriv]
    have h1 : 0 < c1 * p * x ^ (p - 1 - 1) := by positivity
    have h2 : 0 ≤ c2 * q * x ^ (q - 1 - 1) := by positivity
    have h3 : c1 * (p * ((p - 1) * x ^ (p - 1 - 1))) = (p - 1) * (c1 * p * x ^ (p - 1 - 1)) := by
      ring
    have h4 : c2 * (q * ((q - 1) * x ^ (q - 1 - 1))) = (q - 1) * (c2 * q * x ^ (q - 1 - 1)) := by
      ring
    rw [h3, h4]
    nlinarith
  · have h := (tendsto_rpow_neg_nhdsGT_zero (show p - 1 < 0 by linarith)).const_mul_atTop
      (show 0 < c1 * p by positivity)
    refine tendsto_atTop_mono' _ ?_ h
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [(hd y hy).deriv]
    have hy' : (0 : ℝ) < y := hy
    have h2 : 0 ≤ c2 * (q * y ^ (q - 1)) := by positivity
    linarith
  · have h1 := (tendsto_rpow_neg_atTop (show 0 < 1 - p by linarith)).const_mul (c1 * p)
    have h2 := (tendsto_rpow_neg_atTop (show 0 < 1 - q by linarith)).const_mul (c2 * q)
    rw [mul_zero] at h1 h2
    have h := h1.add h2
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [(hd y hy).deriv, show -(1 - p) = p - 1 by ring, show -(1 - q) = q - 1 by ring]
    ring

/-- Cobb–Douglas in `(K, H, X)`: `K^α H^β X^{1−α−β}` (Acemoglu, (3.18), with `X = AL`). -/
noncomputable def augmentedCD (α β K H X : ℝ) : ℝ := K ^ α * H ^ β * X ^ (1 - α - β)

/-- A Cobb–Douglas term plus `c ≥ 0` times a second one:
`K^α H^β X^{1−α−β} + c K^{α'} H^{β'} X^{1−α'−β'}`. With `c = 0` this is `augmentedCD α β`;
with `α' + β' = 1` the second term does not use `X`. -/
noncomputable def augmentedTwoCD (α β c α' β' K H X : ℝ) : ℝ :=
  K ^ α * H ^ β * X ^ (1 - α - β) + c * (K ^ α' * H ^ β' * X ^ (1 - α' - β'))

/-- Constant returns for one Cobb–Douglas term. -/
theorem augmented_cd_term_crs {a b l K H X : ℝ} (hl : 0 < l) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hX : 0 ≤ X) : (l * K) ^ a * (l * H) ^ b * (l * X) ^ (1 - a - b) =
      l * (K ^ a * H ^ b * X ^ (1 - a - b)) := by
  rw [Real.mul_rpow hl.le hK, Real.mul_rpow hl.le hH, Real.mul_rpow hl.le hX]
  have : l ^ a * l ^ b * l ^ (1 - a - b) = l := by
    rw [← Real.rpow_add hl, ← Real.rpow_add hl, show a + b + (1 - a - b) = 1 by ring,
      Real.rpow_one]
  calc l ^ a * K ^ a * (l ^ b * H ^ b) * (l ^ (1 - a - b) * X ^ (1 - a - b))
      = (l ^ a * l ^ b * l ^ (1 - a - b)) * (K ^ a * H ^ b * X ^ (1 - a - b)) := by ring
    _ = l * (K ^ a * H ^ b * X ^ (1 - a - b)) := by rw [this]

/-- A Cobb–Douglas term is `C²` on the open orthant. -/
theorem augmented_cd_term_contDiffAt {a b : ℝ} {p : ℝ × ℝ × ℝ} (h1 : 0 < p.1) (h2 : 0 < p.2.1)
    (h3 : 0 < p.2.2) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ => p.1 ^ a * p.2.1 ^ b * p.2.2 ^ (1 - a - b)) p :=
  (((Real.contDiffAt_rpow_const_of_ne h1.ne').comp p contDiffAt_fst).mul
    ((Real.contDiffAt_rpow_const_of_ne h2.ne').comp p (contDiffAt_fst.comp p contDiffAt_snd))).mul
    ((Real.contDiffAt_rpow_const_of_ne h3.ne').comp p (contDiffAt_snd.comp p contDiffAt_snd))

/-- A Cobb–Douglas term with nonnegative exponents is continuous. -/
theorem augmented_cd_term_continuous {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    Continuous (fun p : ℝ × ℝ × ℝ => p.1 ^ a * p.2.1 ^ b * p.2.2 ^ (1 - a - b)) :=
  (((Real.continuous_rpow_const ha).comp continuous_fst).mul
    ((Real.continuous_rpow_const hb).comp (continuous_fst.comp continuous_snd))).mul
    ((Real.continuous_rpow_const (by linarith)).comp (continuous_snd.comp continuous_snd))

/-- Acemoglu, Example 3.2 setting: `K^α H^β X^{1−α−β} + c K^{α'} H^{β'} X^{1−α'−β'}` with
`α, β > 0`, `α + β < 1`, `c ≥ 0`, `α', β' > 0`, `α' + β' ≤ 1` satisfies Assumption 1′. -/
theorem augmentedTwoCD_assumption_1_prime {α β c α' β' : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < 1) (hc : 0 ≤ c) (hα' : 0 < α') (hβ' : 0 < β') (hαβ' : α' + β' ≤ 1) :
    assumption_1_prime (augmentedTwoCD α β c α' β') := by
  have hγ : 0 < 1 - α - β := by linarith
  have hγ' : 0 ≤ 1 - α' - β' := by linarith
  have hK : ∀ H X, 0 < H → 0 < X → (fun K' => augmentedTwoCD α β c α' β' K' H X) =
      fun y => (H ^ β * X ^ (1 - α - β)) * y ^ α + (c * (H ^ β' * X ^ (1 - α' - β'))) * y ^ α' :=
    fun H X _ _ => funext fun y => by unfold augmentedTwoCD; ring
  have hH : ∀ K X, 0 < K → 0 < X → (fun H' => augmentedTwoCD α β c α' β' K H' X) =
      fun y => (K ^ α * X ^ (1 - α - β)) * y ^ β + (c * (K ^ α' * X ^ (1 - α' - β'))) * y ^ β' :=
    fun K X _ _ => funext fun y => by unfold augmentedTwoCD; ring
  have hX : ∀ K H, 0 < K → 0 < H → (fun X' => augmentedTwoCD α β c α' β' K H X') =
      fun y => (K ^ α * H ^ β) * y ^ (1 - α - β) + (c * (K ^ α' * H ^ β')) * y ^ (1 - α' - β') :=
    fun K H _ _ => funext fun y => by unfold augmentedTwoCD; ring
  have tK : ∀ H X : ℝ, 0 < H → 0 < X → _ := fun H X hH0 hX0 =>
    augmented_twoPower (c1 := H ^ β * X ^ (1 - α - β)) (c2 := c * (H ^ β' * X ^ (1 - α' - β')))
      (by positivity) (by positivity) hα (by linarith) hα'.le (by linarith)
  have tH : ∀ K X : ℝ, 0 < K → 0 < X → _ := fun K X hK0 hX0 =>
    augmented_twoPower (c1 := K ^ α * X ^ (1 - α - β)) (c2 := c * (K ^ α' * X ^ (1 - α' - β')))
      (by positivity) (by positivity) hβ (by linarith) hβ'.le (by linarith)
  have tX : ∀ K H : ℝ, 0 < K → 0 < H → _ := fun K H hK0 hH0 =>
    augmented_twoPower (c1 := K ^ α * H ^ β) (c2 := c * (K ^ α' * H ^ β'))
      (by positivity) (by positivity) hγ (by linarith) hγ' (by linarith)
  refine ⟨fun K H X hK0 hH0 hX0 => ?_, ?_, ?_, fun K H X hK0 hH0 hX0 => ?_,
    fun K H X hK0 hH0 hX0 => ?_, fun K H X hK0 hH0 hX0 => ?_, fun K H X hK0 hH0 hX0 => ?_,
    fun K H X hK0 hH0 hX0 => ?_, fun K H X hK0 hH0 hX0 => ?_, fun l K H X hl hK0 hH0 hX0 => ?_⟩
  · unfold augmentedTwoCD; positivity
  · exact ((augmented_cd_term_continuous hα.le hβ.le hαβ.le).add (continuous_const.mul
      (augmented_cd_term_continuous hα'.le hβ'.le hαβ'))).continuousOn
  · intro p hp
    exact ((augmented_cd_term_contDiffAt hp.1 hp.2.1 hp.2.2).add (contDiffAt_const.mul
      (augmented_cd_term_contDiffAt hp.1 hp.2.1 hp.2.2))).contDiffWithinAt
  · rw [hK H X hH0 hX0]; exact (tK H X hH0 hX0).1 K hK0
  · rw [hH K X hK0 hX0]; exact (tH K X hK0 hX0).1 H hH0
  · rw [hX K H hK0 hH0]; exact (tX K H hK0 hH0).1 X hX0
  · rw [hK H X hH0 hX0]; exact (tK H X hH0 hX0).2.1 K hK0
  · rw [hH K X hK0 hX0]; exact (tH K X hK0 hX0).2.1 H hH0
  · rw [hX K H hK0 hH0]; exact (tX K H hK0 hH0).2.1 X hX0
  · unfold augmentedTwoCD
    rw [augmented_cd_term_crs hl hK0 hH0 hX0, augmented_cd_term_crs hl hK0 hH0 hX0]
    ring

/-- The same sums of Cobb–Douglas terms satisfy the Inada conditions, Assumption 2′. -/
theorem augmentedTwoCD_assumption_2_prime {α β c α' β' : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < 1) (hc : 0 ≤ c) (hα' : 0 < α') (hβ' : 0 < β') (hαβ' : α' + β' ≤ 1) :
    assumption_2_prime (augmentedTwoCD α β c α' β') := by
  have hγ : 0 < 1 - α - β := by linarith
  have hγ' : 0 ≤ 1 - α' - β' := by linarith
  have hK : ∀ H X, (fun K' => augmentedTwoCD α β c α' β' K' H X) =
      fun y => (H ^ β * X ^ (1 - α - β)) * y ^ α + (c * (H ^ β' * X ^ (1 - α' - β'))) * y ^ α' :=
    fun H X => funext fun y => by unfold augmentedTwoCD; ring
  have hH : ∀ K X, (fun H' => augmentedTwoCD α β c α' β' K H' X) =
      fun y => (K ^ α * X ^ (1 - α - β)) * y ^ β + (c * (K ^ α' * X ^ (1 - α' - β'))) * y ^ β' :=
    fun K X => funext fun y => by unfold augmentedTwoCD; ring
  have hX : ∀ K H, (fun X' => augmentedTwoCD α β c α' β' K H X') =
      fun y => (K ^ α * H ^ β) * y ^ (1 - α - β) + (c * (K ^ α' * H ^ β')) * y ^ (1 - α' - β') :=
    fun K H => funext fun y => by unfold augmentedTwoCD; ring
  have tK : ∀ H X : ℝ, 0 < H → 0 < X → _ := fun H X hH0 hX0 =>
    augmented_twoPower (c1 := H ^ β * X ^ (1 - α - β)) (c2 := c * (H ^ β' * X ^ (1 - α' - β')))
      (by positivity) (by positivity) hα (by linarith) hα'.le (by linarith)
  have tH : ∀ K X : ℝ, 0 < K → 0 < X → _ := fun K X hK0 hX0 =>
    augmented_twoPower (c1 := K ^ α * X ^ (1 - α - β)) (c2 := c * (K ^ α' * X ^ (1 - α' - β')))
      (by positivity) (by positivity) hβ (by linarith) hβ'.le (by linarith)
  have tX : ∀ K H : ℝ, 0 < K → 0 < H → _ := fun K H hK0 hH0 =>
    augmented_twoPower (c1 := K ^ α * H ^ β) (c2 := c * (K ^ α' * H ^ β'))
      (by positivity) (by positivity) hγ (by linarith) hγ' (by linarith)
  refine ⟨fun H X hH0 hX0 => ?_, fun H X hH0 hX0 => ?_, fun K X hK0 hX0 => ?_,
    fun K X hK0 hX0 => ?_, fun K H hK0 hH0 => ?_, fun K H hK0 hH0 => ?_⟩
  · rw [hK H X]; exact (tK H X hH0 hX0).2.2.1
  · rw [hK H X]; exact (tK H X hH0 hX0).2.2.2
  · rw [hH K X]; exact (tH K X hK0 hX0).2.2.1
  · rw [hH K X]; exact (tH K X hK0 hX0).2.2.2
  · rw [hX K H]; exact (tX K H hK0 hH0).2.2.1
  · rw [hX K H]; exact (tX K H hK0 hH0).2.2.2

/-- Cobb–Douglas is the `c = 0` case of `augmentedTwoCD`. -/
theorem augmentedCD_eq_twoCD (α β : ℝ) : augmentedCD α β = augmentedTwoCD α β 0 (1 / 2) (1 / 2) :=
  funext fun K => funext fun H => funext fun X => by simp [augmentedCD, augmentedTwoCD]

/-- Acemoglu, Example 3.2, MS p. 103: the Cobb–Douglas `K^α H^β (AL)^{1−α−β}` with `α, β > 0`
and `α + β < 1` satisfies Assumption 1′. -/
theorem example_3_2_assumption_1_prime {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) :
    assumption_1_prime (augmentedCD α β) := by
  rw [augmentedCD_eq_twoCD]
  exact augmentedTwoCD_assumption_1_prime hα hβ hαβ le_rfl one_half_pos one_half_pos
    (by norm_num)

/-- Acemoglu, Example 3.2, MS p. 103: the same Cobb–Douglas satisfies Assumption 2′. -/
theorem example_3_2_assumption_2_prime {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) :
    assumption_2_prime (augmentedCD α β) := by
  rw [augmentedCD_eq_twoCD]
  exact augmentedTwoCD_assumption_2_prime hα hβ hαβ le_rfl one_half_pos one_half_pos
    (by norm_num)

/-! ### Steady states and Proposition 3.1 -/

/-- Acemoglu, (3.14), MS p. 100: the `k̇ = 0` locus, `s_k f(k, h) − (δ_k + g + n) k = 0`. -/
def equation_3_14 (F : ℝ → ℝ → ℝ → ℝ) (sk δk g n k h : ℝ) : Prop :=
  sk * F k h 1 - (δk + g + n) * k = 0

/-- Acemoglu, (3.15), MS p. 100: the `ḣ = 0` locus, `s_h f(k, h) − (δ_h + g + n) h = 0`. -/
def equation_3_15 (F : ℝ → ℝ → ℝ → ℝ) (sh δh g n k h : ℝ) : Prop :=
  sh * F k h 1 - (δh + g + n) * h = 0

/-- Every steady state lies on the ray `h = (s_h a)/(s_k b) k`: both equations fix
`f(k, h) = a k / s_k = b h / s_h`. -/
theorem augmented_steady_ratio {F : ℝ → ℝ → ℝ → ℝ} {sk sh a b k h : ℝ} (hsk : 0 < sk)
    (hb : 0 < b) (h14 : sk * F k h 1 - a * k = 0) (h15 : sh * F k h 1 - b * h = 0) :
    h = sh * a / (sk * b) * k := by
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linear_combination (-sk) * h15 + sh * h14

/-- On the ray `h = ρ k`, `f(k, ρk) = k F(1, ρ, 1/k)` (constant returns). -/
theorem augmented_ray_value {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F) {k ρ : ℝ}
    (hk : 0 < k) (hρ : 0 < ρ) : F k (ρ * k) 1 = k * F 1 ρ (1 / k) := by
  have := hF.crs k 1 ρ (1 / k) hk one_pos hρ (by positivity)
  rwa [mul_one, mul_comm k ρ, mul_one_div_cancel hk.ne'] at this

/-- Acemoglu, Proposition 3.1 (uniqueness), MS p. 100: two steady states with `k, h > 0` are
equal (`h > 0` is not needed as a hypothesis). Only monotonicity and constant returns are used:
both lie on the ray
`h = (s_h a)/(s_k b) k`, along which `f(k, h)/k = F(1, ρ, 1/k)` is strictly decreasing. -/
theorem proposition_3_1_unique {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {sk sh δk δh g n k₁ h₁ k₂ h₂ : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (ha : 0 < δk + g + n)
    (hb : 0 < δh + g + n) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (e₁ : equation_3_14 F sk δk g n k₁ h₁) (f₁ : equation_3_15 F sh δh g n k₁ h₁)
    (e₂ : equation_3_14 F sk δk g n k₂ h₂) (f₂ : equation_3_15 F sh δh g n k₂ h₂) :
    k₁ = k₂ ∧ h₁ = h₂ := by
  unfold equation_3_14 at e₁ e₂
  unfold equation_3_15 at f₁ f₂
  set a := δk + g + n
  set b := δh + g + n
  set ρ := sh * a / (sk * b) with hρdef
  have hρ : 0 < ρ := by positivity
  have r₁ := augmented_steady_ratio hsk hb e₁ f₁
  have r₂ := augmented_steady_ratio hsk hb e₂ f₂
  rw [← hρdef] at r₁ r₂
  have v : ∀ k : ℝ, 0 < k → sk * F k (ρ * k) 1 - a * k = 0 → sk * F 1 ρ (1 / k) = a := by
    intro k hk he
    rw [augmented_ray_value hF hk hρ] at he
    have : k * (sk * F 1 ρ (1 / k) - a) = 0 := by linear_combination he
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hk.ne'
    · linarith
  rw [r₁] at e₁
  rw [r₂] at e₂
  have v₁ := v k₁ hk₁ e₁
  have v₂ := v k₂ hk₂ e₂
  have hinv : 1 / k₁ = 1 / k₂ := by
    refine (hF.monoX 1 ρ one_pos hρ).injOn (show (0 : ℝ) < 1 / k₁ by positivity)
      (show (0 : ℝ) < 1 / k₂ by positivity) ?_
    have : sk * (F 1 ρ (1 / k₁) - F 1 ρ (1 / k₂)) = 0 := by linear_combination v₁ - v₂
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hsk.ne'
    · simpa using sub_eq_zero.mp h
  have hk : k₁ = k₂ := by
    have := congrArg (fun x => 1 / x) hinv
    simpa using this
  exact ⟨hk, by rw [r₁, r₂, hk]⟩

/-- Acemoglu, Proposition 3.1 (existence), MS p. 100, exact form: a steady state with
`k, h > 0` exists iff `s_k F(1, ρ, X) = δ_k + g + n` for some `X > 0`, where
`ρ = s_h (δ_k + g + n)/(s_k (δ_h + g + n))`; the steady state is then `(1/X, ρ/X)`. -/
theorem proposition_3_1_exists_iff {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {sk sh δk δh g n : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (ha : 0 < δk + g + n)
    (hb : 0 < δh + g + n) :
    (∃ k h, 0 < k ∧ 0 < h ∧ equation_3_14 F sk δk g n k h ∧ equation_3_15 F sh δh g n k h) ↔
      ∃ X, 0 < X ∧ sk * F 1 (sh * (δk + g + n) / (sk * (δh + g + n))) X = δk + g + n := by
  unfold equation_3_14 equation_3_15
  set a := δk + g + n
  set b := δh + g + n
  set ρ := sh * a / (sk * b) with hρdef
  have hρ : 0 < ρ := by positivity
  constructor
  · rintro ⟨k, h, hk, hh, e, f⟩
    have r := augmented_steady_ratio hsk hb e f
    rw [← hρdef] at r
    rw [r, augmented_ray_value hF hk hρ] at e
    refine ⟨1 / k, by positivity, ?_⟩
    have : k * (sk * F 1 ρ (1 / k) - a) = 0 := by linear_combination e
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hk.ne'
    · linarith
  · rintro ⟨X, hX, hXe⟩
    have hv := augmented_ray_value hF (show (0 : ℝ) < 1 / X by positivity) hρ
    rw [one_div_one_div] at hv
    refine ⟨1 / X, ρ * (1 / X), by positivity, by positivity, ?_, ?_⟩
    · rw [hv]
      linear_combination (1 / X) * hXe
    · have hF1 : F 1 ρ X = a / sk := by field_simp; linarith
      rw [hv, hF1, hρdef]
      field_simp
      ring

/-- Acemoglu, Proposition 3.1, MS p. 100, corrected: under Assumption 1′, if effective labour
is essential (`F(K, H, 0) = 0`) and output along every ray `(1, ρ, X)` is unbounded in `X`,
there is a unique steady state with `k, h > 0`. (These two conditions replace the book's
appeal to Assumption 2′, which does not suffice: `proposition_3_1_printed_false`; they hold for
Cobb–Douglas: `proposition_3_1_cobbDouglas`.) -/
theorem proposition_3_1 {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1_prime F)
    (h0 : ∀ K H, 0 < K → 0 < H → F K H 0 = 0)
    (hinf : ∀ ρ, 0 < ρ → Tendsto (fun X => F 1 ρ X) atTop atTop)
    {sk sh δk δh g n : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (ha : 0 < δk + g + n)
    (hb : 0 < δh + g + n) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ equation_3_14 F sk δk g n p.1 p.2 ∧
      equation_3_15 F sh δh g n p.1 p.2 := by
  have hF := h1.monotoneCRS
  set ρ := sh * (δk + g + n) / (sk * (δh + g + n)) with hρdef
  have hρ : 0 < ρ := by positivity
  have hex : ∃ X, 0 < X ∧ sk * F 1 ρ X = δk + g + n := by
    obtain ⟨X₁, hX₁, hX₁0⟩ := (((hinf ρ hρ).eventually_gt_atTop ((δk + g + n) / sk)).and
      (eventually_gt_atTop 0)).exists
    have hc : ContinuousOn (fun X => F 1 ρ X) (Icc 0 X₁) := by
      refine h1.continuous.comp (continuous_const.prodMk
        (continuous_const.prodMk continuous_id)).continuousOn ?_
      intro X hX
      exact ⟨mem_Ici.mpr zero_le_one, mem_Ici.mpr hρ.le, mem_Ici.mpr hX.1⟩
    have h00 : F 1 ρ 0 = 0 := h0 1 ρ one_pos hρ
    have hpos : 0 < (δk + g + n) / sk := by positivity
    obtain ⟨X, hXI, hXe⟩ := intermediate_value_Icc hX₁0.le hc
      ⟨by simp only [h00]; exact hpos.le, hX₁.le⟩
    have hXne : X ≠ 0 := by
      rintro rfl
      simp only [h00] at hXe
      exact hpos.ne' hXe.symm
    refine ⟨X, lt_of_le_of_ne hXI.1 (Ne.symm hXne), ?_⟩
    simp only at hXe
    rw [hXe]
    field_simp
  obtain ⟨k, h, hk, hh, e, f⟩ := (proposition_3_1_exists_iff hF hsk hsh ha hb).mpr hex
  refine ⟨(k, h), ⟨hk, hh, e, f⟩, ?_⟩
  rintro ⟨k', h'⟩ ⟨hk', hh', e', f'⟩
  obtain ⟨r1, r2⟩ := proposition_3_1_unique hF hsk hsh ha hb hk' hk e' f' e f
  exact Prod.ext r1 r2

/-- The extra conditions of the corrected `proposition_3_1` hold for Cobb–Douglas: effective
labour is essential and `F(1, ρ, X) = ρ^β X^{1−α−β} → ∞`. -/
theorem proposition_3_1_cobbDouglas {α β : ℝ} (hαβ : α + β < 1) :
    (∀ K H, 0 < K → 0 < H → augmentedCD α β K H 0 = 0) ∧
      ∀ ρ, 0 < ρ → Tendsto (fun X => augmentedCD α β 1 ρ X) atTop atTop := by
  have hγ : 0 < 1 - α - β := by linarith
  refine ⟨fun K H _ _ => by simp [augmentedCD, Real.zero_rpow hγ.ne'], fun ρ hρ => ?_⟩
  have h := (tendsto_rpow_atTop hγ).const_mul_atTop (show 0 < ρ ^ β by positivity)
  refine h.congr fun X => ?_
  simp [augmentedCD]

/-- The `F` of `proposition_3_1_printed_false`: `K^{1/3}H^{1/3}X^{1/3} + K^{1/2}H^{1/2}`. -/
theorem augmented_counterexample_assumptions :
    assumption_1_prime (augmentedTwoCD (1 / 3) (1 / 3) 1 (1 / 2) (1 / 2)) ∧
      assumption_2_prime (augmentedTwoCD (1 / 3) (1 / 3) 1 (1 / 2) (1 / 2)) := by
  constructor
  · exact augmentedTwoCD_assumption_1_prime (by norm_num) (by norm_num) (by norm_num) zero_le_one
      (by norm_num) (by norm_num) (by norm_num)
  · exact augmentedTwoCD_assumption_2_prime (by norm_num) (by norm_num) (by norm_num) zero_le_one
      (by norm_num) (by norm_num) (by norm_num)

/-- Acemoglu, Proposition 3.1 (existence), MS p. 100, is false as printed: Assumptions 1′–2′
do not give a steady state. For `F = K^{1/3}H^{1/3}X^{1/3} + K^{1/2}H^{1/2}` (which satisfies
both, `augmented_counterexample_assumptions`) with `s_k = s_h = 1/2`, `δ_k = δ_h = 1/10`,
`g = n = 0`, any steady state would have `h = k` and `(k^{2/3} + k)/2 = k/10`. The term
`(KH)^{1/2}` makes `(K, H)` jointly an AK technology. -/
theorem proposition_3_1_printed_false :
    ¬ ∀ F : ℝ → ℝ → ℝ → ℝ, assumption_1_prime F → assumption_2_prime F →
      ∀ sk sh δk δh g n : ℝ, 0 < sk → 0 < sh → sk + sh ≤ 1 → 0 < δk → 0 < δh → 0 ≤ g →
        0 ≤ n → ∃ k h, 0 < k ∧ 0 < h ∧ equation_3_14 F sk δk g n k h ∧
          equation_3_15 F sh δh g n k h := by
  intro H
  obtain ⟨k, h, hk, hh, e, f⟩ := H _ augmented_counterexample_assumptions.1
    augmented_counterexample_assumptions.2 (1 / 2) (1 / 2) (1 / 10) (1 / 10) 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl
  unfold equation_3_14 at e
  unfold equation_3_15 at f
  have r := augmented_steady_ratio (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 10 + 0 + 0 by norm_num) e f
  have hρ : (1 : ℝ) / 2 * (1 / 10 + 0 + 0) / (1 / 2 * (1 / 10 + 0 + 0)) = 1 := by norm_num
  rw [hρ, one_mul] at r
  subst r
  unfold augmentedTwoCD at e
  have hkk : h ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) = h := by
    rw [← Real.rpow_add hk, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hpos : 0 < h ^ (1 / 3 : ℝ) * h ^ (1 / 3 : ℝ) := by positivity
  rw [Real.one_rpow, Real.one_rpow, hkk] at e
  nlinarith

/-! ### Euler's theorem and the slopes (3.16)–(3.17) -/

/-- Euler's theorem for the three-input constant-returns `F` of Assumption 1′:
`F = F_K K + F_H H + F_X X` on the open orthant. -/
theorem augmented_euler {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1_prime F) {k h X : ℝ}
    (hk : 0 < k) (hh : 0 < h) (hX : 0 < X) :
    F k h X = deriv (fun K' => F K' h X) k * k + deriv (fun H' => F k H' X) h * h +
      deriv (fun X' => F k h X') X * X := by
  set G : ℝ × ℝ × ℝ → ℝ := fun p => F p.1 p.2.1 p.2.2 with hG
  have hmem : Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (k, h, X) :=
    (isOpen_Ioi.prod (isOpen_Ioi.prod isOpen_Ioi)).mem_nhds ⟨hk, hh, hX⟩
  have hd : HasFDerivAt G (fderiv ℝ G (k, h, X)) (k, h, X) :=
    ((h1.smooth.contDiffAt hmem).differentiableAt (by norm_num)).hasFDerivAt
  set L := fderiv ℝ G (k, h, X)
  have dK : HasDerivAt (fun K' => F K' h X) (L (1, 0, 0)) k := by
    have := hd.comp_hasDerivAt (x := k) (f := fun K' => (K', h, X))
      ((hasDerivAt_id k).prodMk (hasDerivAt_const k (h, X)))
    exact this
  have dH : HasDerivAt (fun H' => F k H' X) (L (0, 1, 0)) h := by
    have := hd.comp_hasDerivAt (x := h) (f := fun H' => (k, H', X))
      ((hasDerivAt_const h k).prodMk ((hasDerivAt_id h).prodMk (hasDerivAt_const h X)))
    exact this
  have dX : HasDerivAt (fun X' => F k h X') (L (0, 0, 1)) X := by
    have := hd.comp_hasDerivAt (x := X) (f := fun X' => (k, h, X'))
      ((hasDerivAt_const X k).prodMk ((hasDerivAt_const X h).prodMk (hasDerivAt_id X)))
    exact this
  have dl : HasDerivAt (fun l => G (l * k, l * h, l * X)) (L (k, h, X)) 1 := by
    have hf : HasDerivAt (fun l : ℝ => (l * k, l * h, l * X)) (k, h, X) 1 := by
      have e1 := (hasDerivAt_id (1 : ℝ)).mul_const k
      have e2 := (hasDerivAt_id (1 : ℝ)).mul_const h
      have e3 := (hasDerivAt_id (1 : ℝ)).mul_const X
      simp only [id, one_mul] at e1 e2 e3
      exact e1.prodMk (e2.prodMk e3)
    have hd1 : HasFDerivAt G L ((fun l : ℝ => (l * k, l * h, l * X)) 1) := by simpa using hd
    exact hd1.comp_hasDerivAt (x := 1) hf
  have dl' : HasDerivAt (fun l => G (l * k, l * h, l * X)) (F k h X) 1 := by
    have e : HasDerivAt (fun l : ℝ => l * F k h X) (F k h X) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const (F k h X)
    refine e.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with l hl
    exact h1.crs l k h X hl hk.le hh.le hX.le
  have hsplit : ((k, h, X) : ℝ × ℝ × ℝ) =
      k • ((1, 0, 0) : ℝ × ℝ × ℝ) + h • ((0, 1, 0) : ℝ × ℝ × ℝ) + X • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    ext <;> simp
  have hL : L (k, h, X) = k * L (1, 0, 0) + h * L (0, 1, 0) + X * L (0, 0, 1) := by
    rw [hsplit, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
  rw [dK.deriv, dH.deriv, dX.deriv, dl'.unique dl, hL]
  ring

/-- Acemoglu, (3.16)–(3.17) and the slope comparison in the proof of Proposition 3.1, MS
pp. 100–102: at a steady state with `k, h > 0`, writing `f_k, f_h` for the partials at
`(k, h, 1)`, the numerators `(δ_k+g+n) − s_k f_k` and `(δ_h+g+n) − s_h f_h` are positive, both
loci have positive slope, and the `ḣ = 0` slope `s_h f_k/((δ_h+g+n) − s_h f_h)` is below the
`k̇ = 0` slope `((δ_k+g+n) − s_k f_k)/(s_k f_h)`. The key inequality `f_k k + f_h h < f` comes
from Euler's theorem and `F_X > 0` (the book invokes strict joint concavity of `f`, which
Assumption 1′ does not give). The slope formulas themselves are the implicit-function-theorem
values the book writes; only their signs and comparison are proved here. -/
theorem equation_3_16_3_17 {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1_prime F)
    {sk sh δk δh g n k h : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (hk : 0 < k) (hh : 0 < h)
    (e : equation_3_14 F sk δk g n k h) (f : equation_3_15 F sh δh g n k h) :
    deriv (fun K' => F K' h 1) k * k + deriv (fun H' => F k H' 1) h * h < F k h 1 ∧
      0 < (δk + g + n) - sk * deriv (fun K' => F K' h 1) k ∧
      0 < (δh + g + n) - sh * deriv (fun H' => F k H' 1) h ∧
      0 < ((δk + g + n) - sk * deriv (fun K' => F K' h 1) k) /
        (sk * deriv (fun H' => F k H' 1) h) ∧
      0 < sh * deriv (fun K' => F K' h 1) k / ((δh + g + n) - sh * deriv (fun H' => F k H' 1) h) ∧
      sh * deriv (fun K' => F K' h 1) k / ((δh + g + n) - sh * deriv (fun H' => F k H' 1) h) <
        ((δk + g + n) - sk * deriv (fun K' => F K' h 1) k) /
          (sk * deriv (fun H' => F k H' 1) h) := by
  unfold equation_3_14 at e
  unfold equation_3_15 at f
  set a := δk + g + n
  set b := δh + g + n
  set fk := deriv (fun K' => F K' h 1) k
  set fh := deriv (fun H' => F k H' 1) h
  set fx := deriv (fun X' => F k h X') 1
  set y := F k h 1
  have hfk : 0 < fk := h1.FK_pos k h 1 hk hh one_pos
  have hfh : 0 < fh := h1.FH_pos k h 1 hk hh one_pos
  have hfx : 0 < fx := h1.FX_pos k h 1 hk hh one_pos
  have hy : 0 < y := h1.monotoneCRS.pos k h 1 hk hh one_pos
  have heul : y = fk * k + fh * h + fx * 1 := augmented_euler h1 hk hh one_pos
  have hak : a * k = sk * y := by linarith
  have hbh : b * h = sh * y := by linarith
  have hA : 0 < a - sk * fk := by
    have : (a - sk * fk) * k = sk * (fh * h + fx) := by rw [sub_mul, hak, heul]; ring
    have h2 : 0 < (a - sk * fk) * k := by rw [this]; positivity
    exact pos_of_mul_pos_left h2 hk.le
  have hB : 0 < b - sh * fh := by
    have : (b - sh * fh) * h = sh * (fk * k + fx) := by rw [sub_mul, hbh, heul]; ring
    have h2 : 0 < (b - sh * fh) * h := by rw [this]; positivity
    exact pos_of_mul_pos_left h2 hh.le
  refine ⟨by nlinarith, hA, hB, by positivity, by positivity, ?_⟩
  rw [div_lt_div_iff₀ hB (by positivity)]
  have key : (a - sk * fk) * (b - sh * fh) * (k * h) - sh * fk * (sk * fh) * (k * h) =
      sk * sh * y * fx := by
    have e1 : (a - sk * fk) * k = sk * (y - fk * k) := by rw [sub_mul, hak]; ring
    have e2 : (b - sh * fh) * h = sh * (y - fh * h) := by rw [sub_mul, hbh]; ring
    calc (a - sk * fk) * (b - sh * fh) * (k * h) - sh * fk * (sk * fh) * (k * h)
        = ((a - sk * fk) * k) * ((b - sh * fh) * h) - sh * fk * (sk * fh) * (k * h) := by ring
      _ = sk * (y - fk * k) * (sh * (y - fh * h)) - sh * fk * (sk * fh) * (k * h) := by
          rw [e1, e2]
      _ = sk * sh * y * (y - fk * k - fh * h) := by ring
      _ = sk * sh * y * fx := by rw [heul]; ring
  have hkh : 0 < k * h := mul_pos hk hh
  have : 0 < sk * sh * y * fx := by positivity
  nlinarith

/-! ### Exercise 3.7: comparative statics -/

/-- The comparative-statics step: if the parameters move to `s_k' ≥ s_k`, `a' ≤ a` and the new
steady state has `k₂/k₁ ≤ h₂/h₁`, then `k₁ ≤ k₂`. -/
theorem augmented_compstat_core {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {sk a sk' a' k₁ h₁ k₂ h₂ : ℝ} (hsk : 0 < sk) (hk₁ : 0 < k₁) (hh₁ : 0 < h₁) (hk₂ : 0 < k₂)
    (hh₂ : 0 < h₂) (e₁ : sk * F k₁ h₁ 1 = a * k₁) (e₂ : sk' * F k₂ h₂ 1 = a' * k₂)
    (hs : sk ≤ sk') (ha : a' ≤ a) (hle : k₂ / k₁ ≤ h₂ / h₁) : k₁ ≤ k₂ := by
  by_contra hlt
  rw [not_le] at hlt
  have hlow := augmented_ratio_lower hF hk₂ hh₂ hk₁ hh₁ hle
  have hgt : F k₁ h₁ 1 < F k₁ h₁ (k₁ / k₂) :=
    hF.monoX k₁ h₁ hk₁ hh₁ (mem_Ioi.mpr one_pos) (show (0 : ℝ) < k₁ / k₂ by positivity)
      (by rw [lt_div_iff₀ hk₂]; linarith)
  have h1 : F k₁ h₁ 1 / k₁ < F k₂ h₂ 1 / k₂ :=
    lt_of_lt_of_le (div_lt_div_of_pos_right hgt hk₁) hlow
  have hs' : 0 < sk' := lt_of_lt_of_le hsk hs
  have hF1 : 0 < F k₁ h₁ 1 / k₁ := div_pos (hF.pos k₁ h₁ 1 hk₁ hh₁ one_pos) hk₁
  have ea : sk * (F k₁ h₁ 1 / k₁) = a := by field_simp; linarith
  have ea' : sk' * (F k₂ h₂ 1 / k₂) = a' := by field_simp; linarith
  nlinarith [mul_lt_mul_of_pos_left h1 hs', mul_le_mul_of_nonneg_right hs hF1.le]

/-- Acemoglu, Exercise 3.7, MS p. 127 (weak form): if `s_k, s_h` weakly rise and
`a = δ_k + g + n`, `b = δ_h + g + n` weakly fall, both steady-state ratios weakly rise. -/
theorem exercise_3_7_monotone {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {sk sh a b sk' sh' a' b' k₁ h₁ k₂ h₂ : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (hk₁ : 0 < k₁)
    (hh₁ : 0 < h₁) (hk₂ : 0 < k₂) (hh₂ : 0 < h₂) (e₁ : sk * F k₁ h₁ 1 = a * k₁)
    (f₁ : sh * F k₁ h₁ 1 = b * h₁) (e₂ : sk' * F k₂ h₂ 1 = a' * k₂)
    (f₂ : sh' * F k₂ h₂ 1 = b' * h₂) (hs : sk ≤ sk') (hs' : sh ≤ sh') (ha : a' ≤ a)
    (hb : b' ≤ b) : k₁ ≤ k₂ ∧ h₁ ≤ h₂ := by
  rcases le_total (k₂ / k₁) (h₂ / h₁) with hle | hle
  · have hk := augmented_compstat_core hF hsk hk₁ hh₁ hk₂ hh₂ e₁ e₂ hs ha hle
    refine ⟨hk, ?_⟩
    have h1 : 1 ≤ k₂ / k₁ := by rw [le_div_iff₀ hk₁]; linarith
    have h2 : 1 ≤ h₂ / h₁ := le_trans h1 hle
    rwa [le_div_iff₀ hh₁, one_mul] at h2
  · have hh := augmented_compstat_core hF.swap hsh hh₁ hk₁ hh₂ hk₂ f₁ f₂ hs' hb hle
    refine ⟨?_, hh⟩
    have h1 : 1 ≤ h₂ / h₁ := by rw [le_div_iff₀ hh₁]; linarith
    have h2 : 1 ≤ k₂ / k₁ := le_trans h1 hle
    rwa [le_div_iff₀ hk₁, one_mul] at h2

/-- The strictness step: with `s_k' ≥ s_k`, `a' ≤ a`, the new steady state cannot keep `k`
unchanged while raising `h`. -/
theorem augmented_compstat_strict_core {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {sk a sk' a' k₁ h₁ h₂ : ℝ} (hsk : 0 < sk) (hk₁ : 0 < k₁) (hh₁ : 0 < h₁)
    (e₁ : sk * F k₁ h₁ 1 = a * k₁) (e₂ : sk' * F k₁ h₂ 1 = a' * k₁) (hs : sk ≤ sk')
    (ha : a' ≤ a) (hlt : h₁ < h₂) : False := by
  have hgt : F k₁ h₁ 1 < F k₁ h₂ 1 :=
    hF.monoH k₁ 1 hk₁ one_pos hh₁ (show (0 : ℝ) < h₂ by linarith) hlt
  have hF2 : 0 < F k₁ h₂ 1 := hF.pos k₁ h₂ 1 hk₁ (by linarith) one_pos
  linarith [mul_lt_mul_of_pos_left hgt hsk, mul_le_mul_of_nonneg_right hs hF2.le,
    mul_le_mul_of_nonneg_right ha hk₁.le]

/-- Acemoglu, Exercise 3.7, MS p. 127 (strict form): if `s_k, s_h` weakly rise and
`a = δ_k + g + n`, `b = δ_h + g + n` weakly fall, at least one strictly, then both
steady-state ratios strictly rise. -/
theorem exercise_3_7_strict {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {sk sh a b sk' sh' a' b' k₁ h₁ k₂ h₂ : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (hk₁ : 0 < k₁)
    (hh₁ : 0 < h₁) (hk₂ : 0 < k₂) (hh₂ : 0 < h₂) (e₁ : sk * F k₁ h₁ 1 = a * k₁)
    (f₁ : sh * F k₁ h₁ 1 = b * h₁) (e₂ : sk' * F k₂ h₂ 1 = a' * k₂)
    (f₂ : sh' * F k₂ h₂ 1 = b' * h₂) (hs : sk ≤ sk') (hs' : sh ≤ sh') (ha : a' ≤ a)
    (hb : b' ≤ b) (hstrict : sk < sk' ∨ sh < sh' ∨ a' < a ∨ b' < b) : k₁ < k₂ ∧ h₁ < h₂ := by
  obtain ⟨hk, hh⟩ := exercise_3_7_monotone hF hsk hsh hk₁ hh₁ hk₂ hh₂ e₁ f₁ e₂ f₂ hs hs' ha hb
  have both : k₁ = k₂ → h₁ = h₂ → False := by
    rintro rfl rfl
    have hy : 0 < F k₁ h₁ 1 := hF.pos k₁ h₁ 1 hk₁ hh₁ one_pos
    rcases hstrict with h | h | h | h
    · nlinarith [mul_le_mul_of_nonneg_right ha hk₁.le]
    · nlinarith [mul_le_mul_of_nonneg_right hb hh₁.le]
    · nlinarith [mul_le_mul_of_nonneg_right hs hy.le]
    · nlinarith [mul_le_mul_of_nonneg_right hs' hy.le]
  refine ⟨lt_of_le_of_ne hk fun hkeq => ?_, lt_of_le_of_ne hh fun hheq => ?_⟩
  · rcases lt_or_eq_of_le hh with hlt | heq
    · subst hkeq
      exact augmented_compstat_strict_core hF hsk hk₁ hh₁ e₁ e₂ hs ha hlt
    · exact both hkeq heq
  · rcases lt_or_eq_of_le hk with hlt | heq
    · subst hheq
      exact augmented_compstat_strict_core hF.swap hsh hh₁ hk₁ f₁ f₂ hs' hb hlt
    · exact both heq hheq

/-- Acemoglu, Exercise 3.7, MS p. 127: a higher `s_k` raises both `k*` and `h*`. -/
theorem exercise_3_7_sk {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1_prime F)
    {sk sk' sh δk δh g n k₁ h₁ k₂ h₂ : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (hlt : sk < sk')
    (hk₁ : 0 < k₁) (hh₁ : 0 < h₁) (hk₂ : 0 < k₂) (hh₂ : 0 < h₂)
    (e₁ : equation_3_14 F sk δk g n k₁ h₁) (f₁ : equation_3_15 F sh δh g n k₁ h₁)
    (e₂ : equation_3_14 F sk' δk g n k₂ h₂) (f₂ : equation_3_15 F sh δh g n k₂ h₂) :
    k₁ < k₂ ∧ h₁ < h₂ := by
  unfold equation_3_14 at e₁ e₂
  unfold equation_3_15 at f₁ f₂
  exact exercise_3_7_strict (a := δk + g + n) (b := δh + g + n) (a' := δk + g + n)
    (b' := δh + g + n) h1.monotoneCRS hsk hsh hk₁ hh₁ hk₂ hh₂ (by linarith) (by linarith)
    (by linarith) (by linarith) hlt.le le_rfl le_rfl le_rfl (Or.inl hlt)

/-- Acemoglu, Exercise 3.7, MS p. 127: a higher `s_h` raises both `k*` and `h*`. -/
theorem exercise_3_7_sh {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1_prime F)
    {sk sh sh' δk δh g n k₁ h₁ k₂ h₂ : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (hlt : sh < sh')
    (hk₁ : 0 < k₁) (hh₁ : 0 < h₁) (hk₂ : 0 < k₂) (hh₂ : 0 < h₂)
    (e₁ : equation_3_14 F sk δk g n k₁ h₁) (f₁ : equation_3_15 F sh δh g n k₁ h₁)
    (e₂ : equation_3_14 F sk δk g n k₂ h₂) (f₂ : equation_3_15 F sh' δh g n k₂ h₂) :
    k₁ < k₂ ∧ h₁ < h₂ := by
  unfold equation_3_14 at e₁ e₂
  unfold equation_3_15 at f₁ f₂
  exact exercise_3_7_strict (a := δk + g + n) (b := δh + g + n) (a' := δk + g + n)
    (b' := δh + g + n) h1.monotoneCRS hsk hsh hk₁ hh₁ hk₂ hh₂ (by linarith) (by linarith)
    (by linarith) (by linarith) le_rfl hlt.le le_rfl le_rfl (Or.inr (Or.inl hlt))

/-- Acemoglu, Exercise 3.7, MS p. 127: a higher population growth rate `n` lowers both `k*` and
`h*` (it raises both effective depreciation rates `δ_k + g + n` and `δ_h + g + n`). -/
theorem exercise_3_7_n {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1_prime F)
    {sk sh δk δh g n n' k₁ h₁ k₂ h₂ : ℝ} (hsk : 0 < sk) (hsh : 0 < sh) (hlt : n < n')
    (hk₁ : 0 < k₁) (hh₁ : 0 < h₁) (hk₂ : 0 < k₂) (hh₂ : 0 < h₂)
    (e₁ : equation_3_14 F sk δk g n k₁ h₁) (f₁ : equation_3_15 F sh δh g n k₁ h₁)
    (e₂ : equation_3_14 F sk δk g n' k₂ h₂) (f₂ : equation_3_15 F sh δh g n' k₂ h₂) :
    k₂ < k₁ ∧ h₂ < h₁ := by
  unfold equation_3_14 at e₁ e₂
  unfold equation_3_15 at f₁ f₂
  exact exercise_3_7_strict (a := δk + g + n') (b := δh + g + n') (a' := δk + g + n)
    (b' := δh + g + n) h1.monotoneCRS hsk hsh hk₂ hh₂ hk₁ hh₁ (by linarith) (by linarith)
    (by linarith) (by linarith) le_rfl le_rfl (by linarith) (by linarith)
    (Or.inr (Or.inr (Or.inl (by linarith))))

/-! ### The laws of motion of `k` and `h` -/

/-- Acemoglu, MS p. 100: from `K̇ = s_k F(K, H, AL) − δ_k K`, `Ȧ/A = g` and `L̇/L = n`, the
effective ratio `k = K/(AL)` satisfies `k̇ = s_k f(k, h) − (δ_k + g + n) k` with
`f(k, h) = F(k, h, 1)` (constant returns). -/
theorem augmented_law_of_motion {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {K H A L : ℝ → ℝ} {sk δk g n t : ℝ} (hK : 0 < K t) (hH : 0 < H t) (hA : 0 < A t)
    (hL : 0 < L t) (dK : HasDerivAt K (sk * F (K t) (H t) (A t * L t) - δk * K t) t)
    (dA : HasDerivAt A (g * A t) t) (dL : HasDerivAt L (n * L t) t) :
    HasDerivAt (fun s => K s / (A s * L s))
      (sk * F (K t / (A t * L t)) (H t / (A t * L t)) 1 - (δk + g + n) * (K t / (A t * L t)))
      t := by
  have hX : 0 < A t * L t := mul_pos hA hL
  have hc := hF.crs (A t * L t) (K t / (A t * L t)) (H t / (A t * L t)) 1 hX (by positivity)
    (by positivity) one_pos
  rw [mul_div_cancel₀ _ hX.ne', mul_div_cancel₀ _ hX.ne', mul_one] at hc
  refine (dK.div (dA.mul dL) hX.ne').congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [hc]
  field_simp
  ring

/-- Acemoglu, MS p. 100: the same for `h = H/(AL)`:
`ḣ = s_h f(k, h) − (δ_h + g + n) h` (by the `K ↔ H` symmetry). -/
theorem augmented_law_of_motion_h {F : ℝ → ℝ → ℝ → ℝ} (hF : AugmentedMonotoneCRS F)
    {K H A L : ℝ → ℝ} {sh δh g n t : ℝ} (hK : 0 < K t) (hH : 0 < H t) (hA : 0 < A t)
    (hL : 0 < L t) (dH : HasDerivAt H (sh * F (K t) (H t) (A t * L t) - δh * H t) t)
    (dA : HasDerivAt A (g * A t) t) (dL : HasDerivAt L (n * L t) t) :
    HasDerivAt (fun s => H s / (A s * L s))
      (sh * F (K t / (A t * L t)) (H t / (A t * L t)) 1 - (δh + g + n) * (H t / (A t * L t)))
      t :=
  augmented_law_of_motion (F := fun K H X => F H K X) hF.swap hH hK hA hL dH dA dL

end AugmentedSolow

end Acemoglu.SolowData
