/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluPoliticalEconomy.OligarchyGames

/-!
# The baseline model of distributional conflict and growth (Acemoglu, §§22.2.1–22.2.3)

Acemoglu, *Introduction to Modern Economic Growth*, §§22.2.1–22.2.3, MS pp. 938–949, and
Exercise 22.1 (MS p. 1014). Risk-neutral agents, a neoclassical per-worker technology `f` with
derivative `f'`, one-period tax commitment, full employment ((22.6)); quantities per worker.

Assumptions on `f` (`taxGrowth_Neoclassical`): `f` continuous on `[0, ∞)`, `f(0) = 0`,
differentiable on `(0, ∞)` with `f' > 0` strictly decreasing and continuous, and the Inada
limits `f' → ∞` at `0⁺`, `f' → 0` at `∞`. Instance: `f(k) = 2√k` (`taxGrowth_sqrt_neoclassical`).

* `f'` maps `(0, ∞)` onto `(0, ∞)` (`taxGrowth_fp_surj`); (22.11) defines
  `k̂(τ) = (f')⁻¹((β⁻¹ + δ − 1)/(1 − τ))` for `τ < 1` (`taxGrowth_khat`, `equation_22_11`), and
  `k* = k̂(0)` solves (22.4) (`equation_22_4`).
* (22.10): `k > 0` satisfies the Euler equation iff `k = k̂(τ)` (`equation_22_10`), and `k̂(τ)` is
  the unique maximiser over `k ≥ 0` of the per-period investment problem
  `β((1 − τ)f(k) + (1 − δ)k) − k` (`taxGrowth_khat_max`).
* (22.9): with linear utility the entrepreneur's lifetime payoff splits into the initial term
  and one investment problem per date (`equation_22_9`).
* Proposition 22.1: for every tax sequence with `τ(s) < 1` the unique economic equilibrium is
  `k(s) = k̂(τ(s))` (`proposition_22_1`), with wage `ŵ(τ(s))` of (22.13).
* (22.12): `k̂' = f'(k̂)/((1 − τ)f''(k̂)) < 0` (`equation_22_12`); `k̂` is strictly decreasing and
  continuous (`taxGrowth_khat_strictAnti`, `taxGrowth_khat_continuousAt`), tends to `0` as
  `τ → 1` (`taxGrowth_khat_tendsto`).
* (22.14)–(22.16), Exercise 22.1: the revenue `R(τ) = τf(k̂(τ))` vanishes at `0`, is positive on
  `(0, 1)`, tends to `0` at `1` and has a global maximiser `τ̂ ∈ (0, 1)` on `[0, 1)`
  (`exercise_22_1`); at it the first-order condition (22.16) holds (`equation_22_16`).
* Proposition 22.2: `k̂(τ̂) < k*` and `ŵ(τ̂) < w*` (`proposition_22_2`); the elite's SPE prescribe a
  revenue maximiser after every history, and with a unique maximiser the unique SPE is the
  constant (Markov) tax `τ̂` (`proposition_22_2_spe`). Uniqueness of the equilibrium as printed
  needs a unique global maximiser of `R` (which (22.16) does not give; it holds in the
  Cobb–Douglas case, `proposition_22_2_cd`).
* MS p. 948: the equilibrium is not Pareto inefficient given the linear-tax instruments: a policy
  giving the elite at least their equilibrium transfer in every period must tax at a revenue
  maximiser and give nothing to workers and the middle class (`taxGrowth_not_pareto`,
  `taxGrowth_not_pareto_seq`).
-/

namespace Acemoglu.PoliticalEconomy

open Set Real Filter Topology

section Technology

/-- The book's Assumptions 1–2 on the per-worker technology, as used in §22.2. -/
def taxGrowth_Neoclassical (f fp : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧ f 0 = 0 ∧ (∀ k, 0 < k → HasDerivAt f (fp k) k) ∧
    (∀ k, 0 < k → 0 < fp k) ∧ StrictAntiOn fp (Ioi 0) ∧ ContinuousOn fp (Ioi 0) ∧
    Tendsto fp (𝓝[>] 0) atTop ∧ Tendsto fp atTop (𝓝 0)

/-- Inada and continuity: `f'` maps `(0, ∞)` onto `(0, ∞)`. -/
theorem taxGrowth_fp_surj {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {y : ℝ}
    (hy : 0 < y) : ∃ k, 0 < k ∧ fp k = y := by
  obtain ⟨-, -, -, -, hanti, hcont, h0, hinf⟩ := hF
  obtain ⟨a, ha1, ha0⟩ := ((h0.eventually (eventually_gt_atTop y)).and
    self_mem_nhdsWithin).exists
  obtain ⟨b, hb1, hb2⟩ := ((hinf.eventually (gt_mem_nhds hy)).and
    (eventually_gt_atTop a)).exists
  have ha0' : (0 : ℝ) < a := ha0
  have hab : a ≤ b := hb2.le
  have hsub := intermediate_value_Icc' hab (hcont.mono (fun x hx => lt_of_lt_of_le ha0' hx.1))
  obtain ⟨k, hk, hfk⟩ := hsub ⟨hb1.le, ha1.le⟩
  exact ⟨k, lt_of_lt_of_le ha0' hk.1, hfk⟩

/-- `f'` is injective on `(0, ∞)`. -/
theorem taxGrowth_fp_inj {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {k k' : ℝ}
    (hk : 0 < k) (hk' : 0 < k') (h : fp k = fp k') : k = k' :=
  hF.2.2.2.2.1.injOn hk hk' h

/-- The user cost `β⁻¹ + δ − 1 > 0`. -/
theorem taxGrowth_cost_pos {β δ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) :
    0 < β⁻¹ + δ - 1 := by
  have : 1 < β⁻¹ := one_lt_inv₀ hβ0 |>.2 hβ1
  linarith

/-- Acemoglu, (22.11), MS p. 945: `k̂(τ) = (f')⁻¹((β⁻¹ + δ − 1)/(1 − τ))`. -/
noncomputable def taxGrowth_khat (fp : ℝ → ℝ) (β δ τ : ℝ) : ℝ :=
  Function.invFunOn fp (Ioi 0) ((β⁻¹ + δ - 1) / (1 - τ))

/-- Acemoglu, (22.11), MS p. 945: for `τ < 1`, `k̂(τ) > 0` and `f'(k̂(τ)) = (β⁻¹ + δ − 1)/(1 − τ)`;
it is the only such `k > 0`. -/
theorem equation_22_11 {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {β δ τ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) (hτ : τ < 1) :
    0 < taxGrowth_khat fp β δ τ ∧ fp (taxGrowth_khat fp β δ τ) = (β⁻¹ + δ - 1) / (1 - τ) ∧
      ∀ k, 0 < k → fp k = (β⁻¹ + δ - 1) / (1 - τ) → k = taxGrowth_khat fp β δ τ := by
  have hy : 0 < (β⁻¹ + δ - 1) / (1 - τ) :=
    div_pos (taxGrowth_cost_pos hβ0 hβ1 hδ) (by linarith)
  have hex := taxGrowth_fp_surj hF hy
  have hex' : ∃ k ∈ Ioi (0 : ℝ), fp k = (β⁻¹ + δ - 1) / (1 - τ) := by
    obtain ⟨k, hk, h⟩ := hex; exact ⟨k, hk, h⟩
  have hmem : 0 < taxGrowth_khat fp β δ τ := Function.invFunOn_mem hex'
  have heq : fp (taxGrowth_khat fp β δ τ) = (β⁻¹ + δ - 1) / (1 - τ) :=
    Function.invFunOn_eq hex'
  exact ⟨hmem, heq, fun k hk h => taxGrowth_fp_inj hF hk hmem (h.trans heq.symm)⟩

/-- Acemoglu, (22.4), MS p. 940: `k* = k̂(0)` satisfies `f'(k*) = β⁻¹ + δ − 1`. -/
theorem equation_22_4 {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {β δ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) :
    0 < taxGrowth_khat fp β δ 0 ∧ fp (taxGrowth_khat fp β δ 0) = β⁻¹ + δ - 1 := by
  have h := equation_22_11 hF hβ0 hβ1 hδ zero_lt_one
  simpa using And.intro h.1 h.2.1

/-- Acemoglu, (22.10), MS p. 944: for `k > 0` and `τ < 1`, the Euler equation
`β((1 − τ)f'(k) + 1 − δ) = 1` holds iff `k = k̂(τ)`. -/
theorem equation_22_10 {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {β δ τ k : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) (hτ : τ < 1) (hk : 0 < k) :
    β * ((1 - τ) * fp k + (1 - δ)) = 1 ↔ k = taxGrowth_khat fp β δ τ := by
  have h := equation_22_11 hF hβ0 hβ1 hδ hτ
  have h1 : (1 - τ) ≠ 0 := by linarith
  constructor
  · intro he
    apply h.2.2 k hk
    field_simp
    have : β * (1 - τ) * fp k = 1 - β * (1 - δ) := by linarith
    field_simp at this ⊢
    nlinarith
  · rintro rfl
    rw [h.2.1]
    field_simp
    ring

/-- The instance `f(k) = 2√k`, `f'(k) = 1/√k` satisfies the assumptions. -/
theorem taxGrowth_sqrt_neoclassical :
    taxGrowth_Neoclassical (fun k => 2 * √k) (fun k => 1 / √k) := by
  refine ⟨(continuous_const.mul Real.continuous_sqrt).continuousOn, by simp, fun k hk => ?_,
    fun k hk => by have := Real.sqrt_pos.2 hk; positivity, ?_, ?_, ?_, ?_⟩
  · have := (Real.hasDerivAt_sqrt hk.ne').const_mul 2
    convert this using 1
    have := Real.sqrt_pos.2 hk
    field_simp
  · intro x hx y hy hxy
    have h1 := Real.sqrt_pos.2 (show (0 : ℝ) < x from hx)
    exact one_div_lt_one_div_of_lt h1 (Real.sqrt_lt_sqrt (le_of_lt hx) hxy)
  · intro x hx
    exact (continuousAt_const.div Real.continuous_sqrt.continuousAt
      (Real.sqrt_pos.2 (show (0 : ℝ) < x from hx)).ne').continuousWithinAt
  · have h : Tendsto (fun k : ℝ => √k) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      · exact eventually_nhdsWithin_of_forall (fun x hx => Real.sqrt_pos.2 hx)
    have := tendsto_inv_nhdsGT_zero.comp h
    simp only [one_div]
    exact this
  · have := tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
    simp only [one_div]
    exact this

end Technology

section Investment

/-- The entrepreneur's per-period investment problem (MS p. 944): choosing next period's
capital-labour ratio `k` at unit cost, with `β((1 − τ)f(k) + (1 − δ)k)` returned next period. -/
noncomputable def taxGrowth_invest (f : ℝ → ℝ) (β δ τ k : ℝ) : ℝ :=
  β * ((1 - τ) * f k + (1 - δ) * k) - k

/-- `f` is continuous on `[0, ∞)` and differentiable on `(0, ∞)`. -/
theorem taxGrowth_invest_continuousOn {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp)
    (β δ τ : ℝ) : ContinuousOn (taxGrowth_invest f β δ τ) (Ici 0) := by
  unfold taxGrowth_invest
  exact ((continuousOn_const.mul ((continuousOn_const.mul hF.1).add
    (continuousOn_const.mul continuousOn_id))).sub continuousOn_id)

theorem taxGrowth_invest_hasDerivAt {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp)
    {β δ τ k : ℝ} (hk : 0 < k) :
    HasDerivAt (taxGrowth_invest f β δ τ) (β * ((1 - τ) * fp k + (1 - δ)) - 1) k := by
  have h := (((hF.2.2.1 k hk).const_mul (1 - τ)).add
    ((hasDerivAt_id k).const_mul (1 - δ))).const_mul β |>.sub (hasDerivAt_id k)
  convert h using 1
  · funext y; simp [taxGrowth_invest]
  · ring

/-- Acemoglu, (22.10), MS p. 944: for `τ < 1`, `k̂(τ)` is the unique maximiser over `k ≥ 0` of
the investment problem `β((1 − τ)f(k) + (1 − δ)k) − k`. -/
theorem taxGrowth_khat_max {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {β δ τ k : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) (hτ : τ < 1) (hk : 0 ≤ k)
    (hne : k ≠ taxGrowth_khat fp β δ τ) :
    taxGrowth_invest f β δ τ k < taxGrowth_invest f β δ τ (taxGrowth_khat fp β δ τ) := by
  obtain ⟨hk0, hfk, -⟩ := equation_22_11 hF hβ0 hβ1 hδ hτ
  set kh := taxGrowth_khat fp β δ τ
  have h1τ : 0 < 1 - τ := by linarith
  have hzero : β * ((1 - τ) * fp kh + (1 - δ)) - 1 = 0 := by
    rw [hfk]; field_simp; ring
  have hanti := hF.2.2.2.2.1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : StrictMonoOn (taxGrowth_invest f β δ τ) (Icc 0 kh) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        ((taxGrowth_invest_continuousOn hF β δ τ).mono (fun x hx => hx.1))
      intro x hx
      rw [interior_Icc] at hx
      rw [(taxGrowth_invest_hasDerivAt hF (β := β) (δ := δ) (τ := τ) hx.1).deriv]
      have : fp kh < fp x := hanti hx.1 hk0 hx.2
      nlinarith [mul_lt_mul_of_pos_left this h1τ]
    exact hmono ⟨hk, hlt.le⟩ ⟨hk0.le, le_rfl⟩ hlt
  · have hmono : StrictAntiOn (taxGrowth_invest f β δ τ) (Ici kh) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _)
        ((taxGrowth_invest_continuousOn hF β δ τ).mono (fun x hx => le_trans hk0.le hx))
      intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := lt_trans hk0 hx
      rw [(taxGrowth_invest_hasDerivAt hF (β := β) (δ := δ) (τ := τ) hx0).deriv]
      have : fp x < fp kh := hanti hk0 hx0 hx
      nlinarith [mul_lt_mul_of_pos_left this h1τ]
    exact hmono (show kh ∈ Ici kh from le_refl kh) (show k ∈ Ici kh from hgt.le) hgt

/-- Acemoglu, (22.9), MS p. 943: with linear utility the lifetime payoff
`∑ β^s (P_s − K_{s+1} + Q_s)` (with `P_s = (1 − τ_s)f(K_s) + (1 − δ)K_s` and `Q_s` the wage bill
and transfers) regroups as the initial term plus one investment problem per date,
`P_0 + ∑ β^s(βP_{s+1} − K_{s+1}) + ∑ β^s Q_s`. -/
theorem equation_22_9 {β : ℝ} (P K Q : ℕ → ℝ) (hP : Summable fun s => β ^ s * P s)
    (hK : Summable fun s => β ^ s * K (s + 1)) (hQ : Summable fun s => β ^ s * Q s) :
    ∑' s, β ^ s * (P s - K (s + 1) + Q s) =
      P 0 + ∑' s, β ^ s * (β * P (s + 1) - K (s + 1)) + ∑' s, β ^ s * Q s := by
  have hP1 : Summable fun s => β ^ s * (β * P (s + 1)) := by
    have := (summable_nat_add_iff 1).2 hP
    refine this.congr (fun s => ?_)
    ring
  have e1 : ∑' s, β ^ s * P s = P 0 + ∑' s, β ^ s * (β * P (s + 1)) := by
    rw [hP.tsum_eq_zero_add]
    congr 1
    · simp
    · congr 1; funext s; ring
  have e2 : (fun s => β ^ s * (P s - K (s + 1) + Q s)) =
      fun s => (β ^ s * P s - β ^ s * K (s + 1)) + β ^ s * Q s := by funext s; ring
  have e3 : (fun s => β ^ s * (β * P (s + 1) - K (s + 1))) =
      fun s => β ^ s * (β * P (s + 1)) - β ^ s * K (s + 1) := by funext s; ring
  rw [e2, e3, (hP.sub hK).tsum_add hQ, hP.tsum_sub hK, hP1.tsum_sub hK, e1]
  ring

/-- An economic equilibrium given a tax sequence (MS p. 943): at every date the capital-labour
ratio solves that date's investment problem. -/
def taxGrowth_IsEcoEqm (f : ℝ → ℝ) (β δ : ℝ) (τ k : ℕ → ℝ) : Prop :=
  ∀ s, 0 ≤ k s ∧ ∀ k', 0 ≤ k' → taxGrowth_invest f β δ (τ s) k' ≤ taxGrowth_invest f β δ (τ s) (k s)

/-- Acemoglu, Proposition 22.1, MS p. 945 (with the needed `τ(s) < 1`): for every tax sequence
the unique economic equilibrium is `k(s) = k̂(τ(s))` at every date. -/
theorem proposition_22_1 {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {β δ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) (τ k : ℕ → ℝ) (hτ : ∀ s, τ s < 1) :
    taxGrowth_IsEcoEqm f β δ τ k ↔ k = fun s => taxGrowth_khat fp β δ (τ s) := by
  constructor
  · intro h
    funext s
    by_contra hne
    have := h s
    have hlt := taxGrowth_khat_max hF hβ0 hβ1 hδ (hτ s) this.1 hne
    have hle := this.2 _ (equation_22_11 hF hβ0 hβ1 hδ (hτ s)).1.le
    linarith
  · rintro rfl s
    refine ⟨(equation_22_11 hF hβ0 hβ1 hδ (hτ s)).1.le, fun k' hk' => ?_⟩
    by_cases h : k' = taxGrowth_khat fp β δ (τ s)
    · rw [h]
    · exact (taxGrowth_khat_max hF hβ0 hβ1 hδ (hτ s) hk' h).le

end Investment

section Khat

/-- The inverse of `f'` is strictly decreasing on `(0, ∞)` and maps it onto `(0, ∞)`. -/
theorem taxGrowth_inv_facts {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) :
    (∀ y, 0 < y → 0 < Function.invFunOn fp (Ioi 0) y ∧ fp (Function.invFunOn fp (Ioi 0) y) = y)
      ∧ StrictAntiOn (Function.invFunOn fp (Ioi 0)) (Ioi 0) ∧
      Function.invFunOn fp (Ioi 0) '' Ioi 0 = Ioi 0 := by
  have hinv : ∀ y, 0 < y → 0 < Function.invFunOn fp (Ioi 0) y ∧
      fp (Function.invFunOn fp (Ioi 0) y) = y := by
    intro y hy
    obtain ⟨k, hk, h⟩ := taxGrowth_fp_surj hF hy
    exact ⟨Function.invFunOn_mem ⟨k, hk, h⟩, Function.invFunOn_eq ⟨k, hk, h⟩⟩
  refine ⟨hinv, fun x hx y hy hxy => ?_, ?_⟩
  · by_contra h
    push Not at h
    have := hF.2.2.2.2.1.antitoneOn (hinv x hx).1 (hinv y hy).1 h
    rw [(hinv x hx).2, (hinv y hy).2] at this
    linarith
  · ext k
    constructor
    · rintro ⟨y, hy, rfl⟩; exact (hinv y hy).1
    · intro hk
      have hk' : (0 : ℝ) < k := hk
      refine ⟨fp k, hF.2.2.2.1 k hk', ?_⟩
      have h := hinv (fp k) (hF.2.2.2.1 k hk')
      exact taxGrowth_fp_inj hF h.1 hk' h.2

/-- The inverse of `f'` is continuous on `(0, ∞)`. -/
theorem taxGrowth_inv_continuousAt {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {y : ℝ}
    (hy : 0 < y) : ContinuousAt (Function.invFunOn fp (Ioi 0)) y := by
  obtain ⟨hinv, hanti, himg⟩ := taxGrowth_inv_facts hF
  set g := Function.invFunOn fp (Ioi 0)
  have hmono : StrictMonoOn (fun x => -g x) (Ioi 0) := fun a ha b hb hab => by
    simp only [neg_lt_neg_iff]; exact hanti ha hb hab
  have himg' : (fun x => -g x) '' Ioi 0 = Iio 0 := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [mem_Iio, neg_lt_zero]
      exact (hinv x hx).1
    · intro hz
      have : -z ∈ g '' Ioi 0 := by rw [himg]; simpa using hz
      obtain ⟨x, hx, hgx⟩ := this
      exact ⟨x, hx, by simp [hgx]⟩
  have hc := hmono.continuousAt_of_image_mem_nhds (Ioi_mem_nhds hy)
    (by rw [himg']; exact Iio_mem_nhds (by simpa using (hinv y hy).1))
  have := hc.neg
  convert this using 1
  funext x
  simp

/-- `k̂` is strictly decreasing on `τ < 1`. -/
theorem taxGrowth_khat_strictAnti {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {β δ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) :
    StrictAntiOn (taxGrowth_khat fp β δ) (Iio 1) := by
  intro x hx y hy hxy
  have hx1 : (0 : ℝ) < 1 - x := by have : x < 1 := hx; linarith
  have hy1 : (0 : ℝ) < 1 - y := by have : y < 1 := hy; linarith
  have hc := taxGrowth_cost_pos hβ0 hβ1 hδ
  exact (taxGrowth_inv_facts hF).2.1 (div_pos hc hx1) (div_pos hc hy1)
    (div_lt_div_of_pos_left hc hy1 (by linarith))

/-- `k̂` is continuous at every `τ < 1`. -/
theorem taxGrowth_khat_continuousAt {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp)
    {β δ τ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) (hτ : τ < 1) :
    ContinuousAt (taxGrowth_khat fp β δ) τ := by
  have hc := taxGrowth_cost_pos hβ0 hβ1 hδ
  have h1 : ContinuousAt (fun τ : ℝ => (β⁻¹ + δ - 1) / (1 - τ)) τ :=
    continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by linarith)
  exact ContinuousAt.comp (f := fun τ : ℝ => (β⁻¹ + δ - 1) / (1 - τ))
    (taxGrowth_inv_continuousAt hF (div_pos hc (by linarith))) h1

/-- Acemoglu, (22.12), MS p. 945: if `f'` has derivative `f''(k̂) < 0` at `k̂(τ)`, then
`k̂'(τ) = f'(k̂)/((1 − τ)f''(k̂)) < 0`. -/
theorem equation_22_12 {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {β δ τ fpp : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) (hτ : τ < 1)
    (hfpp : HasDerivAt fp fpp (taxGrowth_khat fp β δ τ)) (hneg : fpp < 0) :
    HasDerivAt (taxGrowth_khat fp β δ)
      (fp (taxGrowth_khat fp β δ τ) / ((1 - τ) * fpp)) τ ∧
      fp (taxGrowth_khat fp β δ τ) / ((1 - τ) * fpp) < 0 := by
  have hc := taxGrowth_cost_pos hβ0 hβ1 hδ
  have h1τ : (0 : ℝ) < 1 - τ := by linarith
  set y0 := (β⁻¹ + δ - 1) / (1 - τ)
  have hy0 : 0 < y0 := div_pos hc h1τ
  obtain ⟨hinv, -, -⟩ := taxGrowth_inv_facts hF
  have hg : HasDerivAt (Function.invFunOn fp (Ioi 0)) fpp⁻¹ y0 :=
    HasDerivAt.of_local_left_inverse (taxGrowth_inv_continuousAt hF hy0) hfpp hneg.ne
      (Filter.eventually_of_mem (Ioi_mem_nhds hy0) fun y hy => (hinv y hy).2)
  have hy : HasDerivAt (fun τ : ℝ => (β⁻¹ + δ - 1) / (1 - τ))
      ((β⁻¹ + δ - 1) / (1 - τ) ^ 2) τ := by
    have := (hasDerivAt_const τ (β⁻¹ + δ - 1)).div ((hasDerivAt_id τ).const_sub 1) h1τ.ne'
    convert this using 1
    · funext x; simp
    · simp
  have hk := hg.comp τ hy
  have hfk : fp (taxGrowth_khat fp β δ τ) = y0 := (equation_22_11 hF hβ0 hβ1 hδ hτ).2.1
  refine ⟨?_, ?_⟩
  · convert hk using 1
    · rfl
    · rw [hfk]
      simp only [y0]
      field_simp
  · rw [hfk]
    exact div_neg_of_pos_of_neg hy0 (mul_neg_of_pos_of_neg h1τ hneg)

/-- `k̂(τ) → 0` as `τ → 1⁻` (MS p. 944, "there will never be 100% taxation"). -/
theorem taxGrowth_khat_tendsto {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {β δ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) :
    Tendsto (taxGrowth_khat fp β δ) (𝓝[<] 1) (𝓝 0) := by
  have hc := taxGrowth_cost_pos hβ0 hβ1 hδ
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · exact eventually_nhdsWithin_of_forall fun τ hτ =>
      lt_trans ha (equation_22_11 hF hβ0 hβ1 hδ hτ).1
  · have hfa := hF.2.2.2.1 a ha
    have hlt : 1 - (β⁻¹ + δ - 1) / fp a < 1 := by
      have := div_pos hc hfa; linarith
    filter_upwards [Ioo_mem_nhdsLT hlt] with τ hτ
    have hτ1 : τ < 1 := hτ.2
    have h1τ : 0 < 1 - τ := by linarith
    obtain ⟨hk0, hfk, -⟩ := equation_22_11 hF hβ0 hβ1 hδ hτ1
    by_contra hge
    push Not at hge
    have h1 := hF.2.2.2.2.1.antitoneOn ha hk0 hge
    rw [hfk] at h1
    have h2 : 1 - τ < (β⁻¹ + δ - 1) / fp a := by linarith [hτ.1]
    rw [lt_div_iff₀ hfa] at h2
    rw [div_le_iff₀ h1τ] at h1
    nlinarith

end Khat

section Elite

/-- The competitive wage per worker `w(k) = f(k) − kf'(k)` ((22.7), (22.13)). -/
noncomputable def taxGrowth_wage (f fp : ℝ → ℝ) (k : ℝ) : ℝ := f k - k * fp k

/-- `w(k) > 0` for `k > 0`. -/
theorem taxGrowth_wage_pos {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {k : ℝ}
    (hk : 0 < k) : 0 < taxGrowth_wage f fp k := by
  obtain ⟨c, hc, hfc⟩ := exists_hasDerivAt_eq_slope f fp hk (hF.1.mono Icc_subset_Ici_self)
    (fun x hx => hF.2.2.1 x hx.1)
  have h1 : fp k < fp c := hF.2.2.2.2.1 hc.1 hk hc.2
  rw [hfc, hF.2.1, sub_zero, sub_zero, lt_div_iff₀ hk] at h1
  unfold taxGrowth_wage
  linarith

/-- `w` is strictly increasing on `(0, ∞)`. -/
theorem taxGrowth_wage_strictMono {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) :
    StrictMonoOn (taxGrowth_wage f fp) (Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) < x := hx
  obtain ⟨c, hc, hfc⟩ := exists_hasDerivAt_eq_slope f fp hxy
    (hF.1.mono (fun z hz => le_trans hx0.le hz.1))
    (fun z hz => hF.2.2.1 z (lt_trans hx0 hz.1))
  have h1 : fp y < fp c := hF.2.2.2.2.1 (lt_trans hx0 hc.1) hy hc.2
  have h2 : fp y < fp x := hF.2.2.2.2.1 hx hy hxy
  rw [hfc, lt_div_iff₀ (by linarith)] at h1
  unfold taxGrowth_wage
  nlinarith

/-- Output per worker is positive at positive capital. -/
theorem taxGrowth_f_pos {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {k : ℝ}
    (hk : 0 < k) : 0 < f k := by
  have := taxGrowth_wage_pos hF hk
  have := hF.2.2.2.1 k hk
  unfold taxGrowth_wage at *
  nlinarith

/-- Acemoglu, (22.14), MS p. 947: tax revenue per worker `τ f(k̂(τ))` (the elite's transfer is
this over `θ^e`). -/
noncomputable def taxGrowth_revenue (f fp : ℝ → ℝ) (β δ τ : ℝ) : ℝ :=
  τ * f (taxGrowth_khat fp β δ τ)

/-- The revenue is continuous at every `τ < 1`. -/
theorem taxGrowth_revenue_continuousAt {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp)
    {β δ τ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) (hτ : τ < 1) :
    ContinuousAt (taxGrowth_revenue f fp β δ) τ := by
  have hk := (equation_22_11 hF hβ0 hβ1 hδ hτ).1
  have hf : ContinuousAt f (taxGrowth_khat fp β δ τ) := (hF.2.2.1 _ hk).continuousAt
  exact continuousAt_id.mul (hf.comp (taxGrowth_khat_continuousAt hF hβ0 hβ1 hδ hτ))

/-- Acemoglu, Exercise 22.1, MS p. 1014 (with MS pp. 944, 947). The revenue vanishes at `τ = 0`,
is positive on `(0, 1)` and tends to `0` as `τ → 1` (no investment under full taxation), so it
has a global maximiser `τ̂` on `[0, 1)`, and every such maximiser lies in `(0, 1)`. -/
theorem exercise_22_1 {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {β δ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) :
    taxGrowth_revenue f fp β δ 0 = 0 ∧
      (∀ τ ∈ Ioo (0 : ℝ) 1, 0 < taxGrowth_revenue f fp β δ τ) ∧
      Tendsto (taxGrowth_revenue f fp β δ) (𝓝[<] 1) (𝓝 0) ∧
      (∃ τh ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ Ico (0 : ℝ) 1,
        taxGrowth_revenue f fp β δ τ ≤ taxGrowth_revenue f fp β δ τh) ∧
      ∀ τh ∈ Ico (0 : ℝ) 1, (∀ τ ∈ Ico (0 : ℝ) 1,
        taxGrowth_revenue f fp β δ τ ≤ taxGrowth_revenue f fp β δ τh) → τh ∈ Ioo (0 : ℝ) 1 := by
  set R := taxGrowth_revenue f fp β δ
  have hR0 : R 0 = 0 := by simp [R, taxGrowth_revenue]
  have hpos : ∀ τ ∈ Ioo (0 : ℝ) 1, 0 < R τ := fun τ hτ =>
    mul_pos hτ.1 (taxGrowth_f_pos hF (equation_22_11 hF hβ0 hβ1 hδ hτ.2).1)
  have hlim : Tendsto R (𝓝[<] 1) (𝓝 0) := by
    have hk : Tendsto (taxGrowth_khat fp β δ) (𝓝[<] 1) (𝓝[Ici 0] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨taxGrowth_khat_tendsto hF hβ0 hβ1 hδ,
        eventually_nhdsWithin_of_forall fun τ hτ =>
          (equation_22_11 hF hβ0 hβ1 hδ hτ).1.le⟩
    have hf := ((hF.1 0 (Set.mem_Ici.2 le_rfl)).tendsto).comp hk
    rw [hF.2.1] at hf
    have hid : Tendsto (fun τ : ℝ => τ) (𝓝[<] 1) (𝓝 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have := hid.mul hf
    rw [mul_zero] at this
    exact this
  have hhalf : 0 < R (1 / 2) := hpos _ ⟨by norm_num, by norm_num⟩
  have hev : ∀ᶠ τ in 𝓝[<] (1 : ℝ), R τ < R (1 / 2) := hlim.eventually (gt_mem_nhds hhalf)
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
  set b := max l (1 / 2)
  have hb1 : b < 1 := max_lt (by simpa using hl) (by norm_num)
  have hcont : ContinuousOn R (Icc 0 b) := fun τ hτ =>
    (taxGrowth_revenue_continuousAt hF hβ0 hβ1 hδ (lt_of_le_of_lt hτ.2 hb1)).continuousWithinAt
  obtain ⟨τh, hτh, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, le_rfl, le_trans (by norm_num) (le_max_right l (1 / 2))⟩ hcont
  have hhalfmem : (1 / 2 : ℝ) ∈ Icc 0 b := ⟨by norm_num, le_max_right _ _⟩
  have hge : R (1 / 2) ≤ R τh := hmax hhalfmem
  have hglob : ∀ τ ∈ Ico (0 : ℝ) 1, R τ ≤ R τh := by
    intro τ hτ
    by_cases h : τ ≤ b
    · exact hmax ⟨hτ.1, h⟩
    · push Not at h
      have : R τ < R (1 / 2) := hsub ⟨lt_of_le_of_lt (le_max_left _ _) h, hτ.2⟩
      linarith
  have hτh0 : τh ≠ 0 := by
    intro h; rw [h, hR0] at hge; linarith
  refine ⟨hR0, hpos, hlim, ⟨τh, ⟨lt_of_le_of_ne hτh.1 (Ne.symm hτh0),
    lt_of_le_of_lt hτh.2 hb1⟩, hglob⟩, fun t ht hmt => ⟨lt_of_le_of_ne ht.1 ?_, ht.2⟩⟩
  intro h
  have := hmt (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [← h, hR0] at this
  linarith

/-- Acemoglu, (22.16), MS p. 947: at an interior maximiser `τ̂ ∈ (0, 1)` of the revenue (with
`f''(k̂(τ̂)) < 0`), `f(k̂) + τ̂/(1 − τ̂) · f'(k̂)²/f''(k̂) = 0`. -/
theorem equation_22_16 {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {β δ τh fpp : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) (hτh : τh ∈ Ioo (0 : ℝ) 1)
    (hmax : ∀ τ ∈ Ico (0 : ℝ) 1, taxGrowth_revenue f fp β δ τ ≤ taxGrowth_revenue f fp β δ τh)
    (hfpp : HasDerivAt fp fpp (taxGrowth_khat fp β δ τh)) (hneg : fpp < 0) :
    f (taxGrowth_khat fp β δ τh) + τh / (1 - τh) * fp (taxGrowth_khat fp β δ τh) ^ 2 / fpp = 0
    := by
  have hk := (equation_22_11 hF hβ0 hβ1 hδ hτh.2).1
  have hd := (equation_22_12 hF hβ0 hβ1 hδ hτh.2 hfpp hneg).1
  have hR : HasDerivAt (taxGrowth_revenue f fp β δ)
      (1 * f (taxGrowth_khat fp β δ τh) + τh * (fp (taxGrowth_khat fp β δ τh) *
        (fp (taxGrowth_khat fp β δ τh) / ((1 - τh) * fpp)))) τh :=
    (hasDerivAt_id τh).mul ((hF.2.2.1 _ hk).comp τh hd)
  have hloc : IsLocalMax (taxGrowth_revenue f fp β δ) τh :=
    Filter.eventually_of_mem (Ico_mem_nhds hτh.1 hτh.2) hmax
  have h0 := hloc.hasDerivAt_eq_zero hR
  have h1 : (1 - τh) ≠ 0 := by linarith [hτh.2]
  rw [← h0]
  field_simp

/-- Acemoglu, Proposition 22.2, MS p. 948 (static part). Let `τ̂` maximise the revenue on
`[0, 1)` (it exists, `exercise_22_1`). Then `τ̂ ∈ (0, 1)`, `k̂(τ̂) < k* = k̂(0)` and
`ŵ(τ̂) = (1 − τ̂)w(k̂(τ̂)) < w* = w(k*)`. -/
theorem proposition_22_2 {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {β δ τh : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) (hτh : τh ∈ Ico (0 : ℝ) 1)
    (hmax : ∀ τ ∈ Ico (0 : ℝ) 1, taxGrowth_revenue f fp β δ τ ≤ taxGrowth_revenue f fp β δ τh) :
    τh ∈ Ioo (0 : ℝ) 1 ∧ taxGrowth_khat fp β δ τh < taxGrowth_khat fp β δ 0 ∧
      (1 - τh) * taxGrowth_wage f fp (taxGrowth_khat fp β δ τh) <
        taxGrowth_wage f fp (taxGrowth_khat fp β δ 0) := by
  have hin := (exercise_22_1 hF hβ0 hβ1 hδ).2.2.2.2 τh hτh hmax
  have hk := taxGrowth_khat_strictAnti hF hβ0 hβ1 hδ (Set.mem_Iio.2 zero_lt_one)
    (show τh ∈ Iio 1 from hin.2) hin.1
  have hk0 := (equation_22_11 hF hβ0 hβ1 hδ hin.2).1
  have hk1 := (equation_22_11 hF hβ0 hβ1 hδ zero_lt_one).1
  have hw := taxGrowth_wage_strictMono hF hk0 hk1 hk
  have hwp := taxGrowth_wage_pos hF hk0
  refine ⟨hin, hk, ?_⟩
  nlinarith [hin.1]

/-- Acemoglu, Proposition 22.2 with Proposition 22.7, MS pp. 947–948 (dynamic part): in the
elite's game (taxes in `[0, 1)`, revenue `R(τ)/θ^e`) a strategy is an SPE iff it prescribes a
revenue maximiser after every history; if `τ̂` is the unique maximiser, the unique SPE is the
constant (Markov) tax `τ̂`. -/
theorem proposition_22_2_spe {f fp : ℝ → ℝ} (hF : taxGrowth_Neoclassical f fp) {β δ θe : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) (hθe : 0 < θe) (τh : ↥(Ico (0 : ℝ) 1))
    (hmax : ∀ τ ∈ Ico (0 : ℝ) 1, taxGrowth_revenue f fp β δ τ ≤ taxGrowth_revenue f fp β δ τh)
    (σ : Miao.DynamicGames.CGProfile Unit ↥(Ico (0 : ℝ) 1)) :
    (Miao.DynamicGames.cg_IsSPE β (fun _ (y : ↥(Ico (0 : ℝ) 1)) =>
        taxGrowth_revenue f fp β δ y / θe) univ σ ↔
      ∀ h (y : ↥(Ico (0 : ℝ) 1)), taxGrowth_revenue f fp β δ y ≤
        taxGrowth_revenue f fp β δ (σ h).2) ∧
    ((∀ τ ∈ Ico (0 : ℝ) 1, τ ≠ τh → taxGrowth_revenue f fp β δ τ <
        taxGrowth_revenue f fp β δ τh) →
      (Miao.DynamicGames.cg_IsSPE β (fun _ (y : ↥(Ico (0 : ℝ) 1)) =>
        taxGrowth_revenue f fp β δ y / θe) univ σ ↔ σ = fun _ => ((), τh))) := by
  set R : ↥(Ico (0 : ℝ) 1) → ℝ := fun y => taxGrowth_revenue f fp β δ y / θe
  have hlo : ∀ y : ↥(Ico (0 : ℝ) 1), 0 ≤ R y := by
    intro y
    have hk := (equation_22_11 hF hβ0 hβ1 hδ y.2.2).1
    have := taxGrowth_f_pos hF hk
    have := y.2.1
    simp only [R, taxGrowth_revenue]
    positivity
  have hhi : ∀ y, R y ≤ R τh := fun y => div_le_div_of_nonneg_right (hmax y y.2) hθe.le
  have hM := oligarchy_abs_le hlo hhi
  refine ⟨?_, fun huniq => ?_⟩
  · rw [oligarchy_spe_iff hβ0.le hβ1 hM hhi]
    constructor
    · intro h k y
      have := h k y
      exact (div_le_div_iff_of_pos_right hθe).1 this
    · intro h k y
      exact div_le_div_of_nonneg_right (h k y) hθe.le
  · exact oligarchy_unique_spe hβ0.le hβ1 hM (fun y hy => div_lt_div_of_pos_right
      (huniq y y.2 (fun h => hy (Subtype.ext h))) hθe) σ

/-- Acemoglu, MS p. 948: the equilibrium is not Pareto inefficient given the instruments (one
period). If a feasible policy `(τ, T^w, T^m, T^e)` with nonnegative transfers and the budget
`T^w + θ^mT^m + θ^eT^e ≤ R(τ)` gives the elite at least their equilibrium transfer `R(τ̂)/θ^e`,
then `T^w = T^m = 0`, `T^e = R(τ̂)/θ^e` and `τ` is itself a revenue maximiser; so with a unique
maximiser nobody else can be made better off. -/
theorem taxGrowth_not_pareto {R : ℝ → ℝ} {θe θm τ τh Tw Tm Te : ℝ} (hθe : 0 < θe)
    (hθm : 0 < θm) (hmax : R τ ≤ R τh) (hw : 0 ≤ Tw) (hm : 0 ≤ Tm)
    (hb : Tw + θm * Tm + θe * Te ≤ R τ) (he : R τh / θe ≤ Te) :
    Tw = 0 ∧ Tm = 0 ∧ Te = R τh / θe ∧ R τ = R τh := by
  rw [div_le_iff₀ hθe] at he
  have h1 : θm * Tm = 0 := by nlinarith
  have hTm : Tm = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hθm.ne'
    · exact h
  refine ⟨by nlinarith, hTm, ?_, by nlinarith⟩
  rw [eq_div_iff hθe.ne']; nlinarith

/-- Acemoglu, MS p. 948 (all periods): if each period's elite transfer is at most `R(τ̂)/θ^e`
and the discounted sum is at least that of the equilibrium, every period's transfer equals
`R(τ̂)/θ^e`. Combined with `taxGrowth_not_pareto`, no feasible policy sequence is a Pareto
improvement on the equilibrium when the revenue maximiser is unique. -/
theorem taxGrowth_not_pareto_seq {β c : ℝ} {Te : ℕ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hle : ∀ t, Te t ≤ c) (hs : Summable fun t => β ^ t * Te t)
    (hge : ∑' t, β ^ t * c ≤ ∑' t, β ^ t * Te t) : ∀ t, Te t = c := by
  intro t
  by_contra hne
  have hlt : Te t < c := lt_of_le_of_ne (hle t) hne
  have hc : Summable fun t : ℕ => β ^ t * c :=
    (summable_geometric_of_lt_one hβ0.le hβ1).mul_right c
  have := Summable.tsum_lt_tsum (f := fun t => β ^ t * Te t) (g := fun t => β ^ t * c) (i := t)
    (fun s => mul_le_mul_of_nonneg_left (hle s) (pow_nonneg hβ0.le s))
    (mul_lt_mul_of_pos_left hlt (pow_pos hβ0 t)) hs hc
  linarith

end Elite

end Acemoglu.PoliticalEconomy
