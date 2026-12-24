/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluSchumpeterian.StepByStepNoExpiry

/-!
# Existence of a steady state with full patent protection (Acemoglu, §14.4, `κ = 0`)

Acemoglu, *Introduction to Modern Economic Growth*, §14.4.3, MS p. 552. Existence of a steady-state
equilibrium at `κ = 0`, by letting `κ ↓ 0` in `stepByStep_steadyStateExists_holds`.

Assumptions: `lam > 1`, `ρ > 0`, `G` convex on `[0, ∞)`, differentiable, `G(0) = 0`,
`γ = G′(0) > 0`, and the *tail condition*: for some `δ > 0`, `xG′(x) − G(x) ≥ (γ + δ)x` for all
large `x`. It holds for quadratic and power costs, and makes `G` superlinear
(`stepByStepK0_superlinear`). It cannot be dropped: `stepByStepK0_cex` has a superlinear `G` with
`xG′(x) − G(x) < γx` for all `x > 0` and no steady state at `κ = 0`.

* `stepByStepK0_omega_lower`: the labour share in every steady state is bounded below by one
  constant for all `κ ∈ [0, 1]`. (At a small `ω` neck-and-neck firms innovate very fast; labour
  market clearing then forces `z₋₁ + κ` to be small, which forces `v₀ − v₋₁ ≤ ω(γ + δ/2)`, too
  small a gap for such a high neck-and-neck rate under the tail condition.)
* `stepByStepK0_uniform`: bounds on `ω`, `z`, `v` and on the support of `μ`, uniform in
  `κ ∈ (0, 1]`.
* `stepByStep_steadyStateExists_noExpiry`: existence at `κ = 0`;
  `stepByStep_steadyStateExists_nonneg`: for every `κ ≥ 0`.
* `stepByStep_positive_growth_exists_noExpiry`: if also `ρG′(0) < 1 − lam⁻¹`, a steady state with
  `g > 0`, `z₋₁ > 0`, `z₀ > 0` exists (and all steady states are of this kind).
* `stepByStep_noExpiry_quadratic`: the case `G(z) = az + bz²`.
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set Finset

section StepByStepNoExpiryExistence

/-! ### Preliminaries -/

/-- The tail condition makes `G` superlinear: `G(x)/x − (γ + δ) log x` is increasing. -/
theorem stepByStepK0_superlinear {G G' : ℝ → ℝ} {c Z : ℝ} (hc : 0 < c)
    (hGd : ∀ x, 0 < x → HasDerivAt G (G' x) x)
    (htail : ∀ x, Z ≤ x → c * x ≤ x * G' x - G x) (B : ℝ) : ∃ z, 0 < z ∧ B * z < G z := by
  set a := max Z 1 with ha
  have ha1 : 1 ≤ a := le_max_right _ _
  have hder : ∀ x, 0 < x → HasDerivAt (fun x => G x / x - c * log x)
      ((G' x * x - G x * 1) / x ^ 2 - c * x⁻¹) x := fun x hx =>
    ((hGd x hx).div (hasDerivAt_id x) hx.ne').sub ((hasDerivAt_log hx.ne').const_mul c)
  have hmono : MonotoneOn (fun x => G x / x - c * log x) (Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a) (fun x hx => ?_) (fun x hx => ?_)
      fun x hx => ?_
    · exact (hder x (by have := mem_Ici.1 hx; linarith)).continuousAt.continuousWithinAt
    · rw [interior_Ici] at hx
      exact (hder x (by have := mem_Ioi.1 hx; linarith)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hx
      have hxa : a < x := hx
      have hx0 : 0 < x := by linarith
      rw [(hder x hx0).deriv]
      have h := htail x (le_trans (le_max_left _ _) hxa.le)
      have e : (G' x * x - G x * 1) / x ^ 2 - c * x⁻¹ = (x * G' x - G x - c * x) / x ^ 2 := by
        field_simp
      rw [e]
      exact div_nonneg (by linarith) (by positivity)
  set K := G a / a - c * log a with hK
  set w := max a (exp ((|B - K| + 1) / c)) with hw
  have hwa : a ≤ w := le_max_left _ _
  have hw0 : 0 < w := by linarith
  refine ⟨w, hw0, ?_⟩
  have h1 := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hwa) hwa
  simp only at h1
  have h2 : (|B - K| + 1) / c ≤ log w := (le_log_iff_exp_le hw0).2 (le_max_right _ _)
  rw [div_le_iff₀ hc] at h2
  have h3 := le_abs_self (B - K)
  rw [← lt_div_iff₀ hw0]
  linarith

/-- Superlinearity and convexity: `G(x) ≥ Bx` for all large `x`. -/
theorem stepByStepK0_eventually_ge {G : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0)
    {B a x : ℝ} (ha : 0 < a) (haG : B * a < G a) (hx : a ≤ x) : B * x ≤ G x := by
  have h := stepByStepEx_ratio hconv hG0 ha hx
  have hx0 : 0 < x := lt_of_lt_of_le ha hx
  have h1 := mul_lt_mul_of_pos_right haG hx0
  have h2 : a * (B * x) ≤ a * G x := by nlinarith
  exact le_of_mul_le_mul_left h2 ha

/-- Followers do no more R&D than neck-and-neck firms: `z₋₁ ≤ z₀` (Proposition 14.13, here
without strict convexity of `G`). -/
theorem stepByStepK0_follower_le_neck {lam ρ κ ω γ : ℝ} {G : ℝ → ℝ} {v : ℕ → ℝ} {vm1 : ℝ}
    {z : ℕ → ℝ} {zm1 : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hω : 0 < ω) (hγ : 0 < γ)
    (hG0 : G 0 = 0) (hGγ : ∀ x, 0 ≤ x → γ * x ≤ G x)
    (hV : stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1) : zm1 ≤ z 0 := by
  rcases eq_or_lt_of_le hV.2.2.1.1 with h0 | h0
  · rw [(stepByStepK0_neck_zero hlam hρ hκ hω hγ hG0 hGγ hV h0.symm).2.2, ← h0]
  have hGnn : ∀ x, 0 ≤ x → 0 ≤ G x := fun x hx => le_trans (mul_nonneg hγ.le hx) (hGγ x hx)
  obtain ⟨hv0, -, -, -, -⟩ := proposition_14_11 hlam hρ hκ hω.le hG0 hGnn hV
  have he := hV.2.1
  rw [stepByStep_neckObj] at he
  have hG : 0 < ω * G (z 0) := mul_pos hω (lt_of_lt_of_le (mul_pos hγ h0) (hGγ _ h0.le))
  have hcmp : v 0 - vm1 < v 1 - v 0 := by
    have : z 0 * (v 0 - vm1) < z 0 * (v 1 - v 0) := by nlinarith [mul_nonneg hρ.le hv0]
    exact lt_of_mul_lt_mul_left this h0.le
  refine stepByStep_policy_mono (G := G) (ω := ω) (K := κ * (v 0 - vm1))
    (K' := z 0 * (vm1 - v 0)) (fun x => ?_) (fun x => ?_) hV.2.2.2.2 hV.2.2.1 hcmp
  · unfold stepByStep_followerObj; ring
  · unfold stepByStep_neckObj; ring

/-! ### A lower bound on the labour share, uniform in `κ` -/

/-- **The labour share is bounded away from zero uniformly in `κ ∈ [0, 1]`** under the tail
condition `xG′(x) − G(x) ≥ (γ + δ)x` for `x ≥ Z`. -/
theorem stepByStepK0_omega_lower {lam ρ γ δ Z : ℝ} {G G' : ℝ → ℝ} (hlam : 1 < lam)
    (hρ : 0 < ρ) (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0) (hγ : 0 < γ)
    (hd : HasDerivWithinAt G γ (Ici 0) 0) (hGd : ∀ x, 0 < x → HasDerivAt G (G' x) x)
    (hδ : 0 < δ) (htail : ∀ x, Z ≤ x → (γ + δ) * x ≤ x * G' x - G x) :
    ∃ lo, 0 < lo ∧ ∀ (κ : ℝ) (N : ℕ) (μ v : ℕ → ℝ) (vm1 : ℝ) (z : ℕ → ℝ) (zm1 ω g : ℝ),
      0 ≤ κ → κ ≤ 1 → definition_14_1 lam ρ κ G N μ v vm1 z zm1 ω g → lo ≤ ω := by
  have hGγ : ∀ x, 0 ≤ x → γ * x ≤ G x := fun x hx => stepByStepK0_G_ge hconv hG0 hd hx
  have hGnn : ∀ x, 0 ≤ x → 0 ≤ G x := fun x hx => le_trans (mul_nonneg hγ.le hx) (hGγ x hx)
  -- `G(t) ≤ (γ + δ/4)t` at some `t ∈ (0, 1]`
  obtain ⟨t, ht0, ht1, htG⟩ : ∃ t, 0 < t ∧ t ≤ 1 ∧ G t ≤ (γ + δ / 4) * t := by
    have h1 := (stepByStepK0_tendsto_ratio hG0 hd).eventually
      (gt_mem_nhds (by linarith : γ < γ + δ / 4))
    obtain ⟨t, ht, ht'⟩ := (h1.and (Ioc_mem_nhdsGT one_pos)).exists
    exact ⟨t, ht'.1, ht'.2, ((div_lt_iff₀ ht'.1).1 ht).le⟩
  -- `G(x) ≥ (4/t)x` for `x ≥ A`
  obtain ⟨A, hA0, hAG⟩ := stepByStepK0_superlinear (by linarith : 0 < γ + δ) hGd htail (4 / t)
  set M := max (max A Z) (4 * (ρ + 1) * (γ + δ) / δ) with hM
  have hMA : A ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMZ : Z ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hMδ : 4 * (ρ + 1) * (γ + δ) ≤ M * δ := by
    rw [← div_le_iff₀ hδ]; exact le_max_right _ _
  have hM0 : 0 < M := lt_of_lt_of_le hA0 hMA
  have ha : 0 < 1 - lam⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hlam)
  have hGM : 0 < G (M + 1) := lt_of_lt_of_le (by positivity) (hGγ (M + 1) (by linarith))
  set lo := min (1 / 2) ((1 - lam⁻¹) / (2 * ((ρ + 1 + 2 * M) * G (M + 1)))) with hlo
  have hden : 0 < (ρ + 1 + 2 * M) * G (M + 1) := mul_pos (by linarith) hGM
  refine ⟨lo, lt_min (by norm_num) (by positivity), ?_⟩
  intro κ N μ v vm1 z zm1 ω g hκ hκ1 h
  obtain ⟨hμ, hV, -, ⟨hω, hL⟩, -⟩ := h
  by_contra hlt
  push Not at hlt
  have hω1 : ω < 1 / 2 := lt_of_lt_of_le hlt (min_le_left _ _)
  have hω2 : ω * (2 * ((ρ + 1 + 2 * M) * G (M + 1))) < 1 - lam⁻¹ := by
    rw [← lt_div_iff₀ (by positivity)]; exact lt_of_lt_of_le hlt (min_le_right _ _)
  obtain ⟨hv0, hvm1, hfv, hmono, -⟩ := proposition_14_11 hlam hρ hκ hω.le hG0 hGnn hV
  have hzle := stepByStepK0_follower_le_neck hlam hρ hκ hω hγ hG0 hGγ hV
  have hz0 := hV.2.2.1.1
  have hzm := hV.2.2.2.2.1
  have hE0 : 0 ≤ v 0 - vm1 := by linarith
  have e0 := hV.2.1
  have em := hV.2.2.2.1
  simp only [stepByStep_neckObj] at e0
  simp only [stepByStep_followerObj] at em
  have hcost0 := mul_nonneg hω.le (hGnn _ hz0)
  have hcostm := mul_nonneg hω.le (hGnn _ hzm)
  have hD0 : 0 < v 1 - v 0 := sub_pos.2 (hmono Nat.zero_lt_one)
  -- the neck-and-neck rate exceeds `M`
  have hzM : M < z 0 := by
    by_contra hc
    push Not at hc
    have e1 := (hV.1 1 le_rfl).2.2 0 le_rfl
    rw [← (hV.1 1 le_rfl).1] at e1
    simp only [stepByStep_leaderObj, stepByStep_profit, hG0, pow_one] at e1
    have h1 : 1 - lam⁻¹ ≤ (ρ + (zm1 + κ) + z 0) * (v 1 - v 0) := by
      nlinarith [mul_nonneg hz0 hE0]
    have h2 := hV.2.2.1.2 (z 0 + 1) (by linarith)
    simp only [stepByStep_neckObj] at h2
    have h3 : v 1 - v 0 ≤ ω * G (M + 1) := by
      have := mul_le_mul_of_nonneg_left (stepByStepEx_G_le hconv hG0 hGnn
        (⟨by linarith, by linarith⟩ : z 0 + 1 ∈ Icc 0 (M + 1))) hω.le
      linarith
    have h4 : (ρ + (zm1 + κ) + z 0) * (v 1 - v 0) ≤ (ρ + 1 + 2 * M) * (ω * G (M + 1)) :=
      mul_le_mul (by linarith) h3 hD0.le (by linarith)
    linarith
  -- labour market clearing makes `c = z₋₁ + κ` small
  have hterm : ∀ n, 0 ≤ μ n * ((ω * lam ^ n)⁻¹ + stepByStep_rdLabour G z zm1 n) := by
    intro n
    refine mul_nonneg (hμ.1 n) (add_nonneg (inv_nonneg.2 (mul_nonneg hω.le
      (pow_nonneg (by linarith) n))) ?_)
    unfold stepByStep_rdLabour
    split_ifs with hn
    · exact mul_nonneg zero_le_two (hGnn _ hz0)
    · exact add_nonneg (hGnn _ (hV.1 n (by omega)).2.1) (hGnn _ hzm)
  have hL0 := Finset.single_le_sum (fun n _ => hterm n) (Finset.mem_range.2 (Nat.succ_pos N))
  rw [hL] at hL0
  simp only [stepByStep_rdLabour, ite_true, pow_zero, mul_one] at hL0
  have hμ0 := hμ.1 0
  have hμω : μ 0 ≤ 1 / 2 := by
    have h1 : μ 0 * ω⁻¹ ≤ 1 := by linarith [mul_nonneg hμ0 (hGnn _ hz0)]
    rw [← div_eq_mul_inv, div_le_one hω] at h1
    linarith
  have h102 := equation_14_102 hμ
  have hct : zm1 + κ ≤ t / 2 := by
    have h1 := stepByStepK0_eventually_ge hconv hG0 hA0 hAG (le_trans hMA hzM.le)
    have h2 := mul_le_mul_of_nonneg_left h1 hμ0
    have h3 : 0 ≤ μ 0 * ω⁻¹ := mul_nonneg hμ0 (inv_nonneg.2 hω.le)
    have h4 : 4 / t * (2 * z 0 * μ 0) ≤ 1 := by linarith
    rw [h102, div_mul_eq_mul_div, div_le_one ht0] at h4
    linarith [mul_nonneg (sub_nonneg.2 hμω) (add_nonneg hzm hκ)]
  -- hence the follower's increment is at most `ω(γ + δ/2)`
  have hE : v 0 - vm1 ≤ ω * (γ + δ / 2) := by
    have h1 := hV.2.2.2.2.2 t ht0.le
    simp only [stepByStep_followerObj] at h1
    have h2 := mul_le_mul_of_nonneg_left htG hω.le
    have h3 := mul_le_mul_of_nonneg_left (hGγ zm1 hzm) hω.le
    have hs : 0 < t - zm1 := by linarith
    have h4 : (t - zm1) * (v 0 - vm1) ≤ (t - zm1) * (ω * (γ + δ / 2)) := by
      have h5 : 0 ≤ ω * δ * (t / 2 - zm1) :=
        mul_nonneg (mul_nonneg hω.le hδ.le) (by linarith)
      linarith
    exact le_of_mul_le_mul_left h4 hs
  -- contradiction with the tail condition at `z₀`
  have hz0p : 0 < z 0 := by linarith
  have hNo : ∀ x, stepByStep_neckObj ω G v vm1 (z 0) x =
      z 0 * (vm1 - v 0) + x * (v 1 - v 0) - ω * G x :=
    fun x => by unfold stepByStep_neckObj; ring
  have hfoc := equation_14_97 hNo hV.2.2.1 hz0p (hGd _ hz0p)
  rw [hfoc] at e0
  have h1 := mul_le_mul_of_nonneg_left (htail (z 0) (le_trans hMZ hzM.le)) hω.le
  have h2 : ω * ((γ + δ) * z 0) ≤ (ρ + (zm1 + κ) + z 0) * (v 0 - vm1) := by linarith
  have h3 : (ρ + (zm1 + κ) + z 0) * (v 0 - vm1) ≤ (ρ + 1 + z 0) * (ω * (γ + δ / 2)) :=
    mul_le_mul (by linarith) hE hE0 (by linarith)
  have h4 : ω * ((γ + δ) * z 0) ≤ ω * ((ρ + 1 + z 0) * (γ + δ / 2)) := by linarith
  have h5 := le_of_mul_le_mul_left h4 hω
  have h6 := mul_lt_mul_of_pos_right hzM hδ
  linarith [mul_pos (by linarith : 0 < ρ + 1) hδ, mul_pos (by linarith : 0 < ρ + 1) hγ]

/-! ### Uniform bounds and the limit `κ ↓ 0` -/

/-- Increments are at most `1/(ρn)`: they decrease from `n = 1` on and sum to at most `1/ρ`. -/
theorem stepByStepK0_increment_bound {lam ρ κ ω γ : ℝ} {G : ℝ → ℝ} {v : ℕ → ℝ} {vm1 : ℝ}
    {z : ℕ → ℝ} {zm1 : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hω : 0 < ω)
    (hγ : 0 < γ) (hG0 : G 0 = 0) (hGγ : ∀ x, 0 ≤ x → γ * x ≤ G x)
    (hV : stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1) (hbdd : BddAbove (range v)) (n : ℕ) :
    ((n : ℝ) + 1) * (v (n + 2) - v (n + 1)) ≤ 1 / ρ := by
  have hGnn : ∀ x, 0 ≤ x → 0 ≤ G x := fun x hx => le_trans (mul_nonneg hγ.le hx) (hGγ x hx)
  obtain ⟨hv0, -, -, hmono, -⟩ := proposition_14_11 hlam hρ hκ hω.le hG0 hGnn hV
  have hb := (proposition_14_11_bound hlam hρ hκ hω hγ hG0 hGγ hV hbdd).1
  have hdec := fun m (hm : 1 ≤ m) =>
    stepByStep_increments_decreasing hlam hρ hκ hω.le hG0 hGnn hV hbdd hm
  have key : ((n : ℝ) + 1) * (v (n + 2) - v (n + 1)) ≤ v (n + 2) - v 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hdec (n + 1) (by omega)
      have h2 : ((n : ℝ) + 1) * (v (n + 3) - v (n + 2)) ≤
          ((n : ℝ) + 1) * (v (n + 2) - v (n + 1)) :=
        mul_le_mul_of_nonneg_left h1.le (by positivity)
      push_cast
      change ((n : ℝ) + 1 + 1) * (v (n + 3) - v (n + 2)) ≤ v (n + 3) - v 1
      linarith
  have h1 : 0 ≤ v 1 := hv0.trans (hmono Nat.zero_lt_one).le
  linarith [hb (n + 2)]

/-- **Bounds uniform in `κ ∈ (0, 1]`**: there are `lo > 0`, `Zb`, `hi` and `n₀` such that every
steady state with `0 < κ ≤ 1` is a steady state with gap support `{0, …, n₀}`, `ω ∈ [lo, hi]`,
all R&D rates in `[0, Zb]` and all values in `[0, 1/ρ]`. -/
theorem stepByStepK0_uniform {lam ρ γ δ Z : ℝ} {G G' : ℝ → ℝ} (hlam : 1 < lam)
    (hρ : 0 < ρ) (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0) (hγ : 0 < γ)
    (hd : HasDerivWithinAt G γ (Ici 0) 0) (hGd : ∀ x, 0 < x → HasDerivAt G (G' x) x)
    (hδ : 0 < δ) (htail : ∀ x, Z ≤ x → (γ + δ) * x ≤ x * G' x - G x) :
    ∃ (lo hi Zb : ℝ) (n₀ : ℕ), 0 < lo ∧
      ∀ (κ : ℝ) (N : ℕ) (μ v : ℕ → ℝ) (vm1 : ℝ) (z : ℕ → ℝ) (zm1 ω g : ℝ),
        0 < κ → κ ≤ 1 → definition_14_1 lam ρ κ G N μ v vm1 z zm1 ω g →
        stepByStep_IsStationaryDist κ zm1 z n₀ μ ∧ stepByStep_LabourClears lam ω G z zm1 n₀ μ ∧
        (∀ n, μ n ∈ Icc (0 : ℝ) 1) ∧ (∀ n, v n ∈ Icc (0 : ℝ) (1 / ρ)) ∧ vm1 ∈ Icc (0 : ℝ) (1 / ρ) ∧
        (∀ n, z n ∈ Icc 0 Zb) ∧ zm1 ∈ Icc 0 Zb ∧ ω ∈ Icc lo hi := by
  have hGγ : ∀ x, 0 ≤ x → γ * x ≤ G x := fun x hx => stepByStepK0_G_ge hconv hG0 hd hx
  have hGnn : ∀ x, 0 ≤ x → 0 ≤ G x := fun x hx => le_trans (mul_nonneg hγ.le hx) (hGγ x hx)
  obtain ⟨lo, hlo, hlow⟩ := stepByStepK0_omega_lower hlam hρ hconv hG0 hγ hd hGd hδ htail
  obtain ⟨Zb, hZb, hZbG⟩ := stepByStepK0_superlinear (by linarith : 0 < γ + δ) hGd htail
    (1 / (ρ * lo))
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (1 / (ρ * (lo * γ)))
  refine ⟨lo, 1 + 2 * (Zb / ρ), Zb, n₁ + 1, hlo, ?_⟩
  intro κ N μ v vm1 z zm1 ω g hκ hκ1 h
  have hωlo := hlow κ N μ v vm1 z zm1 ω g hκ.le hκ1 h
  obtain ⟨hμ, hV, hbdd, ⟨hω, hL⟩, -⟩ := h
  obtain ⟨hv0, hvm1, hfv, hmono, -⟩ := proposition_14_11 hlam hρ hκ.le hω.le hG0 hGnn hV
  have hb := (proposition_14_11_bound hlam hρ hκ.le hω hγ hG0 hGγ hV hbdd).1
  have hvn : ∀ n, 0 ≤ v n := fun n => hv0.trans (hmono.monotone (Nat.zero_le n))
  have hzm := hV.2.2.2.2.1
  have hz : ∀ n, 0 ≤ z n := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hV.2.2.1.1
    · exact (hV.1 n hn).2.1
  have hopt : ∀ n w, 0 ≤ w →
      w * (v (n + 1) - v n) - ω * G w ≤ z n * (v (n + 1) - v n) - ω * G (z n) := by
    intro n w hw
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := hV.2.2.1.2 w hw
      simp only [stepByStep_neckObj, zero_add] at this ⊢
      linarith
    · have := (hV.1 n hn).2.2 w hw
      simp only [stepByStep_leaderObj] at this
      linarith
  have hoptm : ∀ w, 0 ≤ w → w * (v 0 - vm1) - ω * G w ≤ zm1 * (v 0 - vm1) - ω * G zm1 := by
    intro w hw
    have := hV.2.2.2.2.2 w hw
    simp only [stepByStep_followerObj] at this
    linarith
  -- bounds on R&D rates and costs, from `ωG(x) ≤ xΔ ≤ x/ρ`
  have hbound : ∀ x Δ, 0 ≤ x → Δ ≤ 1 / ρ → 0 ≤ x * Δ - ω * G x → x ≤ Zb ∧ ω * G x ≤ Zb / ρ := by
    intro x Δ hx hΔ hs
    have h1 : ω * G x ≤ x * (1 / ρ) := by linarith [mul_le_mul_of_nonneg_left hΔ hx]
    have hxZ : x ≤ Zb := by
      by_contra hc
      push Not at hc
      have hx0 : 0 < x := lt_trans hZb hc
      have h2 := stepByStepEx_ratio hconv hG0 hZb hc.le
      have h3 := mul_lt_mul_of_pos_right hZbG hx0
      have h4 : Zb * (1 / (ρ * lo) * x) < Zb * G x := by nlinarith
      have h5 := lt_of_mul_lt_mul_left h4 hZb.le
      have h6 := mul_lt_mul_of_pos_left h5 hlo
      have h7 : lo * (1 / (ρ * lo) * x) = x * (1 / ρ) := by field_simp
      have h8 := mul_le_mul_of_nonneg_right hωlo (hGnn x hx)
      linarith
    refine ⟨hxZ, h1.trans ?_⟩
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hxZ hρ.le
  have hZn : ∀ n, z n ≤ Zb ∧ ω * G (z n) ≤ Zb / ρ := fun n =>
    hbound (z n) (v (n + 1) - v n) (hz n) (by linarith [hb (n + 1), hvn n]) (by
      have := hopt n 0 le_rfl
      simp only [zero_mul, hG0, mul_zero, sub_zero] at this
      exact this)
  have hZm : zm1 ≤ Zb ∧ ω * G zm1 ≤ Zb / ρ :=
    hbound zm1 (v 0 - vm1) hzm (by linarith [hb 0]) (by
      have := hoptm 0 le_rfl
      simp only [zero_mul, hG0, mul_zero, sub_zero] at this
      exact this)
  -- no R&D from gap `n₁ + 1` on
  have hzz : ∀ n, n₁ + 1 ≤ n → z n = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hk : (n₁ : ℝ) ≤ k := by exact_mod_cast (by omega : n₁ ≤ k)
    have h1 := stepByStepK0_increment_bound hlam hρ hκ.le hω hγ hG0 hGγ hV hbdd k
    have hlt : v (k + 1 + 1) - v (k + 1) < lo * γ := by
      by_contra hc
      push Not at hc
      have h2 : 1 < n₁ * (ρ * (lo * γ)) := (div_lt_iff₀ (by positivity)).1 hn₁
      have h3 : ((k : ℝ) + 1) * (lo * γ) ≤ 1 / ρ :=
        (mul_le_mul_of_nonneg_left hc (by positivity)).trans h1
      rw [le_div_iff₀ hρ] at h3
      have h4 : (n₁ : ℝ) * (lo * γ * ρ) ≤ (k + 1) * (lo * γ * ρ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    by_contra hne
    have hpos : 0 < z (k + 1) := lt_of_le_of_ne (hz _) (Ne.symm hne)
    have h0 := hopt (k + 1) 0 le_rfl
    simp only [zero_mul, hG0, mul_zero, sub_zero] at h0
    have h2 := mul_le_mul hωlo (hGγ _ hpos.le) (by positivity) hω.le
    have h3 := mul_lt_mul_of_pos_left hlt hpos
    linarith
  have hsupp : ∀ n, n₁ + 1 < n → μ n = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := hμ.2.2.2.1 k (by omega)
    rw [hzz k (by omega), zero_mul] at h1
    refine (mul_eq_zero.1 h1).resolve_left (ne_of_gt ?_)
    linarith [hz (k + 1)]
  have hsum : ∀ f : ℕ → ℝ, (∀ n, μ n = 0 → f n = 0) →
      ∑ n ∈ range (N + 1), f n = ∑ n ∈ range (n₁ + 1 + 1), f n := by
    intro f hf
    have e : ∀ K L : ℕ, K ≤ L → (∀ n, K < n → μ n = 0) →
        ∑ n ∈ range (K + 1), f n = ∑ n ∈ range (L + 1), f n := by
      intro K L hKL hK
      refine Finset.sum_subset (fun n hn => ?_) fun n _ hn => hf n (hK n ?_)
      · have := Finset.mem_range.1 hn
        exact Finset.mem_range.2 (by omega)
      · have : ¬ n < K + 1 := fun h => hn (Finset.mem_range.2 h)
        omega
    rw [e N (max N (n₁ + 1)) (le_max_left _ _) hμ.2.1,
      ← e (n₁ + 1) (max N (n₁ + 1)) (le_max_right _ _) hsupp]
  have hsum1 : ∑ n ∈ range (n₁ + 1 + 1), μ n = 1 := by
    rw [← hsum μ fun _ h => h]; exact hμ.2.2.1
  have hL' : ∑ n ∈ range (n₁ + 1 + 1),
      μ n * ((ω * lam ^ n)⁻¹ + stepByStep_rdLabour G z zm1 n) = 1 := by
    rw [← hsum _ fun n h => by rw [h, zero_mul]]; exact hL
  have hωhi : ω ≤ 1 + 2 * (Zb / ρ) := by
    have h1 : ω * ∑ n ∈ range (n₁ + 1 + 1),
        μ n * ((ω * lam ^ n)⁻¹ + stepByStep_rdLabour G z zm1 n) ≤
        ∑ n ∈ range (n₁ + 1 + 1), μ n * (1 + 2 * (Zb / ρ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      have e : ω * (μ n * ((ω * lam ^ n)⁻¹ + stepByStep_rdLabour G z zm1 n)) =
          μ n * ((lam ^ n)⁻¹ + ω * stepByStep_rdLabour G z zm1 n) := by
        have : (0 : ℝ) < lam ^ n := pow_pos (by linarith) n
        field_simp
      rw [e]
      refine mul_le_mul_of_nonneg_left (add_le_add
        (inv_le_one_of_one_le₀ (one_le_pow₀ hlam.le)) ?_) (hμ.1 n)
      unfold stepByStep_rdLabour
      split_ifs
      · linarith [(hZn 0).2]
      · linarith [(hZn n).2, hZm.2]
    rw [hL', mul_one, ← Finset.sum_mul, hsum1, one_mul] at h1
    exact h1
  refine ⟨⟨hμ.1, hsupp, hsum1, hμ.2.2.2.1, hμ.2.2.2.2⟩, ⟨hω, hL'⟩, fun n => ⟨hμ.1 n, ?_⟩,
    fun n => ⟨hvn n, hb n⟩, ⟨hvm1, hfv.trans (hb 0)⟩, fun n => ⟨hz n, (hZn n).1⟩,
    ⟨hzm, hZm.1⟩, ⟨hωlo, hωhi⟩⟩
  by_cases hn : n < n₁ + 1 + 1
  · rw [← hsum1]
    exact Finset.single_le_sum (fun k _ => hμ.1 k) (Finset.mem_range.2 hn)
  · rw [hsupp n (by omega)]; exact zero_le_one

/-- `G` is continuous on `[0, ∞)` along sequences of nonnegative rates. -/
theorem stepByStepK0_tendsto_G {G : ℝ → ℝ} (hcont : ContinuousOn G (Ici 0)) {u : ℕ → ℝ} {x : ℝ}
    (hu : ∀ k, 0 ≤ u k) (hx : 0 ≤ x) (h : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun k => G (u k)) atTop (𝓝 (G x)) :=
  (hcont x hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall hu⟩)

/-- **Closedness of the steady-state conditions.** Pointwise limits, as `κₖ → κ`, of steady states
with a common gap support and `ω` bounded away from zero are steady states. -/
theorem stepByStepK0_limit {lam ρ κ lo Vb : ℝ} {G : ℝ → ℝ} (hlam : 1 < lam)
    (hcont : ContinuousOn G (Ici 0)) (hlo : 0 < lo) {N : ℕ} {κs vm1s zm1s ωs : ℕ → ℝ}
    {μs vs zs : ℕ → ℕ → ℝ}
    (hμ : ∀ k, stepByStep_IsStationaryDist (κs k) (zm1s k) (zs k) N (μs k))
    (hV : ∀ k, stepByStep_IsValueSystem lam ρ (κs k) (ωs k) G (vs k) (vm1s k) (zs k) (zm1s k))
    (hL : ∀ k, stepByStep_LabourClears lam (ωs k) G (zs k) (zm1s k) N (μs k))
    (hω : ∀ k, lo ≤ ωs k) (hvb : ∀ k n, vs k n ≤ Vb) {μ v z : ℕ → ℝ} {vm1 zm1 ω : ℝ}
    (tκ : Tendsto κs atTop (𝓝 κ)) (tμ : ∀ n, Tendsto (fun k => μs k n) atTop (𝓝 (μ n)))
    (tv : ∀ n, Tendsto (fun k => vs k n) atTop (𝓝 (v n)))
    (tz : ∀ n, Tendsto (fun k => zs k n) atTop (𝓝 (z n)))
    (tvm : Tendsto vm1s atTop (𝓝 vm1)) (tzm : Tendsto zm1s atTop (𝓝 zm1))
    (tω : Tendsto ωs atTop (𝓝 ω)) :
    definition_14_1 lam ρ κ G N μ v vm1 z zm1 ω (stepByStep_growthRate lam z N μ) := by
  have hzs : ∀ n k, 0 ≤ zs k n := fun n k => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (hV k).2.2.1.1
    · exact ((hV k).1 n hn).2.1
  have hzms : ∀ k, 0 ≤ zm1s k := fun k => (hV k).2.2.2.2.1
  have hz : ∀ n, 0 ≤ z n := fun n => ge_of_tendsto' (tz n) (hzs n)
  have hzm : 0 ≤ zm1 := ge_of_tendsto' tzm hzms
  have hωl : lo ≤ ω := ge_of_tendsto' tω hω
  have hω0 : 0 < ω := lt_of_lt_of_le hlo hωl
  have tG : ∀ n, Tendsto (fun k => G (zs k n)) atTop (𝓝 (G (z n))) := fun n =>
    stepByStepK0_tendsto_G hcont (hzs n) (hz n) (tz n)
  have tGm : Tendsto (fun k => G (zm1s k)) atTop (𝓝 (G zm1)) :=
    stepByStepK0_tendsto_G hcont hzms hzm tzm
  -- limits of the three objectives, for rates `w k → w'` with converging costs
  have tL : ∀ n (w : ℕ → ℝ) (w' : ℝ), Tendsto w atTop (𝓝 w') →
      Tendsto (fun k => G (w k)) atTop (𝓝 (G w')) →
      Tendsto (fun k => stepByStep_leaderObj lam (ωs k) (zm1s k + κs k) G (vs k) n (w k)) atTop
        (𝓝 (stepByStep_leaderObj lam ω (zm1 + κ) G v n w')) := fun n w w' hw hGw =>
    ((tendsto_const_nhds.sub (tω.mul hGw)).add (hw.mul ((tv (n + 1)).sub (tv n)))).add
      ((tzm.add tκ).mul ((tv 0).sub (tv n)))
  have tN : ∀ (w : ℕ → ℝ) (w' : ℝ), Tendsto w atTop (𝓝 w') →
      Tendsto (fun k => G (w k)) atTop (𝓝 (G w')) →
      Tendsto (fun k => stepByStep_neckObj (ωs k) G (vs k) (vm1s k) (zs k 0) (w k)) atTop
        (𝓝 (stepByStep_neckObj ω G v vm1 (z 0) w')) := fun w w' hw hGw =>
    ((tω.mul hGw).neg.add (hw.mul ((tv 1).sub (tv 0)))).add ((tz 0).mul (tvm.sub (tv 0)))
  have tF : ∀ (w : ℕ → ℝ) (w' : ℝ), Tendsto w atTop (𝓝 w') →
      Tendsto (fun k => G (w k)) atTop (𝓝 (G w')) →
      Tendsto (fun k => stepByStep_followerObj (ωs k) (κs k) G (vs k) (vm1s k) (w k)) atTop
        (𝓝 (stepByStep_followerObj ω κ G v vm1 w')) := fun w w' hw hGw =>
    (tω.mul hGw).neg.add ((hw.add tκ).mul ((tv 0).sub tvm))
  refine ⟨⟨fun n => ge_of_tendsto' (tμ n) fun k => (hμ k).1 n, fun n hn => ?_, ?_, fun n hn => ?_,
    ?_⟩, ⟨fun n hn => ⟨?_, hz n, fun w hw => ?_⟩, ?_, ⟨hz 0, fun w hw => ?_⟩, ?_,
      ⟨hzm, fun w hw => ?_⟩⟩, ⟨Vb, ?_⟩, ⟨hω0, ?_⟩, rfl⟩
  · exact tendsto_nhds_unique (tμ n) (tendsto_const_nhds.congr fun k => ((hμ k).2.1 n hn).symm)
  · exact tendsto_nhds_unique (tendsto_finsetSum _ fun n _ => tμ n)
      (tendsto_const_nhds.congr fun k => (hμ k).2.2.1.symm)
  · exact tendsto_nhds_unique ((((tz (n + 1)).add tzm).add tκ).mul (tμ (n + 1)))
      (((tz n).mul (tμ n)).congr fun k => ((hμ k).2.2.2.1 n hn).symm)
  · exact tendsto_nhds_unique ((((tz 1).add tzm).add tκ).mul (tμ 1))
      (((tendsto_const_nhds.mul (tz 0)).mul (tμ 0)).congr fun k => ((hμ k).2.2.2.2).symm)
  · exact tendsto_nhds_unique (tendsto_const_nhds.mul (tv n))
      ((tL n _ _ (tz n) (tG n)).congr fun k => ((hV k).1 n hn).1.symm)
  · exact le_of_tendsto_of_tendsto' (tL n _ _ tendsto_const_nhds tendsto_const_nhds)
      (tL n _ _ (tz n) (tG n)) fun k => ((hV k).1 n hn).2.2 w hw
  · exact tendsto_nhds_unique (tendsto_const_nhds.mul (tv 0))
      ((tN _ _ (tz 0) (tG 0)).congr fun k => (hV k).2.1.symm)
  · exact le_of_tendsto_of_tendsto' (tN _ _ tendsto_const_nhds tendsto_const_nhds)
      (tN _ _ (tz 0) (tG 0)) fun k => (hV k).2.2.1.2 w hw
  · exact tendsto_nhds_unique (tendsto_const_nhds.mul tvm)
      ((tF _ _ tzm tGm).congr fun k => (hV k).2.2.2.1.symm)
  · exact le_of_tendsto_of_tendsto' (tF _ _ tendsto_const_nhds tendsto_const_nhds)
      (tF _ _ tzm tGm) fun k => (hV k).2.2.2.2.2 w hw
  · rintro _ ⟨n, rfl⟩
    exact le_of_tendsto' (tv n) fun k => hvb k n
  · refine tendsto_nhds_unique (tendsto_finsetSum _ fun n _ => (tμ n).mul
      (((tω.mul tendsto_const_nhds).inv₀ ?_).add ?_))
      (tendsto_const_nhds.congr fun k => (hL k).2.symm)
    · exact (mul_pos hω0 (pow_pos (by linarith) n)).ne'
    · unfold stepByStep_rdLabour
      split_ifs
      · exact tendsto_const_nhds.mul (tG 0)
      · exact (tG n).add tGm

/-! ### Existence -/

/-- **Existence of a steady-state equilibrium with full patent protection** (`κ = 0`; Acemoglu,
§14.4.3, MS p. 552): for `lam > 1`, `ρ > 0` and `G` convex and differentiable on `[0, ∞)`,
`G(0) = 0`, `γ = G′(0) > 0`, with `xG′(x) − G(x) ≥ (γ + δ)x` for all large `x` and some `δ > 0`.
Limit of the equilibria at `κ = 1/(k + 1)`. The equilibrium found can be the no-R&D one when
`1 − lam⁻¹ ≤ ργ`; otherwise see `stepByStep_positive_growth_exists_noExpiry`. -/
theorem stepByStep_steadyStateExists_noExpiry {lam ρ γ δ Z : ℝ} {G G' : ℝ → ℝ} (hlam : 1 < lam)
    (hρ : 0 < ρ) (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0) (hγ : 0 < γ)
    (hd : HasDerivWithinAt G γ (Ici 0) 0) (hGd : ∀ x, 0 < x → HasDerivAt G (G' x) x)
    (hδ : 0 < δ) (htail : ∀ x, Z ≤ x → (γ + δ) * x ≤ x * G' x - G x) :
    stepByStep_SteadyStateExists lam ρ 0 G := by
  have hcont : ContinuousOn G (Ici 0) := by
    intro x hx
    rcases eq_or_lt_of_le (mem_Ici.1 hx) with h | h
    · rw [← h]; exact hd.continuousWithinAt
    · exact (hGd x h).continuousAt.continuousWithinAt
  obtain ⟨lo, hi, Zb, n₀, hlo, H⟩ := stepByStepK0_uniform hlam hρ hconv hG0 hγ hd hGd hδ htail
  have hκpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hκle : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  choose Ns μs vs vm1s zs zm1s ωs gs hs using fun k : ℕ =>
    stepByStep_steadyStateExists_holds hlam hρ (hκpos k) hconv hcont hG0 hγ
      (fun x hx => stepByStepK0_G_ge hconv hG0 hd hx)
      (stepByStepK0_superlinear (by linarith : 0 < γ + δ) hGd htail)
  have B := fun k => H _ _ _ _ _ _ _ _ _ (hκpos k) (hκle k) (hs k)
  -- a compact set containing all these equilibria
  set K : Set ((ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × ℝ × ℝ × ℝ) :=
    (univ.pi fun _ => Icc 0 1) ×ˢ (univ.pi fun _ => Icc 0 (1 / ρ)) ×ˢ (univ.pi fun _ => Icc 0 Zb) ×ˢ
      Icc 0 (1 / ρ) ×ˢ Icc 0 Zb ×ˢ Icc lo hi with hK
  have hKc : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod ((isCompact_univ_pi fun _ =>
      isCompact_Icc).prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))))
  have hmem : ∀ k, (μs k, vs k, zs k, vm1s k, zm1s k, ωs k) ∈ K := by
    intro k
    obtain ⟨-, -, b1, b2, b3, b4, b5, b6⟩ := B k
    exact ⟨fun n _ => b1 n, fun n _ => b2 n, fun n _ => b4 n, b3, b5, b6⟩
  obtain ⟨⟨μ, v, z, vm1, zm1, ω⟩, -, φ, hφ, hlim⟩ := hKc.tendsto_subseq hmem
  have l1 := (Prod.tendsto_iff _ _).1 hlim
  have l2 := (Prod.tendsto_iff _ _).1 l1.2
  have l3 := (Prod.tendsto_iff _ _).1 l2.2
  have l4 := (Prod.tendsto_iff _ _).1 l3.2
  have l5 := (Prod.tendsto_iff _ _).1 l4.2
  have tκ : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  exact ⟨_, _, _, _, _, _, _, _, stepByStepK0_limit (ρ := ρ) (Vb := 1 / ρ) hlam hcont hlo
    (fun k => (B (φ k)).1) (fun k => (hs (φ k)).2.1) (fun k => (B (φ k)).2.1)
    (fun k => (B (φ k)).2.2.2.2.2.2.2.1) (fun k n => ((B (φ k)).2.2.2.1 n).2) tκ
    (tendsto_pi_nhds.1 l1.1) (tendsto_pi_nhds.1 l2.1) (tendsto_pi_nhds.1 l3.1) l4.1 l5.1 l5.2⟩

/-- **Existence for every `κ ≥ 0`** under the same conditions. -/
theorem stepByStep_steadyStateExists_nonneg {lam ρ κ γ δ Z : ℝ} {G G' : ℝ → ℝ} (hlam : 1 < lam)
    (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0) (hγ : 0 < γ)
    (hd : HasDerivWithinAt G γ (Ici 0) 0) (hGd : ∀ x, 0 < x → HasDerivAt G (G' x) x)
    (hδ : 0 < δ) (htail : ∀ x, Z ≤ x → (γ + δ) * x ≤ x * G' x - G x) :
    stepByStep_SteadyStateExists lam ρ κ G := by
  rcases eq_or_lt_of_le hκ with h | h
  · rw [← h]
    exact stepByStep_steadyStateExists_noExpiry hlam hρ hconv hG0 hγ hd hGd hδ htail
  · refine stepByStep_steadyStateExists_holds hlam hρ h hconv (fun x hx => ?_) hG0 hγ
      (fun x hx => stepByStepK0_G_ge hconv hG0 hd hx)
      (stepByStepK0_superlinear (by linarith : 0 < γ + δ) hGd htail)
    rcases eq_or_lt_of_le (mem_Ici.1 hx) with h0 | h0
    · rw [← h0]; exact hd.continuousWithinAt
    · exact (hGd x h0).continuousAt.continuousWithinAt

/-- **Existence of a growing steady state with full patent protection** (`κ = 0`): if moreover
`ρG′(0) < 1 − lam⁻¹`, there is a steady-state equilibrium with `g > 0`, in which followers and
neck-and-neck firms do R&D and a positive share of industries is neck and neck. (By
`stepByStepK0_positive_growth` every steady state is then of this kind.) -/
theorem stepByStep_positive_growth_exists_noExpiry {lam ρ γ δ Z : ℝ} {G G' : ℝ → ℝ}
    (hlam : 1 < lam) (hρ : 0 < ρ) (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0) (hγ : 0 < γ)
    (hd : HasDerivWithinAt G γ (Ici 0) 0) (hGd : ∀ x, 0 < x → HasDerivAt G (G' x) x)
    (hδ : 0 < δ) (htail : ∀ x, Z ≤ x → (γ + δ) * x ≤ x * G' x - G x)
    (hcond : ρ * γ < 1 - lam⁻¹) :
    ∃ (N : ℕ) (μ v : ℕ → ℝ) (vm1 : ℝ) (z : ℕ → ℝ) (zm1 ω g : ℝ),
      definition_14_1 lam ρ 0 G N μ v vm1 z zm1 ω g ∧ 0 < g ∧ 0 < zm1 ∧ 0 < z 0 ∧ 0 < μ 0 := by
  obtain ⟨N, μ, v, vm1, z, zm1, ω, g, h⟩ :=
    stepByStep_steadyStateExists_noExpiry hlam hρ hconv hG0 hγ hd hGd hδ htail
  obtain ⟨h1, h2, h3, h4⟩ := stepByStepK0_positive_growth hlam hρ le_rfl hconv hG0 hγ hd
    (by rwa [add_zero]) h
  exact ⟨N, μ, v, vm1, z, zm1, ω, g, h, h1, h4 rfl, h2, h3⟩

/-- **Quadratic R&D costs** `G(z) = az + bz²` (`a, b > 0`) with `κ = 0`: a steady state always
exists; one with zero growth exists iff `1 − lam⁻¹ ≤ ρa`; if `ρa < 1 − lam⁻¹`, every steady state
has positive growth. -/
theorem stepByStep_noExpiry_quadratic {lam ρ a b : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (ha : 0 < a)
    (hb : 0 < b) :
    stepByStep_SteadyStateExists lam ρ 0 (fun z => a * z + b * z ^ 2) ∧
    ((∃ (N : ℕ) (μ v : ℕ → ℝ) (vm1 : ℝ) (z : ℕ → ℝ) (zm1 ω : ℝ),
      definition_14_1 lam ρ 0 (fun z => a * z + b * z ^ 2) N μ v vm1 z zm1 ω 0) ↔
        1 - lam⁻¹ ≤ ρ * a) ∧
    (ρ * a < 1 - lam⁻¹ → ∀ (N : ℕ) (μ v : ℕ → ℝ) (vm1 : ℝ) (z : ℕ → ℝ) (zm1 ω g : ℝ),
      definition_14_1 lam ρ 0 (fun z => a * z + b * z ^ 2) N μ v vm1 z zm1 ω g → 0 < g) := by
  have hder : ∀ x : ℝ, HasDerivAt (fun z : ℝ => a * z + b * z ^ 2) (a + 2 * b * x) x := fun x =>
    (((hasDerivAt_id x).const_mul a).add ((hasDerivAt_pow 2 x).const_mul b)).congr_deriv (by
      push_cast; ring)
  have hd : HasDerivWithinAt (fun z : ℝ => a * z + b * z ^ 2) a (Ici 0) 0 := by
    simpa using (hder 0).hasDerivWithinAt (s := Ici 0)
  have hconv : ConvexOn ℝ (Ici 0) fun z : ℝ => a * z + b * z ^ 2 := by
    have h1 : ConvexOn ℝ (Ici 0) fun z : ℝ => a * z := (convexOn_id (convex_Ici 0)).smul ha.le
    have h2 : ConvexOn ℝ (Ici 0) fun z : ℝ => b * z ^ 2 := (convexOn_pow 2).smul hb.le
    exact h1.add h2
  have hG0 : a * (0 : ℝ) + b * 0 ^ 2 = 0 := by ring
  refine ⟨stepByStep_steadyStateExists_noExpiry (δ := 1) (Z := (a + 1) / b) hlam hρ hconv hG0 ha
    hd (fun x _ => hder x) one_pos fun x hx => ?_, ?_, fun hc N μ v vm1 z zm1 ω g h => ?_⟩
  · have hx0 : 0 ≤ x := le_trans (by positivity) hx
    rw [div_le_iff₀ hb] at hx
    have := mul_le_mul_of_nonneg_right hx hx0
    linarith
  · have h := stepByStepK0_zero_growth_iff (κ := 0) hlam hρ le_rfl hconv hG0 ha hd
    rwa [add_zero] at h
  · exact (stepByStepK0_positive_growth hlam hρ le_rfl hconv hG0 ha hd
      (by rwa [add_zero]) h).1

/-- The economy of the counterexample `stepByStepK0_cex` has a steady state for every `κ > 0`, but
none at `κ = 0`: existence is lost in the limit of full patent protection. -/
theorem stepByStepK0_cex_discontinuity :
    (∀ κ : ℝ, 0 < κ → stepByStep_SteadyStateExists 2 (1 / 4) κ stepByStepK0_cexG) ∧
      ¬ stepByStep_SteadyStateExists 2 (1 / 4) 0 stepByStepK0_cexG :=
  ⟨fun _ hκ => stepByStep_steadyStateExists_holds (by norm_num) (by norm_num) hκ
    stepByStepK0_cexG_props.1.convexOn stepByStepK0_cexG_props.2.1 stepByStepK0_cexG_props.2.2.1
    one_pos stepByStepK0_cexG_props.2.2.2.1 stepByStepK0_cexG_props.2.2.2.2, stepByStepK0_cex⟩

end StepByStepNoExpiryExistence

end Acemoglu.Schumpeterian
