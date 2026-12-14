/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import EulerTransversality.GrowthModel
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Consumption and saving with a certain income stream (Acemoglu, Example 6.5, Exercises 6.12–6.13)

Assets evolve as `a(t+1) = (1 + r)(a(t) + w(t) − c(t))`, so `c(t) = a(t) + w(t) − a(t+1)/(1 + r)`,
with `a(t) ≥ 0`, `c(t) ≥ 0`; the consumer maximizes `Σ βᵗ u(c(t))`.

* `equation_6_29`, `equation_6_30`, `equation_6_31`: the consumption Euler equation from the
  first-order and envelope conditions, and the sign rule (6.31).
* `example_6_5_not_strictConcave`: `U(a, a′) = u(a + w − a′/(1 + r))` is not strictly concave
  (it is constant along `(1, 1 + r)`), so Assumption 6.3 fails and Theorem 6.4 / Corollary 6.1
  do not apply as the text claims.
* `consumption_household_bound`: the finite-horizon bound for budgets
  `c(t) = ρ(t)a(t) + w(t) − θ(t)a(t+1)` under the Euler equation (concavity and telescoping).
* `exercise_6_12_1`: with time-varying wages, a path with positive consumption satisfying
  (6.30) and the transversality condition `βᵗu'(c(t))a(t) → 0` is optimal (catching-up), so the
  rule (6.31) still describes the optimum.
* `exercise_6_12_2`: the budget identity and the intertemporal budget constraint; initial
  consumption is pinned down by it, and rises with `a(0)`.
* `exercise_6_12_3`: with `u = ln`, `c(0) = (1 − β)(a(0) + Σ (1 + r)^{−t} w(t))`.
* `exercise_6_12_4`: income streams with the same present value give the same consumption path.
* `exercise_6_13_1_printed_false`: for `r < β⁻¹ − 1` no path satisfying (6.30) at every date stays
  in `(0, ā)`; `exercise_6_13_1`: for `r = β⁻¹ − 1` the constant-consumption path keeps
  `a(t) = a(0) ∈ (0, ā)` and is optimal.
* `exercise_6_13_2`: for `r > β⁻¹ − 1` no path satisfying (6.30) at every date stays bounded.
* `cs_euler_necessary`: (6.30) holds at every date where an optimal plan is interior;
  `exercise_6_13_1_optimal_printed_false`: hence for `r < β⁻¹ − 1` no optimal plan with positive
  consumption stays in `(0, ā)`.
-/


namespace Acemoglu.DynamicProgramming

open Set Filter Topology

section ConsumptionSaving

/-- **Acemoglu, (6.29), MS p. 242.** With `U(a, a′) = u(a + w − a′/(1 + r))`,
`∂U/∂a′ = −u'(c)/(1 + r)`, and the first-order condition (6.22) `∂U/∂a′ + βV'(a′) = 0` becomes
`u'(c) = β(1 + r)V'(a′)`. -/
theorem equation_6_29 {u : ℝ → ℝ} {β r a w a' du dV : ℝ} (hr : 0 < 1 + r)
    (hu : HasDerivAt u du (a + w - a' / (1 + r))) :
    HasDerivAt (fun y => u (a + w - y / (1 + r))) (-du / (1 + r)) a' ∧
      (-du / (1 + r) + β * dV = 0 → du = β * (1 + r) * dV) := by
  refine ⟨?_, fun h => ?_⟩
  · have hin : HasDerivAt (fun y => a + w - y / (1 + r)) (-(1 / (1 + r))) a' := by
      have := ((hasDerivAt_id a').div_const (1 + r)).const_sub (a + w)
      simpa using this
    have := hu.comp a' hin
    convert this using 1
    · rfl
    · ring
  · field_simp at h
    linarith

/-- **Acemoglu, (6.30), MS p. 242.** `∂U/∂a = u'(c)`, so the envelope condition (6.23) gives
`V'(a′) = u'(c′)`, and with (6.29) the consumption Euler equation `u'(c) = β(1 + r)u'(c′)`. -/
theorem equation_6_30 {u : ℝ → ℝ} {β r a w a' du du' dV : ℝ}
    (hu : HasDerivAt u du (a + w - a' / (1 + r))) (h629 : du = β * (1 + r) * dV)
    (henv : dV = du') :
    HasDerivAt (fun x => u (x + w - a' / (1 + r))) du a ∧ du = β * (1 + r) * du' := by
  refine ⟨?_, by rw [h629, henv]⟩
  have hin : HasDerivAt (fun x => x + w - a' / (1 + r)) 1 a := by
    simpa using ((hasDerivAt_id a).add_const w).sub_const (a' / (1 + r))
  convert hu.comp a hin using 1 <;> first | rfl | ring

/-- **Acemoglu, (6.31), MS p. 243.** If `u'` is positive and strictly decreasing and
`u'(c) = β(1 + r)u'(c′)`, then consumption is constant if `r = β⁻¹ − 1`, rises if
`r > β⁻¹ − 1` and falls if `r < β⁻¹ − 1`. -/
theorem equation_6_31 {du : ℝ → ℝ} (hanti : StrictAntiOn du (Ioi 0)) {β r c c' : ℝ}
    (hβ : 0 < β) (hc : 0 < c) (hc' : 0 < c') (hpos : 0 < du c')
    (heuler : du c = β * (1 + r) * du c') :
    (r = 1 / β - 1 → c = c') ∧ (1 / β - 1 < r → c < c') ∧ (r < 1 / β - 1 → c' < c) := by
  have key : ∀ r', r' = 1 / β - 1 ∨ 1 / β - 1 < r' ∨ r' < 1 / β - 1 := fun r' => by
    rcases lt_trichotomy r' (1 / β - 1) with h | h | h <;> tauto
  have hβr : ∀ s : ℝ, β * (1 + s) = 1 + β * (s - (1 / β - 1)) := fun s => by
    field_simp; ring
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h, hβr, sub_self, mul_zero, add_zero, one_mul] at heuler
    exact hanti.injOn hc hc' heuler
  · have hgt : du c' < du c := by
      rw [heuler, hβr]
      have : 0 < β * (r - (1 / β - 1)) := mul_pos hβ (by linarith)
      nlinarith
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with he | hlt
    · rw [he] at hgt; exact lt_irrefl _ hgt
    · exact absurd (hanti hc' hc hlt) (not_lt.2 hgt.le)
  · have hlt : du c < du c' := by
      rw [heuler, hβr]
      have : β * (r - (1 / β - 1)) < 0 := mul_neg_of_pos_of_neg hβ (by linarith)
      nlinarith
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with he | hlt'
    · rw [he] at hlt; exact lt_irrefl _ hlt
    · exact absurd (hanti hc hc' hlt') (not_lt.2 hlt.le)

/-- **Acemoglu, Example 6.5, MS p. 242, as printed: "Theorems 6.1–6.6 apply".** The return
`U(a, a′) = u(a + w − a′/(1 + r))` is never strictly concave on the choice set
`{(a, a′) ∈ [0, ā]² : c ≥ 0}` (for any `u`, `w ≥ 0`, `r > 0`, `ā > 0`): it is constant along the
direction `(1, 1 + r)`. So Assumption 6.3 (strict concavity) fails, and Theorem 6.4 and
Corollary 6.1 cannot be cited for this problem. -/
theorem example_6_5_not_strictConcave (u : ℝ → ℝ) {w r abar : ℝ} (hw : 0 ≤ w) (hr : 0 < r)
    (ha : 0 < abar) :
    ¬ StrictConcaveOn ℝ {p : ℝ × ℝ | p.1 ∈ Icc 0 abar ∧ p.2 ∈ Icc 0 abar ∧
      0 ≤ p.1 + w - p.2 / (1 + r)} (fun p => u (p.1 + w - p.2 / (1 + r))) := by
  intro h
  set s := abar / (2 + r)
  have hs : 0 < s := div_pos ha (by linarith)
  have hs1 : s < abar := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hs2 : (1 + r) * s < abar := by
    rw [show (1 + r) * s = abar * ((1 + r) / (2 + r)) by simp only [s]; ring]
    have : (1 + r) / (2 + r) < 1 := by rw [div_lt_one (by linarith)]; linarith
    nlinarith
  have hc : ∀ x : ℝ, x + w - (1 + r) * x / (1 + r) = w := fun x => by
    field_simp; ring
  have hp : ((0 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | p.1 ∈ Icc 0 abar ∧ p.2 ∈ Icc 0 abar ∧
      0 ≤ p.1 + w - p.2 / (1 + r)} := ⟨⟨le_rfl, ha.le⟩, ⟨le_rfl, ha.le⟩, by simpa using hw⟩
  have hq : (s, (1 + r) * s) ∈ {p : ℝ × ℝ | p.1 ∈ Icc 0 abar ∧ p.2 ∈ Icc 0 abar ∧
      0 ≤ p.1 + w - p.2 / (1 + r)} :=
    ⟨⟨hs.le, hs1.le⟩, ⟨by positivity, hs2.le⟩, by simp only; rw [hc]; exact hw⟩
  have hne : ((0 : ℝ), (0 : ℝ)) ≠ (s, (1 + r) * s) := by
    intro he; exact hs.ne (congrArg Prod.fst he)
  have := h.2 hp hq hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add] at this
  have m : 1 / 2 * s + w - 1 / 2 * ((1 + r) * s) / (1 + r) = w := by field_simp; ring
  simp only [zero_div, sub_zero, hc s, m] at this
  linarith

/-- **The household's finite-horizon bound.** For budgets `c(t) = ρ(t)a(t) + w(t) − θ(t)a(t+1)`,
`u` concave on `[0, ∞)`, a path `a` with positive consumption, `u'(c(t)) = du(t)` and the Euler
equation `du(t)θ(t) = βρ(t+1)du(t+1)`, every plan `a'` from the same `a(0)` with nonnegative
consumption satisfies
`Σ_{t<T} βᵗu(c'(t)) ≤ Σ_{t<T} βᵗu(c(t)) − βᵀ du(T)ρ(T)(a'(T) − a(T))`. -/
theorem consumption_household_bound {u : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hu : ConcaveOn ℝ (Ici 0) u) {ρ θ w a a' du : ℕ → ℝ}
    (hc : ∀ t, 0 < ρ t * a t + w t - θ t * a (t + 1))
    (hdu : ∀ t, HasDerivAt u (du t) (ρ t * a t + w t - θ t * a (t + 1)))
    (heuler : ∀ t, du t * θ t = β * ρ (t + 1) * du (t + 1)) (h0 : a' 0 = a 0)
    (hc' : ∀ t, 0 ≤ ρ t * a' t + w t - θ t * a' (t + 1)) (T : ℕ) :
    ∑ t ∈ Finset.range T, β ^ t * u (ρ t * a' t + w t - θ t * a' (t + 1)) ≤
      ∑ t ∈ Finset.range T, β ^ t * u (ρ t * a t + w t - θ t * a (t + 1)) -
        β ^ T * (du T * ρ T * (a' T - a T)) := by
  induction T with
  | zero => simp [h0]
  | succ T ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have htan := DPExtensions.EulerTransversality.concave_tangent hu (mem_Ici.2 (hc T).le)
      (mem_Ici.2 (hc' T)) (hdu T)
    have hb := pow_pos hβ T
    have key := mul_le_mul_of_nonneg_left htan hb.le
    have e : β ^ T * (du T * θ T * (a' (T + 1) - a (T + 1))) =
        β ^ (T + 1) * (du (T + 1) * ρ (T + 1) * (a' (T + 1) - a (T + 1))) := by
      rw [heuler T, pow_succ]; ring
    have e2 : β ^ T * (u (ρ T * a T + w T - θ T * a (T + 1)) + du T *
        (ρ T * a' T + w T - θ T * a' (T + 1) - (ρ T * a T + w T - θ T * a (T + 1)))) =
        β ^ T * u (ρ T * a T + w T - θ T * a (T + 1)) + β ^ T * (du T * ρ T * (a' T - a T)) -
          β ^ T * (du T * θ T * (a' (T + 1) - a (T + 1))) := by ring
    linarith [key, ih, e, e2]

/-- Consumption in Example 6.5: `c(t) = a(t) + w(t) − a(t+1)/(1 + r)`. -/
noncomputable def csCons (r : ℝ) (w a : ℕ → ℝ) (t : ℕ) : ℝ := a t + w t - a (t + 1) / (1 + r)

theorem csCons_eq (r : ℝ) (w a : ℕ → ℝ) (t : ℕ) :
    csCons r w a t = 1 * a t + w t - (1 + r)⁻¹ * a (t + 1) := by
  simp only [csCons]; ring

/-- **Acemoglu, Exercise 6.12(1), MS p. 256: time-varying wages.** Let `u` be concave on
`[0, ∞)`, `r > −1`, and `a` a plan with `a(t) ≥ 0`, positive consumption, the consumption Euler
equation (6.30) `u'(c(t)) = β(1 + r)u'(c(t+1))` and the transversality condition
`βᵗu'(c(t))a(t) → 0`. Then no feasible plan (`a'(t) ≥ 0`, `c'(t) ≥ 0`) from the same `a(0)` is
eventually ahead by any `ε > 0`. The Euler equation, hence the rule (6.31), is the same as with
constant wages. -/
theorem exercise_6_12_1 {u : ℝ → ℝ} {β r : ℝ} (hβ : 0 < β) (hr : 0 < 1 + r)
    (hu : ConcaveOn ℝ (Ici 0) u) {w a du : ℕ → ℝ} (ha : ∀ t, 0 ≤ a t)
    (hc : ∀ t, 0 < csCons r w a t) (hdu : ∀ t, HasDerivAt u (du t) (csCons r w a t))
    (hdu0 : ∀ t, 0 ≤ du t) (heuler : ∀ t, du t = β * (1 + r) * du (t + 1))
    (htvc : Tendsto (fun t => β ^ t * (du t * a t)) atTop (𝓝 0)) :
    ∀ a' : ℕ → ℝ, a' 0 = a 0 → (∀ t, 0 ≤ a' (t + 1)) → (∀ t, 0 ≤ csCons r w a' t) →
      ∀ ε > 0, ∀ᶠ T in atTop, ∑ t ∈ Finset.range T, β ^ t * u (csCons r w a' t) ≤
        ∑ t ∈ Finset.range T, β ^ t * u (csCons r w a t) + ε := by
  intro a' h0 ha' hc' ε hε
  have hb := consumption_household_bound (ρ := fun _ => 1) (θ := fun _ => (1 + r)⁻¹) (w := w)
    hβ hu (a := a) (a' := a') (du := du) (fun t => by rw [← csCons_eq]; exact hc t)
    (fun t => by rw [← csCons_eq]; exact hdu t)
    (fun t => by rw [heuler t]; field_simp) h0 (fun t => by rw [← csCons_eq]; exact hc' t)
  filter_upwards [htvc.eventually (gt_mem_nhds hε)] with T hT
  have hbT := hb T
  simp only [← csCons_eq] at hbT
  have ha'T : 0 ≤ a' T := by
    rcases T with _ | T
    · rw [h0]; exact ha 0
    · exact ha' T
  have : 0 ≤ β ^ T * (du T * a' T) := by
    have := hdu0 T; positivity
  nlinarith

/-- **Acemoglu, Exercise 6.12(2), MS p. 256: the budget identity.** Along any plan,
`(1 + r)^{−T}a(T) = a(0) + Σ_{t<T}(1 + r)^{−t}(w(t) − c(t))`; hence if `(1 + r)^{−T}a(T) → 0`
and the present value of wages is `W`, the present value of consumption is `a(0) + W` (the
intertemporal budget constraint that, with the Euler equation, pins down `c(0)`). -/
theorem exercise_6_12_2 {r : ℝ} (hr : 0 < 1 + r) (w a : ℕ → ℝ) :
    (∀ T, ((1 + r) ^ T)⁻¹ * a T =
      a 0 + ∑ t ∈ Finset.range T, ((1 + r) ^ t)⁻¹ * (w t - csCons r w a t)) ∧
    ∀ W : ℝ, (∀ t, 0 ≤ csCons r w a t) → HasSum (fun t => ((1 + r) ^ t)⁻¹ * w t) W →
      Tendsto (fun T => ((1 + r) ^ T)⁻¹ * a T) atTop (𝓝 0) →
      HasSum (fun t => ((1 + r) ^ t)⁻¹ * csCons r w a t) (a 0 + W) := by
  have hid : ∀ T, ((1 + r) ^ T)⁻¹ * a T =
      a 0 + ∑ t ∈ Finset.range T, ((1 + r) ^ t)⁻¹ * (w t - csCons r w a t) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      simp only [csCons, pow_succ]
      have h1 : (1 + r) ^ T ≠ 0 := (pow_pos hr T).ne'
      field_simp
      ring
  refine ⟨hid, fun W hc hW hlim => ?_⟩
  refine (hasSum_iff_tendsto_nat_of_nonneg
    (fun t => mul_nonneg (inv_nonneg.2 (pow_pos hr t).le) (hc t)) _).2 ?_
  have hps : ∀ T, ∑ t ∈ Finset.range T, ((1 + r) ^ t)⁻¹ * csCons r w a t =
      a 0 + ∑ t ∈ Finset.range T, ((1 + r) ^ t)⁻¹ * w t - ((1 + r) ^ T)⁻¹ * a T := by
    intro T
    rw [hid T]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  simp only [hps]
  have := (hW.tendsto_sum_nat.const_add (a 0)).sub hlim
  rw [sub_zero] at this
  exact this

/-- Two Euler paths `du(c(t)) = K du(c(t+1))` (with `du` strictly decreasing) keep their initial
order at every date. -/
theorem cs_euler_order {du : ℝ → ℝ} (hanti : StrictAntiOn du (Ioi 0)) {K : ℝ} (hK : 0 < K)
    {c c' : ℕ → ℝ} (hc : ∀ t, 0 < c t) (hc' : ∀ t, 0 < c' t)
    (he : ∀ t, du (c t) = K * du (c (t + 1))) (he' : ∀ t, du (c' t) = K * du (c' (t + 1)))
    (h0 : c 0 < c' 0) (t : ℕ) : c t < c' t := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    have h1 : du (c' t) < du (c t) := hanti (hc t) (hc' t) ih
    rw [he t, he' t] at h1
    have h2 : du (c' (t + 1)) < du (c (t + 1)) := lt_of_mul_lt_mul_left h1 hK.le
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with h | h
    · rw [h] at h2; exact lt_irrefl _ h2
    · exact absurd (hanti (hc' _) (hc _) h) (not_lt.2 h2.le)

/-- **The present value of consumption pins down the Euler path.** For two Euler paths with
`du` strictly decreasing and present values `S`, `S'` (discount factor `q > 0`): `S < S'` forces
`c(0) < c'(0)`, and `S = S'` forces `c = c'`. -/
theorem cs_pdv_determines {du : ℝ → ℝ} (hanti : StrictAntiOn du (Ioi 0)) {K q : ℝ} (hK : 0 < K)
    (hq : 0 < q) {c c' : ℕ → ℝ} (hc : ∀ t, 0 < c t) (hc' : ∀ t, 0 < c' t)
    (he : ∀ t, du (c t) = K * du (c (t + 1))) (he' : ∀ t, du (c' t) = K * du (c' (t + 1)))
    {S S' : ℝ} (hS : HasSum (fun t => q ^ t * c t) S) (hS' : HasSum (fun t => q ^ t * c' t) S') :
    (S < S' → c 0 < c' 0) ∧ (S = S' → c = c') := by
  have hlt : ∀ {x y : ℕ → ℝ} {X Y : ℝ}, (∀ t, 0 < x t) → (∀ t, 0 < y t) →
      (∀ t, du (x t) = K * du (x (t + 1))) → (∀ t, du (y t) = K * du (y (t + 1))) →
      HasSum (fun t => q ^ t * x t) X → HasSum (fun t => q ^ t * y t) Y → x 0 < y 0 → X < Y :=
    fun hx hy hex hey hX hY h0 => by
      have hord := cs_euler_order hanti hK hx hy hex hey h0
      exact hasSum_lt (fun t => mul_le_mul_of_nonneg_left (hord t).le (pow_pos hq t).le)
        (mul_lt_mul_of_pos_left (hord 0) (pow_pos hq 0)) hX hY
  have heq : c 0 = c' 0 → c = c' := fun h0 => by
    funext t
    induction t with
    | zero => exact h0
    | succ t ih =>
      have := he t
      rw [ih, he' t] at this
      exact (hanti.injOn (hc' _) (hc _) (mul_left_cancel₀ hK.ne' this)).symm
  refine ⟨fun hSS => ?_, fun hSS => ?_⟩
  · rcases lt_trichotomy (c 0) (c' 0) with h | h | h
    · exact h
    · rw [heq h] at hS; exact absurd (hS.unique hS') hSS.ne
    · exact absurd (hlt hc' hc he' he hS' hS h) (not_lt.2 hSS.le)
  · rcases lt_trichotomy (c 0) (c' 0) with h | h | h
    · exact absurd (hlt hc hc' he he' hS hS' h) (by rw [hSS]; exact lt_irrefl _)
    · exact heq h
    · exact absurd (hlt hc' hc he' he hS' hS h) (by rw [hSS]; exact lt_irrefl _)

/-- **Acemoglu, Exercise 6.12(2), MS p. 256: comparative statics of `c(0)`.** For two consumers
facing the same wages, both on Euler paths (6.30) satisfying the intertemporal budget constraint
`Σ (1 + r)^{−t}c(t) = a(0) + W`, the one with more initial assets consumes strictly more at date
`0` (and at every date); with equal assets the paths coincide. -/
theorem exercise_6_12_2_initial {du : ℝ → ℝ} (hanti : StrictAntiOn du (Ioi 0)) {β r : ℝ}
    (hβ : 0 < β) (hr : 0 < 1 + r) {c c' : ℕ → ℝ} (hc : ∀ t, 0 < c t) (hc' : ∀ t, 0 < c' t)
    (he : ∀ t, du (c t) = β * (1 + r) * du (c (t + 1)))
    (he' : ∀ t, du (c' t) = β * (1 + r) * du (c' (t + 1))) {a₀ a₀' W : ℝ}
    (hS : HasSum (fun t => ((1 + r)⁻¹) ^ t * c t) (a₀ + W))
    (hS' : HasSum (fun t => ((1 + r)⁻¹) ^ t * c' t) (a₀' + W)) :
    (a₀ < a₀' → ∀ t, c t < c' t) ∧ (a₀ = a₀' → c = c') := by
  have hK : 0 < β * (1 + r) := mul_pos hβ hr
  have hq : 0 < (1 + r)⁻¹ := inv_pos.2 hr
  obtain ⟨h1, h2⟩ := cs_pdv_determines hanti hK hq hc hc' he he' hS hS'
  exact ⟨fun h => cs_euler_order hanti hK hc hc' he he' (h1 (by linarith)),
    fun h => h2 (by rw [h])⟩

/-- **Acemoglu, Exercise 6.12(3), MS p. 257: logarithmic utility.** With `u'(c) = 1/c` the
Euler equation gives `c(t) = (β(1 + r))ᵗc(0)`, and the intertemporal budget constraint
`Σ (1 + r)^{−t}c(t) = a(0) + W` gives `c(0) = (1 − β)(a(0) + W)`. -/
theorem exercise_6_12_3 {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr : 0 < 1 + r) {c : ℕ → ℝ}
    (hc : ∀ t, 0 < c t) (he : ∀ t, 1 / c t = β * (1 + r) * (1 / c (t + 1))) {a₀ W : ℝ}
    (hS : HasSum (fun t => ((1 + r)⁻¹) ^ t * c t) (a₀ + W)) :
    (∀ t, c t = (β * (1 + r)) ^ t * c 0) ∧ c 0 = (1 - β) * (a₀ + W) := by
  have hpath : ∀ t, c t = (β * (1 + r)) ^ t * c 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h := he t
      have h1 := (hc t).ne'
      have h2 := (hc (t + 1)).ne'
      field_simp at h
      rw [pow_succ, mul_comm _ (β * (1 + r)), mul_assoc, ← ih]
      linarith
  refine ⟨hpath, ?_⟩
  have hterm : (fun t => ((1 + r)⁻¹) ^ t * c t) = fun t => c 0 * β ^ t := by
    funext t
    rw [hpath t, ← mul_assoc, ← mul_pow,
      show (1 + r)⁻¹ * (β * (1 + r)) = β by field_simp, mul_comm]
  rw [hterm] at hS
  have hgeo := (hasSum_geometric_of_lt_one hβ0.le hβ1).mul_left (c 0)
  have := hS.unique hgeo
  have h1 : (1 - β) ≠ 0 := by linarith
  rw [this]
  field_simp

/-- **Acemoglu, Exercise 6.12(4), MS p. 257.** Two wage profiles with the same present value
`Σ (1 + r)^{−t}w(t) = Σ (1 + r)^{−t}w̃(t)` lead (from the same `a(0)`, on Euler paths satisfying
the intertemporal budget constraint) to the same initial consumption and the same consumption
path: only the present value of earnings matters. -/
theorem exercise_6_12_4 {du : ℝ → ℝ} (hanti : StrictAntiOn du (Ioi 0)) {β r : ℝ}
    (hβ : 0 < β) (hr : 0 < 1 + r) {c c' : ℕ → ℝ} (hc : ∀ t, 0 < c t) (hc' : ∀ t, 0 < c' t)
    (he : ∀ t, du (c t) = β * (1 + r) * du (c (t + 1)))
    (he' : ∀ t, du (c' t) = β * (1 + r) * du (c' (t + 1))) {a₀ W W' : ℝ} (hW : W = W')
    (hS : HasSum (fun t => ((1 + r)⁻¹) ^ t * c t) (a₀ + W))
    (hS' : HasSum (fun t => ((1 + r)⁻¹) ^ t * c' t) (a₀ + W')) : c = c' := by
  rw [← hW] at hS'
  exact (exercise_6_12_2_initial hanti hβ hr hc hc' he he' hS hS').2 rfl

/-- Along an Euler path, `du(c(t)) = K⁻ᵗ du(c(0))`. -/
theorem cs_euler_power {du : ℝ → ℝ} {K : ℝ} (hK : 0 < K) {c : ℕ → ℝ}
    (he : ∀ t, du (c t) = K * du (c (t + 1))) (t : ℕ) : du (c t) = (K⁻¹) ^ t * du (c 0) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := he t
    rw [ih] at h
    rw [pow_succ]
    field_simp at h ⊢
    linarith

/-- **Acemoglu, Exercise 6.13(1), MS p. 257, as printed ("when `r ≤ β − 1`, `a(t) ∈ (0, ā)` for all
`t`"; `β − 1` is a misprint for `β⁻¹ − 1`).** For `r < β⁻¹ − 1` (and `r > 0`, constant wage
`w > 0`, `u'` positive and strictly decreasing) no plan that satisfies the consumption Euler
equation (6.30) at every date, as an interior solution must, stays in `(0, ā)` for all `t`: marginal
utility grows like `(β(1 + r))^{−t}`, so consumption falls below `w/2` and assets then grow
without bound. The borrowing constraint must bind in finite time. -/
theorem exercise_6_13_1_printed_false {du : ℝ → ℝ} (hanti : StrictAntiOn du (Ioi 0))
    (hdu : ∀ c, 0 < c → 0 < du c) {β r w abar : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (hlow : β * (1 + r) < 1) (hw : 0 < w) {a : ℕ → ℝ} (hcpos : ∀ t, 0 < csCons r (fun _ => w) a t)
    (he : ∀ t, du (csCons r (fun _ => w) a t) =
      β * (1 + r) * du (csCons r (fun _ => w) a (t + 1))) :
    ¬ ∀ t, a t ∈ Ioo 0 abar := by
  intro hin
  set c := csCons r (fun _ => w) a
  have hK : 0 < β * (1 + r) := mul_pos hβ (by linarith)
  have hpow := cs_euler_power hK he
  -- marginal utility explodes
  have hgrow : Tendsto (fun t => du (c t)) atTop atTop := by
    have h1 : 1 < (β * (1 + r))⁻¹ := one_lt_inv₀ hK |>.2 hlow
    have := (tendsto_pow_atTop_atTop_of_one_lt h1).atTop_mul_const (hdu _ (hcpos 0))
    exact this.congr fun t => (hpow t).symm
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hgrow.eventually_gt_atTop (du (w / 2)))
  have hsmall : ∀ t ≥ N, c t < w / 2 := fun t ht => by
    by_contra hle
    push Not at hle
    have := hN t ht
    rcases eq_or_lt_of_le hle with h | h
    · rw [← h] at this; exact lt_irrefl _ this
    · exact absurd (hanti (show (0 : ℝ) < w / 2 by linarith) (lt_of_lt_of_le
        (show (0 : ℝ) < w / 2 by linarith) h.le) h) (not_lt.2 this.le)
  -- assets grow by at least `w/2` per period after `N`
  have hstep : ∀ t ≥ N, a t + w / 2 ≤ a (t + 1) := fun t ht => by
    have hc := hsmall t ht
    have ha := (hin t).1
    simp only [c, csCons] at hc
    have h1r : 0 < 1 + r := by linarith
    have : a (t + 1) / (1 + r) > a t + w / 2 := by linarith
    rw [gt_iff_lt, lt_div_iff₀ h1r] at this
    nlinarith
  have hlin : ∀ n : ℕ, a N + n * (w / 2) ≤ a (N + n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := hstep (N + n) (by omega)
      push_cast
      rw [← add_assoc]
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (abar / (w / 2))
  have h1 := hlin n
  have h2 := (hin (N + n)).2
  have h3 := (hin N).1
  rw [div_lt_iff₀ (by linarith)] at hn
  linarith

/-- **Acemoglu, Exercise 6.13(1), corrected: `r = β⁻¹ − 1`.** With a constant wage `w > 0` and
`a(0) > 0`, the plan with constant consumption `c = w + ra(0)/(1 + r)` keeps `a(t) = a(0)`, which
lies in `(0, ā)` for `ā = a(0) + w(1 + r)/r` (initial wealth plus the present value of wages),
and it is optimal (no feasible plan is eventually ahead of it). -/
theorem exercise_6_13_1 {u : ℝ → ℝ} (hu : ConcaveOn ℝ (Ici 0) u) {β r w a₀ du : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hr : r = 1 / β - 1) (hw : 0 < w) (ha₀ : 0 < a₀)
    (hdu : HasDerivAt u du (w + r * a₀ / (1 + r))) (hdu0 : 0 ≤ du) :
    let a : ℕ → ℝ := fun _ => a₀
    (∀ t, a t ∈ Ioo 0 (a₀ + w * (1 + r) / r)) ∧
    (∀ t, csCons r (fun _ => w) a t = w + r * a₀ / (1 + r)) ∧
    ∀ a' : ℕ → ℝ, a' 0 = a₀ → (∀ t, 0 ≤ a' (t + 1)) → (∀ t, 0 ≤ csCons r (fun _ => w) a' t) →
      ∀ ε > 0, ∀ᶠ T in atTop, ∑ t ∈ Finset.range T, β ^ t * u (csCons r (fun _ => w) a' t) ≤
        ∑ t ∈ Finset.range T, β ^ t * u (csCons r (fun _ => w) a t) + ε := by
  intro a
  have hr0 : 0 < r := by
    rw [hr, sub_pos, lt_div_iff₀ hβ0]; linarith
  have h1r : 0 < 1 + r := by linarith
  have hcons : ∀ t, csCons r (fun _ => w) a t = w + r * a₀ / (1 + r) := fun t => by
    simp only [csCons, a]; field_simp; ring
  refine ⟨fun t => ⟨ha₀, ?_⟩, hcons, fun a' h0 ha' hc' => ?_⟩
  · have : 0 < w * (1 + r) / r := by positivity
    simp only [a]; linarith
  refine exercise_6_12_1 hβ0 h1r hu (a := a) (du := fun _ => du) (fun _ => ha₀.le)
    (fun t => by rw [hcons]; positivity) (fun t => by rw [hcons]; exact hdu) (fun _ => hdu0)
    (fun t => by
      have : β * (1 + r) = 1 := by rw [hr]; field_simp; ring
      rw [this, one_mul]) ?_ a' h0 ha' hc'
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const (du * a₀)
  rw [zero_mul] at this
  exact this

/-- **Acemoglu, Exercise 6.13(2), MS p. 257** (printed "`r > β − 1`", read `r > β⁻¹ − 1`). With
`u'` positive and strictly decreasing, no plan with `a(t) ∈ [0, ā)` satisfies the Euler
equation (6.30) at every date: marginal utility would fall like `(β(1 + r))^{−t}` to `0`, while
consumption `c(t) ≤ a(t) + w < ā + w` keeps it above `u'(ā + w) > 0`. -/
theorem exercise_6_13_2 {du : ℝ → ℝ} (hanti : StrictAntiOn du (Ioi 0))
    (hdu : ∀ c, 0 < c → 0 < du c) {β r w abar : ℝ} (hβ : 0 < β) (hr : 0 < 1 + r)
    (hhigh : 1 < β * (1 + r)) (hw : 0 ≤ w) {a : ℕ → ℝ}
    (hcpos : ∀ t, 0 < csCons r (fun _ => w) a t)
    (he : ∀ t, du (csCons r (fun _ => w) a t) =
      β * (1 + r) * du (csCons r (fun _ => w) a (t + 1))) :
    ¬ ∀ t, a t ∈ Ico 0 abar := by
  intro hin
  set c := csCons r (fun _ => w) a
  have hK : 0 < β * (1 + r) := mul_pos hβ hr
  have hpow := cs_euler_power hK he
  have hdec : Tendsto (fun t => du (c t)) atTop (𝓝 0) := by
    have h1 : (β * (1 + r))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hhigh
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.2 hK).le h1).mul_const (du (c 0))
    rw [zero_mul] at this
    exact this.congr fun t => (hpow t).symm
  have habar : 0 < abar + w := by linarith [(hin 0).1, (hin 0).2]
  have hlow : ∀ t, du (abar + w) ≤ du (c t) := fun t => by
    have hct : c t < abar + w := by
      have := (hin (t + 1)).1
      have := (hin t).2
      simp only [c, csCons]
      have : 0 ≤ a (t + 1) / (1 + r) := div_nonneg (hin (t + 1)).1 hr.le
      linarith
    exact (hanti (hcpos t) habar hct).le
  have := ge_of_tendsto hdec (Eventually.of_forall hlow)
  linarith [hdu _ habar]

/-- A feasible plan of Example 6.5 with the artificial bound `ā`: `a(0) = a₀`,
`a(t+1) ∈ [0, ā]` and `c(t) ≥ 0`. -/
def CsFeasible (r abar a₀ : ℝ) (w a : ℕ → ℝ) : Prop :=
  a 0 = a₀ ∧ ∀ t, a (t + 1) ∈ Icc 0 abar ∧ 0 ≤ csCons r w a t

/-- Lifetime utility `Σ βᵗu(c(t))`. -/
noncomputable def csWelfare (u : ℝ → ℝ) (β r : ℝ) (w a : ℕ → ℝ) : ℝ :=
  ∑' t, β ^ t * u (csCons r w a t)

/-- Feasible plans with bounded wages have summable utility. -/
theorem cs_summable {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) {β r abar a₀ W : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hr : 0 < 1 + r) (ha₀ : a₀ ∈ Icc 0 abar) {w : ℕ → ℝ}
    (hw : ∀ t, w t ≤ W) {a : ℕ → ℝ} (ha : CsFeasible r abar a₀ w a) :
    Summable fun t => β ^ t * u (csCons r w a t) := by
  obtain ⟨x, -, hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2
    (show (0 : ℝ) ≤ max (abar + W) 0 from le_max_right _ _))
    ((hu.mono (Icc_subset_Ici_self)).norm)
  have hat : ∀ t, a t ≤ abar := fun t => by
    rcases t with _ | t
    · rw [ha.1]; exact ha₀.2
    · exact (ha.2 t).1.2
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_right ‖u x‖) (fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ0 t)
  have hc := (ha.2 t).2
  have hle : csCons r w a t ≤ max (abar + W) 0 := by
    have := (ha.2 t).1.1
    have : 0 ≤ a (t + 1) / (1 + r) := div_nonneg this hr.le
    simp only [csCons] at hc ⊢
    linarith [hat t, hw t, le_max_left (abar + W) 0]
  exact hx ⟨hc, hle⟩

/-- **The consumption Euler equation is necessary at an interior optimum (Example 6.5).** If `a`
maximizes `Σ βᵗu(c(t))` over feasible plans and, at some date, `a(t+1) ∈ (0, ā)` with `c(t)`,
`c(t+1) > 0` and `u` differentiable there, then `u'(c(t)) = β(1 + r)u'(c(t+1))` ((6.30)). -/
theorem cs_euler_necessary {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) {β r abar a₀ W : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hr : 0 < 1 + r) (ha₀ : a₀ ∈ Icc 0 abar) {w : ℕ → ℝ}
    (hw : ∀ t, w t ≤ W) {a : ℕ → ℝ} (ha : CsFeasible r abar a₀ w a)
    (hopt : ∀ a', CsFeasible r abar a₀ w a' → csWelfare u β r w a' ≤ csWelfare u β r w a)
    {t : ℕ} (hin : a (t + 1) ∈ Ioo 0 abar) (hc0 : 0 < csCons r w a t)
    (hc1 : 0 < csCons r w a (t + 1)) {d0 d1 : ℝ} (hd0 : HasDerivAt u d0 (csCons r w a t))
    (hd1 : HasDerivAt u d1 (csCons r w a (t + 1))) : d0 = β * (1 + r) * d1 := by
  set y0 := a (t + 1)
  set ct : ℝ → ℝ := fun y => a t + w t - y / (1 + r)
  set ct1 : ℝ → ℝ := fun y => y + w (t + 1) - a (t + 2) / (1 + r)
  set g : ℝ → ℝ := fun y => β ^ t * u (ct y) + β ^ (t + 1) * u (ct1 y)
  set f : ℕ → ℝ := fun s => β ^ s * u (csCons r w a s)
  have hf : HasSum f (csWelfare u β r w a) :=
    (cs_summable hu hβ0.le hβ1 hr ha₀ hw ha).hasSum
  have hupd : ∀ y, (fun s => β ^ s * u (csCons r w (Function.update a (t + 1) y) s)) =
      Function.update (Function.update f t (β ^ t * u (ct y))) (t + 1)
        (β ^ (t + 1) * u (ct1 y)) := fun y => by
    funext s
    by_cases h1 : s = t + 1
    · subst h1
      simp only [Function.update_self, csCons, ct1,
        Function.update_of_ne (show t + 1 + 1 ≠ t + 1 by omega)]
    by_cases h2 : s = t
    · subst h2
      simp only [Function.update_of_ne h1, Function.update_self, csCons, ct]
    simp only [Function.update_of_ne h1, Function.update_of_ne h2, f, csCons,
      Function.update_of_ne (show s + 1 ≠ t + 1 by omega)]
  have hval : ∀ y, csWelfare u β r w (Function.update a (t + 1) y) =
      csWelfare u β r w a + (g y - g y0) := fun y => by
    have h := (hf.update t (β ^ t * u (ct y))).update (t + 1) (β ^ (t + 1) * u (ct1 y))
    rw [← hupd y] at h
    rw [csWelfare, h.tsum_eq]
    simp only [Function.update_of_ne (show t + 1 ≠ t by omega), f, g, ct, ct1, y0, csCons]
    ring
  have hloc : IsLocalMax g y0 := by
    have e1 : ∀ᶠ y in 𝓝 y0, y ∈ Ioo 0 abar := Ioo_mem_nhds hin.1 hin.2
    have hct : ContinuousAt ct y0 := by fun_prop
    have hct1 : ContinuousAt ct1 y0 := by fun_prop
    have e2 : ∀ᶠ y in 𝓝 y0, 0 < ct y := hct.eventually (lt_mem_nhds (by
      simpa only [ct, csCons] using hc0))
    have e3 : ∀ᶠ y in 𝓝 y0, 0 < ct1 y := hct1.eventually (lt_mem_nhds (by
      simpa only [ct1, csCons] using hc1))
    filter_upwards [e1, e2, e3] with y hy hy2 hy3
    have hfe : CsFeasible r abar a₀ w (Function.update a (t + 1) y) := by
      refine ⟨by rw [Function.update_of_ne (by omega)]; exact ha.1, fun s => ⟨?_, ?_⟩⟩
      · by_cases h : s + 1 = t + 1
        · rw [h, Function.update_self]; exact ⟨hy.1.le, hy.2.le⟩
        · rw [Function.update_of_ne h]; exact (ha.2 s).1
      · by_cases h1 : s = t + 1
        · subst h1
          simp only [csCons, Function.update_self,
            Function.update_of_ne (show t + 1 + 1 ≠ t + 1 by omega)]
          exact hy3.le
        by_cases h2 : s = t
        · subst h2
          simp only [csCons, Function.update_self,
            Function.update_of_ne (show s ≠ s + 1 by omega)]
          exact hy2.le
        simp only [csCons, Function.update_of_ne h1,
          Function.update_of_ne (show s + 1 ≠ t + 1 by omega)]
        exact (ha.2 s).2
    have := hopt _ hfe
    rw [hval] at this
    linarith
  have hct' : HasDerivAt ct (-(1 + r)⁻¹) y0 := by
    have := ((hasDerivAt_id y0).div_const (1 + r)).const_sub (a t + w t)
    exact this.congr_deriv (by rw [one_div])
  have hct1' : HasDerivAt ct1 1 y0 := by
    exact ((hasDerivAt_id y0).add_const (w (t + 1))).sub_const (a (t + 2) / (1 + r))
  have hd0' : HasDerivAt u d0 (ct y0) := by simpa only [ct, csCons] using hd0
  have hd1' : HasDerivAt u d1 (ct1 y0) := by simpa only [ct1, csCons] using hd1
  have hg : HasDerivAt g (β ^ t * (d0 * -(1 + r)⁻¹) + β ^ (t + 1) * (d1 * 1)) y0 :=
    ((hd0'.comp y0 hct').const_mul _).add ((hd1'.comp y0 hct1').const_mul _)
  have h0 := hloc.hasDerivAt_eq_zero hg
  have hbt : 0 < β ^ t := pow_pos hβ0 t
  rw [pow_succ] at h0
  have : β ^ t * (d0 - β * (1 + r) * d1) = 0 := by
    have e : β ^ t * (d0 - β * (1 + r) * d1) =
        -(1 + r) * (β ^ t * (d0 * -(1 + r)⁻¹) + β ^ t * β * (d1 * 1)) := by
      field_simp
      ring
    rw [e, h0, mul_zero]
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hbt.ne'
  · linarith

/-- **Acemoglu, Exercise 6.13(1), as printed, for optimal plans.** Under the hypotheses of
`exercise_6_13_1_printed_false`, with `u` continuous on `[0, ∞)` and differentiable on `(0, ∞)`:
no optimal plan with positive consumption has `a(t) ∈ (0, ā)` for every `t` (the interior
Euler equation would hold at every date, `cs_euler_necessary`). -/
theorem exercise_6_13_1_optimal_printed_false {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0))
    (hdiff : ∀ c, 0 < c → DifferentiableAt ℝ u c) (hanti : StrictAntiOn (deriv u) (Ioi 0))
    (hdu : ∀ c, 0 < c → 0 < deriv u c) {β r w abar a₀ : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hr : 0 < r) (hlow : β * (1 + r) < 1) (hw : 0 < w) (ha₀ : a₀ ∈ Icc 0 abar) {a : ℕ → ℝ}
    (ha : CsFeasible r abar a₀ (fun _ => w) a)
    (hopt : ∀ a', CsFeasible r abar a₀ (fun _ => w) a' →
      csWelfare u β r (fun _ => w) a' ≤ csWelfare u β r (fun _ => w) a)
    (hcpos : ∀ t, 0 < csCons r (fun _ => w) a t) : ¬ ∀ t, a t ∈ Ioo 0 abar := by
  intro hin
  have he : ∀ t, deriv u (csCons r (fun _ => w) a t) =
      β * (1 + r) * deriv u (csCons r (fun _ => w) a (t + 1)) := fun t =>
    cs_euler_necessary hu hβ hβ1 (by linarith) ha₀ (fun _ => le_refl w) ha hopt (hin (t + 1))
      (hcpos t) (hcpos (t + 1)) (hdiff _ (hcpos t)).hasDerivAt (hdiff _ (hcpos (t + 1))).hasDerivAt
  exact exercise_6_13_1_printed_false hanti hdu hβ hr hlow hw hcpos he hin

end ConsumptionSaving

end Acemoglu.DynamicProgramming
