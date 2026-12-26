/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStochasticGrowth.AZStatic

/-! # Acemoglu Ch. 17.6.4: constrained inefficiency in the Acemoglu–Zilibotti model

The planner's problem (17.56) and Proposition 17.12 (Acemoglu, *Introduction to Modern Economic
Growth*, MS pp. 684–687; Exercise 17.29). Allocations are functions `I(j)` on `[0, n]`.

* `azPlanner_objective`, `azPlanner_Feasible`: the objective of (17.56) and its feasible set
  (budget, minimum sizes `I(j) ≥ M(j)` on the open sectors, positive consumption).
* `azPlanner_le_portfolioMax`: relaxation — no feasible allocation with `n` open sectors beats
  the household optimum `V(n)` with the same `n` (Exercise 17.23).
* `azPlanner_eqm_feasible`: the equilibrium allocation of Proposition 17.8 is feasible for the
  planner and attains `V(n*)`.
* `azPlanner_le_eqm_of_le`: allocations with at most `n*` sectors are no better than equilibrium.
* `proposition_17_12_inefficient`: for `s < D` (and `γ > 0`) opening slightly more sectors and
  cross-subsidising them out of the no-minimum-size sectors strictly raises welfare.
* `proposition_17_12_more_sectors`: hence any solution of (17.56) opens strictly more sectors,
  `n^S > n*`.
* `proposition_17_12_waterfilling`, `azPlanner_waterfill_shape`: for given `n` and `X` the
  optimal portfolio has the "water-filling" form (17.57), `I^S(j) = max {M(j), M(j*)}`.
* `proposition_17_12_full`: for `s ≥ D`, `n^S = n* = 1`, `I^S(j) = s` is optimal.
* `exercise_17_29`: the combined statement.
-/

namespace Acemoglu.StochasticGrowth

open Real Set Filter Topology MeasureTheory

section AZEfficiency

/-- The integral over `[0, c]` of a function that is constant on `[0, a]`, `(a, b]` and
`(b, c]`. -/
theorem azPlanner_integral_three {f : ℝ → ℝ} {a b c u v w : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (h1 : EqOn f (fun _ => u) (Icc 0 a)) (h2 : EqOn f (fun _ => v) (Ioc a b))
    (h3 : EqOn f (fun _ => w) (Ioc b c)) :
    IntegrableOn f (Icc 0 c) ∧ ∫ j in Icc 0 c, f j = a * u + (b - a) * v + (c - b) * w := by
  have i1 : IntegrableOn f (Icc 0 a) :=
    (integrableOn_const measure_Icc_lt_top.ne).congr_fun h1.symm measurableSet_Icc
  have i2 : IntegrableOn f (Ioc a b) :=
    (integrableOn_const measure_Ioc_lt_top.ne).congr_fun h2.symm measurableSet_Ioc
  have i3 : IntegrableOn f (Ioc b c) :=
    (integrableOn_const measure_Ioc_lt_top.ne).congr_fun h3.symm measurableSet_Ioc
  have e1 : Icc 0 c = Icc 0 a ∪ Ioc a c := (Icc_union_Ioc_eq_Icc ha (hab.trans hbc)).symm
  have e2 : Ioc a c = Ioc a b ∪ Ioc b c := (Ioc_union_Ioc_eq_Ioc hab hbc).symm
  have d1 : Disjoint (Icc 0 a) (Ioc a c) :=
    Set.disjoint_left.2 fun x hx hx' => by linarith [hx.2, hx'.1]
  have d2 : Disjoint (Ioc a b) (Ioc b c) :=
    Set.disjoint_left.2 fun x hx hx' => by linarith [hx.2, hx'.1]
  refine ⟨by rw [e1, e2]; exact i1.union (i2.union i3), ?_⟩
  rw [e1, setIntegral_union d1 measurableSet_Ioc i1 (by rw [e2]; exact i2.union i3), e2,
    setIntegral_union d2 measurableSet_Ioc i2 i3, setIntegral_congr_fun measurableSet_Icc h1,
    setIntegral_congr_fun measurableSet_Ioc h2, setIntegral_congr_fun measurableSet_Ioc h3,
    setIntegral_const, setIntegral_const, setIntegral_const, Real.volume_real_Icc_of_le ha,
    Real.volume_real_Ioc_of_le hab, Real.volume_real_Ioc_of_le hbc]
  simp only [smul_eq_mul, sub_zero]
  ring

/-- Acemoglu, objective (17.56), MS p. 685:
`∫₀ⁿ log (q X + Q I(j)) dj + (1 − n) log (q X)`. -/
noncomputable def azPlanner_objective (q Q n X : ℝ) (I : ℝ → ℝ) : ℝ :=
  (∫ j in Icc 0 n, log (q * X + Q * I j)) + (1 - n) * log (q * X)

/-- Feasible allocations for (17.56): `n ∈ [0, 1]`, safe investment `X ≥ 0` (positive unless all
sectors are open), the minimum size `I(j) ≥ M(j)` met in each open sector `j ≤ n`, positive
consumption, integrability, and the budget `X + ∫₀ⁿ I ≤ s`. -/
def azPlanner_Feasible (q Q D γ s n X : ℝ) (I : ℝ → ℝ) : Prop :=
  0 ≤ n ∧ n ≤ 1 ∧ 0 ≤ X ∧ (n < 1 → 0 < X) ∧ (∀ j ∈ Icc 0 n, azModel_M D γ j ≤ I j) ∧
    (∀ j ∈ Icc 0 n, 0 < q * X + Q * I j) ∧ IntegrableOn I (Icc 0 n) ∧
    IntegrableOn (fun j => log (q * X + Q * I j)) (Icc 0 n) ∧ X + ∫ j in Icc 0 n, I j ≤ s

/-- Relaxation: a feasible planner allocation with `n` open sectors yields no more than the
household optimum `V(n)` with the same open set (Exercise 17.23 with `J = [0, n]`). -/
theorem azPlanner_le_portfolioMax {q Q D γ s n X : ℝ} {I : ℝ → ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hs : 0 < s) (h : azPlanner_Feasible q Q D γ s n X I) :
    azPlanner_objective q Q n X I ≤ azModel_portfolioMax q Q 1 1 n s := by
  obtain ⟨hn0, hn1, hX0, hXpos, hM, hpos, hI, hlog, hbud⟩ := h
  have hQ : 0 < Q := by linarith
  unfold azPlanner_objective
  rcases hn0.lt_or_eq with hn0' | hn0'
  · rcases hn1.lt_or_eq with hn1' | hn1'
    · have hvol : volume.real (Icc (0 : ℝ) n) = n := by
        rw [Real.volume_real_Icc_of_le hn0, sub_zero]
      have hX := hXpos hn1'
      have := exercise_17_23 (RG := 1) (RB := 1) (J := Icc 0 n) hq hqQ one_pos one_pos
        measurableSet_Icc (by rw [hvol]; exact hn0') (by rw [hvol]; exact hn1') hs hX hpos hI
        (by simpa using hlog) hbud
      simpa [hvol] using this
    · -- all sectors open
      subst hn1'
      unfold azModel_portfolioMax
      simp only [sub_self, zero_mul, add_zero, one_mul]
      have hb := mul_pos hQ hs
      have hpt : ∀ j ∈ Icc (0 : ℝ) 1, log (q * X + Q * I j) ≤
          (log (Q * s) + q * X / (Q * s) - 1) + I j / s := by
        intro j hj
        have h := azModel_log_le (hpos j hj) hb
        have e : (q * X + Q * I j) / (Q * s) = q * X / (Q * s) + I j / s := by field_simp
        linarith
      have hc : IntegrableOn (fun _ : ℝ => log (Q * s) + q * X / (Q * s) - 1) (Icc 0 1) :=
        integrableOn_const measure_Icc_lt_top.ne
      have h2 : IntegrableOn (fun j => (log (Q * s) + q * X / (Q * s) - 1) + I j / s) (Icc 0 1) :=
        hc.add (hI.div_const s)
      have hmono := setIntegral_mono_on hlog h2 measurableSet_Icc hpt
      rw [integral_add hc (hI.div_const s), setIntegral_const, integral_div,
        Real.volume_real_Icc_of_le zero_le_one, smul_eq_mul] at hmono
      have hle : q * X ≤ Q * X := mul_le_mul_of_nonneg_right hqQ.le hX0
      have : q * X / (Q * s) + (∫ j in Icc (0 : ℝ) 1, I j) / s ≤ 1 := by
        rw [div_add_div _ _ (by positivity) hs.ne', div_le_one (by positivity)]
        nlinarith
      linarith
  · -- no sector open
    subst hn0'
    have hX := hXpos (by norm_num)
    have hnull : volume (Icc (0 : ℝ) 0) = 0 := by simp
    rw [setIntegral_measure_zero _ hnull] at *
    unfold azModel_portfolioMax
    simp only [zero_mul, zero_add, sub_zero, one_mul]
    have hXs : azModel_Xstar q Q 0 s = s := by unfold azModel_Xstar; simp [hQ.ne']
    rw [hXs]
    exact Real.log_le_log (mul_pos hq hX) (mul_le_mul_of_nonneg_left (by linarith) hq.le)

/-- The interior static equilibrium for `0 < s < D`: `n* ∈ (γ, 1)` and `M(n*) = I*(n*)`. -/
theorem azModel_nStar_interior {q Q D γ s : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hs : 0 < s) (hsD : s < D) :
    γ < azModel_nStar q Q D γ s ∧ azModel_nStar q Q D γ s < 1 ∧
      azModel_M D γ (azModel_nStar q Q D γ s) =
        azModel_Istar q Q (azModel_nStar q Q D γ s) s := by
  have heqm := (proposition_17_8 (n := azModel_nStar q Q D γ s) hq hqQ hγ0 hγ1 hD hQ hs).2 rfl
  rw [azModel_isStaticEqm_iff hq hqQ hγ0 hγ1 hD hs] at heqm
  rcases heqm with ⟨_, hDs⟩ | ⟨h1, h2, h3⟩
  · linarith
  · obtain ⟨hγ, _⟩ := azModel_nStar_ge hq hqQ hγ1 hD hs
    exact ⟨hγ, h2, h3⟩

/-- Acemoglu, MS p. 685: the equilibrium allocation of Proposition 17.8 (open set `[0, n*]`,
balanced investment `I*(n*)`, safe investment `X*`) is feasible for the planner and attains the
household value `V(n*)`. -/
theorem azPlanner_eqm_feasible {q Q D γ s : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hs : 0 < s) (hsD : s < D) :
    azPlanner_Feasible q Q D γ s (azModel_nStar q Q D γ s)
        (azModel_Xstar q Q (azModel_nStar q Q D γ s) s)
        (fun _ => azModel_Istar q Q (azModel_nStar q Q D γ s) s) ∧
      azPlanner_objective q Q (azModel_nStar q Q D γ s)
          (azModel_Xstar q Q (azModel_nStar q Q D γ s) s)
          (fun _ => azModel_Istar q Q (azModel_nStar q Q D γ s) s) =
        azModel_portfolioMax q Q 1 1 (azModel_nStar q Q D γ s) s := by
  obtain ⟨hmγ, hm1, hMm⟩ := azModel_nStar_interior hq hqQ hγ0 hγ1 hD hQ hs hsD
  set m := azModel_nStar q Q D γ s with hm
  have hm0 : 0 ≤ m := hγ0.trans hmγ.le
  have hX := azModel_Xstar_pos hq hqQ hm1 hs
  have hQ0 : 0 < Q := by linarith
  have hgood := azModel_portfolio_goodCapital (s := s) hq hqQ hm1.le
  have hbud := azModel_portfolio_budget (s := s) hq hqQ hm1.le
  have hvol : volume.real (Icc (0 : ℝ) m) = m := by rw [Real.volume_real_Icc_of_le hm0, sub_zero]
  refine ⟨⟨hm0, hm1.le, hX.le, fun _ => hX, fun j hj => ?_, fun j _ => ?_,
    integrableOn_const measure_Icc_lt_top.ne, integrableOn_const measure_Icc_lt_top.ne, ?_⟩, ?_⟩
  · rw [← hMm]
    exact azModel_M_mono hD.le hγ1 hj.2
  · rw [hgood]; positivity
  · rw [setIntegral_const, hvol, smul_eq_mul]
    linarith
  · unfold azPlanner_objective azModel_portfolioMax
    rw [setIntegral_const, hvol, smul_eq_mul, hgood]
    simp only [one_mul]

/-- Allocations opening at most `n*` sectors are no better than the equilibrium. -/
theorem azPlanner_le_eqm_of_le {q Q D γ s n X : ℝ} {I : ℝ → ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ1 : γ < 1) (hD : 0 < D) (hs : 0 < s)
    (h : azPlanner_Feasible q Q D γ s n X I) (hn : n ≤ azModel_nStar q Q D γ s) :
    azPlanner_objective q Q n X I ≤ azModel_portfolioMax q Q 1 1 (azModel_nStar q Q D γ s) s := by
  have h1 := azPlanner_le_portfolioMax hq hqQ hs h
  obtain ⟨_, hle1⟩ := azModel_nStar_ge hq hqQ hγ1 hD hs
  rcases hn.lt_or_eq with hlt | heq
  · have := azModel_portfolioMax_one_strictMono hq hqQ hs h.1 hlt hle1
    linarith
  · calc azPlanner_objective q Q n X I ≤ azModel_portfolioMax q Q 1 1 n s := h1
      _ = _ := by rw [heq]

/-- Acemoglu, Proposition 17.12, MS p. 685 (core of the inefficiency): if `s < D` (not all sectors
can open) and `γ > 0`, the planner can strictly improve on the equilibrium by opening more sectors
`[n*, n* + ε]` at their minimum sizes, financed by investing less in the sectors `[0, γ]` that
have no minimum size requirement (a non-balanced portfolio, cross-subsidisation). -/
theorem proposition_17_12_inefficient {q Q D γ s : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hs : 0 < s) (hsD : s < D) :
    ∃ n' X' : ℝ, ∃ I' : ℝ → ℝ, azModel_nStar q Q D γ s < n' ∧
      azPlanner_Feasible q Q D γ s n' X' I' ∧
      azModel_portfolioMax q Q 1 1 (azModel_nStar q Q D γ s) s <
        azPlanner_objective q Q n' X' I' := by
  obtain ⟨hmγ, hm1, hMm⟩ := azModel_nStar_interior hq hqQ hγ0.le hγ1 hD hQ hs hsD
  set m := azModel_nStar q Q D γ s with hm
  have hQ0 : 0 < Q := by linarith
  have hX := azModel_Xstar_pos hq hqQ hm1 hs
  set X := azModel_Xstar q Q m s with hXdef
  set c := azModel_Istar q Q m s with hcdef
  have hc := azModel_Istar_pos (n := m) hq hqQ hm1.le hs
  set d := D / (1 - γ) with hd
  have hd0 : 0 < d := div_pos hD (by linarith)
  set A := q * X + Q * c with hA
  have hAs : A = Q * s := azModel_portfolio_goodCapital hq hqQ hm1.le
  have hbud := azModel_portfolio_budget (s := s) hq hqQ hm1.le
  have hqX : 0 < q * X := mul_pos hq hX
  have hA0 : 0 < A := by rw [hA]; positivity
  -- the first-order gain from opening a marginal sector
  set φ : ℝ → ℝ := fun ε => log (A / (q * X)) - Q * (c + d * ε) / (A - Q * (ε * (c + d * ε) / γ))
    with hφ
  have hφ0 : 0 < φ 0 := by
    simp only [hφ, mul_zero, add_zero, zero_mul, zero_div, sub_zero]
    have h := azModel_log_lt hqX hA0 (by rw [hA]; intro h; linarith [mul_pos hQ0 hc])
    rw [Real.log_div hA0.ne' hqX.ne']
    have e : q * X / A - 1 = -(Q * c / A) := by
      rw [div_sub_one hA0.ne', ← neg_div]
      congr 1
      rw [hA]
      ring
    linarith
  have hφc : ContinuousAt φ 0 := by
    apply ContinuousAt.sub continuousAt_const
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simp only [mul_zero, add_zero, zero_mul, zero_div, sub_zero]
    exact hA0.ne'
  have ev1 : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < φ ε := continuousAt_const.eventually_lt hφc hφ0
  have ev2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε * (c + d * ε) / γ < c := by
    have hψ : ContinuousAt (fun ε : ℝ => ε * (c + d * ε) / γ) 0 := by fun_prop
    have := hψ.eventually_lt continuousAt_const (by simpa using hc)
    exact this
  have ev3 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < 1 - m :=
    continuousAt_id.eventually_lt continuousAt_const (by simpa using hm1)
  obtain ⟨ε, hε0, hεφ, hεδ, hε1⟩ := (ev1.and (ev2.and ev3)).exists_gt
  set δ := ε * (c + d * ε) / γ with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hγδ : γ * δ = ε * (c + d * ε) := by rw [hδ]; field_simp
  set I' : ℝ → ℝ := fun j => if j ≤ γ then c - δ else if j ≤ m then c else c + d * ε with hI'
  have e1 : EqOn I' (fun _ => c - δ) (Icc 0 γ) := fun j hj => by simp [hI', hj.2]
  have e2 : EqOn I' (fun _ => c) (Ioc γ m) := fun j hj => by
    simp [hI', not_le.2 hj.1, hj.2]
  have e3 : EqOn I' (fun _ => c + d * ε) (Ioc m (m + ε)) := fun j hj => by
    simp [hI', not_le.2 (hmγ.trans hj.1), not_le.2 hj.1]
  obtain ⟨hIint, hIval⟩ := azPlanner_integral_three hγ0.le hmγ.le (by linarith) e1 e2 e3
  obtain ⟨hLint, hLval⟩ := azPlanner_integral_three (f := fun j => log (q * X + Q * I' j))
    (c := m + ε) (u := log (q * X + Q * (c - δ))) (v := log (q * X + Q * c))
    (w := log (q * X + Q * (c + d * ε))) hγ0.le hmγ.le (by linarith)
    (fun j hj => by simp only; rw [e1 hj]) (fun j hj => by simp only; rw [e2 hj])
    (fun j hj => by simp only; rw [e3 hj])
  have hcδ : 0 < c - δ := by linarith
  have hdε := mul_pos hd0 hε0
  clear ev1 ev2 ev3 hφc hφ0
  refine ⟨m + ε, X, I', by linarith, ⟨by linarith, by linarith, hX.le, fun _ => hX,
    fun j hj => ?_, fun j hj => ?_, hIint, hLint, ?_⟩, ?_⟩
  · -- minimum sizes
    by_cases h1 : j ≤ γ
    · rw [azModel_M_of_le hD.le hγ1 h1]
      simp only [hI', h1, ↓reduceIte]
      linarith
    · by_cases h2 : j ≤ m
      · simp only [hI', h1, h2, ↓reduceIte]
        rw [← hMm]
        exact azModel_M_mono hD.le hγ1 h2
      · simp only [hI', h1, h2, ↓reduceIte]
        push Not at h1 h2
        rw [azModel_M_of_ge hD.le hγ1 h1.le, ← hMm, azModel_M_of_ge hD.le hγ1 hmγ.le, ← hd]
        calc d * (j - γ) ≤ d * ((m - γ) + ε) :=
              mul_le_mul_of_nonneg_left (by linarith [hj.2]) hd0.le
          _ = d * (m - γ) + d * ε := by ring
  · -- positive consumption
    have hle : c - δ ≤ I' j := by
      simp only [hI']
      split_ifs <;> linarith
    linarith [mul_le_mul_of_nonneg_left hle hQ0.le, mul_pos hQ0 hcδ]
  · -- budget
    rw [hIval]
    have e : γ * (c - δ) + (m - γ) * c + (m + ε - m) * (c + d * ε) = m * c := by
      linear_combination (-1 : ℝ) * hγδ
    rw [e]
    linarith
  · -- welfare comparison
    unfold azPlanner_objective azModel_portfolioMax
    rw [hLval]
    simp only [one_mul]
    rw [← hAs]
    have hAδ : 0 < A - Q * δ := by rw [hA]; linarith [mul_pos hQ0 hcδ]
    have r1 : q * X + Q * (c - δ) = A - Q * δ := by rw [hA]; ring
    have r2 : q * X + Q * c = A := hA.symm
    have r3 : q * X + Q * (c + d * ε) = A + Q * (d * ε) := by rw [hA]; ring
    rw [r1, r2, r3]
    have b1 := azModel_log_le hA0 hAδ
    have b2 : log A ≤ log (A + Q * (d * ε)) :=
      Real.log_le_log hA0 (by linarith [mul_pos hQ0 hdε])
    have hfrac : A / (A - Q * δ) - 1 = Q * δ / (A - Q * δ) := by
      field_simp
      ring
    have key : γ * (Q * δ / (A - Q * δ)) = ε * (Q * (c + d * ε) / (A - Q * δ)) := by
      rw [show ε * (Q * (c + d * ε) / (A - Q * δ)) = Q * (ε * (c + d * ε)) / (A - Q * δ) by ring,
        ← hγδ]
      ring
    have hφε : 0 < log (A / (q * X)) - Q * (c + d * ε) / (A - Q * δ) := hεφ
    rw [Real.log_div hA0.ne' hqX.ne'] at hφε
    have hprod := mul_pos hε0 hφε
    have b1' := mul_le_mul_of_nonneg_left (show log A ≤ log (A - Q * δ) +
      Q * δ / (A - Q * δ) by linarith) hγ0.le
    have b2' := mul_le_mul_of_nonneg_left b2 hε0.le
    have hgoal : γ * log (A - Q * δ) + (m - γ) * log A + (m + ε - m) * log (A + Q * (d * ε)) +
        (1 - (m + ε)) * log (q * X) - (m * log A + (1 - m) * log (q * X)) =
        γ * log (A - Q * δ) - γ * log A + ε * log (A + Q * (d * ε)) - ε * log (q * X) := by ring
    have e1' : γ * (log (A - Q * δ) + Q * δ / (A - Q * δ)) =
        γ * log (A - Q * δ) + γ * (Q * δ / (A - Q * δ)) := by ring
    have e2' : ε * (log A - log (q * X) - Q * (c + d * ε) / (A - Q * δ)) =
        ε * log A - ε * log (q * X) - ε * (Q * (c + d * ε) / (A - Q * δ)) := by ring
    linarith

/-- Acemoglu, Proposition 17.12, first bullet, MS p. 685: if `s < D` (and `γ > 0`), any solution
of the planner's problem (17.56) opens strictly more sectors than the equilibrium,
`n^S[K] > n*[K]`. (Existence and uniqueness of the planner's optimum are not formalised.) -/
theorem proposition_17_12_more_sectors {q Q D γ s n X : ℝ} {I : ℝ → ℝ} (hq : 0 < q)
    (hqQ : q < Q) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hs : 0 < s)
    (hsD : s < D) (hfeas : azPlanner_Feasible q Q D γ s n X I)
    (hopt : ∀ n' X' I', azPlanner_Feasible q Q D γ s n' X' I' →
      azPlanner_objective q Q n' X' I' ≤ azPlanner_objective q Q n X I) :
    azModel_nStar q Q D γ s < n := by
  by_contra hle
  push Not at hle
  obtain ⟨n', X', I', _, hf', hlt⟩ := proposition_17_12_inefficient hq hqQ hγ0 hγ1 hD hQ hs hsD
  have h1 := azPlanner_le_eqm_of_le hq hqQ hγ1 hD hs hfeas hle
  have h2 := hopt n' X' I' hf'
  linarith

/-- Acemoglu, (17.57) and Figure 17.5, MS pp. 685–686: for given `n` and `X`, the "water-filling"
portfolio `I°(j) = max {M(j), λ}` is optimal among all portfolios meeting the minimum sizes with
no larger total investment: sectors with small minimum sizes receive the common amount `λ` and
the others exactly their minimum size. -/
theorem proposition_17_12_waterfilling {q Q D γ n X lam : ℝ} {I : ℝ → ℝ} (hq : 0 < q)
    (hqQ : q < Q) (hc : 0 < q * X + Q * lam)
    (hM : ∀ j ∈ Icc 0 n, azModel_M D γ j ≤ I j) (hpos : ∀ j ∈ Icc 0 n, 0 < q * X + Q * I j)
    (hI : IntegrableOn I (Icc 0 n)) (hlog : IntegrableOn (fun j => log (q * X + Q * I j)) (Icc 0 n))
    (hbud : ∫ j in Icc 0 n, I j ≤ ∫ j in Icc 0 n, max (azModel_M D γ j) lam) :
    ∫ j in Icc 0 n, log (q * X + Q * I j) ≤
      ∫ j in Icc 0 n, log (q * X + Q * max (azModel_M D γ j) lam) := by
  have hQ : 0 < Q := by linarith
  have hMc : Continuous (azModel_M D γ) := by unfold azModel_M; fun_prop
  have hIo : Continuous (fun j => max (azModel_M D γ j) lam) := hMc.max continuous_const
  have hapos : ∀ j, 0 < q * X + Q * max (azModel_M D γ j) lam := fun j => by
    nlinarith [le_max_right (azModel_M D γ j) lam]
  have hIoint : IntegrableOn (fun j => max (azModel_M D γ j) lam) (Icc 0 n) :=
    hIo.integrableOn_Icc
  have hLoint : IntegrableOn (fun j => log (q * X + Q * max (azModel_M D γ j) lam)) (Icc 0 n) :=
    ((continuous_const.add (continuous_const.mul hIo)).log fun j => (hapos j).ne').integrableOn_Icc
  set k := Q / (q * X + Q * lam) with hk
  have hk0 : 0 < k := div_pos hQ hc
  have hpt : ∀ j ∈ Icc 0 n, log (q * X + Q * I j) ≤
      log (q * X + Q * max (azModel_M D γ j) lam) + k * (I j - max (azModel_M D γ j) lam) := by
    intro j hj
    have h := azModel_log_le (hpos j hj) (hapos j)
    have e : (q * X + Q * I j) / (q * X + Q * max (azModel_M D γ j) lam) - 1 =
        Q * (I j - max (azModel_M D γ j) lam) / (q * X + Q * max (azModel_M D γ j) lam) := by
      field_simp [(hapos j).ne']
      ring
    have hb : Q * (I j - max (azModel_M D γ j) lam) / (q * X + Q * max (azModel_M D γ j) lam) ≤
        k * (I j - max (azModel_M D γ j) lam) := by
      rcases le_total (azModel_M D γ j) lam with hle | hle
      · rw [max_eq_right hle, hk]
        field_simp
        rfl
      · rw [max_eq_left hle, hk]
        have hnn : 0 ≤ I j - azModel_M D γ j := by linarith [hM j hj]
        have hden : q * X + Q * lam ≤ q * X + Q * azModel_M D γ j := by nlinarith
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (mul_nonneg hQ.le hnn) hc hden
    linarith
  have hint3 : IntegrableOn (fun j => k * (I j - max (azModel_M D γ j) lam)) (Icc 0 n) :=
    (hI.sub hIoint).const_mul k
  have hint2 : IntegrableOn (fun j => log (q * X + Q * max (azModel_M D γ j) lam) +
      k * (I j - max (azModel_M D γ j) lam)) (Icc 0 n) := hLoint.add hint3
  have hmono := setIntegral_mono_on hlog hint2 measurableSet_Icc hpt
  rw [integral_add hLoint hint3, integral_const_mul, integral_sub hI hIoint] at hmono
  have : k * ((∫ j in Icc 0 n, I j) - ∫ j in Icc 0 n, max (azModel_M D γ j) lam) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hk0.le (by linarith)
  linarith

/-- The shape (17.57) of the water-filling portfolio with `λ = M(j*)`: `I°(j) = M(j*)` for
`j ≤ j*` and `I°(j) = M(j)` for `j ≥ j*` (Figure 17.5). -/
theorem azPlanner_waterfill_shape {D γ jstar j : ℝ} (hD : 0 ≤ D) (hγ1 : γ < 1) :
    (j ≤ jstar → max (azModel_M D γ j) (azModel_M D γ jstar) = azModel_M D γ jstar) ∧
      (jstar ≤ j → max (azModel_M D γ j) (azModel_M D γ jstar) = azModel_M D γ j) :=
  ⟨fun h => max_eq_right (azModel_M_mono hD hγ1 h),
    fun h => max_eq_left (azModel_M_mono hD hγ1 h)⟩

/-- Acemoglu, Proposition 17.12, second bullet, MS p. 685: if `s ≥ D`, the planner opens all
sectors and invests `I^S(j) = s` in each, which is also the equilibrium allocation
(`n* = 1`). -/
theorem proposition_17_12_full {q Q D γ s : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ1 : γ < 1)
    (hD : 0 < D) (hDs : D ≤ s) :
    azPlanner_Feasible q Q D γ s 1 0 (fun _ => s) ∧
      (∀ n X I, azPlanner_Feasible q Q D γ s n X I →
        azPlanner_objective q Q n X I ≤ azPlanner_objective q Q 1 0 (fun _ => s)) ∧
      azModel_nStar q Q D γ s = 1 := by
  have hs : 0 < s := hD.trans_le hDs
  have hQ : 0 < Q := by linarith
  have hval : azPlanner_objective q Q 1 0 (fun _ => s) = log (Q * s) := by
    unfold azPlanner_objective
    rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one]
    simp
  refine ⟨⟨zero_le_one, le_rfl, le_rfl, fun h => absurd h (lt_irrefl 1), fun j hj => ?_,
    fun j _ => by simp only [mul_zero, zero_add]; positivity,
    integrableOn_const measure_Icc_lt_top.ne, integrableOn_const measure_Icc_lt_top.ne, ?_⟩,
    fun n X I h => ?_, (azModel_nStar_eq_one_iff hq hqQ hγ1 hD hs).2 hDs⟩
  · have := azModel_M_mono hD.le hγ1 hj.2
    rw [azModel_M_one hD.le hγ1] at this
    linarith
  · rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one]
    simp
  · rw [hval]
    have h1 := azPlanner_le_portfolioMax hq hqQ hs h
    have hV1 : azModel_portfolioMax q Q 1 1 1 s = log (Q * s) := by
      unfold azModel_portfolioMax; simp
    rcases h.2.1.lt_or_eq with hlt | heq
    · have := azModel_portfolioMax_one_strictMono hq hqQ hs h.1 hlt le_rfl
      linarith
    · calc azPlanner_objective q Q n X I ≤ azModel_portfolioMax q Q 1 1 n s := h1
        _ = log (Q * s) := by rw [heq, hV1]

/-- Acemoglu, Exercise 17.29, MS p. 694: when not all sectors can be active (`s < D`, `γ > 0`) the
equilibrium allocation (balanced portfolio on `[0, n*]`) is feasible but not optimal for the
planner, and every planner optimum opens more than `n*` sectors. -/
theorem exercise_17_29 {q Q D γ s : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hs : 0 < s) (hsD : s < D) :
    azPlanner_Feasible q Q D γ s (azModel_nStar q Q D γ s)
        (azModel_Xstar q Q (azModel_nStar q Q D γ s) s)
        (fun _ => azModel_Istar q Q (azModel_nStar q Q D γ s) s) ∧
      (∃ n' X' : ℝ, ∃ I' : ℝ → ℝ, azPlanner_Feasible q Q D γ s n' X' I' ∧
        azPlanner_objective q Q (azModel_nStar q Q D γ s)
            (azModel_Xstar q Q (azModel_nStar q Q D γ s) s)
            (fun _ => azModel_Istar q Q (azModel_nStar q Q D γ s) s) <
          azPlanner_objective q Q n' X' I') ∧
      (∀ n X I, azPlanner_Feasible q Q D γ s n X I →
        (∀ n' X' I', azPlanner_Feasible q Q D γ s n' X' I' →
          azPlanner_objective q Q n' X' I' ≤ azPlanner_objective q Q n X I) →
        azModel_nStar q Q D γ s < n) := by
  obtain ⟨hf, hv⟩ := azPlanner_eqm_feasible hq hqQ hγ0.le hγ1 hD hQ hs hsD
  obtain ⟨n', X', I', _, hf', hlt⟩ := proposition_17_12_inefficient hq hqQ hγ0 hγ1 hD hQ hs hsD
  exact ⟨hf, ⟨n', X', I', hf', by rw [hv]; exact hlt⟩, fun n X I h hopt =>
    proposition_17_12_more_sectors hq hqQ hγ0 hγ1 hD hQ hs hsD h hopt⟩

end AZEfficiency

end Acemoglu.StochasticGrowth
