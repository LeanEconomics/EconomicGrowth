/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import OverlappingGenerations.OPEfficiency

/-! # Overaccumulation and Pareto optimality (Acemoglu §9.4)

Acemoglu, *Introduction to Modern Economic Growth*, §9.4, MS pp. 355–358. The baseline
two-period overlapping-generations economy with full depreciation (`δ = 1`), population growth
`n` and per-capita technology `f`, so that `R = f′(k)` and `w = f(k) − kf′(k)`.

* The per-capita resource constraint `f(k(t)) = (1+n)k(t+1) + c₁(t) + c₂(t)/(1+n)` from the
  aggregate one (`overaccum_resource_per_capita`).
* The social planner, maximising `Σ β_Sᵗ [u(c₁(t)) + βu(c₂(t+1))]`:
  - the perturbations used are feasible and change the planner's objective by one or two terms
    (`overaccum_intertemporal_feasible`, `overaccum_intertemporal_welfare`,
    `overaccum_intergenerational_feasible`, `overaccum_intergenerational_welfare`);
  - its intertemporal first-order condition `u′(c₁(t)) = βf′(k(t+1))u′(c₂(t+1))`, the
    individual Euler equation (9.5) (`overaccum_planner_euler`);
  - its intergenerational first-order condition `β_S u′(c₁(t)) = β(1+n)u′(c₂(t))`
    (`overaccum_planner_intergenerational`);
  - in a planner steady state `β_S f′(k^S) = 1 + n` (`overaccum_planner_steady_state`), a
    condition on `f`, `n`, `β_S` only; such a `k^S` exists and is unique
    (`overaccum_planner_steady_exists`, `overaccum_planner_steady_unique`).
* Steady-state consumption `c* = f(k*) − (1+n)k*`, its derivative `f′(k*) − (1+n)`
  (`overaccum_steady_consumption_hasDerivAt`); the golden rule `f′(k_gold) = 1+n`;
  `k* > k_gold ⇔ r* < n` (`overaccum_inefficient_iff`).
* Proposition 9.6 with Acemoglu's perturbation, using the **exact** consumption change
  `Δc(t) = (1+n)Δk − [f(k*) − f(k* − Δk)]` (`proposition_9_6`, positivity
  `overaccum_delta_c_pos`). The printed `Δc(t) = −(f′(k* − Δk) − (1+n))Δk` is only a lower
  bound (`overaccum_delta_c_ge_printed`) and is never exact under strict concavity
  (`proposition_9_6_delta_c_printed_false`).
* Proposition 9.6, second construction (move straight to `k_gold`), from Miao's
  `op_dynamic_inefficiency` (`proposition_9_6_golden_rule`).
* Exercise 9.8(2): with log utility and `f(k) = k^α`, the steady state has
  `R* = α(1+n)(1+β)/(β(1−α))`, and it is dynamically inefficient iff `α < β/(1+2β)`
  (`exercise_9_8_2`).

Not formalised: convergence of the planner's path to `k^S` (the book's "it can be shown"; no
existence theorem for the planner's problem is proved here, so the first-order conditions are
necessary conditions for an optimum assumed to exist).
-/

namespace Acemoglu.OverlappingGenerations

open Filter Topology

section Resource

/-- Acemoglu, §9.4, MS p. 355: dividing `F(K(t), L(t)) = K(t+1) + L(t)c₁(t) + L(t−1)c₂(t)` by
`L(t)`, with `L(t) = (1+n)L(t−1)`, `L(t+1) = (1+n)L(t)` and `F(K, L) = Lf(K/L)`, gives
`f(k(t)) = (1+n)k(t+1) + c₁(t) + c₂(t)/(1+n)`. -/
theorem overaccum_resource_per_capita {f : ℝ → ℝ} {n K K' L Lm L' c1 c2 : ℝ} (hn : 0 < 1 + n)
    (hLm : 0 < Lm) (hL : L = (1 + n) * Lm) (hL' : L' = (1 + n) * L)
    (h : L * f (K / L) = K' + L * c1 + Lm * c2) :
    f (K / L) = (1 + n) * (K' / L') + c1 + c2 / (1 + n) := by
  have hL0 : 0 < L := by rw [hL]; positivity
  subst hL'
  subst hL
  field_simp
  field_simp at h
  linarith

end Resource

section Planner

/-- A feasible allocation of the baseline economy (Acemoglu, MS p. 355): capital `k(t) ≥ 0`,
consumption of the young `c₁(t) > 0` and of the old `c₂(t) > 0`, and the per-capita resource
constraint `f(k(t)) = (1+n)k(t+1) + c₁(t) + c₂(t)/(1+n)`. -/
def OveraccumFeasible (f : ℝ → ℝ) (n : ℝ) (k c1 c2 : ℕ → ℝ) : Prop :=
  ∀ t, 0 ≤ k t ∧ 0 < c1 t ∧ 0 < c2 t ∧ f (k t) = (1 + n) * k (t + 1) + c1 t + c2 t / (1 + n)

/-- The planner's weighted utility of generation `t`, `β_Sᵗ (u(c₁(t)) + βu(c₂(t+1)))`
(Acemoglu, MS p. 355). -/
noncomputable def overaccumWelfare (u : ℝ → ℝ) (β βS : ℝ) (c1 c2 : ℕ → ℝ) (t : ℕ) : ℝ :=
  βS ^ t * (u (c1 t) + β * u (c2 (t + 1)))

/-- A planner optimum (Acemoglu, MS p. 355): a feasible allocation with summable weighted
utilities whose sum is at least that of any feasible allocation with the same initial capital and
the same consumption of the initial old (who are not in the objective). -/
def OveraccumPlannerOptimal (u f : ℝ → ℝ) (β βS n : ℝ) (k c1 c2 : ℕ → ℝ) : Prop :=
  OveraccumFeasible f n k c1 c2 ∧ Summable (overaccumWelfare u β βS c1 c2) ∧
    ∀ k' c1' c2' : ℕ → ℝ, OveraccumFeasible f n k' c1' c2' → k' 0 = k 0 → c2' 0 = c2 0 →
      Summable (overaccumWelfare u β βS c1' c2') →
        ∑' s, overaccumWelfare u β βS c1' c2' s ≤ ∑' s, overaccumWelfare u β βS c1 c2 s

/-- The intertemporal perturbation of generation `t`: `c₁(t) − ε`, capital `k(t+1) + ε/(1+n)`,
and the extra output `f(k(t+1) + ε/(1+n)) − f(k(t+1))` given to the old at `t+1`. -/
noncomputable def overaccumPertK (k : ℕ → ℝ) (n ε : ℝ) (t : ℕ) : ℕ → ℝ :=
  fun s => if s = t + 1 then k (t + 1) + ε / (1 + n) else k s

/-- The perturbed young consumption, `c₁(t) − ε` at date `t`. -/
def overaccumPertC1 (c1 : ℕ → ℝ) (ε : ℝ) (t : ℕ) : ℕ → ℝ :=
  fun s => if s = t then c1 t - ε else c1 s

/-- The perturbed old consumption at `t + 1`. -/
noncomputable def overaccumPertC2 (f : ℝ → ℝ) (k c2 : ℕ → ℝ) (n ε : ℝ) (t : ℕ) : ℕ → ℝ :=
  fun s => if s = t + 1 then c2 (t + 1) + (1 + n) * (f (k (t + 1) + ε / (1 + n)) - f (k (t + 1)))
    else c2 s

/-- Generation `t`'s utility along the intertemporal perturbation. -/
noncomputable def overaccumPhi (u f : ℝ → ℝ) (β n : ℝ) (k c1 c2 : ℕ → ℝ) (t : ℕ) (ε : ℝ) : ℝ :=
  u (c1 t - ε) + β * u (c2 (t + 1) + (1 + n) * (f (k (t + 1) + ε / (1 + n)) - f (k (t + 1))))

/-- The intertemporal perturbation satisfies every resource constraint. -/
theorem overaccum_intertemporal_feasible {f : ℝ → ℝ} {n ε : ℝ} {k c1 c2 : ℕ → ℝ} (t : ℕ)
    (hn : 0 < 1 + n) (hres : ∀ s, f (k s) = (1 + n) * k (s + 1) + c1 s + c2 s / (1 + n)) (s : ℕ) :
    f (overaccumPertK k n ε t s) = (1 + n) * overaccumPertK k n ε t (s + 1) +
      overaccumPertC1 c1 ε t s + overaccumPertC2 f k c2 n ε t s / (1 + n) := by
  unfold overaccumPertK overaccumPertC1 overaccumPertC2
  by_cases h1 : s = t
  · subst h1
    have h := hres s
    simp only [show s ≠ s + 1 by omega, ↓reduceIte]
    field_simp
    field_simp at h
    linarith
  · by_cases h2 : s = t + 1
    · subst h2
      have h := hres (t + 1)
      simp only [h1, ↓reduceIte, show t + 1 + 1 ≠ t + 1 by omega]
      field_simp
      field_simp at h
      linarith
    · simp only [h1, h2, ↓reduceIte, show s + 1 ≠ t + 1 by omega]
      exact hres s

/-- The intertemporal perturbation changes only generation `t`'s term of the planner's
objective, by `β_Sᵗ (φ(ε) − φ(0))`. -/
theorem overaccum_intertemporal_welfare {u f : ℝ → ℝ} {β βS n ε : ℝ} {k c1 c2 : ℕ → ℝ}
    (t : ℕ) :
    overaccumWelfare u β βS (overaccumPertC1 c1 ε t) (overaccumPertC2 f k c2 n ε t) =
      fun s => overaccumWelfare u β βS c1 c2 s + if s = t then
        βS ^ t * (overaccumPhi u f β n k c1 c2 t ε - overaccumPhi u f β n k c1 c2 t 0) else 0 := by
  funext s
  unfold overaccumWelfare overaccumPertC1 overaccumPertC2 overaccumPhi
  by_cases h : s = t
  · subst h
    simp only [↓reduceIte, zero_div, add_zero, sub_zero, sub_self, mul_zero]
    ring
  · simp only [h, ↓reduceIte, show s + 1 ≠ t + 1 by omega, add_zero]

/-- The intergenerational perturbation at date `m + 1`: `c₁(m+1) − ε`, `c₂(m+1) + (1+n)ε`. -/
def overaccumShiftC1 (c1 : ℕ → ℝ) (ε : ℝ) (m : ℕ) : ℕ → ℝ :=
  fun s => if s = m + 1 then c1 (m + 1) - ε else c1 s

/-- The perturbed old consumption, `c₂(m+1) + (1+n)ε` at date `m + 1`. -/
def overaccumShiftC2 (c2 : ℕ → ℝ) (n ε : ℝ) (m : ℕ) : ℕ → ℝ :=
  fun s => if s = m + 1 then c2 (m + 1) + (1 + n) * ε else c2 s

/-- The combined change of generations `m` and `m + 1` along the intergenerational
perturbation, divided by `β_Sᵐ`. -/
noncomputable def overaccumPsi (u : ℝ → ℝ) (β βS n : ℝ) (c1 c2 : ℕ → ℝ) (m : ℕ) (ε : ℝ) : ℝ :=
  β * (u (c2 (m + 1) + (1 + n) * ε) - u (c2 (m + 1))) + βS * (u (c1 (m + 1) - ε) - u (c1 (m + 1)))

/-- The intergenerational perturbation satisfies every resource constraint. -/
theorem overaccum_intergenerational_feasible {f : ℝ → ℝ} {n ε : ℝ} {k c1 c2 : ℕ → ℝ} (m : ℕ)
    (hn : 0 < 1 + n) (hres : ∀ s, f (k s) = (1 + n) * k (s + 1) + c1 s + c2 s / (1 + n)) (s : ℕ) :
    f (k s) = (1 + n) * k (s + 1) + overaccumShiftC1 c1 ε m s +
      overaccumShiftC2 c2 n ε m s / (1 + n) := by
  unfold overaccumShiftC1 overaccumShiftC2
  by_cases h : s = m + 1
  · subst h
    have h := hres (m + 1)
    simp only [↓reduceIte]
    field_simp
    field_simp at h
    linarith
  · simp only [h, ↓reduceIte]
    exact hres s

/-- The intergenerational perturbation changes the planner's objective by `β_Sᵐ ψ(ε)`, spread
over generations `m` and `m + 1`. -/
theorem overaccum_intergenerational_welfare {u : ℝ → ℝ} {β βS n ε : ℝ} {c1 c2 : ℕ → ℝ}
    (m : ℕ) :
    overaccumWelfare u β βS (overaccumShiftC1 c1 ε m) (overaccumShiftC2 c2 n ε m) =
      fun s => overaccumWelfare u β βS c1 c2 s +
        ((if s = m then βS ^ m * (β * (u (c2 (m + 1) + (1 + n) * ε) - u (c2 (m + 1)))) else 0) +
          if s = m + 1 then βS ^ (m + 1) * (u (c1 (m + 1) - ε) - u (c1 (m + 1))) else 0) := by
  funext s
  unfold overaccumWelfare overaccumShiftC1 overaccumShiftC2
  by_cases h : s = m
  · subst h
    simp only [↓reduceIte, show s ≠ s + 1 by omega, ↓reduceIte, add_zero]
    ring
  · by_cases h' : s = m + 1
    · subst h'
      simp only [↓reduceIte, h, ↓reduceIte, show m + 1 + 1 ≠ m + 1 by omega, zero_add]
      ring
    · simp only [h, h', ↓reduceIte, show s + 1 ≠ m + 1 by omega, add_zero]

/-- Acemoglu, §9.4, MS p. 355: the planner's first-order condition
`u′(c₁(t)) = βf′(k(t+1))u′(c₂(t+1))`, identical to the individual Euler equation (9.5) since
`R(t+1) = f′(k(t+1))`. Necessary at a planner optimum with `k(t+1) > 0`. -/
theorem overaccum_planner_euler {u up f : ℝ → ℝ} {β βS n fpk : ℝ} {k c1 c2 : ℕ → ℝ} (t : ℕ)
    (hn : 0 < 1 + n) (hβS : 0 < βS) (hopt : OveraccumPlannerOptimal u f β βS n k c1 c2)
    (hk : 0 < k (t + 1)) (hu1 : HasDerivAt u (up (c1 t)) (c1 t))
    (hu2 : HasDerivAt u (up (c2 (t + 1))) (c2 (t + 1))) (hf : HasDerivAt f fpk (k (t + 1))) :
    up (c1 t) = β * fpk * up (c2 (t + 1)) := by
  obtain ⟨hfeas, hsum, hmax⟩ := hopt
  set φ := overaccumPhi u f β n k c1 c2 t with hφ
  -- the derivative of `φ` at `0`
  have hin : HasDerivAt (fun ε : ℝ => k (t + 1) + ε / (1 + n)) (1 / (1 + n)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).div_const (1 + n)).const_add (k (t + 1))
  have hfin : HasDerivAt (fun ε : ℝ => f (k (t + 1) + ε / (1 + n))) (fpk * (1 / (1 + n))) 0 :=
    hf.comp_of_eq 0 hin (by simp)
  have hc2 : HasDerivAt (fun ε : ℝ => c2 (t + 1) + (1 + n) * (f (k (t + 1) + ε / (1 + n)) -
      f (k (t + 1)))) ((1 + n) * (fpk * (1 / (1 + n)))) 0 :=
    ((hfin.sub_const _).const_mul (1 + n)).const_add _
  have hu2' := hu2.comp_of_eq 0 hc2 (by simp)
  have hc1 : HasDerivAt (fun ε : ℝ => c1 t - ε) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub (c1 t)
  have hu1' := hu1.comp_of_eq 0 hc1 (by simp)
  have hφd : HasDerivAt φ (up (c1 t) * (-1) +
      β * (up (c2 (t + 1)) * ((1 + n) * (fpk * (1 / (1 + n)))))) 0 :=
    hu1'.add (hu2'.const_mul β)
  -- `0` is a local maximum of `φ`
  have hloc : IsLocalMax φ 0 := by
    have hcont : ContinuousAt (fun ε : ℝ => c2 (t + 1) + (1 + n) * (f (k (t + 1) + ε / (1 + n)) -
        f (k (t + 1)))) 0 := hc2.continuousAt
    have e1 : ∀ᶠ ε in 𝓝 (0 : ℝ), (0 : ℝ) < c2 (t + 1) + (1 + n) *
        (f (k (t + 1) + ε / (1 + n)) - f (k (t + 1))) :=
      hcont.eventually (lt_mem_nhds (by simpa using (hfeas (t + 1)).2.2.1))
    have e2 : ∀ᶠ ε in 𝓝 (0 : ℝ), (0 : ℝ) < k (t + 1) + ε / (1 + n) :=
      hin.continuousAt.eventually (lt_mem_nhds (by simpa using hk))
    have e3 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < c1 t := eventually_lt_nhds (hfeas t).2.1
    filter_upwards [e1, e2, e3] with ε h1 h2 h3
    have hfe : OveraccumFeasible f n (overaccumPertK k n ε t) (overaccumPertC1 c1 ε t)
        (overaccumPertC2 f k c2 n ε t) := by
      intro s
      refine ⟨?_, ?_, ?_, overaccum_intertemporal_feasible t hn (fun s => (hfeas s).2.2.2) s⟩
      · unfold overaccumPertK
        split_ifs
        · exact h2.le
        · exact (hfeas s).1
      · unfold overaccumPertC1
        split_ifs
        · linarith
        · exact (hfeas s).2.1
      · unfold overaccumPertC2
        split_ifs
        · exact h1
        · exact (hfeas s).2.2.1
    have hW := overaccum_intertemporal_welfare (u := u) (β := β) (βS := βS) (n := n) (ε := ε)
      (k := k) (c1 := c1) (c2 := c2) (f := f) t
    have hsum' : Summable (overaccumWelfare u β βS (overaccumPertC1 c1 ε t)
        (overaccumPertC2 f k c2 n ε t)) := by
      rw [hW]; exact hsum.add (hasSum_ite_eq t _).summable
    have hle := hmax _ _ _ hfe (by simp [overaccumPertK]) (by simp [overaccumPertC2]) hsum'
    rw [hW, hsum.tsum_add (hasSum_ite_eq t _).summable,
      tsum_ite_eq t (fun _ => βS ^ t * (φ ε - φ 0))] at hle
    have hpos : 0 < βS ^ t := pow_pos hβS t
    have : βS ^ t * (φ ε - φ 0) ≤ 0 := by linarith
    have : φ ε - φ 0 ≤ 0 := by
      by_contra hc
      push Not at hc
      have := mul_pos hpos hc
      linarith
    linarith
  have h0 := hloc.hasDerivAt_eq_zero hφd
  have hn' : (1 + n) ≠ 0 := hn.ne'
  field_simp at h0
  linarith

/-- Acemoglu, §9.4, MS p. 355–356: the planner's intergenerational first-order condition at a
date `m + 1 ≥ 1`, from moving `ε` of consumption from the young to the old at that date:
`β_S u′(c₁(m+1)) = β(1+n)u′(c₂(m+1))`. -/
theorem overaccum_planner_intergenerational {u up f : ℝ → ℝ} {β βS n : ℝ} {k c1 c2 : ℕ → ℝ}
    (m : ℕ) (hn : 0 < 1 + n) (hβS : 0 < βS) (hopt : OveraccumPlannerOptimal u f β βS n k c1 c2)
    (hu1 : HasDerivAt u (up (c1 (m + 1))) (c1 (m + 1)))
    (hu2 : HasDerivAt u (up (c2 (m + 1))) (c2 (m + 1))) :
    βS * up (c1 (m + 1)) = β * (1 + n) * up (c2 (m + 1)) := by
  obtain ⟨hfeas, hsum, hmax⟩ := hopt
  set ψ := overaccumPsi u β βS n c1 c2 m with hψ
  have hc2 : HasDerivAt (fun ε : ℝ => c2 (m + 1) + (1 + n) * ε) (1 + n) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (1 + n)).const_add (c2 (m + 1))
  have hc1 : HasDerivAt (fun ε : ℝ => c1 (m + 1) - ε) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub (c1 (m + 1))
  have hd2 := hu2.comp_of_eq 0 hc2 (by simp)
  have hd1 := hu1.comp_of_eq 0 hc1 (by simp)
  have hψd : HasDerivAt ψ (β * (up (c2 (m + 1)) * (1 + n)) + βS * (up (c1 (m + 1)) * (-1))) 0 :=
    ((hd2.sub_const (u (c2 (m + 1)))).const_mul β).add
      ((hd1.sub_const (u (c1 (m + 1)))).const_mul βS)
  have hloc : IsLocalMax ψ 0 := by
    have e1 : ∀ᶠ ε in 𝓝 (0 : ℝ), (0 : ℝ) < c2 (m + 1) + (1 + n) * ε :=
      hc2.continuousAt.eventually (lt_mem_nhds (by simpa using (hfeas (m + 1)).2.2.1))
    have e2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < c1 (m + 1) := eventually_lt_nhds (hfeas (m + 1)).2.1
    filter_upwards [e1, e2] with ε h1 h2
    have hfe : OveraccumFeasible f n k (overaccumShiftC1 c1 ε m) (overaccumShiftC2 c2 n ε m) := by
      intro s
      refine ⟨(hfeas s).1, ?_, ?_,
        overaccum_intergenerational_feasible m hn (fun s => (hfeas s).2.2.2) s⟩
      · unfold overaccumShiftC1
        split_ifs
        · linarith
        · exact (hfeas s).2.1
      · unfold overaccumShiftC2
        split_ifs
        · exact h1
        · exact (hfeas s).2.2.1
    have hW := overaccum_intergenerational_welfare (u := u) (β := β) (βS := βS) (n := n)
      (ε := ε) (c1 := c1) (c2 := c2) m
    have hs1 := (hasSum_ite_eq m (βS ^ m * (β * (u (c2 (m + 1) + (1 + n) * ε) -
      u (c2 (m + 1)))))).summable
    have hs2 := (hasSum_ite_eq (m + 1) (βS ^ (m + 1) * (u (c1 (m + 1) - ε) -
      u (c1 (m + 1))))).summable
    have hsum' : Summable (overaccumWelfare u β βS (overaccumShiftC1 c1 ε m)
        (overaccumShiftC2 c2 n ε m)) := by
      rw [hW]; exact hsum.add (hs1.add hs2)
    have hle := hmax _ _ _ hfe rfl (by simp [overaccumShiftC2]) hsum'
    rw [hW, hsum.tsum_add (hs1.add hs2), hs1.tsum_add hs2, tsum_ite_eq, tsum_ite_eq] at hle
    have hpos : 0 < βS ^ m := pow_pos hβS m
    have e : βS ^ m * (β * (u (c2 (m + 1) + (1 + n) * ε) - u (c2 (m + 1)))) +
        βS ^ (m + 1) * (u (c1 (m + 1) - ε) - u (c1 (m + 1))) = βS ^ m * ψ ε := by
      rw [hψ, overaccumPsi, pow_succ]; ring
    have : βS ^ m * ψ ε ≤ 0 := by linarith
    have hψ0 : ψ 0 = 0 := by simp [hψ, overaccumPsi]
    rw [hψ0]
    by_contra hc
    push Not at hc
    have := mul_pos hpos hc
    linarith
  have h0 := hloc.hasDerivAt_eq_zero hψd
  linarith

/-- Acemoglu, §9.4, MS p. 356: in a planner steady state (`c₁`, `c₂`, `k` constant) where both
first-order conditions hold, `β_S f′(k^S) = 1 + n`. The condition involves neither `u` nor `β`. -/
theorem overaccum_planner_steady_state {β βS n fpS u1 u2 : ℝ} (hβ : 0 < β) (hu2 : 0 < u2)
    (heuler : u1 = β * fpS * u2) (hinter : βS * u1 = β * (1 + n) * u2) :
    βS * fpS = 1 + n := by
  have h : β * u2 * (βS * fpS) = β * u2 * (1 + n) := by
    rw [heuler] at hinter; linarith
  have hne : β * u2 ≠ 0 := (mul_pos hβ hu2).ne'
  exact mul_left_cancel₀ hne h

/-- A planner optimum that is a steady state from date `1` on satisfies `β_S f′(k^S) = 1 + n`
(Acemoglu, MS p. 356). -/
theorem overaccum_planner_optimum_steady {u up f : ℝ → ℝ} {β βS n fpS kS : ℝ} {k c1 c2 : ℕ → ℝ}
    (hn : 0 < 1 + n) (hβ : 0 < β) (hβS : 0 < βS)
    (hopt : OveraccumPlannerOptimal u f β βS n k c1 c2) (hkS : 0 < kS)
    (hk : ∀ t, k (t + 1) = kS) (hc1 : ∀ t, c1 (t + 1) = c1 1) (hc2 : ∀ t, c2 (t + 1) = c2 1)
    (hu1 : HasDerivAt u (up (c1 1)) (c1 1)) (hu2 : HasDerivAt u (up (c2 1)) (c2 1))
    (hup : 0 < up (c2 1)) (hf : HasDerivAt f fpS kS) :
    βS * fpS = 1 + n := by
  have he := overaccum_planner_euler 1 hn hβS hopt (by rw [hk]; exact hkS)
    (by rw [hc1 0]; exact hu1) (by rw [hc2 1]; exact hu2) (by rw [hk]; exact hf)
  have hi := overaccum_planner_intergenerational 0 hn hβS hopt hu1 hu2
  rw [hc1 0, hc2 1] at he
  exact overaccum_planner_steady_state hβ hup he hi

/-- The planner's steady state `β_S f′(k^S) = 1 + n` exists when `f′` is continuous,
`f′(0+) = ∞` and `f′(∞) = 0`; from Miao's `op_golden_rule_exists`. -/
theorem overaccum_planner_steady_exists {fp : ℝ → ℝ} {βS n : ℝ} (hβS : 0 < βS) (hn : 0 < 1 + n)
    (hfpc : ContinuousOn fp (Set.Ioi 0)) (hinada : Tendsto fp (𝓝[>] 0) atTop)
    (hinf : Tendsto fp atTop (𝓝 0)) : ∃ kS, 0 < kS ∧ βS * fp kS = 1 + n := by
  obtain ⟨kS, hkS, h⟩ := Miao.OverlappingGenerations.op_golden_rule_exists
    (gn := 1 + (1 + n) / βS) (by have := div_pos hn hβS; linarith) hfpc hinada hinf
  refine ⟨kS, hkS, ?_⟩
  rw [h]
  field_simp
  ring

/-- The planner's steady state is unique when `f′` is strictly decreasing. -/
theorem overaccum_planner_steady_unique {fp : ℝ → ℝ} {βS n k1 k2 : ℝ} (hβS : 0 < βS)
    (hanti : StrictAntiOn fp (Set.Ioi 0)) (hk1 : 0 < k1) (hk2 : 0 < k2)
    (h1 : βS * fp k1 = 1 + n) (h2 : βS * fp k2 = 1 + n) : k1 = k2 :=
  hanti.injOn hk1 hk2 (mul_left_cancel₀ hβS.ne' (h1.trans h2.symm))

end Planner

section GoldenRule

/-- Acemoglu, §9.4, MS p. 356: steady-state consumption `c*(k) = f(k) − (1+n)k` has derivative
`∂c*/∂k* = f′(k*) − (1+n)`. -/
theorem overaccum_steady_consumption_hasDerivAt {f : ℝ → ℝ} {n fpk k : ℝ}
    (hf : HasDerivAt f fpk k) :
    HasDerivAt (fun x => f x - (1 + n) * x) (fpk - (1 + n)) k := by
  have h := hf.sub ((hasDerivAt_id' k).const_mul (1 + n))
  rw [mul_one] at h
  exact h

/-- Acemoglu, §9.4, MS p. 356: in a steady state `f(k*) − (1+n)k* = c₁* + c₂*/(1+n)`. -/
theorem overaccum_steady_consumption {f : ℝ → ℝ} {n k c1 c2 : ℝ}
    (h : f k = (1 + n) * k + c1 + c2 / (1 + n)) : f k - (1 + n) * k = c1 + c2 / (1 + n) := by
  linarith

/-- Acemoglu, §9.4, MS p. 356: with `f′` strictly decreasing and `f′(k_gold) = 1 + n`,
`k* > k_gold` iff `∂c*/∂k* < 0` iff `r* = R* − 1 < n` (dynamic inefficiency). -/
theorem overaccum_inefficient_iff {fp : ℝ → ℝ} {n kstar kG : ℝ}
    (hanti : StrictAntiOn fp (Set.Ioi 0)) (hks : 0 < kstar) (hkG : 0 < kG) (hG : fp kG = 1 + n) :
    (kG < kstar ↔ fp kstar - (1 + n) < 0) ∧ (kG < kstar ↔ fp kstar - 1 < n) := by
  have h : kG < kstar ↔ fp kstar < fp kG := (hanti.lt_iff_gt hks hkG).symm
  rw [hG] at h
  constructor
  · rw [h]; constructor <;> intro h' <;> linarith
  · rw [h]; constructor <;> intro h' <;> linarith

end GoldenRule

section Proposition96

/-- The exact consumption change of Acemoglu's perturbation (MS p. 357): `(1+n)Δk` at `T`,
`(1+n)Δk − [f(k*) − f(k* − Δk)]` afterwards (indexing `T = 0`). -/
noncomputable def overaccumDeltaC (f : ℝ → ℝ) (n kstar Δk : ℝ) (t : ℕ) : ℝ :=
  if t = 0 then (1 + n) * Δk else (1 + n) * Δk - (f kstar - f (kstar - Δk))

/-- For `0 < Δk ≤ k* − k_gold` the exact consumption change after `T` is positive: by strict
concavity the chord slope of `f` on `[k* − Δk, k*]` is below `f′(k_gold) = 1 + n`. -/
theorem overaccum_delta_c_pos {f : ℝ → ℝ} {n kstar kG Δk : ℝ}
    (hconc : StrictConcaveOn ℝ (Set.Ici 0) f) (hkG : 0 ≤ kG) (hfG : HasDerivAt f (1 + n) kG)
    (hΔ : 0 < Δk) (hΔle : Δk ≤ kstar - kG) :
    f kstar - f (kstar - Δk) < (1 + n) * Δk := by
  have hks : kG < kstar := by linarith
  have htan := Miao.OverlappingGenerations.op_strictConcave_tangent hconc
    (Set.mem_Ici.2 hkG) (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ kstar)) hks.ne' hfG
  rcases eq_or_lt_of_le hΔle with he | hlt
  · have : kstar - Δk = kG := by linarith
    rw [this, he]; linarith
  · have hsl := hconc.concaveOn.slope_anti_adjacent (Set.mem_Ici.2 hkG)
      (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ kstar)) (by linarith : kG < kstar - Δk)
      (by linarith : kstar - Δk < kstar)
    have e1 : kstar - (kstar - Δk) = Δk := by ring
    rw [e1] at hsl
    have hpos1 : 0 < kstar - Δk - kG := by linarith
    rw [div_le_div_iff₀ hΔ hpos1] at hsl
    -- `f(k*−Δk) − f(k_gold) ≥` the chord through `k_gold` and `k*`
    have hcomb : (f kstar - f kG) * (kstar - Δk - kG) ≤ (f (kstar - Δk) - f kG) * (kstar - kG) := by
      nlinarith
    have hchord : f kstar - f kG < (1 + n) * (kstar - kG) := by linarith
    nlinarith

/-- Acemoglu, Proposition 9.6, MS p. 357: if the competitive steady state is dynamically
inefficient (`k* > k_gold`, i.e. `r* < n`), lowering next period's capital to `k* − Δk`
(`0 < Δk ≤ k* − k_gold`) and staying there is feasible and, with the exact consumption changes
`Δc(t)` (`overaccumDeltaC`) split between the young (`Δc/2`) and the old (`(1+n)Δc/2`), makes the
current old and every generation strictly better off. -/
theorem proposition_9_6 {u f : ℝ → ℝ} {β n kstar kG c1s c2s Δk : ℝ} (hn : 0 < 1 + n)
    (hβ : 0 ≤ β) (hconc : StrictConcaveOn ℝ (Set.Ici 0) f) (hkG : 0 ≤ kG)
    (hfG : HasDerivAt f (1 + n) kG) (hc1 : 0 < c1s) (hc2 : 0 < c2s)
    (hss : f kstar = (1 + n) * kstar + c1s + c2s / (1 + n)) (hu : StrictMonoOn u (Set.Ioi 0))
    (hΔ : 0 < Δk) (hΔle : Δk ≤ kstar - kG) :
    let k : ℕ → ℝ := fun t => if t = 0 then kstar else kstar - Δk
    let c1 : ℕ → ℝ := fun t => c1s + overaccumDeltaC f n kstar Δk t / 2
    let c2 : ℕ → ℝ := fun t => c2s + (1 + n) * overaccumDeltaC f n kstar Δk t / 2
    OveraccumFeasible f n k c1 c2 ∧ k 0 = kstar ∧ c2s < c2 0 ∧
      ∀ t, u c1s + β * u c2s < u (c1 t) + β * u (c2 (t + 1)) := by
  intro k c1 c2
  have hD : ∀ t, 0 < overaccumDeltaC f n kstar Δk t := by
    intro t
    unfold overaccumDeltaC
    split_ifs
    · positivity
    · linarith [overaccum_delta_c_pos hconc hkG hfG hΔ hΔle]
  have hc1t : ∀ t, c1s < c1 t := fun t => by
    have := hD t; simp only [c1]; linarith
  have hc2t : ∀ t, c2s < c2 t := fun t => by
    have := mul_pos hn (hD t); simp only [c2]; linarith
  refine ⟨?_, rfl, hc2t 0, fun t => ?_⟩
  · intro t
    refine ⟨?_, lt_trans hc1 (hc1t t), lt_trans hc2 (hc2t t), ?_⟩
    · simp only [k]; split_ifs <;> linarith
    · simp only [k, c1, c2, overaccumDeltaC, Nat.add_one_ne_zero, ↓reduceIte]
      rcases t with _ | t
      · simp only [↓reduceIte]
        field_simp
        field_simp at hss
        linarith
      · simp only [Nat.add_one_ne_zero, ↓reduceIte]
        field_simp
        field_simp at hss
        linarith
  · have h1 := hu (show c1s ∈ Set.Ioi 0 from hc1) (show c1 t ∈ Set.Ioi 0 from
      lt_trans hc1 (hc1t t)) (hc1t t)
    have h2 := hu (show c2s ∈ Set.Ioi 0 from hc2) (show c2 (t + 1) ∈ Set.Ioi 0 from
      lt_trans hc2 (hc2t (t + 1))) (hc2t (t + 1))
    nlinarith

/-- The printed `Δc(t) = −(f′(k* − Δk) − (1+n))Δk` (MS p. 357) is a lower bound for the exact
change `(1+n)Δk − [f(k*) − f(k* − Δk)]` when `f` is concave. -/
theorem overaccum_delta_c_ge_printed {f : ℝ → ℝ} {n kstar Δk fpd : ℝ}
    (hconc : ConcaveOn ℝ (Set.Ici 0) f) (hk : 0 ≤ kstar - Δk) (hΔ : 0 ≤ Δk)
    (hfd : HasDerivAt f fpd (kstar - Δk)) :
    -(fpd - (1 + n)) * Δk ≤ (1 + n) * Δk - (f kstar - f (kstar - Δk)) := by
  have := Miao.OverlappingGenerations.op_concave_tangent hconc (Set.mem_Ici.2 hk)
    (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ kstar)) hfd
  have e : kstar - (kstar - Δk) = Δk := by ring
  rw [e] at this
  nlinarith

/-- **Correction** (Acemoglu, MS p. 357): under strict concavity the printed consumption change
`Δc(t) = −(f′(k* − Δk) − (1+n))Δk` for `t > T` is never the exact change
`(1+n)Δk − [f(k*) − f(k* − Δk)]` of the perturbation (it is a mean-value approximation and
strictly understates the gain). -/
theorem proposition_9_6_delta_c_printed_false {f : ℝ → ℝ} {n kstar Δk fpd : ℝ}
    (hconc : StrictConcaveOn ℝ (Set.Ici 0) f) (hk : 0 ≤ kstar - Δk) (hΔ : 0 < Δk)
    (hfd : HasDerivAt f fpd (kstar - Δk)) :
    ¬ ((1 + n) * Δk - (f kstar - f (kstar - Δk)) = -(fpd - (1 + n)) * Δk) := by
  have := Miao.OverlappingGenerations.op_strictConcave_tangent hconc (Set.mem_Ici.2 hk)
    (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ kstar)) (by linarith : kstar ≠ kstar - Δk) hfd
  have e : kstar - (kstar - Δk) = Δk := by ring
  rw [e] at this
  intro h
  nlinarith

/-- Acemoglu, Proposition 9.6, MS p. 357, by Miao's construction (`op_dynamic_inefficiency`,
which has no depreciation; here `f_Miao(k) = f(k) − k` and `g_n = 1 + n`): if `k* > k_gold`,
the allocation that moves capital to `k_gold` at once is feasible, leaves the old at `c₂*` and
gives every young generation strictly more than `c₁*`. -/
theorem proposition_9_6_golden_rule {f : ℝ → ℝ} {n kstar kG c1s c2s : ℝ} (hn : 0 < 1 + n)
    (hconc : StrictConcaveOn ℝ (Set.Ici 0) f) (hkG : 0 ≤ kG) (hfG : HasDerivAt f (1 + n) kG)
    (hks : kG < kstar) (hc1 : 0 < c1s) (hc2 : 0 < c2s)
    (hss : f kstar = (1 + n) * kstar + c1s + c2s / (1 + n)) :
    ∃ k c1 c2 : ℕ → ℝ, OveraccumFeasible f n k c1 c2 ∧ k 0 = kstar ∧
      ∀ t, c1s < c1 t ∧ c2 t = c2s := by
  have hconcM : StrictConcaveOn ℝ (Set.Ici 0) (fun x => f x - x) := by
    have h := hconc.add_concaveOn (convexOn_id (convex_Ici (0 : ℝ))).neg
    convert h using 1
    funext x
    simp [sub_eq_add_neg]
  have hfGM : HasDerivAt (fun x => f x - x) (1 + n - 1) kG := hfG.sub (hasDerivAt_id kG)
  have hssM : kstar + (f kstar - kstar) = (1 + n) * kstar + c1s + c2s / (1 + n) := by linarith
  obtain ⟨k, y, o, ⟨hfeas, hk0, -⟩, hyo⟩ :=
    Miao.OverlappingGenerations.op_dynamic_inefficiency (u := id) (β := 0) hn hconcM hkG hfGM
      hks hc1 hc2 hssM strictMonoOn_id
  refine ⟨k, y, o, fun t => ?_, hk0, hyo⟩
  obtain ⟨h1, h2, h3, h4⟩ := hfeas t
  exact ⟨h1, h2, h3, by linarith⟩

end Proposition96

section Exercise98

/-- Acemoglu, Exercise 9.8(2), MS p. 378: in the canonical model (log utility, `f(k) = k^α`)
the steady state `(1+n)(1+β)k* = β(1−α)(k*)^α` has `R* = α(k*)^{α−1} = α(1+n)(1+β)/(β(1−α))`,
and it is dynamically inefficient (`R* < 1 + n`) iff `α < β/(1+2β)`. -/
theorem exercise_9_8_2 {α β n k : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hn : 0 < 1 + n)
    (hk : 0 < k) (hss : (1 + n) * (1 + β) * k = β * (1 - α) * k ^ α) :
    α * k ^ (α - 1) = α * (1 + n) * (1 + β) / (β * (1 - α)) ∧
      (α * k ^ (α - 1) < 1 + n ↔ α < β / (1 + 2 * β)) := by
  have hpow : k ^ (α - 1) = k ^ α / k := Real.rpow_sub_one hk.ne' α
  have h1α : 0 < 1 - α := by linarith
  have hR : α * k ^ (α - 1) = α * (1 + n) * (1 + β) / (β * (1 - α)) := by
    have hka : k ^ α = (1 + n) * (1 + β) * k / (β * (1 - α)) := by
      rw [hss]; field_simp
    rw [hpow, hka]
    field_simp
  refine ⟨hR, ?_⟩
  rw [hR, div_lt_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
  constructor
  · intro h
    have : α * (1 + β) < β * (1 - α) := by
      have h' : (1 + n) * (α * (1 + β)) < (1 + n) * (β * (1 - α)) := by linarith
      exact lt_of_mul_lt_mul_left h' hn.le
    linarith
  · intro h
    have : α * (1 + β) < β * (1 - α) := by linarith
    nlinarith

end Exercise98

end Acemoglu.OverlappingGenerations
