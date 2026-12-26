/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluSchumpeterian.StepByStep
import LeanEconomics.FixedPoint.Kakutani

/-!
# Existence of a steady-state equilibrium with step-by-step innovation (Acemoglu, §14.4)

Acemoglu, *Introduction to Modern Economic Growth*, §14.4.3, MS p. 552: "it can be proved that a
steady state equilibrium exists" (citing Acemoglu and Akcigit, 2006). We prove it:
`stepByStep_steadyStateExists_holds` gives `stepByStep_SteadyStateExists lam ρ κ G` (a
steady-state equilibrium in the sense of `definition_14_1`, with finite support of the gap
distribution) for every `lam > 1`, `ρ > 0`, `κ > 0` and every R&D cost `G` that is convex and
continuous on `[0, ∞)`, with `G(0) = 0`, `G(z) ≥ γz` for some `γ > 0` (from `G′(0) = γ > 0`
and convexity) and superlinear (`G(z)/z` unbounded, e.g. `G′(z) → ∞`).

The proof applies Kakutani's theorem (`LeanEconomics.FixedPoint.kakutani`) to a finite-dimensional
system. With `lo` a lower bound for the labour share, a gap `N + 1` beyond which no leader does
R&D is fixed in advance (`lam^{−(N+1)} < loγρ`, as in Proposition 14.12), and the values of
leaders more than `N` steps ahead are given in closed form, `vₙ = (πₙ + cv₀)/(ρ + c)`. The
unknowns are `(v₀, …, v_N; z₀, …, z_N; v₋₁; z₋₁; ω)` in a box `K`; the correspondence `F`
updates the values by solving each Bellman equation for its own state given the policies, picks
policies maximising `z min(Δv, 1/ρ) − ωG(z)` over `[0, Z̄]`, and updates `ω` by the labour
market (`ω′ = clamp(ω · labour demand)`), the gap distribution being the explicit stationary law
`stepByStep_unnormDist`. Then:

* `stepByStepEx_values_bounds`: at a fixed point all values lie in `[0, 1/ρ]`, so the clipping
  of `Δv` at `1/ρ` is inactive;
* `stepByStepEx_isMax_extend`: a maximiser over `[0, Z̄]` is a maximiser over `[0, ∞)` (choice
  of `Z̄` and concavity);
* the tail leaders (`n > N`) optimally choose `zₙ = 0`; the labour market clears (the clamp is
  inactive by the bounds `stepByStepEx_ld_lt_hi` and `stepByStepEx_ld_gt`);
* `stepByStepEx_stationary`: the explicit stationary distribution.

Main results: `stepByStep_steadyStateExists_holds` and `stepByStep_steadyStateExists_quadratic`
(for `G(z) = az + bz²`, `a, b > 0`). No theorem of the project takes
`stepByStep_SteadyStateExists` as a hypothesis, so no `_unconditional` corollaries are needed.
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set Finset

section StepByStepExistence

/-! ### The finite-dimensional system -/

/-- The unknowns `(v₀, …, v_N; z₀, …, z_N; v₋₁; z₋₁; ω)`. -/
abbrev stepByStepEx_E (N : ℕ) : Type := (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) × ℝ × ℝ × ℝ

/-- The catch-up rate `c = z₋₁ + κ` (with `z₋₁` replaced by `max z₋₁ 0`). -/
noncomputable def stepByStepEx_c (κ : ℝ) {N : ℕ} (x : stepByStepEx_E N) : ℝ :=
  max x.2.2.2.1 0 + κ

/-- The R&D cost extended to the whole line by `G(max w 0)`. -/
noncomputable def stepByStepEx_Gc (G : ℝ → ℝ) (w : ℝ) : ℝ := G (max w 0)

/-- The values `vₙ`: unknowns for `n ≤ N`, the no-R&D closed form `(πₙ + cv₀)/(ρ + c)` for
`n > N`. -/
noncomputable def stepByStepEx_v (lam ρ κ : ℝ) {N : ℕ} (x : stepByStepEx_E N) (n : ℕ) : ℝ :=
  if h : n < N + 1 then x.1 ⟨n, h⟩ else
    (stepByStep_profit lam n + stepByStepEx_c κ x * x.1 0) / (ρ + stepByStepEx_c κ x)

/-- The policies `zₙ`: unknowns for `n ≤ N` (as `max zₙ 0`), zero for `n > N`. -/
noncomputable def stepByStepEx_z {N : ℕ} (x : stepByStepEx_E N) (n : ℕ) : ℝ :=
  if h : n < N + 1 then max (x.2.1 ⟨n, h⟩) 0 else 0

/-- The value update: each Bellman equation (14.94)–(14.95) solved for the value of its own
state, given the policies and the other values. -/
noncomputable def stepByStepEx_Tv (lam ρ κ : ℝ) (G : ℝ → ℝ) {N : ℕ} (x : stepByStepEx_E N) :
    Fin (N + 1) → ℝ := fun i =>
  if i.val = 0 then
    (-(x.2.2.2.2 * stepByStepEx_Gc G (stepByStepEx_z x 0)) +
      stepByStepEx_z x 0 * stepByStepEx_v lam ρ κ x 1 + stepByStepEx_z x 0 * x.2.2.1) /
      (ρ + 2 * stepByStepEx_z x 0)
  else
    (stepByStep_profit lam i.val - x.2.2.2.2 * stepByStepEx_Gc G (stepByStepEx_z x i.val) +
      stepByStepEx_z x i.val * stepByStepEx_v lam ρ κ x (i.val + 1) +
      stepByStepEx_c κ x * stepByStepEx_v lam ρ κ x 0) /
      (ρ + stepByStepEx_z x i.val + stepByStepEx_c κ x)

/-- The follower's value update from (14.96). -/
noncomputable def stepByStepEx_Tvm1 (lam ρ κ : ℝ) (G : ℝ → ℝ) {N : ℕ} (x : stepByStepEx_E N) :
    ℝ :=
  (-(x.2.2.2.2 * stepByStepEx_Gc G x.2.2.2.1) + stepByStepEx_c κ x * stepByStepEx_v lam ρ κ x 0) /
    (ρ + stepByStepEx_c κ x)

/-- The R&D objective with the value increment clipped at `1/ρ`: `w min(Δ, 1/ρ) − ωG(w)`. -/
noncomputable def stepByStepEx_obj (ρ : ℝ) (G : ℝ → ℝ) {N : ℕ} (x : stepByStepEx_E N)
    (Δ w : ℝ) : ℝ :=
  w * min Δ (1 / ρ) - x.2.2.2.2 * stepByStepEx_Gc G w

/-- The value increment `vₙ₊₁ − vₙ`. -/
noncomputable def stepByStepEx_d (lam ρ κ : ℝ) {N : ℕ} (x : stepByStepEx_E N) (n : ℕ) : ℝ :=
  stepByStepEx_v lam ρ κ x (n + 1) - stepByStepEx_v lam ρ κ x n

/-- The unnormalised stationary gap distribution of the policies of `x`. -/
noncomputable def stepByStepEx_m (κ : ℝ) {N : ℕ} (x : stepByStepEx_E N) (n : ℕ) : ℝ :=
  stepByStep_unnormDist (stepByStepEx_c κ x) (stepByStepEx_z x) n

/-- The stationary gap distribution of the policies of `x` (support `{0, …, N + 1}`). -/
noncomputable def stepByStepEx_mu (κ : ℝ) {N : ℕ} (x : stepByStepEx_E N) (n : ℕ) : ℝ :=
  stepByStepEx_m κ x n / ∑ k ∈ range (N + 2), stepByStepEx_m κ x k

/-- `ω` times the labour demand (14.103). -/
noncomputable def stepByStepEx_ld (lam κ : ℝ) (G : ℝ → ℝ) {N : ℕ} (x : stepByStepEx_E N) : ℝ :=
  ∑ n ∈ range (N + 2), stepByStepEx_mu κ x n * ((lam ^ n)⁻¹ +
    x.2.2.2.2 * stepByStep_rdLabour (stepByStepEx_Gc G) (stepByStepEx_z x) x.2.2.2.1 n)

/-- The box of unknowns. -/
def stepByStepEx_K (N : ℕ) (V Zb lo hi : ℝ) : Set (stepByStepEx_E N) :=
  (univ.pi fun _ => Icc (-V) V) ×ˢ (univ.pi fun _ => Icc 0 Zb) ×ˢ Icc (-V) V ×ˢ Icc 0 Zb ×ˢ
    Icc lo hi

/-- The fixed-point correspondence. -/
def stepByStepEx_F (lam ρ κ : ℝ) (G : ℝ → ℝ) (Zb lo hi : ℝ) {N : ℕ} (x : stepByStepEx_E N) :
    Set (stepByStepEx_E N) :=
  {y | y.1 = stepByStepEx_Tv lam ρ κ G x ∧
    (∀ i : Fin (N + 1), y.2.1 i ∈ Icc 0 Zb ∧ ∀ w ∈ Icc 0 Zb,
      stepByStepEx_obj ρ G x (stepByStepEx_d lam ρ κ x i) w ≤
        stepByStepEx_obj ρ G x (stepByStepEx_d lam ρ κ x i) (y.2.1 i)) ∧
    y.2.2.1 = stepByStepEx_Tvm1 lam ρ κ G x ∧
    (y.2.2.2.1 ∈ Icc 0 Zb ∧ ∀ w ∈ Icc 0 Zb,
      stepByStepEx_obj ρ G x (stepByStepEx_v lam ρ κ x 0 - x.2.2.1) w ≤
        stepByStepEx_obj ρ G x (stepByStepEx_v lam ρ κ x 0 - x.2.2.1) y.2.2.2.1) ∧
    y.2.2.2.2 = max lo (min hi (stepByStepEx_ld lam κ G x))}

/-! ### Continuity -/

theorem stepByStepEx_continuous_Gc {G : ℝ → ℝ} (hcont : ContinuousOn G (Ici 0)) :
    Continuous (stepByStepEx_Gc G) :=
  hcont.comp_continuous (continuous_id.max continuous_const) fun w => le_max_right w 0

theorem stepByStepEx_continuous_c (κ : ℝ) (N : ℕ) :
    Continuous fun x : stepByStepEx_E N => stepByStepEx_c κ x := by
  unfold stepByStepEx_c; fun_prop

theorem stepByStepEx_c_pos {κ : ℝ} (hκ : 0 < κ) {N : ℕ} (x : stepByStepEx_E N) :
    0 < stepByStepEx_c κ x := by
  unfold stepByStepEx_c; have := le_max_right x.2.2.2.1 0; linarith

theorem stepByStepEx_z_nonneg {N : ℕ} (x : stepByStepEx_E N) (n : ℕ) : 0 ≤ stepByStepEx_z x n := by
  unfold stepByStepEx_z; split_ifs
  · exact le_max_right _ _
  · exact le_rfl

theorem stepByStepEx_continuous_v (lam : ℝ) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) (N : ℕ)
    (n : ℕ) : Continuous fun x : stepByStepEx_E N => stepByStepEx_v lam ρ κ x n := by
  unfold stepByStepEx_v
  by_cases h : n < N + 1
  · simp only [h, dite_true]; fun_prop
  · simp only [h, dite_false]
    refine Continuous.div (continuous_const.add
      ((stepByStepEx_continuous_c κ N).mul (by fun_prop)))
      (continuous_const.add (stepByStepEx_continuous_c κ N)) fun x => ?_
    have := stepByStepEx_c_pos hκ x; positivity

theorem stepByStepEx_continuous_z (N : ℕ) (n : ℕ) :
    Continuous fun x : stepByStepEx_E N => stepByStepEx_z x n := by
  unfold stepByStepEx_z
  by_cases h : n < N + 1
  · simp only [h, dite_true]; fun_prop
  · simp only [h, dite_false]; fun_prop

theorem stepByStepEx_continuous_m {κ : ℝ} (hκ : 0 < κ) (N : ℕ) (n : ℕ) :
    Continuous fun x : stepByStepEx_E N => stepByStepEx_m κ x n := by
  have hden : ∀ k (x : stepByStepEx_E N), stepByStepEx_z x k + stepByStepEx_c κ x ≠ 0 :=
    fun k x => (add_pos_of_nonneg_of_pos (stepByStepEx_z_nonneg x k)
      (stepByStepEx_c_pos hκ x)).ne'
  have hcz : ∀ k, Continuous fun x : stepByStepEx_E N =>
      stepByStepEx_z x k + stepByStepEx_c κ x :=
    fun k => (stepByStepEx_continuous_z N k).add (stepByStepEx_continuous_c κ N)
  have : ∀ n, (Continuous fun x : stepByStepEx_E N => stepByStepEx_m κ x n) ∧
      Continuous fun x : stepByStepEx_E N => stepByStepEx_m κ x (n + 1) := by
    intro n
    induction n with
    | zero =>
        refine ⟨by simp only [stepByStepEx_m, stepByStep_unnormDist]; fun_prop, ?_⟩
        simp only [stepByStepEx_m, stepByStep_unnormDist]
        exact (continuous_const.mul (stepByStepEx_continuous_z N 0)).div (hcz 1) (hden 1)
    | succ n ih =>
        refine ⟨ih.2, ?_⟩
        simp only [stepByStepEx_m, stepByStep_unnormDist]
        exact ((stepByStepEx_continuous_z N (n + 1)).mul ih.2).div (hcz (n + 2)) (hden (n + 2))
  exact (this n).1

theorem stepByStepEx_m_nonneg {κ : ℝ} (hκ : 0 < κ) {N : ℕ} (x : stepByStepEx_E N) (n : ℕ) :
    0 ≤ stepByStepEx_m κ x n :=
  stepByStep_unnormDist_nonneg (stepByStepEx_c_pos hκ x) (stepByStepEx_z_nonneg x) n

theorem stepByStepEx_m_sum_pos {κ : ℝ} (hκ : 0 < κ) {N : ℕ} (x : stepByStepEx_E N) :
    0 < ∑ k ∈ range (N + 2), stepByStepEx_m κ x k := by
  have h := Finset.single_le_sum (f := fun k => stepByStepEx_m κ x k)
    (fun k _ => stepByStepEx_m_nonneg hκ x k) (Finset.mem_range.2 (Nat.succ_pos (N + 1)))
  have h0 : stepByStepEx_m κ x 0 = 1 := rfl
  simp only [h0] at h
  linarith

theorem stepByStepEx_continuous_mu {κ : ℝ} (hκ : 0 < κ) (N : ℕ) (n : ℕ) :
    Continuous fun x : stepByStepEx_E N => stepByStepEx_mu κ x n :=
  (stepByStepEx_continuous_m hκ N n).div
    (continuous_finsetSum _ fun k _ => stepByStepEx_continuous_m hκ N k)
    fun x => (stepByStepEx_m_sum_pos hκ x).ne'

theorem stepByStepEx_continuous_ld (lam : ℝ) {κ : ℝ} (hκ : 0 < κ) {G : ℝ → ℝ}
    (hcont : ContinuousOn G (Ici 0)) (N : ℕ) :
    Continuous fun x : stepByStepEx_E N => stepByStepEx_ld lam κ G x := by
  have hGc := stepByStepEx_continuous_Gc hcont
  refine continuous_finsetSum _ fun n _ => (stepByStepEx_continuous_mu hκ N n).mul
    (continuous_const.add (Continuous.mul (by fun_prop) ?_))
  unfold stepByStep_rdLabour
  split_ifs
  · exact continuous_const.mul (hGc.comp (stepByStepEx_continuous_z N 0))
  · exact (hGc.comp (stepByStepEx_continuous_z N n)).add (hGc.comp (by fun_prop))

theorem stepByStepEx_continuous_Tv (lam : ℝ) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) {G : ℝ → ℝ}
    (hcont : ContinuousOn G (Ici 0)) (N : ℕ) :
    Continuous fun x : stepByStepEx_E N => stepByStepEx_Tv lam ρ κ G x := by
  have hGc := stepByStepEx_continuous_Gc hcont
  have hv := stepByStepEx_continuous_v lam hρ hκ N
  have hz := stepByStepEx_continuous_z N
  have hc := stepByStepEx_continuous_c κ N
  refine continuous_pi fun i => ?_
  unfold stepByStepEx_Tv
  split_ifs
  · refine Continuous.div ?_ (continuous_const.add (continuous_const.mul (hz 0))) fun x => ?_
    · exact ((Continuous.mul (by fun_prop) (hGc.comp (hz 0))).neg.add ((hz 0).mul (hv 1))).add
        ((hz 0).mul (by fun_prop))
    · have := stepByStepEx_z_nonneg x 0; positivity
  · refine Continuous.div ?_ ((continuous_const.add (hz _)).add hc) fun x => ?_
    · exact ((continuous_const.sub (Continuous.mul (by fun_prop) (hGc.comp (hz _)))).add
        ((hz _).mul (hv _))).add (hc.mul (hv 0))
    · have := stepByStepEx_z_nonneg x i.val; have := stepByStepEx_c_pos hκ x; positivity

theorem stepByStepEx_continuous_Tvm1 (lam : ℝ) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ)
    {G : ℝ → ℝ} (hcont : ContinuousOn G (Ici 0)) (N : ℕ) :
    Continuous fun x : stepByStepEx_E N => stepByStepEx_Tvm1 lam ρ κ G x := by
  have hGc := stepByStepEx_continuous_Gc hcont
  have hc := stepByStepEx_continuous_c κ N
  refine Continuous.div ?_ (continuous_const.add hc) fun x => ?_
  · exact (Continuous.mul (by fun_prop) (hGc.comp (by fun_prop))).neg.add
      (hc.mul (stepByStepEx_continuous_v lam hρ hκ N 0))
  · have := stepByStepEx_c_pos hκ x; positivity

theorem stepByStepEx_continuous_d (lam : ℝ) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) (N : ℕ) (n : ℕ) :
    Continuous fun x : stepByStepEx_E N => stepByStepEx_d lam ρ κ x n :=
  (stepByStepEx_continuous_v lam hρ hκ N (n + 1)).sub (stepByStepEx_continuous_v lam hρ hκ N n)

/-! ### Elementary facts on the box and on `G` -/

/-- Convexity and `G(0) = 0`: `G(a)/a ≤ G(z)/z` for `0 < a ≤ z`. -/
theorem stepByStepEx_ratio {G : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0) {a z : ℝ}
    (ha : 0 < a) (haz : a ≤ z) : G a * z ≤ a * G z := by
  have hz : 0 < z := lt_of_lt_of_le ha haz
  have h := hconv.2 (mem_Ici.2 hz.le) (mem_Ici.2 le_rfl) (div_nonneg ha.le hz.le)
    (sub_nonneg.2 ((div_le_one hz).2 haz)) (by ring : a / z + (1 - a / z) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, hG0] at h
  rw [div_mul_cancel₀ a hz.ne'] at h
  have := mul_le_mul_of_nonneg_right h hz.le
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hz.ne'] at this
  linarith

theorem stepByStepEx_G_le {G : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0)
    (hGnn : ∀ x, 0 ≤ x → 0 ≤ G x) {w Zb : ℝ} (hw : w ∈ Icc 0 Zb) : G w ≤ G Zb := by
  rcases eq_or_lt_of_le hw.1 with h | h
  · rw [← h, hG0]; exact hGnn Zb (le_trans hw.1 hw.2)
  · have h1 := stepByStepEx_ratio hconv hG0 h hw.2
    have h2 := mul_le_mul_of_nonneg_right hw.2 (hGnn Zb (le_trans hw.1 hw.2))
    have h3 : G w * Zb ≤ G Zb * Zb := by linarith
    exact le_of_mul_le_mul_right h3 (lt_of_lt_of_le h hw.2)

theorem stepByStepEx_Gc_eq (G : ℝ → ℝ) {w : ℝ} (hw : 0 ≤ w) : stepByStepEx_Gc G w = G w := by
  simp [stepByStepEx_Gc, max_eq_left hw]

theorem stepByStepEx_mem_K {N : ℕ} {V Zb lo hi : ℝ} {x : stepByStepEx_E N} :
    x ∈ stepByStepEx_K N V Zb lo hi ↔ (∀ i, x.1 i ∈ Icc (-V) V) ∧ (∀ i, x.2.1 i ∈ Icc 0 Zb) ∧
      x.2.2.1 ∈ Icc (-V) V ∧ x.2.2.2.1 ∈ Icc 0 Zb ∧ x.2.2.2.2 ∈ Icc lo hi := by
  simp only [stepByStepEx_K, Set.mem_prod, Set.mem_univ_pi]

theorem stepByStepEx_isCompact_K (N : ℕ) (V Zb lo hi : ℝ) :
    IsCompact (stepByStepEx_K N V Zb lo hi) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))

theorem stepByStepEx_convex_K (N : ℕ) (V Zb lo hi : ℝ) : Convex ℝ (stepByStepEx_K N V Zb lo hi) :=
  (convex_pi fun _ _ => convex_Icc _ _).prod ((convex_pi fun _ _ => convex_Icc _ _).prod
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))))

theorem stepByStepEx_isClosed_K (N : ℕ) (V Zb lo hi : ℝ) :
    IsClosed (stepByStepEx_K N V Zb lo hi) :=
  (stepByStepEx_isCompact_K N V Zb lo hi).isClosed

theorem stepByStepEx_z_eq {N : ℕ} {V Zb lo hi : ℝ} {x : stepByStepEx_E N}
    (hx : x ∈ stepByStepEx_K N V Zb lo hi) {n : ℕ} (h : n < N + 1) :
    stepByStepEx_z x n = x.2.1 ⟨n, h⟩ := by
  simp [stepByStepEx_z, h, max_eq_left ((stepByStepEx_mem_K.1 hx).2.1 ⟨n, h⟩).1]

theorem stepByStepEx_z_le {N : ℕ} {V Zb lo hi : ℝ} {x : stepByStepEx_E N}
    (hx : x ∈ stepByStepEx_K N V Zb lo hi) (hZb : 0 ≤ Zb) (n : ℕ) :
    stepByStepEx_z x n ∈ Icc 0 Zb := by
  by_cases h : n < N + 1
  · rw [stepByStepEx_z_eq hx h]; exact (stepByStepEx_mem_K.1 hx).2.1 ⟨n, h⟩
  · simp [stepByStepEx_z, h, hZb]

theorem stepByStepEx_c_eq {N : ℕ} {κ V Zb lo hi : ℝ} {x : stepByStepEx_E N}
    (hx : x ∈ stepByStepEx_K N V Zb lo hi) : stepByStepEx_c κ x = x.2.2.2.1 + κ := by
  simp [stepByStepEx_c, max_eq_left (stepByStepEx_mem_K.1 hx).2.2.2.1.1]

theorem stepByStepEx_div_mem {num den V : ℝ} (hden : 0 < den) (h1 : -(V * den) ≤ num)
    (h2 : num ≤ V * den) : num / den ∈ Icc (-V) V :=
  ⟨by rw [le_div_iff₀ hden]; linarith, by rw [div_le_iff₀ hden]; linarith⟩

/-- On the box, all values (including the closed-form tail) lie in `[-V, V]` when `ρV ≥ 1`. -/
theorem stepByStepEx_v_mem {lam ρ κ : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 < κ) {N : ℕ}
    {V Zb lo hi : ℝ} {x : stepByStepEx_E N} (hx : x ∈ stepByStepEx_K N V Zb lo hi)
    (hV : 1 ≤ ρ * V) (n : ℕ) : stepByStepEx_v lam ρ κ x n ∈ Icc (-V) V := by
  have hxK := stepByStepEx_mem_K.1 hx
  unfold stepByStepEx_v
  split_ifs with h
  · exact hxK.1 _
  · have hc := stepByStepEx_c_pos hκ x
    have h0 := hxK.1 0
    have hp0 := stepByStep_profit_nonneg hlam.le n
    have hp1 := stepByStep_profit_le_one (by linarith : (0 : ℝ) < lam) n
    have hV0 : 0 ≤ V := by nlinarith
    have e1 := mul_le_mul_of_nonneg_left h0.2 hc.le
    have e2 := mul_le_mul_of_nonneg_left h0.1 hc.le
    exact stepByStepEx_div_mem (by positivity) (by nlinarith) (by nlinarith)

/-! ### The correspondence: values in the box, nonempty, convex, closed graph -/

theorem stepByStepEx_obj_concave {ρ : ℝ} {G : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) G) {N : ℕ}
    {x : stepByStepEx_E N} (hω : 0 ≤ x.2.2.2.2) (Δ : ℝ) {z₁ z₂ a b : ℝ} (h₁ : 0 ≤ z₁)
    (h₂ : 0 ≤ z₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * stepByStepEx_obj ρ G x Δ z₁ + b * stepByStepEx_obj ρ G x Δ z₂ ≤
      stepByStepEx_obj ρ G x Δ (a * z₁ + b * z₂) := by
  have hc := hconv.2 (mem_Ici.2 h₁) (mem_Ici.2 h₂) ha hb hab
  simp only [smul_eq_mul] at hc
  have hpos : 0 ≤ a * z₁ + b * z₂ := by positivity
  simp only [stepByStepEx_obj, stepByStepEx_Gc_eq G h₁, stepByStepEx_Gc_eq G h₂,
    stepByStepEx_Gc_eq G hpos]
  nlinarith [mul_le_mul_of_nonneg_left hc hω]

theorem stepByStepEx_continuous_obj {ρ : ℝ} {G : ℝ → ℝ} (hcont : ContinuousOn G (Ici 0)) {N : ℕ}
    (x : stepByStepEx_E N) (Δ : ℝ) : Continuous fun w => stepByStepEx_obj ρ G x Δ w := by
  unfold stepByStepEx_obj
  exact (continuous_id.mul continuous_const).sub
    (continuous_const.mul (stepByStepEx_continuous_Gc hcont))

theorem stepByStepEx_exists_max {ρ : ℝ} {G : ℝ → ℝ} (hcont : ContinuousOn G (Ici 0)) {N : ℕ}
    (x : stepByStepEx_E N) (Δ : ℝ) {Zb : ℝ} (hZb : 0 ≤ Zb) :
    ∃ z ∈ Icc 0 Zb, ∀ w ∈ Icc 0 Zb, stepByStepEx_obj ρ G x Δ w ≤ stepByStepEx_obj ρ G x Δ z := by
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hZb)
    (stepByStepEx_continuous_obj hcont x Δ).continuousOn
  exact ⟨z, hz, fun w hw => hmax hw⟩

theorem stepByStepEx_F_nonempty {lam ρ κ : ℝ} {G : ℝ → ℝ} (hcont : ContinuousOn G (Ici 0))
    {N : ℕ} {Zb lo hi : ℝ} (hZb : 0 ≤ Zb) (x : stepByStepEx_E N) :
    (stepByStepEx_F lam ρ κ G Zb lo hi x).Nonempty := by
  choose zs hzs using fun i : Fin (N + 1) =>
    stepByStepEx_exists_max (ρ := ρ) hcont x (stepByStepEx_d lam ρ κ x i) hZb
  obtain ⟨zm, hzm⟩ := stepByStepEx_exists_max (ρ := ρ) hcont x
    (stepByStepEx_v lam ρ κ x 0 - x.2.2.1) hZb
  exact ⟨(stepByStepEx_Tv lam ρ κ G x, zs, stepByStepEx_Tvm1 lam ρ κ G x, zm,
    max lo (min hi (stepByStepEx_ld lam κ G x))), rfl, hzs, rfl, hzm, rfl⟩

theorem stepByStepEx_F_convex {lam ρ κ : ℝ} {G : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) G) {N : ℕ}
    {Zb lo hi : ℝ} {x : stepByStepEx_E N} (hω : 0 ≤ x.2.2.2.2) :
    Convex ℝ (stepByStepEx_F lam ρ κ G Zb lo hi x) := by
  rintro y₁ ⟨h1v, h1z, h1vm, h1zm, h1ω⟩ y₂ ⟨h2v, h2z, h2vm, h2zm, h2ω⟩ a b ha hb hab
  have hopt : ∀ Δ (z₁ z₂ : ℝ), z₁ ∈ Icc 0 Zb → z₂ ∈ Icc 0 Zb →
      (∀ w ∈ Icc 0 Zb, stepByStepEx_obj ρ G x Δ w ≤ stepByStepEx_obj ρ G x Δ z₁) →
      (∀ w ∈ Icc 0 Zb, stepByStepEx_obj ρ G x Δ w ≤ stepByStepEx_obj ρ G x Δ z₂) →
      a * z₁ + b * z₂ ∈ Icc 0 Zb ∧ ∀ w ∈ Icc 0 Zb,
        stepByStepEx_obj ρ G x Δ w ≤ stepByStepEx_obj ρ G x Δ (a * z₁ + b * z₂) := by
    intro Δ z₁ z₂ hz₁ hz₂ hm₁ hm₂
    refine ⟨(convex_Icc 0 Zb) hz₁ hz₂ ha hb hab, fun w hw => ?_⟩
    have hc := stepByStepEx_obj_concave (ρ := ρ) hconv hω Δ hz₁.1 hz₂.1 ha hb hab
    have e1 := mul_le_mul_of_nonneg_left (hm₁ w hw) ha
    have e2 := mul_le_mul_of_nonneg_left (hm₂ w hw) hb
    have e3 : a * stepByStepEx_obj ρ G x Δ w + b * stepByStepEx_obj ρ G x Δ w =
        stepByStepEx_obj ρ G x Δ w := by rw [← add_mul, hab, one_mul]
    linarith
  refine ⟨?_, fun i => ?_, ?_, ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, h1v, h2v, ← add_smul, hab, one_smul]
  · simpa using hopt _ _ _ (h1z i).1 (h2z i).1 (h1z i).2 (h2z i).2
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul, h1vm, h2vm,
      ← add_mul, hab, one_mul]
  · simpa using hopt _ _ _ h1zm.1 h2zm.1 h1zm.2 h2zm.2
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, h1ω, h2ω, ← add_mul, hab, one_mul]

theorem stepByStepEx_continuous_obj_pair {ρ : ℝ} {G : ℝ → ℝ} (hcont : ContinuousOn G (Ici 0))
    {N : ℕ} {Δ : stepByStepEx_E N → ℝ} (hΔ : Continuous Δ)
    {w : stepByStepEx_E N × stepByStepEx_E N → ℝ} (hw : Continuous w) :
    Continuous fun p : stepByStepEx_E N × stepByStepEx_E N =>
      stepByStepEx_obj ρ G p.1 (Δ p.1) (w p) := by
  unfold stepByStepEx_obj
  exact (hw.mul ((hΔ.comp continuous_fst).min continuous_const)).sub
    (Continuous.mul (by fun_prop) ((stepByStepEx_continuous_Gc hcont).comp hw))

theorem stepByStepEx_F_subset {lam ρ κ : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 < κ)
    {G : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0) (hGnn : ∀ x, 0 ≤ x → 0 ≤ G x)
    {N : ℕ} {V Zb lo hi : ℝ} (hlo : 0 < lo) (hlohi : lo ≤ hi) (hZb : 0 ≤ Zb)
    (hV : 1 + hi * G Zb ≤ ρ * V) {x : stepByStepEx_E N} (hx : x ∈ stepByStepEx_K N V Zb lo hi) :
    stepByStepEx_F lam ρ κ G Zb lo hi x ⊆ stepByStepEx_K N V Zb lo hi := by
  rintro y ⟨hyv, hyz, hyvm, hyzm, hyω⟩
  have hxK := stepByStepEx_mem_K.1 hx
  have hω := hxK.2.2.2.2
  have hGZb : 0 ≤ G Zb := hGnn Zb hZb
  have hV1 : 1 ≤ ρ * V := by nlinarith [mul_nonneg (hlo.le.trans hlohi) hGZb]
  have hV0 : 0 ≤ V := by nlinarith
  have hvm := fun n => stepByStepEx_v_mem (κ := κ) hlam hρ hκ hx hV1 n
  have hc := stepByStepEx_c_pos hκ x
  -- the cost terms `ωG(z)` lie in `[0, hi G(Z̄)]`
  have hcost : ∀ w ∈ Icc 0 Zb, 0 ≤ x.2.2.2.2 * stepByStepEx_Gc G w ∧
      x.2.2.2.2 * stepByStepEx_Gc G w ≤ hi * G Zb := by
    intro w hw
    rw [stepByStepEx_Gc_eq G hw.1]
    exact ⟨mul_nonneg (hlo.le.trans hω.1) (hGnn w hw.1),
      mul_le_mul hω.2 (stepByStepEx_G_le hconv hG0 hGnn hw) (hGnn w hw.1)
        (hlo.le.trans hlohi)⟩
  refine stepByStepEx_mem_K.2 ⟨fun i => ?_, fun i => (hyz i).1, ?_, hyzm.1, ?_⟩
  · rw [hyv]
    unfold stepByStepEx_Tv
    have hz := stepByStepEx_z_le hx hZb i.val
    have hz0 := stepByStepEx_z_le hx hZb 0
    split_ifs with h0
    · obtain ⟨k1, k2⟩ := hcost _ hz0
      have e1 := mul_le_mul_of_nonneg_left (hvm 1).2 hz0.1
      have e2 := mul_le_mul_of_nonneg_left (hvm 1).1 hz0.1
      have e3 := mul_le_mul_of_nonneg_left hxK.2.2.1.2 hz0.1
      have e4 := mul_le_mul_of_nonneg_left hxK.2.2.1.1 hz0.1
      exact stepByStepEx_div_mem (by linarith [hz0.1]) (by nlinarith) (by nlinarith)
    · obtain ⟨k1, k2⟩ := hcost _ hz
      have hp0 := stepByStep_profit_nonneg hlam.le i.val
      have hp1 := stepByStep_profit_le_one (by linarith : (0 : ℝ) < lam) i.val
      have e1 := mul_le_mul_of_nonneg_left (hvm (i.val + 1)).2 hz.1
      have e2 := mul_le_mul_of_nonneg_left (hvm (i.val + 1)).1 hz.1
      have e3 := mul_le_mul_of_nonneg_left (hvm 0).2 hc.le
      have e4 := mul_le_mul_of_nonneg_left (hvm 0).1 hc.le
      exact stepByStepEx_div_mem (by linarith [hz.1]) (by nlinarith) (by nlinarith)
  · rw [hyvm]
    unfold stepByStepEx_Tvm1
    obtain ⟨k1, k2⟩ := hcost _ hxK.2.2.2.1
    have e3 := mul_le_mul_of_nonneg_left (hvm 0).2 hc.le
    have e4 := mul_le_mul_of_nonneg_left (hvm 0).1 hc.le
    exact stepByStepEx_div_mem (by linarith) (by nlinarith) (by nlinarith)
  · rw [hyω]
    exact ⟨le_max_left _ _, max_le hlohi (min_le_left _ _)⟩

theorem stepByStepEx_isClosed_graph (lam : ℝ) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) {G : ℝ → ℝ}
    (hcont : ContinuousOn G (Ici 0)) (N : ℕ) (V Zb lo hi : ℝ) :
    IsClosed (LeanEconomics.FixedPoint.graphOn (stepByStepEx_K N V Zb lo hi)
      (stepByStepEx_F lam ρ κ G Zb lo hi)) := by
  have e : LeanEconomics.FixedPoint.graphOn (stepByStepEx_K N V Zb lo hi)
      (stepByStepEx_F lam ρ κ G Zb lo hi) =
      {p : stepByStepEx_E N × stepByStepEx_E N | p.1 ∈ stepByStepEx_K N V Zb lo hi} ∩
      ({p | p.2.1 = stepByStepEx_Tv lam ρ κ G p.1} ∩
      ({p | ∀ i : Fin (N + 1), p.2.2.1 i ∈ Icc 0 Zb ∧ ∀ w ∈ Icc 0 Zb,
        stepByStepEx_obj ρ G p.1 (stepByStepEx_d lam ρ κ p.1 i) w ≤
          stepByStepEx_obj ρ G p.1 (stepByStepEx_d lam ρ κ p.1 i) (p.2.2.1 i)} ∩
      ({p | p.2.2.2.1 = stepByStepEx_Tvm1 lam ρ κ G p.1} ∩
      ({p | p.2.2.2.2.1 ∈ Icc 0 Zb ∧ ∀ w ∈ Icc 0 Zb,
        stepByStepEx_obj ρ G p.1 (stepByStepEx_v lam ρ κ p.1 0 - p.1.2.2.1) w ≤
          stepByStepEx_obj ρ G p.1 (stepByStepEx_v lam ρ κ p.1 0 - p.1.2.2.1) p.2.2.2.2.1} ∩
      {p | p.2.2.2.2.2 = max lo (min hi (stepByStepEx_ld lam κ G p.1))})))) := rfl
  have hd := stepByStepEx_continuous_d lam hρ hκ N
  have hvm : Continuous fun x : stepByStepEx_E N => stepByStepEx_v lam ρ κ x 0 - x.2.2.1 :=
    (stepByStepEx_continuous_v lam hρ hκ N 0).sub (by fun_prop)
  rw [e]
  refine ((stepByStepEx_isClosed_K N V Zb lo hi).preimage continuous_fst).inter
    ((isClosed_eq (by fun_prop) ((stepByStepEx_continuous_Tv lam hρ hκ hcont N).comp
      continuous_fst)).inter (IsClosed.inter ?_ ((isClosed_eq (by fun_prop)
      ((stepByStepEx_continuous_Tvm1 lam hρ hκ hcont N).comp continuous_fst)).inter
      (IsClosed.inter ?_ (isClosed_eq (by fun_prop) ((continuous_const.max (continuous_const.min
        (stepByStepEx_continuous_ld lam hκ hcont N))).comp continuous_fst))))))
  · rw [Set.ofPred_forall]
    refine isClosed_iInter fun i => ?_
    rw [Set.ofPred_and]
    refine (isClosed_Icc.preimage (by fun_prop)).inter ?_
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun w => ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le
      (stepByStepEx_continuous_obj_pair hcont (hd i) continuous_const)
      (stepByStepEx_continuous_obj_pair hcont (hd i) (by fun_prop))
  · rw [Set.ofPred_and]
    refine (isClosed_Icc.preimage (by fun_prop)).inter ?_
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun w => ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le
      (stepByStepEx_continuous_obj_pair hcont hvm continuous_const)
      (stepByStepEx_continuous_obj_pair hcont hvm (by fun_prop))

/-! ### Optimality over `[0, ∞)` and the stationary distribution -/

/-- A maximiser of `wΔ − ωG(w)` over `[0, Z̄]` maximises it over `[0, ∞)` when `Δ ≤ 1/ρ`,
`ω ≥ lo` and `Z̄/ρ < lo·G(Z̄)` (so the maximiser is interior), by convexity of `G`. -/
theorem stepByStepEx_isMax_extend {G : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0)
    (hGnn : ∀ x, 0 ≤ x → 0 ≤ G x) {ρ ω lo Zb Δ z : ℝ} (hρ : 0 < ρ) (hlo : 0 < lo) (hω : lo ≤ ω)
    (hZbG : Zb < ρ * lo * G Zb) (hΔ : Δ ≤ 1 / ρ) (hz : z ∈ Icc 0 Zb)
    (hmax : ∀ w ∈ Icc 0 Zb, w * Δ - ω * G w ≤ z * Δ - ω * G z) :
    ∀ w, 0 ≤ w → w * Δ - ω * G w ≤ z * Δ - ω * G z := by
  intro w hw
  have hZb0 : 0 ≤ Zb := le_trans hz.1 hz.2
  by_cases hwZ : w ≤ Zb
  · exact hmax w ⟨hw, hwZ⟩
  push Not at hwZ
  have hF0 := hmax 0 ⟨le_rfl, hZb0⟩
  simp only [zero_mul, hG0, mul_zero, sub_zero] at hF0
  have hGZ := hGnn Zb hZb0
  have hFZ : Zb * Δ - ω * G Zb < 0 := by
    have h1 : Zb * Δ ≤ Zb * (1 / ρ) := mul_le_mul_of_nonneg_left hΔ hZb0
    have h2 : Zb * (1 / ρ) < lo * G Zb := by
      rw [mul_one_div, div_lt_iff₀ hρ]; linarith
    have h3 : lo * G Zb ≤ ω * G Zb := mul_le_mul_of_nonneg_right hω hGZ
    linarith
  have hzZ : z < Zb := by
    rcases eq_or_lt_of_le hz.2 with h | h
    · rw [h] at hF0; linarith
    · exact h
  by_contra hgt
  push Not at hgt
  have hwz : 0 < w - z := by linarith
  set a := (w - Zb) / (w - z) with ha
  set b := (Zb - z) / (w - z) with hb
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hwz.le
  have hb0 : 0 < b := div_pos (by linarith) hwz
  have hab : a + b = 1 := by rw [ha, hb, ← add_div]; field_simp; ring
  have hcomb : a * z + b * w = Zb := by
    rw [ha, hb]; field_simp; ring
  have hc := hconv.2 (mem_Ici.2 hz.1) (mem_Ici.2 hw) ha0 hb0.le hab
  simp only [smul_eq_mul, hcomb] at hc
  have hωnn : 0 ≤ ω := hlo.le.trans hω
  have hZmax := hmax Zb ⟨hZb0, le_rfl⟩
  have key : a * (z * Δ - ω * G z) + b * (w * Δ - ω * G w) ≤ Zb * Δ - ω * G Zb := by
    have e2 : a * (z * Δ - ω * G z) + b * (w * Δ - ω * G w) =
        (a * z + b * w) * Δ - ω * (a * G z + b * G w) := by ring
    rw [e2, hcomb]
    nlinarith [mul_le_mul_of_nonneg_left hc hωnn]
  have hstrict := mul_lt_mul_of_pos_left hgt hb0
  have e : a * (z * Δ - ω * G z) + b * (z * Δ - ω * G z) = z * Δ - ω * G z := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- The explicit stationary distribution `μₙ = mₙ / ∑ m` (the existence half of
`stepByStep_stationaryDist_existsUnique`). -/
theorem stepByStepEx_stationary {κ zm1 : ℝ} {z : ℕ → ℝ} {N : ℕ} (hc : 0 < zm1 + κ)
    (hz : ∀ n, 0 ≤ z n) (hN : 1 ≤ N) (hzN : z N = 0) :
    stepByStep_IsStationaryDist κ zm1 z N (fun n => stepByStep_unnormDist (zm1 + κ) z n /
      ∑ k ∈ range (N + 1), stepByStep_unnormDist (zm1 + κ) z k) := by
  set c := zm1 + κ with hcdef
  set m := stepByStep_unnormDist c z with hmdef
  have hm0 : m 0 = 1 := rfl
  have hm1 : m 1 = 2 * z 0 / (z 1 + c) := rfl
  have hm2 : ∀ n, m (n + 2) = z (n + 1) * m (n + 1) / (z (n + 2) + c) := fun _ => rfl
  have hmnn := stepByStep_unnormDist_nonneg hc hz
  have hden : ∀ n, 0 < z n + c := fun n => add_pos_of_nonneg_of_pos (hz n) hc
  have hsupp : ∀ n, N < n → m n = 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
      rw [hm2, hzN, zero_mul, zero_div]
    | succ n hn ih =>
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [hm2, ih, mul_zero, zero_div]
  set S := ∑ n ∈ range (N + 1), m n with hSdef
  have hS : 0 < S := by
    have := Finset.single_le_sum (fun n _ => hmnn n) (Finset.mem_range.2 (Nat.succ_pos N))
    rw [← hSdef] at this
    linarith
  refine ⟨fun n => div_nonneg (hmnn n) hS.le, fun n hn => ?_, ?_, ?_, ?_⟩
  · simp [hsupp n hn]
  · rw [← Finset.sum_div, ← hSdef, div_self hS.ne']
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only
    rw [show k + 1 + 1 = k + 2 from rfl, hm2]
    have hd := hden (k + 2)
    field_simp
    ring
  · simp only
    rw [hm1, hm0]
    have hd := hden 1
    field_simp
    ring

/-! ### At a fixed point: the Bellman equations -/

theorem stepByStepEx_v_fin (lam ρ κ : ℝ) {N : ℕ} (x : stepByStepEx_E N) {n : ℕ} (h : n < N + 1) :
    stepByStepEx_v lam ρ κ x n = x.1 ⟨n, h⟩ := by
  simp [stepByStepEx_v, h]

/-- At a fixed point the Bellman equations (14.94)–(14.96) hold, multiplied out. -/
theorem stepByStepEx_fix_eqs {lam ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) {G : ℝ → ℝ} {N : ℕ}
    {V Zb lo hi : ℝ} {x : stepByStepEx_E N} (hx : x ∈ stepByStepEx_K N V Zb lo hi)
    (hfix : x ∈ stepByStepEx_F lam ρ κ G Zb lo hi x) :
    (ρ + 2 * stepByStepEx_z x 0) * stepByStepEx_v lam ρ κ x 0 =
      -(x.2.2.2.2 * G (stepByStepEx_z x 0)) +
        stepByStepEx_z x 0 * stepByStepEx_v lam ρ κ x 1 + stepByStepEx_z x 0 * x.2.2.1 ∧
    (∀ n, 1 ≤ n → n < N + 1 →
      (ρ + stepByStepEx_z x n + (x.2.2.2.1 + κ)) * stepByStepEx_v lam ρ κ x n =
        stepByStep_profit lam n - x.2.2.2.2 * G (stepByStepEx_z x n) +
          stepByStepEx_z x n * stepByStepEx_v lam ρ κ x (n + 1) +
          (x.2.2.2.1 + κ) * stepByStepEx_v lam ρ κ x 0) ∧
    (∀ n, N + 1 ≤ n → (ρ + (x.2.2.2.1 + κ)) * stepByStepEx_v lam ρ κ x n =
        stepByStep_profit lam n + (x.2.2.2.1 + κ) * stepByStepEx_v lam ρ κ x 0 ∧
      stepByStepEx_z x n = 0) ∧
    (ρ + (x.2.2.2.1 + κ)) * x.2.2.1 =
      -(x.2.2.2.2 * G x.2.2.2.1) + (x.2.2.2.1 + κ) * stepByStepEx_v lam ρ κ x 0 := by
  have hxK := stepByStepEx_mem_K.1 hx
  have hc := stepByStepEx_c_eq (κ := κ) hx
  have hcpos := stepByStepEx_c_pos hκ x
  rw [hc] at hcpos
  have hzn := stepByStepEx_z_nonneg x
  have hTv : ∀ n (h : n < N + 1), stepByStepEx_v lam ρ κ x n =
      stepByStepEx_Tv lam ρ κ G x ⟨n, h⟩ := fun n h => by
    rw [stepByStepEx_v_fin lam ρ κ x h, hfix.1]
  refine ⟨?_, fun n hn1 hn => ?_, fun n hn => ?_, ?_⟩
  · have h := hTv 0 (Nat.succ_pos N)
    simp only [stepByStepEx_Tv, ite_true, stepByStepEx_Gc_eq G (hzn 0)] at h
    rw [h, mul_div_cancel₀]
    have := hzn 0; positivity
  · have h := hTv n hn
    have hn0 : n ≠ 0 := by omega
    simp only [stepByStepEx_Tv, hn0, ite_false, stepByStepEx_Gc_eq G (hzn n), hc] at h
    rw [h, mul_div_cancel₀]
    have := hzn n; positivity
  · have hnot : ¬ n < N + 1 := by omega
    refine ⟨?_, by simp [stepByStepEx_z, hnot]⟩
    have h0 : 0 < N + 1 := Nat.succ_pos N
    simp only [stepByStepEx_v, hnot, dite_false, hc, h0, dite_true]
    rw [mul_div_cancel₀ _ (by positivity)]
    rfl
  · have h := hfix.2.2.1
    simp only [stepByStepEx_Tvm1, stepByStepEx_Gc_eq G hxK.2.2.2.1.1, hc] at h
    rw [h, mul_div_cancel₀]
    positivity

/-- At a fixed point the policies maximise the clipped objectives over `[0, Z̄]`. -/
theorem stepByStepEx_fix_opt {lam ρ κ : ℝ} {G : ℝ → ℝ} {N : ℕ} {V Zb lo hi : ℝ}
    {x : stepByStepEx_E N} (hx : x ∈ stepByStepEx_K N V Zb lo hi)
    (hfix : x ∈ stepByStepEx_F lam ρ κ G Zb lo hi x) :
    (∀ n, n < N + 1 → ∀ w ∈ Icc 0 Zb,
      w * min (stepByStepEx_d lam ρ κ x n) (1 / ρ) - x.2.2.2.2 * G w ≤
        stepByStepEx_z x n * min (stepByStepEx_d lam ρ κ x n) (1 / ρ) -
          x.2.2.2.2 * G (stepByStepEx_z x n)) ∧
    ∀ w ∈ Icc 0 Zb, w * min (stepByStepEx_v lam ρ κ x 0 - x.2.2.1) (1 / ρ) - x.2.2.2.2 * G w ≤
      x.2.2.2.1 * min (stepByStepEx_v lam ρ κ x 0 - x.2.2.1) (1 / ρ) -
        x.2.2.2.2 * G x.2.2.2.1 := by
  have hxK := stepByStepEx_mem_K.1 hx
  refine ⟨fun n hn w hw => ?_, fun w hw => ?_⟩
  · have h := (hfix.2.1 ⟨n, hn⟩).2 w hw
    rw [← stepByStepEx_z_eq hx hn] at h
    simpa only [stepByStepEx_obj, stepByStepEx_Gc_eq G hw.1,
      stepByStepEx_Gc_eq G (stepByStepEx_z_nonneg x n)] using h
  · have h := hfix.2.2.2.1.2 w hw
    simpa only [stepByStepEx_obj, stepByStepEx_Gc_eq G hw.1,
      stepByStepEx_Gc_eq G hxK.2.2.2.1.1] using h

/-- At a fixed point all values lie in `[0, 1/ρ]` (Proposition 14.11's bounds). -/
theorem stepByStepEx_values_bounds {lam ρ κ : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 < κ)
    {G : ℝ → ℝ} (hG0 : G 0 = 0) (hGnn : ∀ x, 0 ≤ x → 0 ≤ G x) {N : ℕ} {V Zb lo hi : ℝ}
    (hlo : 0 < lo) {x : stepByStepEx_E N} (hx : x ∈ stepByStepEx_K N V Zb lo hi)
    (hfix : x ∈ stepByStepEx_F lam ρ κ G Zb lo hi x) :
    (∀ n, 0 ≤ stepByStepEx_v lam ρ κ x n ∧ stepByStepEx_v lam ρ κ x n ≤ 1 / ρ) ∧
      0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 1 / ρ := by
  have hxK := stepByStepEx_mem_K.1 hx
  obtain ⟨E0, En, Et, Em1⟩ := stepByStepEx_fix_eqs (lam := lam) hρ hκ hx hfix
  obtain ⟨O, Om⟩ := stepByStepEx_fix_opt hx hfix
  have hZb : 0 ≤ Zb := le_trans hxK.2.2.2.1.1 hxK.2.2.2.1.2
  have hω : 0 < x.2.2.2.2 := lt_of_lt_of_le hlo hxK.2.2.2.2.1
  have hzm := hxK.2.2.2.1.1
  have hzn := stepByStepEx_z_nonneg x
  have hcost : ∀ w, 0 ≤ w → 0 ≤ x.2.2.2.2 * G w := fun w hw => mul_nonneg hω.le (hGnn w hw)
  set v := stepByStepEx_v lam ρ κ x with hvdef
  set z := stepByStepEx_z x with hzdef
  set vm1 := x.2.2.1
  set zm1 := x.2.2.2.1
  set ω := x.2.2.2.2
  -- the R&D surplus is nonnegative (`z = 0` is feasible)
  have hQ : ∀ n, n < N + 1 → 0 ≤ z n * (v (n + 1) - v n) - ω * G (z n) := by
    intro n hn
    have h := O n hn 0 ⟨le_rfl, hZb⟩
    simp only [zero_mul, hG0, mul_zero, sub_zero] at h
    have := mul_le_mul_of_nonneg_left (min_le_left (stepByStepEx_d lam ρ κ x n) (1 / ρ)) (hzn n)
    simp only [stepByStepEx_d] at h this
    linarith
  have hQm : 0 ≤ zm1 * (v 0 - vm1) - ω * G zm1 := by
    have h := Om 0 ⟨le_rfl, hZb⟩
    simp only [zero_mul, hG0, mul_zero, sub_zero] at h
    have := mul_le_mul_of_nonneg_left (min_le_left (v 0 - vm1) (1 / ρ)) hzm
    linarith
  have hQ0 := hQ 0 (Nat.succ_pos N)
  have hp := stepByStep_profit_nonneg hlam.le
  have hp1 := stepByStep_profit_le_one (by linarith : (0 : ℝ) < lam)
  -- lower bounds
  have hv0 : 0 ≤ v 0 := by
    by_contra hneg
    push Not at hneg
    rcases le_or_gt (v 0) vm1 with h | h
    · have := mul_nonneg (hzn 0) (sub_nonneg.2 h)
      nlinarith
    · nlinarith
  have hvm0 : 0 ≤ vm1 := by
    by_contra hneg
    push Not at hneg
    nlinarith
  have hvn0 : ∀ n, 0 ≤ v n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · exact hv0
    by_cases hn : n < N + 1
    · have e := En n hn1 hn
      have q := hQ n hn
      by_contra hneg
      push Not at hneg
      have := mul_nonneg (add_pos_of_nonneg_of_pos hzm hκ).le hv0
      nlinarith [hp n]
    · have e := (Et n (by omega)).1
      by_contra hneg
      push Not at hneg
      have := mul_nonneg (add_pos_of_nonneg_of_pos hzm hκ).le hv0
      nlinarith [hp n]
  -- upper bounds, at the largest value
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => x.1 i)
    Finset.univ_nonempty
  set U := max (x.1 i0) vm1 with hU
  have hUρ : U ≤ 1 / ρ := by
    by_contra hgt
    push Not at hgt
    have hρU : 1 < ρ * U := by rwa [div_lt_iff₀' hρ] at hgt
    have hU0 : 0 < U := lt_trans (by positivity) hgt
    have hc : 0 < zm1 + κ := add_pos_of_nonneg_of_pos hzm hκ
    have hvU : ∀ n, v n ≤ U := by
      intro n
      by_cases hn : n < N + 1
      · rw [hvdef, stepByStepEx_v_fin lam ρ κ x hn]
        exact le_trans (hi0 _ (Finset.mem_univ _)) (le_max_left _ _)
      · have e := (Et n (by omega)).1
        have h0 : v 0 ≤ U := by
          rw [hvdef, stepByStepEx_v_fin lam ρ κ x (Nat.succ_pos N)]
          exact le_trans (hi0 _ (Finset.mem_univ _)) (le_max_left _ _)
        have := mul_le_mul_of_nonneg_left h0 hc.le
        by_contra hgt'
        push Not at hgt'
        have := mul_lt_mul_of_pos_left hgt' (by linarith : 0 < ρ + (zm1 + κ))
        nlinarith [hp1 n]
    have hvmU : vm1 ≤ U := le_max_right _ _
    rcases le_total vm1 (x.1 i0) with h | h
    · have hUi : U = v i0.val := by
        rw [hU, max_eq_left h, hvdef, stepByStepEx_v_fin lam ρ κ x i0.2]
      by_cases hi : i0.val = 0
      · rw [hi] at hUi
        have e1 := mul_le_mul_of_nonneg_left (hvU 1) (hzn 0)
        have e2 := mul_le_mul_of_nonneg_left hvmU (hzn 0)
        have := hcost _ (hzn 0)
        rw [← hUi] at E0
        nlinarith
      · have e := En i0.val (by omega) i0.2
        have e1 := mul_le_mul_of_nonneg_left (hvU (i0.val + 1)) (hzn i0.val)
        have e2 := mul_le_mul_of_nonneg_left (hvU 0) hc.le
        have := hcost _ (hzn i0.val)
        rw [← hUi] at e
        nlinarith [hp1 i0.val]
    · have hUm : U = vm1 := by rw [hU, max_eq_right h]
      have e2 := mul_le_mul_of_nonneg_left (hvU 0) hc.le
      have := hcost _ hzm
      rw [← hUm] at Em1
      nlinarith
  refine ⟨fun n => ⟨hvn0 n, ?_⟩, hvm0, le_trans (le_max_right _ _) hUρ⟩
  by_cases hn : n < N + 1
  · rw [hvdef, stepByStepEx_v_fin lam ρ κ x hn]
    exact le_trans (hi0 _ (Finset.mem_univ _)) (le_trans (le_max_left _ _) hUρ)
  · have e := (Et n (by omega)).1
    have h0 : v 0 ≤ 1 / ρ := by
      rw [hvdef, stepByStepEx_v_fin lam ρ κ x (Nat.succ_pos N)]
      exact le_trans (hi0 _ (Finset.mem_univ _)) (le_trans (le_max_left _ _) hUρ)
    have hc : 0 < zm1 + κ := add_pos_of_nonneg_of_pos hzm hκ
    have h2 := mul_le_mul_of_nonneg_left h0 hc.le
    have h3 : (ρ + (zm1 + κ)) * (1 / ρ) = 1 + (zm1 + κ) * (1 / ρ) := by field_simp
    have h4 : (ρ + (zm1 + κ)) * v n ≤ (ρ + (zm1 + κ)) * (1 / ρ) := by
      rw [e, h3]; linarith [hp1 n]
    exact le_of_mul_le_mul_left h4 (by linarith)

/-- The labour demand of the neck-and-neck industries exceeds supply at low labour shares:
with `μ₀ = c/(c + 2z₀)` (corrected (14.102)), `ω ≤ lo = κ/(2(κ + 2A))` and `G(z) ≥ (1 + 1/κ)z`
beyond `A ≥ 1`, `μ₀(1 + 2ωG(z₀)) > ω`. -/
theorem stepByStepEx_mu0_bound {κ c μ0 z0 ω lo A Gz : ℝ} (hκ : 0 < κ) (hc : κ ≤ c)
    (hμ0 : 0 ≤ μ0) (hμ1 : μ0 ≤ 1) (h102 : 2 * z0 * μ0 = (1 - μ0) * c)
    (hω : 0 < ω) (hωl : ω ≤ lo) (hloA : lo = κ / (2 * (κ + 2 * A))) (hA1 : 1 ≤ A)
    (hGz : 0 ≤ Gz) (hAG : A < z0 → (1 + 1 / κ) * z0 ≤ Gz) :
    ω < μ0 * (1 + ω * (2 * Gz)) := by
  have hkey : κ ≤ μ0 * (κ + 2 * z0) := by
    have := mul_nonneg (sub_nonneg.2 hμ1) (sub_nonneg.2 hc)
    nlinarith
  have hμpos : 0 < μ0 := by
    rcases eq_or_lt_of_le hμ0 with h | h
    · rw [← h] at hkey; linarith
    · exact h
  have hextra : 0 ≤ μ0 * (ω * (2 * Gz)) := by positivity
  rcases le_or_gt z0 A with hzA | hzA
  · have h1 : κ ≤ μ0 * (κ + 2 * A) := by
      have := mul_le_mul_of_nonneg_left (by linarith : κ + 2 * z0 ≤ κ + 2 * A) hμ0
      linarith
    have h2 : 2 * lo ≤ μ0 := by
      rw [hloA, show 2 * (κ / (2 * (κ + 2 * A))) = κ / (κ + 2 * A) by field_simp,
        div_le_iff₀ (by linarith)]
      linarith
    have : lo < 2 * lo := by
      rw [hloA]; have : 0 < κ / (2 * (κ + 2 * A)) := by positivity
      linarith
    nlinarith
  · have hG := hAG hzA
    have h1 : μ0 * (2 * ((1 + 1 / κ) * z0)) ≤ μ0 * (2 * Gz) :=
      mul_le_mul_of_nonneg_left (by linarith) hμ0
    have h2 : κ * (μ0 * (2 * ((1 + 1 / κ) * z0))) = μ0 * (2 * κ * z0 + 2 * z0) := by
      field_simp
    have h3 : μ0 * (κ + 2 * z0) < μ0 * (2 * κ * z0 + 2 * z0) :=
      mul_lt_mul_of_pos_left (by nlinarith) hμpos
    have h4 : κ * 1 < κ * (μ0 * (2 * Gz)) := by
      have := mul_le_mul_of_nonneg_left h1 hκ.le
      linarith
    have h5 : 1 < μ0 * (2 * Gz) := lt_of_mul_lt_mul_left h4 hκ.le
    have h6 := mul_lt_mul_of_pos_left h5 hω
    nlinarith

/-! ### At a fixed point: a steady-state equilibrium -/

/-- **A fixed point is a steady-state equilibrium** (`definition_14_1`), given the choice of the
constants: `lo = κ/(2(κ + 2A))` with `G(z) ≥ (1 + 1/κ)z` beyond `A ≥ 1`, `Z̄/ρ < lo·G(Z̄)`,
`lam^{−(N+1)} < loγρ` and `hi > 1 + 2Z̄/ρ`. -/
theorem stepByStepEx_fix_eqm {lam ρ κ γ : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 < κ)
    {G : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0) (hγ : 0 < γ)
    (hGγ : ∀ x, 0 ≤ x → γ * x ≤ G x) {N : ℕ} {V Zb lo hi A : ℝ} (hlo : 0 < lo)
    (hZbG : Zb < ρ * lo * G Zb) (hN : (lam⁻¹) ^ (N + 1) < lo * γ * ρ)
    (hhi : 1 + 2 * Zb / ρ < hi) (hloA : lo = κ / (2 * (κ + 2 * A))) (hA1 : 1 ≤ A)
    (hAG : ∀ z, A < z → (1 + 1 / κ) * z ≤ G z) {x : stepByStepEx_E N}
    (hx : x ∈ stepByStepEx_K N V Zb lo hi) (hfix : x ∈ stepByStepEx_F lam ρ κ G Zb lo hi x) :
    definition_14_1 lam ρ κ G (N + 1) (stepByStepEx_mu κ x) (stepByStepEx_v lam ρ κ x) x.2.2.1
      (stepByStepEx_z x) x.2.2.2.1 x.2.2.2.2
      (stepByStep_growthRate lam (stepByStepEx_z x) (N + 1) (stepByStepEx_mu κ x)) := by
  have hGnn : ∀ x, 0 ≤ x → 0 ≤ G x := fun x hx => le_trans (mul_nonneg hγ.le hx) (hGγ x hx)
  have hxK := stepByStepEx_mem_K.1 hx
  obtain ⟨E0, En, Et, Em1⟩ := stepByStepEx_fix_eqs (lam := lam) hρ hκ hx hfix
  obtain ⟨O, Om⟩ := stepByStepEx_fix_opt hx hfix
  obtain ⟨hvb, hvm0, hvm1⟩ := stepByStepEx_values_bounds hlam hρ hκ hG0 hGnn hlo hx hfix
  have hZb0 : 0 ≤ Zb := le_trans hxK.2.2.2.1.1 hxK.2.2.2.1.2
  have hωlo := hxK.2.2.2.2.1
  have hω : 0 < x.2.2.2.2 := lt_of_lt_of_le hlo hωlo
  have hzm := hxK.2.2.2.1
  have hzn := stepByStepEx_z_nonneg x
  have hzZ := stepByStepEx_z_le hx hZb0
  have hc := stepByStepEx_c_eq (κ := κ) hx
  have hcpos : 0 < x.2.2.2.1 + κ := add_pos_of_nonneg_of_pos hzm.1 hκ
  set v := stepByStepEx_v lam ρ κ x with hvdef
  set z := stepByStepEx_z x with hzdef
  set vm1 := x.2.2.1 with hvm1def
  set zm1 := x.2.2.2.1 with hzm1def
  set ω := x.2.2.2.2 with hωdef
  set c := zm1 + κ with hcdef
  -- the clipping is inactive and the policies are optimal over `[0, ∞)`
  have hd : ∀ n, v (n + 1) - v n ≤ 1 / ρ := fun n => by linarith [(hvb (n + 1)).2, (hvb n).1]
  have hdm : v 0 - vm1 ≤ 1 / ρ := by linarith [(hvb 0).2]
  have hopt : ∀ n, n < N + 1 → ∀ w, 0 ≤ w →
      w * (v (n + 1) - v n) - ω * G w ≤ z n * (v (n + 1) - v n) - ω * G (z n) := by
    intro n hn
    refine stepByStepEx_isMax_extend hconv hG0 hGnn hρ hlo hωlo hZbG (hd n) (hzZ n)
      fun w hw => ?_
    have h := O n hn w hw
    have hmin : min (stepByStepEx_d lam ρ κ x n) (1 / ρ) = v (n + 1) - v n := min_eq_left (hd n)
    rw [hmin] at h
    exact h
  have hoptm : ∀ w, 0 ≤ w → w * (v 0 - vm1) - ω * G w ≤ zm1 * (v 0 - vm1) - ω * G zm1 := by
    refine stepByStepEx_isMax_extend hconv hG0 hGnn hρ hlo hωlo hZbG hdm hzm fun w hw => ?_
    have h := Om w hw
    have hmin : min (v 0 - vm1) (1 / ρ) = v 0 - vm1 := min_eq_left hdm
    rw [hmin] at h
    exact h
  -- the tail: no R&D is optimal
  have htail : ∀ n, N + 1 ≤ n → ∀ w, 0 ≤ w → w * (v (n + 1) - v n) ≤ ω * G w := by
    intro n hn w hw
    have e1 := (Et n hn).1
    have e2 := (Et (n + 1) (by omega)).1
    have hps := stepByStep_profit_succ lam n
    have hinv : (lam ^ n)⁻¹ ≤ (lam⁻¹) ^ (N + 1) := by
      rw [← inv_pow]
      exact pow_le_pow_of_le_one (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ hlam.le) hn
    have hl1 : 0 ≤ 1 - lam⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hlam.le)
    have hl2 : 1 - lam⁻¹ ≤ 1 := by have := inv_nonneg.2 (by linarith : (0 : ℝ) ≤ lam); linarith
    have hpow : 0 ≤ (lam ^ n)⁻¹ := inv_nonneg.2 (pow_nonneg (by linarith) n)
    have hdiff : (ρ + c) * (v (n + 1) - v n) ≤ (lam ^ n)⁻¹ := by
      have : (ρ + c) * (v (n + 1) - v n) = (lam ^ n)⁻¹ * (1 - lam⁻¹) := by
        rw [← hps]; linear_combination e2 - e1
      rw [this]; exact mul_le_of_le_one_right hpow hl2
    have hlt : v (n + 1) - v n < ω * γ := by
      have h1 : lo * γ * ρ ≤ ω * γ * ρ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hωlo hγ.le) hρ.le
      have h1' : ω * γ * ρ ≤ ω * γ * (ρ + c) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hω.le hγ.le)
      have e3 : ω * γ * (ρ + c) = (ρ + c) * (ω * γ) := by ring
      have h2 : (ρ + c) * (v (n + 1) - v n) < (ρ + c) * (ω * γ) := by linarith
      exact lt_of_mul_lt_mul_left h2 (by linarith)
    have h3 := mul_le_mul_of_nonneg_left hlt.le hw
    have h4 := mul_le_mul_of_nonneg_left (hGγ w hw) hω.le
    have e4 : w * (ω * γ) = ω * (γ * w) := by ring
    linarith
  -- the stationary distribution
  have hmu : stepByStepEx_mu κ x = fun n => stepByStep_unnormDist (zm1 + κ) z n /
      ∑ k ∈ range (N + 1 + 1), stepByStep_unnormDist (zm1 + κ) z k := by
    funext n; simp only [stepByStepEx_mu, stepByStepEx_m, hc]; rfl
  have hμ : stepByStep_IsStationaryDist κ zm1 z (N + 1) (stepByStepEx_mu κ x) := by
    rw [hmu]
    exact stepByStepEx_stationary hcpos hzn (by omega) (Et (N + 1) le_rfl).2
  set μ := stepByStepEx_mu κ x with hμdef
  -- labour market
  have hrdeq : ∀ n, stepByStep_rdLabour (stepByStepEx_Gc G) z zm1 n =
      stepByStep_rdLabour G z zm1 n := by
    intro n
    unfold stepByStep_rdLabour
    split_ifs
    · rw [stepByStepEx_Gc_eq G (hzn 0)]
    · rw [stepByStepEx_Gc_eq G (hzn n), stepByStepEx_Gc_eq G hzm.1]
  have hωG : ∀ n, ω * G (z n) ≤ Zb / ρ := by
    intro n
    by_cases hn : n < N + 1
    · have h := O n hn 0 ⟨le_rfl, hZb0⟩
      simp only [zero_mul, hG0, mul_zero, sub_zero] at h
      have h1 := mul_le_mul_of_nonneg_left (min_le_right (stepByStepEx_d lam ρ κ x n) (1 / ρ))
        (hzn n)
      have h2 := mul_le_mul_of_nonneg_right (hzZ n).2 (by positivity : (0 : ℝ) ≤ 1 / ρ)
      rw [div_eq_mul_one_div Zb ρ]
      linarith
    · rw [(Et n (by omega)).2, hG0, mul_zero]; positivity
  have hωGm : ω * G zm1 ≤ Zb / ρ := by
    have h := Om 0 ⟨le_rfl, hZb0⟩
    simp only [zero_mul, hG0, mul_zero, sub_zero] at h
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (v 0 - vm1) (1 / ρ)) hzm.1
    have h2 := mul_le_mul_of_nonneg_right hzm.2 (by positivity : (0 : ℝ) ≤ 1 / ρ)
    rw [div_eq_mul_one_div Zb ρ]
    linarith
  have hrd : ∀ n, 0 ≤ stepByStep_rdLabour G z zm1 n ∧
      ω * stepByStep_rdLabour G z zm1 n ≤ 2 * Zb / ρ := by
    intro n
    unfold stepByStep_rdLabour
    split_ifs
    · refine ⟨by have := hGnn _ (hzn 0); positivity, ?_⟩
      have := hωG 0; rw [mul_div_assoc]; linarith
    · refine ⟨add_nonneg (hGnn _ (hzn n)) (hGnn _ hzm.1), ?_⟩
      have := hωG n; rw [mul_div_assoc, mul_add]; linarith
  have hμnn := hμ.1
  have hμsum := hμ.2.2.1
  set ld := stepByStepEx_ld lam κ G x with hlddef
  have hld : ld = ∑ n ∈ range (N + 1 + 1),
      μ n * ((lam ^ n)⁻¹ + ω * stepByStep_rdLabour G z zm1 n) := by
    rw [hlddef, stepByStepEx_ld]
    exact Finset.sum_congr rfl fun n _ => by rw [hrdeq n]
  have hterm_nn : ∀ n, 0 ≤ μ n * ((lam ^ n)⁻¹ + ω * stepByStep_rdLabour G z zm1 n) := fun n =>
    mul_nonneg (hμnn n) (add_nonneg (inv_nonneg.2 (pow_nonneg (by linarith) n))
      (mul_nonneg hω.le (hrd n).1))
  have hld_hi : ld < hi := by
    have h : ld ≤ ∑ n ∈ range (N + 1 + 1), μ n * (1 + 2 * Zb / ρ) := by
      rw [hld]
      refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (hμnn n)
      have := inv_le_one_of_one_le₀ (one_le_pow₀ hlam.le : (1 : ℝ) ≤ lam ^ n)
      linarith [(hrd n).2]
    rw [← Finset.sum_mul, hμsum, one_mul] at h
    linarith
  have hld_lo : ω ≤ lo → ω < ld := by
    intro hωl
    have h0 := Finset.single_le_sum (fun n _ => hterm_nn n) (Finset.mem_range.2
      (Nat.succ_pos (N + 1)))
    rw [← hld] at h0
    simp only [pow_zero, inv_one, stepByStep_rdLabour, ite_true] at h0
    have h102 := equation_14_102 hμ
    have hμ1 : μ 0 ≤ 1 := by
      have := Finset.single_le_sum (fun n _ => hμnn n) (Finset.mem_range.2
        (Nat.succ_pos (N + 1)))
      linarith
    have hb := stepByStepEx_mu0_bound hκ (c := c) (by linarith [hzm.1]) (hμnn 0) hμ1
      h102 hω hωl hloA hA1 (hGnn _ (hzn 0)) (hAG (z 0))
    linarith
  have hωld : ω = ld := by
    have h := hfix.2.2.2.2
    rw [← hωdef, ← hlddef, min_eq_right hld_hi.le] at h
    rcases le_or_gt lo ld with hl | hl
    · rw [max_eq_right hl] at h; exact h
    · rw [max_eq_left hl.le] at h
      have := hld_lo h.le
      linarith
  -- assembly
  refine ⟨hμ, ⟨fun n hn1 => ?_, ?_, ?_, ?_, ?_⟩, ⟨1 / ρ, ?_⟩, ⟨hω, ?_⟩, rfl⟩
  · have eL : ∀ u, stepByStep_leaderObj lam ω c G v n u = stepByStep_profit lam n +
        (u * (v (n + 1) - v n) - ω * G u) + c * (v 0 - v n) := fun u => by
      simp only [stepByStep_leaderObj]; ring
    by_cases hn : n < N + 1
    · refine ⟨?_, hzn n, fun w hw => ?_⟩
      · rw [eL]; linear_combination En n hn1 hn
      · rw [eL, eL]; linarith [hopt n hn w hw]
    · have ht := Et n (by omega)
      refine ⟨?_, hzn n, fun w hw => ?_⟩
      · rw [eL, ht.2, hG0]; linear_combination ht.1
      · rw [eL, eL, ht.2, hG0]; linarith [htail n (by omega) w hw]
  · simp only [stepByStep_neckObj]; linear_combination E0
  · refine ⟨hzn 0, fun w hw => ?_⟩
    simp only [stepByStep_neckObj]
    linarith [hopt 0 (Nat.succ_pos N) w hw]
  · simp only [stepByStep_followerObj]; linear_combination Em1
  · refine ⟨hzm.1, fun w hw => ?_⟩
    have eF : ∀ u, stepByStep_followerObj ω κ G v vm1 u =
        u * (v 0 - vm1) - ω * G u + κ * (v 0 - vm1) := fun u => by
      simp only [stepByStep_followerObj]; ring
    rw [eF, eF]
    linarith [hoptm w hw]
  · rintro _ ⟨n, rfl⟩; exact (hvb n).2
  · have e : ∀ n ∈ range (N + 1 + 1), μ n * ((ω * lam ^ n)⁻¹ + stepByStep_rdLabour G z zm1 n) =
        μ n * ((lam ^ n)⁻¹ + ω * stepByStep_rdLabour G z zm1 n) / ω := fun n _ => by
      have : (0 : ℝ) < lam ^ n := pow_pos (by linarith) n
      field_simp
    rw [Finset.sum_congr rfl e, ← Finset.sum_div, ← hld, ← hωld, div_self hω.ne']

/-! ### Existence -/

/-- **Existence of a steady-state equilibrium** (Acemoglu, §14.4.3, MS p. 552; Acemoglu and
Akcigit, 2006): for `lam > 1`, `ρ > 0`, `κ > 0` and an R&D cost `G` that is convex and continuous
on `[0, ∞)`, with `G(0) = 0`, `G(z) ≥ γz` (`γ > 0`) and superlinear, a steady-state equilibrium
(`definition_14_1`, with a gap distribution of finite support) exists. Proof: Kakutani's theorem
on the finite-dimensional system of this module (`stepByStepEx_fix_eqm`). -/
theorem stepByStep_steadyStateExists_holds {lam ρ κ γ : ℝ} {G : ℝ → ℝ} (hlam : 1 < lam)
    (hρ : 0 < ρ) (hκ : 0 < κ) (hconv : ConvexOn ℝ (Ici 0) G) (hcont : ContinuousOn G (Ici 0))
    (hG0 : G 0 = 0) (hγ : 0 < γ) (hGγ : ∀ x, 0 ≤ x → γ * x ≤ G x)
    (hsup : ∀ B : ℝ, ∃ z, 0 < z ∧ B * z < G z) : stepByStep_SteadyStateExists lam ρ κ G := by
  have hGnn : ∀ x, 0 ≤ x → 0 ≤ G x := fun x hx => le_trans (mul_nonneg hγ.le hx) (hGγ x hx)
  -- `G(z) ≥ (1 + 1/κ) z` beyond `A`
  obtain ⟨A0, hA0, hA0G⟩ := hsup (1 + 1 / κ)
  set A := max A0 1 with hAdef
  have hA1 : 1 ≤ A := le_max_right _ _
  have hAG : ∀ z, A < z → (1 + 1 / κ) * z ≤ G z := by
    intro z hz
    have hz0 : A0 < z := lt_of_le_of_lt (le_max_left _ _) hz
    have hr := stepByStepEx_ratio hconv hG0 hA0 hz0.le
    have hzpos : 0 < z := lt_trans hA0 hz0
    have h1 := mul_lt_mul_of_pos_right hA0G hzpos
    have h2 : A0 * ((1 + 1 / κ) * z) < A0 * G z := by nlinarith
    exact (lt_of_mul_lt_mul_left h2 hA0.le).le
  -- the constants
  set lo := κ / (2 * (κ + 2 * A)) with hlodef
  have hlo : 0 < lo := by positivity
  have hlo1 : lo < 1 := by
    rw [hlodef, div_lt_one (by positivity)]; linarith
  obtain ⟨Zb, hZb, hZbG'⟩ := hsup (1 / (ρ * lo))
  have hZbG : Zb < ρ * lo * G Zb := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)] at hZbG'
    linarith
  set hi := 2 + 2 * Zb / ρ with hhidef
  have hhi : 1 + 2 * Zb / ρ < hi := by rw [hhidef]; linarith
  have hlohi : lo ≤ hi := by
    have : 0 ≤ 2 * Zb / ρ := by positivity
    linarith
  set V := (1 + hi * G Zb) / ρ with hVdef
  have hV : 1 + hi * G Zb ≤ ρ * V := by rw [hVdef, mul_div_cancel₀ _ hρ.ne']
  have hV0 : 0 ≤ V := by
    have := hGnn Zb hZb.le
    have : 0 ≤ hi := by linarith
    positivity
  obtain ⟨N, hN'⟩ := exists_pow_lt_of_lt_one (mul_pos (mul_pos hlo hγ) hρ)
    (inv_lt_one_of_one_lt₀ hlam)
  have hN : (lam⁻¹) ^ (N + 1) < lo * γ * ρ :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (inv_nonneg.2 (by linarith))
      (inv_le_one_of_one_le₀ hlam.le) (Nat.le_succ N)) hN'
  -- Kakutani
  have hne : (stepByStepEx_K N V Zb lo hi).Nonempty :=
    ⟨(fun _ => 0, fun _ => 0, 0, 0, lo), stepByStepEx_mem_K.2
      ⟨fun _ => ⟨by linarith, hV0⟩, fun _ => ⟨le_rfl, hZb.le⟩, ⟨by linarith, hV0⟩,
        ⟨le_rfl, hZb.le⟩, ⟨le_rfl, hlohi⟩⟩⟩
  obtain ⟨x, hxK, hxF⟩ := LeanEconomics.FixedPoint.kakutani
    (stepByStepEx_isCompact_K N V Zb lo hi) (stepByStepEx_convex_K N V Zb lo hi) hne
    (fun x _ => stepByStepEx_F_nonempty (lam := lam) (κ := κ) hcont hZb.le x)
    (fun x hx => stepByStepEx_F_convex hconv
      (hlo.le.trans (stepByStepEx_mem_K.1 hx).2.2.2.2.1))
    (fun x hx => stepByStepEx_F_subset hlam hρ hκ hconv hG0 hGnn hlo hlohi hZb.le hV hx)
    (stepByStepEx_isClosed_graph lam hρ hκ hcont N V Zb lo hi)
  exact ⟨_, _, _, _, _, _, _, _, stepByStepEx_fix_eqm hlam hρ hκ hconv hG0 hγ hGγ hlo hZbG hN
    hhi hlodef hA1 hAG hxK hxF⟩

/-- Existence for quadratic R&D costs `G(z) = az + bz²` (`a, b > 0`), for every `lam > 1`,
`ρ > 0`, `κ > 0`. -/
theorem stepByStep_steadyStateExists_quadratic {lam ρ κ a b : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ)
    (hκ : 0 < κ) (ha : 0 < a) (hb : 0 < b) :
    stepByStep_SteadyStateExists lam ρ κ (fun z => a * z + b * z ^ 2) := by
  refine stepByStep_steadyStateExists_holds hlam hρ hκ ?_ (by fun_prop : Continuous
    fun z : ℝ => a * z + b * z ^ 2).continuousOn (by ring) ha (fun x hx => by nlinarith)
    fun B => ⟨(|B| + 1) / b, by positivity, ?_⟩
  · have h1 : ConvexOn ℝ (Ici 0) fun z : ℝ => a * z :=
      (convexOn_id (convex_Ici 0)).smul ha.le
    have h2 : ConvexOn ℝ (Ici 0) fun z : ℝ => b * z ^ 2 := (convexOn_pow 2).smul hb.le
    exact h1.add h2
  · have hz : 0 < (|B| + 1) / b := by positivity
    have e : b * ((|B| + 1) / b) = |B| + 1 := by field_simp
    have hB := le_abs_self B
    nlinarith [mul_pos ha hz]

/-- The R&D cost `stepByStep_instG` of the solved instance has a steady-state equilibrium for
every `lam > 1`, `ρ > 0`, `κ > 0` (not only at `lam = 2`, `ρ = κ = 1/10`). -/
theorem stepByStep_steadyStateExists_instG {lam ρ κ : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ)
    (hκ : 0 < κ) : stepByStep_SteadyStateExists lam ρ κ stepByStep_instG :=
  stepByStep_steadyStateExists_quadratic hlam hρ hκ (by norm_num) (by norm_num)

end StepByStepExistence

end Acemoglu.Schumpeterian
