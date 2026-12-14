/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluNeoclassicalGrowth.Taxes
import RCKDiscreteTime

/-!
# Exercises 8.10, 8.15–8.17, 8.21, 8.24–8.25 (Acemoglu, Chapter 8)

Acemoglu, *Introduction to Modern Economic Growth*, MS pp. 339–344.

* Exercise 8.10 (capital-augmenting progress): with constant `A` the steady state does not depend
  on `θ` (`exercise_8_10_steady`); a balanced growth path forces the Cobb–Douglas form on the
  range it visits (`exercise_8_10_cobbDouglas`); in the Cobb–Douglas case the common growth rate
  is `γg/(1 − γ)` and the BGP interest rate `ρ + θγg/(1 − γ)` depends on `θ`
  (`exercise_8_10_growth`).
* Exercise 8.15 (Stone–Geary): `ε_u(c) = θc/(c − γ)`, strictly decreasing and tending to `θ`;
  no exact balanced growth path with positive consumption growth (`exercise_8_15`).
* Exercise 8.16: with Cobb–Douglas capital share `α`, steady-state income ratios are
  `((ρ₂ + δ + θg)/(ρ₁ + δ + θg))^{α/(1−α)}`; with `α = 1/3` a 10% difference in discount rates
  (`0.02` vs `0.022`) changes income by less than 5% (`exercise_8_16`).
* Exercise 8.17 (King–Plosser–Rebelo preferences, the sufficiency half): the marginal rate of
  substitution is proportional to `c` and the elasticity of marginal utility of consumption is
  `θ`, so balanced growth with constant hours is consistent (`exercise_8_17`).
* Exercise 8.21 (adjustment costs): the steady-state condition
  `F'(K*) = (ρ + δ)(1 + φ(δ) + δφ'(δ)) − δ²φ'(δ)` (`exercise_8_21`).
* Exercise 8.24 (discrete time, log, Cobb–Douglas, `δ = 1`): the policy `k' = αβk^α` satisfies
  the Euler equation, has the unique steady state `(αβ)^{1/(1−α)}`, converges to it monotonically
  from every `k₀ > 0`, and is optimal (catching-up, proved directly by concavity and
  telescoping; EconomicGrowth's discrete-time library excludes log utility).
* Exercise 8.25 (2)–(3): the detrended problem is EconomicGrowth's discrete-time Cass problem;
  the steady-state condition and global monotone convergence (`exercise_8_25`).
-/

namespace Acemoglu.NeoclassicalGrowth

open Set Filter Topology RamseyCassKoopmans AKMM.ContinuousTime

/-- Acemoglu, Exercise 8.10 (2), MS p. 339: with `A` constant the technology is `f(k) = F(Ak, 1)`
and the steady state `f'(k*) = ρ + δ` is the same for every CRRA curvature `θ`. -/
theorem exercise_8_10_steady {f : ℝ → ℝ} {θ₁ θ₂ ρ δ : ℝ}
    (P₁ : CassPrimitives f (crraUtility θ₁) ρ δ) (P₂ : CassPrimitives f (crraUtility θ₂) ρ δ) :
    cassSteady P₁ = cassSteady P₂ ∧ deriv f (cassSteady P₁) = ρ + δ :=
  ⟨(cassSteady_eq P₂ (cassSteady_spec P₁).1 (cassSteady_spec P₁).2).symm,
    (cassSteady_spec P₁).2⟩

/-- Acemoglu, Exercise 8.10 (3), MS p. 339: on a balanced growth path with `L = 1`,
`A = A₀e^{gt}`, `K = K₀e^{γt}`, `Y = F(AK, 1) = Y₀e^{γt}` (output and capital growing at the
common rate `γ`, `g + γ > 0`), the intensive production function `φ = F(·, 1)` is Cobb–Douglas,
`φ(x) = φ(a)(x/a)^{γ/(g+γ)}`, on the range `x ≥ a = A₀K₀` that the path visits. -/
theorem exercise_8_10_cobbDouglas {φ : ℝ → ℝ} {A₀ K₀ g γ : ℝ} (hA : 0 < A₀) (hK : 0 < K₀)
    (hgγ : 0 < g + γ)
    (hbgp : ∀ t, 0 ≤ t → φ (A₀ * Real.exp (g * t) * (K₀ * Real.exp (γ * t))) =
      φ (A₀ * K₀) * Real.exp (γ * t)) :
    ∀ x, A₀ * K₀ ≤ x → φ x = φ (A₀ * K₀) * (x / (A₀ * K₀)) ^ (γ / (g + γ)) := by
  intro x hx
  have ha : 0 < A₀ * K₀ := mul_pos hA hK
  have hr : 1 ≤ x / (A₀ * K₀) := by rw [le_div_iff₀ ha]; linarith
  set t := Real.log (x / (A₀ * K₀)) / (g + γ) with htdef
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg hr) hgγ.le
  have hxe : A₀ * Real.exp (g * t) * (K₀ * Real.exp (γ * t)) = x := by
    have e : A₀ * Real.exp (g * t) * (K₀ * Real.exp (γ * t)) =
        A₀ * K₀ * Real.exp ((g + γ) * t) := by
      rw [show (g + γ) * t = g * t + γ * t by ring, Real.exp_add]; ring
    rw [e, htdef, mul_div_cancel₀ _ hgγ.ne', Real.exp_log (by linarith)]
    field_simp
  have h := hbgp t ht
  rw [hxe] at h
  rw [h, Real.rpow_def_of_pos (by linarith)]
  congr 2
  rw [htdef]
  ring

/-- Acemoglu, Exercise 8.10 (4), MS p. 339: with `Y = (AK)^γ L^{1−γ}`, `L` constant and
`A` growing at `g`, a BGP with `g_Y = g_K` has `g_K = γ(g + g_K)`, i.e. `g_K = γg/(1 − γ)`; the
Euler equation `g_C = (r − ρ)/θ` with `g_C = g_K` then fixes `r* = ρ + θγg/(1 − γ)`, which
depends on `θ`. -/
theorem exercise_8_10_growth {γ g gK θ ρ r : ℝ} (hγ : γ < 1) (hY : gK = γ * (g + gK))
    (heul : gK = (r - ρ) / θ) (hθ : θ ≠ 0) :
    gK = γ * g / (1 - γ) ∧ r = ρ + θ * (γ * g / (1 - γ)) := by
  have h1 : 1 - γ ≠ 0 := by linarith
  have hg : gK = γ * g / (1 - γ) := by
    field_simp
    linarith
  refine ⟨hg, ?_⟩
  rw [← hg, heul]
  field_simp
  ring

/-- Stone–Geary marginal utility: for `u(c) = ((c − γ)^{1−θ} − 1)/(1 − θ)` and `c > γ`,
`u'(c) = (c − γ)^{−θ}` and `u''(c) = −θ(c − γ)^{−θ−1}`. -/
theorem exercise_8_15_derivs {θ γ c : ℝ} (hθ1 : θ ≠ 1) (hc : γ < c) :
    deriv (fun x => crraUtility θ (x - γ)) c = (c - γ) ^ (-θ) ∧
      deriv (deriv fun x => crraUtility θ (x - γ)) c = -θ * (c - γ) ^ (-θ - 1) := by
  have hd : ∀ x, γ < x → HasDerivAt (fun y => crraUtility θ (y - γ)) ((x - γ) ^ (-θ)) x :=
    fun x hx => by
      exact (continuousHamiltonian_crra_derivs hθ1 (sub_pos.mpr hx)).1.comp_sub_const x γ
  have hev : deriv (fun x => crraUtility θ (x - γ)) =ᶠ[𝓝 c] fun x => (x - γ) ^ (-θ) := by
    filter_upwards [Ioi_mem_nhds hc] with x hx
    exact (hd x hx).deriv
  refine ⟨(hd c hc).deriv, ?_⟩
  rw [hev.deriv_eq]
  exact (continuousHamiltonian_crra_derivs hθ1 (sub_pos.mpr hc)).2.comp_sub_const c γ |>.deriv

/-- Acemoglu, Exercise 8.15 (3), MS p. 340 (Stone–Geary, `γ > 0`, `θ > 0`): the elasticity of
marginal utility is `ε_u(c) = θc/(c − γ)`; it is strictly decreasing on `c > γ` and tends to `θ`
as `c → ∞`, so (Proposition 8.5) there is only an asymptotic BGP: no path with
`c(t) = c₀e^{gt}`, `g > 0`, `c₀ > γ` satisfies the Euler equation `ċ/c = (r − ρ)/ε_u(c)` with a
constant interest rate `r`. -/
theorem exercise_8_15 {θ γ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hγ : 0 < γ) :
    (∀ c, γ < c → saddle_elasticity (fun x => crraUtility θ (x - γ)) c = θ * c / (c - γ)) ∧
    StrictAntiOn (fun c => θ * c / (c - γ)) (Ioi γ) ∧
    Tendsto (fun c => θ * c / (c - γ)) atTop (𝓝 θ) ∧
    ∀ c₀ g r ρ : ℝ, γ < c₀ → 0 < g →
      ¬ ∀ t : ℝ, 0 ≤ t → g * saddle_elasticity (fun x => crraUtility θ (x - γ))
        (c₀ * Real.exp (g * t)) = r - ρ := by
  have hε : ∀ c, γ < c → saddle_elasticity (fun x => crraUtility θ (x - γ)) c =
      θ * c / (c - γ) := by
    intro c hc
    obtain ⟨h1, h2⟩ := exercise_8_15_derivs hθ1 hc
    unfold saddle_elasticity
    rw [h1, h2]
    have hcg : 0 < c - γ := sub_pos.mpr hc
    have hsplit : (c - γ) ^ (-θ - 1) * (c - γ) = (c - γ) ^ (-θ) := by
      rw [Real.rpow_sub_one hcg.ne']; field_simp
    have hp := Real.rpow_pos_of_pos hcg (-θ - 1)
    rw [← hsplit]
    field_simp
  have hanti : StrictAntiOn (fun c => θ * c / (c - γ)) (Ioi γ) := by
    intro a ha b hb hab
    have ha' : 0 < a - γ := sub_pos.mpr ha
    have hb' : 0 < b - γ := sub_pos.mpr hb
    simp only
    rw [div_lt_div_iff₀ hb' ha']
    nlinarith [mul_pos hθ (mul_pos hγ (sub_pos.mpr hab))]
  refine ⟨hε, hanti, ?_, fun c₀ g r ρ hc₀ hg h => ?_⟩
  · have h : Tendsto (fun c : ℝ => θ * (1 + γ / (c - γ))) atTop (𝓝 (θ * (1 + 0))) :=
      (((tendsto_const_nhds (x := γ)).div_atTop (tendsto_atTop_add_const_right _ (-γ)
        tendsto_id)).const_add 1).const_mul θ |>.congr' (by
          filter_upwards with c; simp [sub_eq_add_neg])
    rw [add_zero, mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop γ] with c hc
    have : c - γ ≠ 0 := (sub_pos.mpr hc).ne'
    field_simp
    ring
  · have h0 := h 0 le_rfl
    have h1 := h 1 zero_le_one
    have hc1 : c₀ < c₀ * Real.exp (g * 1) := by
      have := Real.add_one_le_exp (g * 1)
      nlinarith
    have hγ1 : γ < c₀ * Real.exp (g * 1) := hc₀.trans hc1
    rw [mul_zero, Real.exp_zero, mul_one] at h0
    rw [hε _ hc₀] at h0
    rw [hε _ hγ1] at h1
    have := hanti hc₀ hγ1 hc1
    simp only at this
    have := mul_lt_mul_of_pos_left this hg
    linarith

/-- Acemoglu, Exercise 8.16, MS p. 340: with `f(k) = k^α` the steady state solves
`αk^{α−1} = r_j` (`r_j = ρ_j + δ + θg`), so `y_j = k_j^α = (α/r_j)^{α/(1−α)}` and
`y₁/y₂ = (r₂/r₁)^{α/(1−α)}`. With capital share `α = 1/3`, `ρ₁ = 0.02`, `ρ₂ = 0.022` and any
`δ + θg ≥ 0`, the income ratio is below `1.05`. -/
theorem exercise_8_16 {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) :
    (α * ((α / r) ^ (1 / (1 - α))) ^ (α - 1) = r) ∧
    ((α / r) ^ (1 / (1 - α))) ^ α = (α / r) ^ (α / (1 - α)) ∧
    ∀ x : ℝ, 0 ≤ x → ((0.022 + x) / (0.02 + x)) ^ ((1 / 3 : ℝ) / (1 - 1 / 3)) < 1.05 := by
  have h1α : 0 < 1 - α := by linarith
  have har : 0 < α / r := div_pos hα0 hr
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · rw [← Real.rpow_mul har.le]
    have e : 1 / (1 - α) * (α - 1) = -1 := by field_simp; ring
    rw [e, Real.rpow_neg_one]
    field_simp
  · rw [← Real.rpow_mul har.le]
    congr 1
    field_simp
  · have e : ((1 / 3 : ℝ) / (1 - 1 / 3)) = 1 / 2 := by norm_num
    rw [e, ← Real.sqrt_eq_rpow, Real.sqrt_lt' (by norm_num)]
    rw [div_lt_iff₀ (by linarith)]
    nlinarith

/-- Acemoglu, Exercise 8.17 (5), MS p. 341, the sufficiency half: for King–Plosser–Rebelo
preferences `u(c, x) = A c^{1−θ}h(x)/(1 − θ)` (`x = 1 − l` leisure, `θ ≠ 1`) the marginal rate of
substitution `u_x/u_c = c h'(x)/((1 − θ)h(x))` is proportional to `c` (so it grows with the wage
along a BGP with constant hours), and the elasticity of marginal utility of consumption is `θ`.
(The necessity half, that balanced growth forces this form, is not formalised.) -/
theorem exercise_8_17 {A θ c h hx : ℝ} (hA : A ≠ 0) (hθ1 : θ ≠ 1) (hc : 0 < c) (hh : h ≠ 0) :
    let uc := A * c ^ (-θ) * h
    let ux := A * c ^ (1 - θ) * hx / (1 - θ)
    let ucc := A * (-θ * c ^ (-θ - 1)) * h
    ux / uc = c * (hx / ((1 - θ) * h)) ∧ -(ucc * c / uc) = θ := by
  intro uc ux ucc
  have h1 : 1 - θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ1)
  have hp := Real.rpow_pos_of_pos hc (-θ)
  have e1 : c ^ (1 - θ) = c ^ (-θ) * c := by
    rw [show 1 - θ = -θ + 1 by ring, Real.rpow_add_one hc.ne']
  have e2 : c ^ (-θ - 1) * c = c ^ (-θ) := by
    rw [Real.rpow_sub_one hc.ne']; field_simp
  constructor
  · simp only [ux, uc]
    rw [e1]
    field_simp
  · simp only [ucc, uc]
    have : A * (-θ * c ^ (-θ - 1)) * h * c = -θ * (A * c ^ (-θ) * h) := by
      rw [← e2]; ring
    rw [this]
    field_simp

/-- Acemoglu, Exercise 8.21, MS p. 342, the steady state: with installation costs
`I(1 + φ(I/K))` and `K̇ = I − δK`, the steady state has `I/K = δ`, the shadow value of capital in
consumption units `q* = 1 + φ(δ) + δφ'(δ)` (marginal cost of investment), and the costate
equation `q̇ = (ρ + δ)q − F'(K) − (I/K)²φ'(I/K)` at rest gives
`F'(K*) = (ρ + δ)(1 + φ(δ) + δφ'(δ)) − δ²φ'(δ)`. Without costs (`φ = 0`) this is `ρ + δ`.
(The two-dimensional transitional dynamics are not formalised.) -/
theorem exercise_8_21 {ρ δ φδ φ'δ q FK : ℝ} (hq : q = 1 + φδ + δ * φ'δ)
    (hrest : (ρ + δ) * q - FK - δ ^ 2 * φ'δ = 0) :
    FK = (ρ + δ) * (1 + φδ + δ * φ'δ) - δ ^ 2 * φ'δ ∧
      (φδ = 0 → φ'δ = 0 → FK = ρ + δ) := by
  subst hq
  refine ⟨by linarith, fun h1 h2 => ?_⟩
  subst h1 h2
  linarith

/-- Telescoping: if `μ (t + 1) = λ t` then
`Σ_{t<T} (μ t e t − λ t e (t + 1)) = μ 0 e 0 − μ T e T`. -/
theorem exercise_8_24_telescope (μ lam e : ℕ → ℝ) (h : ∀ t, μ (t + 1) = lam t) (T : ℕ) :
    ∑ t ∈ Finset.range T, (μ t * e t - lam t * e (t + 1)) = μ 0 * e 0 - μ T * e T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, ← h T]
    ring

/-- Acemoglu, Exercise 8.24, MS p. 343: discrete time, `u = log`, `f(k) = k^α`, `δ = 1`. The
policy `k_{t+1} = αβk_t^α` (consumption `c_t = (1 − αβ)k_t^α`) satisfies the Euler equation
`1/c_t = β αk_{t+1}^{α−1}/c_{t+1}`; the unique positive steady state is `k* = (αβ)^{1/(1−α)}`;
`log k_t − log k* = α^t (log k₀ − log k*)`, so `k_t → k*`, increasing if `k₀ < k*` and
decreasing if `k₀ > k*`; and the policy is optimal: every feasible path from `k₀` (with
`k_{t+1} ≥ 0`, `c_t > 0`) has `Σ_{t<T} βᵗ log c'_t ≤ Σ_{t<T} βᵗ log c_t + αβ^T/(1 − αβ)`. -/
theorem exercise_8_24 {α β k0 : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hk0 : 0 < k0) :
    let k : ℕ → ℝ := fun t => (fun x => α * β * x ^ α)^[t] k0
    let c : ℕ → ℝ := fun t => k t ^ α - k (t + 1)
    let ks := (α * β) ^ (1 / (1 - α))
    (∀ t, 0 < k t ∧ c t = (1 - α * β) * k t ^ α ∧ 0 < c t) ∧
    (∀ t, 1 / c t = β * (α * k (t + 1) ^ (α - 1)) * (1 / c (t + 1))) ∧
    (∀ x, 0 < x → (x = α * β * x ^ α ↔ x = ks)) ∧
    (∀ t, Real.log (k t) - Real.log ks = α ^ t * (Real.log k0 - Real.log ks)) ∧
    Tendsto k atTop (𝓝 ks) ∧ (k0 < ks → StrictMono k) ∧ (ks < k0 → StrictAnti k) ∧
    ∀ k' : ℕ → ℝ, k' 0 = k0 → (∀ t, 0 ≤ k' t) → (∀ t, 0 < k' t ^ α - k' (t + 1)) →
      ∀ T, ∑ t ∈ Finset.range T, β ^ t * Real.log (k' t ^ α - k' (t + 1)) ≤
        ∑ t ∈ Finset.range T, β ^ t * Real.log (c t) + α * β ^ T / (1 - α * β) := by
  intro k c ks
  have hab : 0 < α * β := mul_pos hα0 hβ0
  have hab1 : α * β < 1 := by nlinarith
  have hsucc : ∀ t, k (t + 1) = α * β * k t ^ α := fun t => by
    simp only [k, Function.iterate_succ_apply']
  have hkpos : ∀ t, 0 < k t := by
    intro t
    induction t with
    | zero => simpa [k] using hk0
    | succ t ih => rw [hsucc]; exact mul_pos hab (Real.rpow_pos_of_pos ih _)
  have hc : ∀ t, c t = (1 - α * β) * k t ^ α := fun t => by
    simp only [c]; rw [hsucc]; ring
  have hcpos : ∀ t, 0 < c t := fun t => by
    rw [hc]; exact mul_pos (by linarith) (Real.rpow_pos_of_pos (hkpos t) _)
  have hks : 0 < ks := Real.rpow_pos_of_pos hab _
  -- logs: `log k_{t+1} = log(αβ) + α log k_t`, `log k* = log(αβ) + α log k*`
  have hlogsucc : ∀ t, Real.log (k (t + 1)) = Real.log (α * β) + α * Real.log (k t) := by
    intro t
    rw [hsucc, Real.log_mul hab.ne' (Real.rpow_pos_of_pos (hkpos t) _).ne',
      Real.log_rpow (hkpos t)]
  have hlogks : Real.log ks = Real.log (α * β) + α * Real.log ks := by
    simp only [ks]
    rw [Real.log_rpow hab]
    have : 1 - α ≠ 0 := by linarith
    field_simp
    ring
  have hdev : ∀ t, Real.log (k t) - Real.log ks = α ^ t * (Real.log k0 - Real.log ks) := by
    intro t
    induction t with
    | zero => simp [k]
    | succ t ih =>
      rw [hlogsucc, pow_succ]
      linear_combination α * ih - hlogks
  have hEu : ∀ t, 1 / c t = β * (α * k (t + 1) ^ (α - 1)) * (1 / c (t + 1)) := by
    intro t
    rw [hc, hc, hsucc]
    have hp := Real.rpow_pos_of_pos (hkpos t) α
    have hq := Real.rpow_pos_of_pos (mul_pos hab hp) α
    have e : (α * β * k t ^ α) ^ (α - 1) = (α * β * k t ^ α) ^ α / (α * β * k t ^ α) := by
      rw [Real.rpow_sub_one (mul_pos hab hp).ne']
    rw [e]
    have : 1 - α * β ≠ 0 := by linarith
    field_simp
  refine ⟨fun t => ⟨hkpos t, hc t, hcpos t⟩, hEu, fun x hx => ?_, hdev, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have hl := congrArg Real.log h
      rw [Real.log_mul hab.ne' (Real.rpow_pos_of_pos hx _).ne', Real.log_rpow hx] at hl
      have hlx : Real.log x = Real.log ks := by
        have : (1 - α) * Real.log x = (1 - α) * Real.log ks := by linarith
        exact mul_left_cancel₀ (by linarith) this
      exact Real.log_injOn_pos (mem_Ioi.mpr hx) (mem_Ioi.mpr hks) hlx
    · intro h
      subst h
      refine Real.log_injOn_pos (mem_Ioi.mpr hks)
        (mem_Ioi.mpr (mul_pos hab (Real.rpow_pos_of_pos hks _))) ?_
      rw [Real.log_mul hab.ne' (Real.rpow_pos_of_pos hks _).ne', Real.log_rpow hks]
      exact hlogks
  · have hpow : Tendsto (fun t : ℕ => α ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1
    have hlog : Tendsto (fun t => Real.log (k t)) atTop (𝓝 (Real.log ks)) := by
      have h := (hpow.mul_const (Real.log k0 - Real.log ks)).const_add (Real.log ks)
      rw [zero_mul, add_zero] at h
      refine h.congr fun t => ?_
      linarith [hdev t]
    have h := (Real.continuous_exp.tendsto _).comp hlog
    rw [Real.exp_log hks] at h
    refine h.congr fun t => ?_
    simp [Real.exp_log (hkpos t)]
  · intro hlt
    refine strictMono_nat_of_lt_succ fun t => ?_
    have hneg : Real.log k0 - Real.log ks < 0 := by
      linarith [Real.log_lt_log hk0 hlt]
    have h1 := hdev t
    have h2 := hdev (t + 1)
    have hp : α ^ (t + 1) < α ^ t := pow_lt_pow_right_of_lt_one₀ hα0 hα1 (Nat.lt_succ_self t)
    have : Real.log (k t) < Real.log (k (t + 1)) := by nlinarith
    exact (Real.log_lt_log_iff (hkpos t) (hkpos (t + 1))).mp this
  · intro hgt
    refine strictAnti_nat_of_succ_lt fun t => ?_
    have hpos : 0 < Real.log k0 - Real.log ks := by
      linarith [Real.log_lt_log hks hgt]
    have h1 := hdev t
    have h2 := hdev (t + 1)
    have hp : α ^ (t + 1) < α ^ t := pow_lt_pow_right_of_lt_one₀ hα0 hα1 (Nat.lt_succ_self t)
    have : Real.log (k (t + 1)) < Real.log (k t) := by nlinarith
    exact (Real.log_lt_log_iff (hkpos (t + 1)) (hkpos t)).mp this
  · intro k' h0' hk' hc' T
    set lam : ℕ → ℝ := fun t => β ^ t / c t with hlam
    set μ : ℕ → ℝ := fun t => lam t * (α * k t ^ (α - 1)) with hμ
    set e : ℕ → ℝ := fun t => k' t - k t with he
    have hEuler : ∀ t, μ (t + 1) = lam t := by
      intro t
      have h := hEu t
      simp only [μ, lam, div_eq_mul_one_div (β ^ _), pow_succ]
      rw [h]
      ring
    have hlam0 : ∀ t, 0 ≤ lam t := fun t => div_nonneg (pow_nonneg hβ0.le t) (hcpos t).le
    have hconc := Real.strictConcaveOn_rpow hα0 hα1
    have hstep : ∀ t, β ^ t * Real.log (k' t ^ α - k' (t + 1)) ≤
        β ^ t * Real.log (c t) + (μ t * e t - lam t * e (t + 1)) := by
      intro t
      have hct := hcpos t
      have hc't := hc' t
      -- `log y ≤ log x + (y − x)/x`
      have hlog : Real.log (k' t ^ α - k' (t + 1)) ≤
          Real.log (c t) + ((k' t ^ α - k' (t + 1)) - c t) / c t := by
        have h := Real.log_le_sub_one_of_pos (div_pos hc't hct)
        rw [Real.log_div hc't.ne' hct.ne'] at h
        have e2 : (k' t ^ α - k' (t + 1)) / c t - 1 = ((k' t ^ α - k' (t + 1)) - c t) / c t := by
          field_simp
        linarith
      -- concavity of `x^α`
      have hsup := RamseyCassKoopmans.concave_support hconc.concaveOn
        (mem_Ici.mpr (hkpos t).le) (mem_Ici.mpr (hk' t))
        (Real.hasDerivAt_rpow_const (p := α) (Or.inl (hkpos t).ne'))
      have hdiff : (k' t ^ α - k' (t + 1)) - c t ≤
          α * k t ^ (α - 1) * e t - e (t + 1) := by
        simp only [c, e]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff (hlam0 t)
      have hb := pow_pos hβ0 t
      have e3 : β ^ t * (((k' t ^ α - k' (t + 1)) - c t) / c t) =
          lam t * ((k' t ^ α - k' (t + 1)) - c t) := by
        simp only [lam]; ring
      have e4 : lam t * (α * k t ^ (α - 1) * e t - e (t + 1)) = μ t * e t - lam t * e (t + 1) := by
        simp only [μ]; ring
      nlinarith [mul_le_mul_of_nonneg_left hlog hb.le]
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) => hstep t
    rw [Finset.sum_add_distrib, exercise_8_24_telescope μ lam e hEuler T] at hsum
    have he0 : e 0 = 0 := by simp only [e, h0']; simp [k]
    have hμT : μ T * k T = α * β ^ T / (1 - α * β) := by
      simp only [μ, lam]
      rw [hc]
      have hp := Real.rpow_pos_of_pos (hkpos T) α
      have e5 : k T ^ (α - 1) * k T = k T ^ α := by
        rw [Real.rpow_sub_one (hkpos T).ne']; field_simp [(hkpos T).ne']
      have : 1 - α * β ≠ 0 := by linarith
      rw [mul_assoc, mul_assoc, e5]
      field_simp
    have hμ0 : 0 ≤ μ T := mul_nonneg (hlam0 T)
      (mul_nonneg hα0.le (Real.rpow_pos_of_pos (hkpos T) _).le)
    have hfin : -(μ T * e T) ≤ μ T * k T := by
      simp only [e]
      nlinarith [hk' T]
    rw [he0, mul_zero, zero_sub] at hsum
    linarith

/-- A positive multiple of a strictly concave function is strictly concave. -/
theorem exercise_8_25_scale {s : Set ℝ} {φ : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (h : StrictConcaveOn ℝ s φ) : StrictConcaveOn ℝ s (fun x => a * φ x) := by
  refine ⟨h.1, fun x hx y hy hxy p q hp hq hpq => ?_⟩
  have := h.2 hx hy hxy hp hq hpq
  simp only [smul_eq_mul] at this ⊢
  nlinarith

open RamseyCassKoopmans.DiscreteTime in
/-- Non-vacuity for Exercise 8.25: with `f(k) = k^α`, `u(c) = c^{1−θ}/(1 − θ)` (`0 < α, θ < 1`),
`g ≥ 0`, `0 < δ ≤ 1` and `β(1 + g)^{1−θ} < 1`, the detrended economy
`(f/(1 + g), u, β(1 + g)^{1−θ}, (g + δ)/(1 + g))` satisfies EconomicGrowth's discrete-time
assumptions. -/
theorem exercise_8_25_primitives {α θ β g δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hβ0 : 0 < β) (hg : 0 ≤ g) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hβg : β * (1 + g) ^ (1 - θ) < 1) :
    Primitives (fun k => 1 / (1 + g) * k ^ α + 0) (fun c => 1 / (1 - θ) * c ^ (1 - θ) + 0)
      (β * (1 + g) ^ (1 - θ)) ((g + δ) / (1 + g)) := by
  have hg1 : 0 < 1 + g := by linarith
  have h1θ : 0 < 1 - θ := by linarith
  obtain ⟨fd, fpc, fpp, -, -, -, fi0, fit, -⟩ :=
    AKMM.ContinuousTime.ramseySaddle_power_props (1 / (1 + g)) 0 α (by positivity) hα1
  obtain ⟨ud, upc, upp, -, -, -, ui0, -, -⟩ :=
    AKMM.ContinuousTime.ramseySaddle_power_props (1 / (1 - θ)) 0 (1 - θ)
      (by rw [one_div, inv_mul_cancel₀ h1θ.ne']; exact one_pos) (by linarith)
  have hfc := exercise_8_25_scale (by positivity : (0 : ℝ) < 1 / (1 + g))
    (Real.strictConcaveOn_rpow hα0 hα1)
  have huc := exercise_8_25_scale (by positivity : (0 : ℝ) < 1 / (1 - θ))
    (Real.strictConcaveOn_rpow (p := 1 - θ) h1θ (by linarith))
  refine ⟨mul_pos hβ0 (Real.rpow_pos_of_pos hg1 _), hβg, div_pos (by linarith) hg1,
    (div_le_one hg1).mpr (by linarith), ?_, by simp [Real.zero_rpow hα0.ne'], ?_, fd, fpp, fpc,
    fi0, fit, ?_, ?_, ud, upp, upc, ui0⟩
  · exact ((continuous_const.mul (Real.continuous_rpow_const hα0.le)).add
      continuous_const).continuousOn
  · simpa using hfc
  · exact ((continuous_const.mul (Real.continuous_rpow_const h1θ.le)).add
      continuous_const).continuousOn
  · simpa using huc

open RamseyCassKoopmans.DiscreteTime in
/-- Acemoglu, Exercise 8.25 (2)–(3), MS p. 344. With `A(t+1) = (1 + g)A(t)`, `A(0) = 1`, no
population growth and CRRA `u`, normalised capital `k̂ = K/A` and consumption obey
`(1 + g)k̂_{t+1} = f(k̂_t) + (1 − δ)k̂_t − ĉ_t`, which is EconomicGrowth's discrete-time resource
constraint for `f̃ = f/(1 + g)`, `1 − δ̃ = (1 − δ)/(1 + g)` and consumption `ĉ/(1 + g)`; and
`βᵗ (A_t ĉ_t)^{1−θ} = (1 + g)^{1−θ} β̃ᵗ (ĉ_t/(1 + g))^{1−θ}` with `β̃ = β(1 + g)^{1−θ}`, so the
optimal plans coincide. (2) The steady state of the detrended problem is unique and satisfies
`β(1 + g)^{−θ}(f'(k*) + 1 − δ) = 1`. (3) From every `k̂₀ > 0` the optimal detrended capital
path converges to it, monotonically (strictly increasing below, strictly decreasing above). -/
theorem exercise_8_25 {f u : ℝ → ℝ} {θ β g δ : ℝ} (hg : 0 ≤ g)
    (P : Primitives (fun k => f k / (1 + g)) u (β * (1 + g) ^ (1 - θ)) ((g + δ) / (1 + g))) :
    (∀ k k' c : ℝ, (1 + g) * k' = f k + (1 - δ) * k - c ↔
      k' = f k / (1 + g) + (1 - (g + δ) / (1 + g)) * k - c / (1 + g)) ∧
    (∀ (t : ℕ) (c : ℝ), 0 < c → β ^ t * ((1 + g) ^ t * c) ^ (1 - θ) =
      (1 + g) ^ (1 - θ) * ((β * (1 + g) ^ (1 - θ)) ^ t * (c / (1 + g)) ^ (1 - θ))) ∧
    (0 < steady P ∧ β * (1 + g) ^ (-θ) * (deriv f (steady P) + 1 - δ) = 1) ∧
    ∀ x : ℝ, 0 < x → ∀ k : ℕ → ℝ, IsOptimal (fun k => f k / (1 + g)) u
      (β * (1 + g) ^ (1 - θ)) ((g + δ) / (1 + g)) x k →
      Tendsto k atTop (𝓝 (steady P)) ∧ (x < steady P → StrictMono k) ∧
        (steady P < x → StrictAnti k) := by
  have hg1 : 0 < 1 + g := by linarith
  refine ⟨fun k k' c => ?_, fun t c hc => ?_, ?_, fun x hx k hk =>
    ⟨hk.tendsto P hx, fun h => (hk.dynamics_below P hx h).1,
      fun h => (hk.dynamics_above P hx h).1⟩⟩
  · constructor <;> intro h
    · field_simp
      linarith
    · rw [h]; field_simp; ring
  · have hp := Real.rpow_pos_of_pos hg1 (1 - θ)
    rw [Real.mul_rpow (pow_pos hg1 t).le hc.le, Real.div_rpow hc.le hg1.le, mul_pow]
    have e : ((1 + g) ^ t) ^ (1 - θ) = ((1 + g) ^ (1 - θ)) ^ t := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hg1.le,
        ← Real.rpow_mul hg1.le]
      ring_nf
    rw [e]
    field_simp
  · obtain ⟨hks, hkd⟩ := steady_spec P
    refine ⟨hks, ?_⟩
    have hfd : deriv (fun k => f k / (1 + g)) (steady P) = deriv f (steady P) / (1 + g) :=
      deriv_div_const (1 + g)
    rw [hfd] at hkd
    set s := steady P
    clear_value s
    have hp := Real.rpow_pos_of_pos hg1 (1 - θ)
    have hβ := P.β_pos
    have hsplit : (1 + g) ^ (1 - θ) = (1 + g) ^ (-θ) * (1 + g) := by
      rw [show 1 - θ = -θ + 1 by ring, Real.rpow_add_one hg1.ne']
    have hq := Real.rpow_pos_of_pos hg1 (-θ)
    rw [hsplit] at hkd
    field_simp at hkd
    have hβ' : 0 < β := by
      by_contra h
      push Not at h
      nlinarith
    calc β * (1 + g) ^ (-θ) * (deriv f s + 1 - δ) =
        β * (deriv f s * (1 + g) ^ (-θ)) + β * (1 + g) ^ (-θ) * (1 - δ) := by ring
      _ = β * (1 / β - (1 + g) ^ (-θ) * (1 + g - (g + δ))) + β * (1 + g) ^ (-θ) * (1 - δ) := by
        rw [hkd]
      _ = 1 := by field_simp; ring

open RamseyCassKoopmans.DiscreteTime in
/-- A concrete detrended economy for Exercise 8.25: `α = θ = 1/2`, `β = 1/2`, `g = δ = 1/10`
(`β(1 + g)^{1−θ} ≤ 0.55 < 1`). -/
theorem exercise_8_25_instance :
    Primitives (fun k => 1 / (1 + 1 / 10) * k ^ (1 / 2 : ℝ) + 0)
      (fun c => 1 / (1 - 1 / 2) * c ^ (1 - 1 / 2 : ℝ) + 0)
      (1 / 2 * (1 + 1 / 10) ^ (1 - 1 / 2 : ℝ)) ((1 / 10 + 1 / 10) / (1 + 1 / 10)) := by
  have h : (1 + 1 / 10 : ℝ) ^ (1 - 1 / 2 : ℝ) ≤ (1 + 1 / 10) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [Real.rpow_one] at h
  exact exercise_8_25_primitives (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)

end Acemoglu.NeoclassicalGrowth
