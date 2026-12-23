/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluTechnologyDiffusion.BenchmarkDiffusion
import AcemogluNeoclassicalGrowth.Detrending

/-!
# Technology diffusion with consumer optimisation (Acemoglu §18.2.2)

Acemoglu, *Introduction to Modern Economic Growth*, §18.2.2, MS pp. 709–710, and
Exercises 18.8–18.9.

Each country has a CRRA household (18.6) with discount rate `ρ − nⱼ`. With `c = C/(AⱼL)`
(consumption per effective worker) and `gⱼ(t) = Ȧⱼ/Aⱼ` from §18.2.1, the normalised system is
`k̇ = f(k) − c − (nⱼ + gⱼ(t) + δ)k`, `ċ/c = (f'(k) − δ − ρ)/θ − gⱼ(t)`
(`diffusionRamseyPath`), which is non-autonomous until `gⱼ(t)` has converged to `g`.

* `section_18_2_2_resource`, `section_18_2_2_euler`: the two equations from the aggregate
  resource constraint and the per-capita Euler equation `c̃̇/c̃ = (f'(k) − δ − ρ)/θ`.
* `proposition_18_3_steady_state`: the unique steady state `(a*, k*, c*)` with (18.5),
  `f'(k*) = ρ + δ + θg`, `c* = f(k*) − (n + g + δ)k* > 0`, and per-capita consumption growing
  at `g`. Reuses Chapter 8's `proposition_8_6` (Cass model with `(d, m) = (ρ − n − (1 − θ)g,
  n + g + δ)`).
* `proposition_18_3_limit`: every equilibrium path that converges (to positive limits) with
  `gⱼ(t) → g` converges to `(k*, c*)` (via `diffusion_deriv_limit_zero`).
* `diffusionSaddleStatement`: existence of a convergent path from every `k(0) > 0` for a given
  technology growth path `gⱼ(·)`. For the non-autonomous system this is the stable manifold of an
  asymptotically autonomous flow, deferred under the programme's decision 6. Proved instances:
  `diffusionSaddleStatement_const` (constant `gⱼ = g`, from Chapter 8's `proposition_8_7`) and
  `diffusionSaddleStatement_at_gap_star` (a country starting at `aⱼ(0) = aⱼ*`).
* `proposition_18_3` (= Exercise 18.8 (2), as far as proved): assembles the above, the gap
  convergence `aⱼ → aⱼ*`, and global saddle-path convergence under `diffusionSaddleStatement`;
  `proposition_18_3_instance`: Cobb–Douglas and CRRA satisfy its primitive hypotheses.
* `exercise_18_8_1`: the transversality condition at the steady state holds iff
  `ρ − nⱼ > (1 − θ)g` (Chapter 8's `equation_8_32`).
* `proposition_18_3_needs_rho_gt_n`: with `θ > 1` and `ρ ≤ nⱼ` (allowed by the printed
  condition) the objective (18.6) diverges (Chapter 8's `detrend_objective_diverges`), so
  `ρ > nⱼ` is also needed.
* `exercise_18_9`: heterogeneous discount rates `ρⱼ`: unique steady states, common growth rate
  `g`, and more patient countries have more effective capital per worker.
-/

namespace Acemoglu.TechnologyDiffusion

open Set Filter Topology
open RamseyCassKoopmans AKMM.ContinuousTime

section DiffusionRamsey

/-- The normalised equilibrium system of §18.2.2 (MS p. 709) for one country, given its
technology growth path `gⱼ(·)`: positive `k, c`, the resource constraint
`k̇ = f(k) − c − (n + gⱼ(t) + δ)k` and the normalised Euler equation
`ċ/c = (f'(k) − δ − ρ)/θ − gⱼ(t)` (for `t > 0`, as in Chapter 8). -/
def diffusionRamseyPath (f : ℝ → ℝ) (θ ρ n δ : ℝ) (gj k c : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → 0 < k t) ∧ (∀ t, 0 ≤ t → 0 < c t) ∧
    (∀ t, 0 ≤ t → HasDerivAt k (f (k t) - c t - (n + gj t + δ) * k t) t) ∧
    (∀ t, 0 < t → HasDerivAt c (c t * ((deriv f (k t) - δ - ρ) / θ - gj t)) t)

/-- Acemoglu, §18.2.2, MS p. 709: from `K̇ = F(K, AⱼL) − C − δK`, constant returns,
`Ȧⱼ = gⱼAⱼ` and `L̇ = nL`, `k = K/(AⱼL)` obeys `k̇ = f(k) − c − (n + gⱼ + δ)k` with
`c = C/(AⱼL)` and `f(k) = F(k, 1)`. -/
theorem section_18_2_2_resource {F : ℝ → ℝ → ℝ} {K C Aj L : ℝ → ℝ} {δ n gj t : ℝ}
    (hA : 0 < Aj t) (hL : 0 < L t)
    (hCRS : F (K t) (Aj t * L t) = Aj t * L t * F (K t / (Aj t * L t)) 1)
    (hK : HasDerivAt K (F (K t) (Aj t * L t) - C t - δ * K t) t)
    (hAd : HasDerivAt Aj (gj * Aj t) t) (hLd : HasDerivAt L (n * L t) t) :
    HasDerivAt (fun u => K u / (Aj u * L u))
      (F (K t / (Aj t * L t)) 1 - C t / (Aj t * L t) - (n + gj + δ) * (K t / (Aj t * L t)))
      t := by
  have hE : HasDerivAt (fun u => Aj u * L u) ((n + gj) * (Aj t * L t)) t :=
    (hAd.mul hLd).congr_deriv (by ring)
  refine (hK.div hE (mul_pos hA hL).ne').congr_deriv ?_
  rw [hCRS]
  field_simp
  ring

/-- Acemoglu, §18.2.2, MS pp. 709–710: the per-capita Euler equation
`c̃̇/c̃ = (r − ρ)/θ` and `Ȧⱼ = gⱼAⱼ` give `ċ/c = (r − ρ)/θ − gⱼ` for `c = c̃/Aⱼ`. -/
theorem section_18_2_2_euler {ct Aj : ℝ → ℝ} {r ρ θ gj t : ℝ} (hA : 0 < Aj t)
    (hc : HasDerivAt ct (ct t * ((r - ρ) / θ)) t) (hAd : HasDerivAt Aj (gj * Aj t) t) :
    HasDerivAt (fun u => ct u / Aj u) (ct t / Aj t * ((r - ρ) / θ - gj)) t := by
  refine (hc.div hAd hA.ne').congr_deriv ?_
  field_simp

/-- Acemoglu, Proposition 18.3 (steady state), MS p. 709. Under `P` (which contains
`ρ − n > (1 − θ)g` as `d > 0` and the neoclassical and CRRA assumptions): `f'(k) = ρ + δ + θg`
has a unique positive root `k*`; `c* = f(k*) − (n + g + δ)k* > 0`; the steady states of the
system ((18.4) with `diffusionRamseyPath`) are exactly `(a*, k*, c*)`; and per-capita
consumption `Aⱼ(t)c* = a* A(0)e^{gt} c*` grows at `g`. Reuses Chapter 8's `proposition_8_6`. -/
theorem proposition_18_3_steady_state {f : ℝ → ℝ} {θ ρ n δ σ g lam A0 : ℝ} (hσ : 0 < σ)
    (hβ : 0 < σ + g - lam) (hθ : 0 < θ)
    (P : CassPrimitives f (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ)) :
    (∃! k : ℝ, 0 < k ∧ deriv f k = ρ + δ + θ * g) ∧
    deriv f (cassSteady P) = ρ + δ + θ * g ∧
    cassSteadyConsumption P = f (cassSteady P) - (n + g + δ) * cassSteady P ∧
    0 < cassSteadyConsumption P ∧
    (∀ x k c : ℝ, 0 < k → 0 < c →
      ((σ - (σ + g - lam) * x = 0 ∧ f k - c - (n + diffusionTechGrowth σ lam x + δ) * k = 0 ∧
          c * ((deriv f k - δ - ρ) / θ - diffusionTechGrowth σ lam x) = 0) ↔
        (x = diffusionGapStar σ g lam ∧ k = cassSteady P ∧ c = cassSteadyConsumption P))) ∧
    ∀ t, HasDerivAt (fun u => diffusionGapStar σ g lam * (A0 * Real.exp (g * u)) *
        cassSteadyConsumption P)
      (g * (diffusionGapStar σ g lam * (A0 * Real.exp (g * t)) * cassSteadyConsumption P)) t := by
  obtain ⟨hex, hks, hcs, hcpos, -⟩ :=
    Acemoglu.NeoclassicalGrowth.proposition_8_6 (A₀ := A0) P
  have gstar := diffusionTechGrowth_star (g := g) (lam := lam) hσ
  have hθ0 := hθ.ne'
  refine ⟨hex, hks, hcs, hcpos, fun x k c hk hc => ⟨?_, ?_⟩, fun t => ?_⟩
  · rintro ⟨hx, hke, hce⟩
    have hx' := (diffusionGapStar_spec hβ x).mp hx
    rw [hx', gstar] at hke hce
    have hr : (deriv f k - δ - ρ) / θ - g = 0 := by
      rcases mul_eq_zero.mp hce with h | h
      · exact absurd h hc.ne'
      · exact h
    have hd : deriv f k = ρ - n - (1 - θ) * g + (n + g + δ) := by
      field_simp at hr
      linarith
    have hkk := (cassSteady_eq P hk hd).symm
    refine ⟨hx', hkk, ?_⟩
    rw [hcs, ← hkk]
    linarith
  · rintro ⟨hx, hkk, hcc⟩
    have hx0 : σ - (σ + g - lam) * x = 0 := (diffusionGapStar_spec hβ x).mpr hx
    rw [hx, gstar, hkk, hcc, hks, hcs]
    refine ⟨hx ▸ hx0, by ring, ?_⟩
    field_simp
    ring
  · have hE : HasDerivAt (fun u => A0 * Real.exp (g * u)) (g * (A0 * Real.exp (g * t))) t := by
      have := ((hasDerivAt_id t).const_mul g).exp.const_mul A0
      refine this.congr_deriv ?_
      simp only [id]
      ring
    exact ((hE.const_mul (diffusionGapStar σ g lam)).mul_const
      (cassSteadyConsumption P)).congr_deriv (by ring)

/-- A differentiable function on `(0, ∞)` that converges cannot have a derivative converging to
a nonzero limit (mean value theorem; a `t > 0` version of EconomicGrowth's
`derivative_limit_zero`). -/
theorem diffusion_deriv_limit_zero {x dx : ℝ → ℝ} {l v : ℝ}
    (hd : ∀ t, 0 < t → HasDerivAt x (dx t) t) (hl : Tendsto x atTop (𝓝 l))
    (hv : Tendsto dx atTop (𝓝 v)) : v = 0 := by
  have key : ∀ {x dx : ℝ → ℝ} {l v : ℝ}, (∀ t, 0 < t → HasDerivAt x (dx t) t) →
      Tendsto x atTop (𝓝 l) → Tendsto dx atTop (𝓝 v) → 0 < v → False := by
    intro x dx l v hd hl hv hv0
    obtain ⟨A, hA⟩ := eventually_atTop.mp
      ((hl.eventually (Metric.ball_mem_nhds l one_pos)).and
        (hv.eventually (lt_mem_nhds (half_lt_self hv0))))
    set A0 := max A 1
    set B := A0 + 4 / v
    have hAB : A0 < B := by have := div_pos (by norm_num : (0 : ℝ) < 4) hv0; linarith
    have hA0 : A ≤ A0 := le_max_left _ _
    have hA1 : 1 ≤ A0 := le_max_right _ _
    obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (f := x) (f' := dx) hAB
      (fun u hu => (hd u (by linarith [hu.1])).continuousAt.continuousWithinAt)
      (fun u hu => hd u (by linarith [hu.1]))
    have hdξ := (hA ξ (by linarith [hξ.1])).2
    rw [hξe, lt_div_iff₀ (sub_pos.mpr hAB)] at hdξ
    have hBA : B - A0 = 4 / v := by simp only [B]; ring
    rw [hBA] at hdξ
    have h4 : v / 2 * (4 / v) = 2 := by field_simp; norm_num
    have h1 := (hA B (by linarith)).1
    have h2 := (hA A0 hA0).1
    rw [Real.dist_eq, abs_lt] at h1 h2
    linarith
  rcases lt_trichotomy v 0 with h | h | h
  · exact (key (x := fun t => -x t) (dx := fun t => -dx t) (fun t ht => (hd t ht).neg) hl.neg
      hv.neg (by linarith)).elim
  · exact h
  · exact (key hd hl hv h).elim

/-- Acemoglu, Proposition 18.3, MS pp. 709–710: if an equilibrium path (`diffusionRamseyPath`)
with `gⱼ(t) → g` converges to positive limits `(k̄, c̄)`, then `(k̄, c̄) = (k*, c*)`: the
steady state is the only possible limit of the non-autonomous system. -/
theorem proposition_18_3_limit {f : ℝ → ℝ} {θ ρ n δ g : ℝ} (hθ : 0 < θ)
    (P : CassPrimitives f (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    {gj k c : ℝ → ℝ} {kbar cbar : ℝ} (hpath : diffusionRamseyPath f θ ρ n δ gj k c)
    (hg : Tendsto gj atTop (𝓝 g)) (hk : Tendsto k atTop (𝓝 kbar))
    (hc : Tendsto c atTop (𝓝 cbar)) (hkb : 0 < kbar) (hcb : 0 < cbar) :
    kbar = cassSteady P ∧ cbar = cassSteadyConsumption P := by
  obtain ⟨-, -, hkd, hcd⟩ := hpath
  have hθ0 := hθ.ne'
  have fcont : ContinuousAt f kbar := (P.f_diff kbar hkb).continuousAt
  have f'cont : ContinuousAt (deriv f) kbar := P.f_prime_cont.continuousAt (Ioi_mem_nhds hkb)
  have hv1 := diffusion_deriv_limit_zero (x := k)
    (dx := fun t => f (k t) - c t - (n + gj t + δ) * k t) (fun t ht => hkd t ht.le) hk
    (((fcont.tendsto.comp hk).sub hc).sub (((hg.const_add n).add_const δ).mul hk))
  have hv2 := diffusion_deriv_limit_zero (x := c)
    (dx := fun t => c t * ((deriv f (k t) - δ - ρ) / θ - gj t)) hcd hc
    (hc.mul (((((f'cont.tendsto.comp hk).sub_const δ).sub_const ρ).div_const θ).sub hg))
  have hr : (deriv f kbar - δ - ρ) / θ - g = 0 := by
    rcases mul_eq_zero.mp hv2 with h | h
    · exact absurd h hcb.ne'
    · exact h
  have hd : deriv f kbar = ρ - n - (1 - θ) * g + (n + g + δ) := by
    field_simp at hr
    linarith
  have hkk := (cassSteady_eq P hkb hd).symm
  refine ⟨hkk, ?_⟩
  change cbar = f (cassSteady P) - (n + g + δ) * cassSteady P
  rw [← hkk]
  linarith

/-- Global saddle-path stability for a given technology growth path `gⱼ(·)`: from every
`k(0) > 0` there is an equilibrium path (`diffusionRamseyPath`) converging to `(ks, cs)`. For a
non-constant `gⱼ` this is the stable manifold of an asymptotically autonomous planar flow, not
proved here (programme decision 6); it enters Proposition 18.3 as a hypothesis, with the proved
instances `diffusionSaddleStatement_const` and `diffusionSaddleStatement_at_gap_star`. -/
def diffusionSaddleStatement (f : ℝ → ℝ) (θ ρ n δ : ℝ) (gj : ℝ → ℝ) (ks cs : ℝ) : Prop :=
  ∀ k0 : ℝ, 0 < k0 → ∃ k c : ℝ → ℝ, k 0 = k0 ∧ diffusionRamseyPath f θ ρ n δ gj k c ∧
    Tendsto k atTop (𝓝 ks) ∧ Tendsto c atTop (𝓝 cs)

/-- Instance of `diffusionSaddleStatement`: with a constant technology growth rate `gⱼ ≡ g` the
system is Chapter 8's normalised Cass model, whose global saddle path is `proposition_8_7`. -/
theorem diffusionSaddleStatement_const {f : ℝ → ℝ} {θ ρ n δ g : ℝ} (hθ : 0 < θ)
    (hθ1 : θ ≠ 1) (P : CassPrimitives f (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ)) :
    diffusionSaddleStatement f θ ρ n δ (fun _ => g) (cassSteady P)
      (cassSteadyConsumption P) := by
  intro k0 hk0
  obtain ⟨k, c, μ, h0, hsol, hk, heul, -, hlim, hclim, -⟩ :=
    Acemoglu.NeoclassicalGrowth.proposition_8_7 hθ hθ1 P hk0
  have hθ0 := hθ.ne'
  refine ⟨k, c, h0, ⟨hk, hsol.1, fun t ht => ?_, fun t ht => ?_⟩, hlim, hclim⟩
  · exact (hsol.2.2.1 t ht).congr_deriv (by ring)
  · refine (heul t ht).congr_deriv ?_
    field_simp

/-- A country starting at its steady-state gap, `a(0) = a*`, stays there, so `gⱼ(t) = g`. -/
theorem diffusion_gap_const {σ g lam : ℝ} (hσ : 0 < σ) (hβ : 0 < σ + g - lam) {a : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t)
    (ha0 : a 0 = diffusionGapStar σ g lam) (t : ℝ) :
    diffusionTechGrowth σ lam (a t) = g := by
  rw [diffusion_gap_closed_form hβ ha t]
  unfold diffusionGapPath
  rw [ha0, sub_self, zero_mul, add_zero]
  exact diffusionTechGrowth_star hσ

/-- Instance of the hypothesis of `proposition_18_3`: a country with `a(0) = a*`. -/
theorem diffusionSaddleStatement_at_gap_star {f : ℝ → ℝ} {θ ρ n δ σ g lam : ℝ} (hσ : 0 < σ)
    (hβ : 0 < σ + g - lam) (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (P : CassPrimitives f (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ)) {a : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t)
    (ha0 : a 0 = diffusionGapStar σ g lam) :
    diffusionSaddleStatement f θ ρ n δ (fun t => diffusionTechGrowth σ lam (a t))
      (cassSteady P) (cassSteadyConsumption P) := by
  have : (fun t => diffusionTechGrowth σ lam (a t)) = fun _ => g :=
    funext (diffusion_gap_const hσ hβ ha ha0)
  rw [this]
  exact diffusionSaddleStatement_const hθ hθ1 P

/-- Acemoglu, Proposition 18.3, MS pp. 709–710 (= Exercise 18.8 (2), p. 745). With
`ρ − n > (1 − θ)g` (inside `P`), `σ > 0`, `λ < g`: the unique steady state has (18.5) and
`f'(k*) = ρ + δ + θg`; `a(t) → a*` and `gⱼ(t) → g` from every `a(0) > 0`; every convergent
equilibrium path converges to `(k*, c*)`; and, given `diffusionSaddleStatement` for the
country's own `gⱼ(·)` (proved when `a(0) = a*`), from every `k(0) > 0` there is an equilibrium
path converging to `(k*, c*)`. -/
theorem proposition_18_3 {f : ℝ → ℝ} {θ ρ n δ σ g lam : ℝ} (hσ : 0 < σ) (hlam : lam < g)
    (hθ : 0 < θ) (P : CassPrimitives f (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    {a : ℝ → ℝ} (ha : ∀ t, HasDerivAt a (σ - (σ + g - lam) * a t) t)
    (hsaddle : diffusionSaddleStatement f θ ρ n δ (fun t => diffusionTechGrowth σ lam (a t))
      (cassSteady P) (cassSteadyConsumption P)) :
    (∃! k : ℝ, 0 < k ∧ deriv f k = ρ + δ + θ * g) ∧
    deriv f (cassSteady P) = ρ + δ + θ * g ∧ 0 < cassSteadyConsumption P ∧
    Tendsto a atTop (𝓝 (diffusionGapStar σ g lam)) ∧
    Tendsto (fun t => diffusionTechGrowth σ lam (a t)) atTop (𝓝 g) ∧
    (∀ k c : ℝ → ℝ, ∀ kbar cbar : ℝ,
      diffusionRamseyPath f θ ρ n δ (fun t => diffusionTechGrowth σ lam (a t)) k c →
      Tendsto k atTop (𝓝 kbar) → Tendsto c atTop (𝓝 cbar) → 0 < kbar → 0 < cbar →
      kbar = cassSteady P ∧ cbar = cassSteadyConsumption P) ∧
    diffusionSaddleStatement f θ ρ n δ (fun t => diffusionTechGrowth σ lam (a t))
      (cassSteady P) (cassSteadyConsumption P) := by
  have hβ : 0 < σ + g - lam := by linarith
  obtain ⟨hex, hks, -, hcpos, -⟩ :=
    proposition_18_3_steady_state (lam := lam) (A0 := 1) hσ hβ hθ P
  exact ⟨hex, hks, hcpos, diffusion_gap_tendsto hβ ha, diffusion_growth_tendsto hσ hβ ha,
    fun k c kbar cbar hp hk hc hkb hcb =>
      proposition_18_3_limit hθ P hp (diffusion_growth_tendsto hσ hβ ha) hk hc hkb hcb,
    hsaddle⟩

/-- Non-vacuity of Proposition 18.3: Cobb–Douglas `f(k) = k^α` with CRRA utility satisfies its
primitive hypotheses whenever `ρ − n > (1 − θ)g` and `n + g + δ > 0`. -/
theorem proposition_18_3_instance {α θ ρ n δ g : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ)
    (hθ1 : θ ≠ 1) (hd : ρ - n > (1 - θ) * g) (hm : 0 < n + g + δ) :
    CassPrimitives (fun k : ℝ => k ^ α) (crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ) :=
  ramseySaddle_primitives hα0 hα1 hθ hθ1 (by linarith) hm

/-- Acemoglu, Exercise 18.8 (1), MS p. 745: the transversality condition at the steady state
(the steady capital stock valued at the shadow price decaying at rate `ρ − n − (1 − θ)g`)
holds iff `ρ − nⱼ > (1 − θ)g`. Chapter 8's `equation_8_32`. -/
theorem exercise_18_8_1 {ρ n θ g ks : ℝ} (hks : 0 < ks) :
    Tendsto (fun t => ks * Real.exp (-(ρ - (1 - θ) * g - n) * t)) atTop (𝓝 0) ↔
      ρ - n > (1 - θ) * g :=
  Acemoglu.NeoclassicalGrowth.equation_8_32 hks

/-- Correction to Proposition 18.3 (as to Props 8.6–8.7): the printed condition
`ρ − nⱼ > (1 − θ)g` allows `ρ ≤ nⱼ` when `θ > 1`; then (18.6) diverges to `+∞` along every
per-capita consumption path with `c̃^{1−θ} ≤ 1/2`, because of its constant term, so the
household problem is not well posed and `ρ > nⱼ` is also needed. Chapter 8's
`detrend_objective_diverges`; `proposition_18_3_needs_rho_gt_n_params` gives parameters. -/
theorem proposition_18_3_needs_rho_gt_n {θ ρ n : ℝ} (hθ : 1 < θ) (hρn : ρ ≤ n)
    {c : ℝ → ℝ} (hc : ∀ t, 0 ≤ t → 0 < c t) (hcc : ContinuousOn c (Ici 0))
    (hhalf : ∀ t, 0 ≤ t → c t ^ (1 - θ) ≤ 1 / 2) :
    Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-(ρ - n) * t) * crraUtility θ (c t)) atTop
      atTop :=
  Acemoglu.NeoclassicalGrowth.detrend_objective_diverges hθ hρn hc hcc hhalf

/-- Parameters for the correction: `θ = 2`, `g = 1`, `ρ = nⱼ = 0` satisfy the printed condition
`ρ − nⱼ > (1 − θ)g` but not `ρ > nⱼ`. -/
theorem proposition_18_3_needs_rho_gt_n_params :
    (0 : ℝ) - 0 > (1 - 2) * 1 ∧ ¬ ((0 : ℝ) > 0) :=
  Acemoglu.NeoclassicalGrowth.assumption_4_without_4'

/-- Acemoglu, Exercise 18.9 (1), MS p. 746: with country-specific `ρⱼ` (and `nⱼ`), each
country has a unique steady state with `f'(kⱼ*) = ρⱼ + δ + θg` and `cⱼ* > 0`; per-capita
consumption `aⱼ* A(0)e^{gt} cⱼ*` grows at the common rate `g`; and more patient countries
(`ρᵢ < ρⱼ`) have more capital per effective worker. Part (3) (saddle-path stability) is
`proposition_18_3` country by country; part (2) (intuition) is not formalised. -/
theorem exercise_18_9 {ι : Type*} {f : ℝ → ℝ} {θ δ g A0 : ℝ} (ρ n σ lam : ι → ℝ)
    (hσ : ∀ j, 0 < σ j) (hβ : ∀ j, 0 < σ j + g - lam j) (hθ : 0 < θ)
    (P : ∀ j, CassPrimitives f (crraUtility θ) (ρ j - n j - (1 - θ) * g) (n j + g + δ))
    (j : ι) :
    (∃! k : ℝ, 0 < k ∧ deriv f k = ρ j + δ + θ * g) ∧
    deriv f (cassSteady (P j)) = ρ j + δ + θ * g ∧ 0 < cassSteadyConsumption (P j) ∧
    (∀ t, HasDerivAt (fun u => diffusionGapStar (σ j) g (lam j) * (A0 * Real.exp (g * u)) *
        cassSteadyConsumption (P j))
      (g * (diffusionGapStar (σ j) g (lam j) * (A0 * Real.exp (g * t)) *
        cassSteadyConsumption (P j))) t) ∧
    ∀ i, ρ i < ρ j → cassSteady (P j) < cassSteady (P i) := by
  obtain ⟨hex, hks, -, hcpos, -, hgrow⟩ :=
    proposition_18_3_steady_state (lam := lam j) (A0 := A0) (hσ j) (hβ j) hθ (P j)
  refine ⟨hex, hks, hcpos, hgrow, fun i hi => ?_⟩
  have hanti : StrictAntiOn (deriv f) (Ioi 0) :=
    ((P j).f_conc.subset Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv (P j).f_diff
  have hkis := (proposition_18_3_steady_state (lam := lam i) (A0 := A0) (hσ i) (hβ i) hθ
    (P i)).2.1
  have hki := (cassSteady_spec (P i)).1
  have hkj := (cassSteady_spec (P j)).1
  by_contra hle
  have := hanti.antitoneOn (mem_Ioi.mpr hki) (mem_Ioi.mpr hkj) (not_lt.mp hle)
  rw [hks, hkis] at this
  linarith

end DiffusionRamsey

end Acemoglu.TechnologyDiffusion
