/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluSchumpeterian.QualityLadderValue
import AcemogluNeoclassicalGrowth.Household

/-! # The baseline quality-ladder model: equilibrium, balanced growth, no transitional dynamics

Acemoglu, §14.1.2–14.1.3 (MS pp. 510–513), Propositions 14.1–14.2 and Exercises 14.3–14.4
(MS pp. 555–556).

**The equilibrium** (`QualityLadderEquilibrium`) is stated per unit of quality, with the static
allocation (14.6)–(14.11) substituted: `Q` (average quality), `C`, the common replacement rate
`z` (continuous; the R&D spending is `Z = zQ/η`), the interest rate `r` (continuous) and the
value per unit of quality `v = V/q`. On `[0, ∞)`: `Q̇ = (λ−1)zQ` (14.20); `z ≥ 0`; the resource
constraint (14.1) as `C + zQ/η = κQ` (`qualityLadder_resource_iff`); the Euler equation (14.14)
with `C > 0`; the value is the present value of the profit flow `βL` discounted at `r + z`
(14.12); free entry (14.13) `ληv ≤ 1` with complementary slackness; the TVC (14.15)
`e^{−∫r}·vQ → 0`.

* **Free entry binds at every date** when `ρ < ληβL` (`qualityLadder_free_entry_binds`): where
  `ληv < 1` there is no research, so `C = κQ` is locally constant and `r = ρ`
  (`qualityLadder_rate_no_entry`), and then `v̇ = ρv − βL` drives `v` below zero (a barrier
  argument, as in our Chapter 13 proof). Then `r + z = ληβL` (14.18) at every date
  (`qualityLadder_rate_of_entry`).
* **No transitional dynamics**: with `r + z = ληβL`, the ratio `w = Q/C` solves the *linear*
  equation `ẇ = B c*(w − 1/c*)` with `B c* > 0`. If `w(0) < 1/c*`, `w` turns negative; if
  `w(0) > 1/c*`, `∫ C/Q` stays bounded and the market value `e^{−∫r}Q/(λη)` stays bounded away
  from `0`, against the TVC. Hence `w ≡ 1/c*` (`qualityLadder_path_of_entry`).
* The balanced path is an equilibrium (`qualityLadder_bgp_equilibrium`).
* Proposition 14.1 (`proposition_14_1`), Proposition 14.2 (`proposition_14_2`), (14.21)
  (`equation_14_21`), Exercise 14.3 (household optimality via Chapter 8's
  `household_sufficiency`, and the TVC criterion, `exercise_14_3`, `qualityLadder_tvc_iff`),
  Exercise 14.4 (`exercise_14_4`).
* **(14.22) is sufficient, not necessary**: the TVC holds iff `(1−θ)(λ−1)ηβL < ρ`, which the
  printed `(1−θ)ληβL < ρ` implies (`equation_14_22_sufficient`); at `β = θ = 1/2`, `λ = 2`,
  `η = L = 1`, `ρ = 3/10` the printed condition fails while the equilibrium exists
  (`equation_14_22_not_necessary`).
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set MeasureTheory

section QualityLadderEquilibrium

/-- Acemoglu, §14.1.2, MS pp. 510–511: **an equilibrium of the baseline quality-ladder model**,
per unit of quality (see the module docstring for the conditions). -/
structure QualityLadderEquilibrium (β lam η L ρ θ Q0 : ℝ) (Q C z r v : ℝ → ℝ) : Prop where
  init : Q 0 = Q0
  r_cont : Continuous r
  z_cont : Continuous z
  qdot : ∀ t, 0 ≤ t → HasDerivAt Q ((lam - 1) * z t * Q t) t
  z_nonneg : ∀ t, 0 ≤ t → 0 ≤ z t
  resource : ∀ t, 0 ≤ t → C t + z t * Q t / η = qualityLadder_kappa β L * Q t
  c_pos : ∀ t, 0 ≤ t → 0 < C t
  euler : ∀ t, 0 ≤ t → HasDerivAt C (C t * ((r t - ρ) / θ)) t
  value : ∀ t, 0 ≤ t →
    Tendsto (qualityLadder_pv (fun s => r s + z s) (fun _ => β * L) t) atTop (𝓝 (v t))
  free_entry : ∀ t, 0 ≤ t → lam * η * v t ≤ 1
  slack : ∀ t, 0 ≤ t → (lam * η * v t - 1) * z t = 0
  tvc : Tendsto (fun t => Real.exp (-∫ s in (0 : ℝ)..t, r s) * (Q t * v t)) atTop (𝓝 0)

/-- Acemoglu, (14.21), MS p. 513: the BGP growth rate `g* = (ληβL − ρ)/(θ + (λ−1)⁻¹)`. -/
noncomputable def qualityLadder_g (β lam η L ρ θ : ℝ) : ℝ :=
  (lam * η * β * L - ρ) / (θ + 1 / (lam - 1))

/-- Acemoglu, Proposition 14.1, MS p. 513: the BGP rate of innovation `z* = g*/(λ−1)`. -/
noncomputable def qualityLadder_z (β lam η L ρ θ : ℝ) : ℝ :=
  qualityLadder_g β lam η L ρ θ / (lam - 1)

/-- Acemoglu, (14.19), MS p. 512: the BGP interest rate `r* = θg* + ρ`. -/
noncomputable def qualityLadder_r (β lam η L ρ θ : ℝ) : ℝ := θ * qualityLadder_g β lam η L ρ θ + ρ

/-- The BGP consumption–quality ratio `c* = κ − z*/η`. -/
noncomputable def qualityLadder_c (β lam η L ρ θ : ℝ) : ℝ :=
  qualityLadder_kappa β L - qualityLadder_z β lam η L ρ θ / η

/-- The identities of the balanced path: `((λ−1)θ + 1)z* = ληβL − ρ`, `g* = (λ−1)z*` and
`r* + z* = ληβL`. -/
theorem qualityLadder_bgp_identities {β lam η L ρ θ : ℝ} (hlam : 1 < lam) (hθ : 0 < θ) :
    ((lam - 1) * θ + 1) * qualityLadder_z β lam η L ρ θ = lam * η * β * L - ρ ∧
      qualityLadder_g β lam η L ρ θ = (lam - 1) * qualityLadder_z β lam η L ρ θ ∧
      qualityLadder_r β lam η L ρ θ + qualityLadder_z β lam η L ρ θ = lam * η * β * L := by
  have hl : 0 < lam - 1 := by linarith
  have hd : 0 < θ + 1 / (lam - 1) := by positivity
  have h1 : ((lam - 1) * θ + 1) * qualityLadder_z β lam η L ρ θ = lam * η * β * L - ρ := by
    unfold qualityLadder_z qualityLadder_g
    field_simp
  have h2 : qualityLadder_g β lam η L ρ θ = (lam - 1) * qualityLadder_z β lam η L ρ θ := by
    unfold qualityLadder_z; field_simp
  refine ⟨h1, h2, ?_⟩
  unfold qualityLadder_r
  rw [h2]
  linarith

/-- Acemoglu, (14.18)–(14.21), MS pp. 512–513: if `r* + z* = ληβL`, `r* = θg* + ρ` and
`g* = (λ−1)z*`, then `g*` is (14.21) and `z* = g*/(λ−1)` (AKMM `eq_13_66`). -/
theorem equation_14_21 {β lam η L ρ θ rs zs gs : ℝ} (hlam : 1 < lam) (hθ : 0 < θ)
    (h18 : rs + zs = lam * η * (β * L)) (h19 : rs = θ * gs + ρ) (h20 : gs = (lam - 1) * zs) :
    gs = qualityLadder_g β lam η L ρ θ ∧ zs = qualityLadder_z β lam η L ρ θ ∧
      rs = qualityLadder_r β lam η L ρ θ := by
  have h := AKMM.Growth.eq_13_66 hlam hθ h18 h19 h20
  have hg : gs = qualityLadder_g β lam η L ρ θ := by
    rw [h.1]; unfold qualityLadder_g; ring_nf
  have hl : (lam - 1) ≠ 0 := by linarith
  refine ⟨hg, ?_, by rw [h19, hg]; rfl⟩
  unfold qualityLadder_z
  rw [← hg, h20]
  field_simp

/-- The TVC on the balanced path: `g* < r*` iff `(1−θ)(λ−1)ηβL < ρ`. -/
theorem qualityLadder_tvc_iff {β lam η L ρ θ : ℝ} (hlam : 1 < lam) (hθ : 0 < θ) :
    qualityLadder_g β lam η L ρ θ < qualityLadder_r β lam η L ρ θ ↔
      (1 - θ) * (lam - 1) * (η * β * L) < ρ := by
  obtain ⟨h1, h2, -⟩ := qualityLadder_bgp_identities (β := β) (η := η) (L := L) (ρ := ρ) hlam hθ
  have hl : 0 < lam - 1 := by linarith
  set zs := qualityLadder_z β lam η L ρ θ
  have hD : 0 < (lam - 1) * θ + 1 := by positivity
  unfold qualityLadder_r
  rw [h2]
  constructor
  · intro h
    have : (1 - θ) * (lam - 1) * zs < ρ := by linarith
    have e : (1 - θ) * (lam - 1) * (((lam - 1) * θ + 1) * zs) <
        ρ * ((lam - 1) * θ + 1) := by nlinarith
    rw [h1] at e
    nlinarith
  · intro h
    have e : (1 - θ) * (lam - 1) * (lam * η * β * L - ρ) < ρ * ((lam - 1) * θ + 1) := by
      nlinarith
    rw [← h1] at e
    have : (1 - θ) * (lam - 1) * zs < ρ := by
      by_contra hc
      push Not at hc
      nlinarith
    linarith

/-- Acemoglu, (14.22), MS p. 513: the printed condition `ρ > (1−θ)ληβL` implies the TVC
condition `ρ > (1−θ)(λ−1)ηβL` (for `ρ > 0`, `λ > 1`, `ηβL > 0`). -/
theorem equation_14_22_sufficient {β lam η L ρ θ : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ)
    (hK : 0 < η * β * L) (h : (1 - θ) * (lam * η * β * L) < ρ) :
    (1 - θ) * (lam - 1) * (η * β * L) < ρ := by
  rcases le_total θ 1 with hθ | hθ
  · have : (1 - θ) * (lam - 1) * (η * β * L) ≤ (1 - θ) * (lam * η * β * L) := by
      have : 0 ≤ (1 - θ) * (η * β * L) := mul_nonneg (by linarith) hK.le
      nlinarith
    linarith
  · have : (1 - θ) * (lam - 1) * (η * β * L) ≤ 0 := by
      have : 0 ≤ (lam - 1) * (η * β * L) := mul_nonneg (by linarith) hK.le
      nlinarith
    linarith

/-- On the balanced path `z* < ηβL` (from the TVC condition), so `c* = κ − z*/η > 0`. -/
theorem qualityLadder_c_pos {β lam η L ρ θ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 1 < lam)
    (hη : 0 < η) (hL : 0 < L) (hθ : 0 < θ) (htvc : (1 - θ) * (lam - 1) * (η * β * L) < ρ) :
    qualityLadder_z β lam η L ρ θ < η * β * L ∧ 0 < qualityLadder_c β lam η L ρ θ := by
  obtain ⟨h1, -, -⟩ := qualityLadder_bgp_identities (β := β) (η := η) (L := L) (ρ := ρ) hlam hθ
  have hl : 0 < lam - 1 := by linarith
  have hD : 0 < (lam - 1) * θ + 1 := by positivity
  have hz : qualityLadder_z β lam η L ρ θ < η * β * L := by
    by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_left hc hD.le
    nlinarith
  refine ⟨hz, ?_⟩
  unfold qualityLadder_c
  have hk := qualityLadder_profit_lt_kappa hβ0 hβ1 hL
  have : qualityLadder_z β lam η L ρ θ / η < β * L := by
    rw [div_lt_iff₀ hη]; linarith
  linarith

/-- In an equilibrium the value per unit of quality solves (14.12) (from `equation_14_12`). -/
theorem qualityLadder_hjb {β lam η L ρ θ Q0 : ℝ} {Q C z r v : ℝ → ℝ}
    (hE : QualityLadderEquilibrium β lam η L ρ θ Q0 Q C z r v) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt v ((r t + z t) * v t - β * L) (Ici t) t ∧
      (0 < t → HasDerivAt v ((r t + z t) * v t - β * L) t) :=
  equation_14_12 hE.r_cont hE.z_cont continuous_const hE.value ht

/-- In an equilibrium, average quality is `Q(t) = Q(0)e^{(λ−1)∫_0^t z} > 0`. -/
theorem qualityLadder_Q_formula {β lam η L ρ θ Q0 : ℝ} {Q C z r v : ℝ → ℝ}
    (hE : QualityLadderEquilibrium β lam η L ρ θ Q0 Q C z r v) (hQ0 : 0 < Q0) {t : ℝ}
    (ht : 0 ≤ t) :
    Q t = Q0 * Real.exp (∫ s in (0 : ℝ)..t, (lam - 1) * z s) ∧ 0 < Q t := by
  have h := Acemoglu.NeoclassicalGrowth.household_linear_ode (b := fun s => (lam - 1) * z s)
    (continuous_const.mul hE.z_cont) (y := Q) (fun s hs => hE.qdot s hs) ht
  rw [hE.init] at h
  exact ⟨h, by rw [h]; positivity⟩

/-- Acemoglu, §14.1.3, MS p. 511: **where free entry is slack there is no research and the
interest rate is `ρ`**. If `ληv(t) < 1`, then by continuity there is no research just after `t`,
`C = κQ` with `Q` locally constant, `Ċ(t) = 0`, and (14.14) gives `r(t) = ρ`. -/
theorem qualityLadder_rate_no_entry {β lam η L ρ θ Q0 : ℝ} {Q C z r v : ℝ → ℝ}
    (hE : QualityLadderEquilibrium β lam η L ρ θ Q0 Q C z r v) (hθ : 0 < θ) {t : ℝ}
    (ht : 0 ≤ t) (hlt : lam * η * v t < 1) : r t = ρ ∧ z t = 0 := by
  have hVc : ContinuousWithinAt v (Ici t) t := (qualityLadder_hjb hE ht).1.continuousWithinAt
  have hev : ∀ᶠ s in 𝓝[≥] t, lam * η * v s < 1 :=
    (hVc.const_mul (lam * η)).eventually_lt_const hlt
  have hZ : ∀ᶠ s in 𝓝[≥] t, z s = 0 := by
    filter_upwards [hev, self_mem_nhdsWithin] with s hs hst
    rcases mul_eq_zero.mp (hE.slack s (ht.trans hst)) with h | h
    · linarith
    · exact h
  have hZt : z t = 0 := hZ.self_of_nhdsWithin (Set.mem_Ici.mpr le_rfl)
  have hCeq : C =ᶠ[𝓝[≥] t] fun s => qualityLadder_kappa β L * Q s := by
    filter_upwards [hZ, self_mem_nhdsWithin] with s hs hst
    have := hE.resource s (ht.trans hst)
    rw [hs, zero_mul, zero_div, add_zero] at this
    exact this
  have hCt : C t = qualityLadder_kappa β L * Q t := by
    have := hE.resource t ht
    rw [hZt, zero_mul, zero_div, add_zero] at this
    exact this
  have h1 : HasDerivWithinAt C (qualityLadder_kappa β L * ((lam - 1) * z t * Q t)) (Ici t) t :=
    ((hE.qdot t ht).const_mul _).hasDerivWithinAt.congr_of_eventuallyEq hCeq hCt
  have h2 := (uniqueDiffWithinAt_Ici t).eq_deriv _ (hE.euler t ht).hasDerivWithinAt h1
  rw [hZt, mul_zero, zero_mul, mul_zero] at h2
  refine ⟨?_, hZt⟩
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h (hE.c_pos t ht).ne'
  · rcases div_eq_zero_iff.mp h with h' | h'
    · linarith
    · exact absurd h' hθ.ne'

/-- Acemoglu, §14.1.3, MS pp. 511–512: **free entry binds at every date**. If `ρ < ληβL`, every
equilibrium has `ληv(t) = 1` for all `t ≥ 0`. If `ληv(t₁) < 1`, then wherever free entry is
slack, `r = ρ` and `z = 0`, so `v̇ = ρv − βL < 0`; a barrier argument keeps `v` below `v(t₁)`,
and then `v` falls at a rate bounded away from zero, becoming negative, while `v ≥ 0`. -/
theorem qualityLadder_free_entry_binds {β lam η L ρ θ Q0 : ℝ} {Q C z r v : ℝ → ℝ}
    (hE : QualityLadderEquilibrium β lam η L ρ θ Q0 Q C z r v) (hlam : 0 < lam) (hη : 0 < η)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hprof : 0 < β * L) (hgrow : ρ < lam * η * β * L) :
    ∀ t, 0 ≤ t → lam * η * v t = 1 := by
  have hle : 0 < lam * η := mul_pos hlam hη
  have hV0 : ∀ t, 0 ≤ t → 0 ≤ v t := fun t ht =>
    qualityLadder_value_nonneg (fun _ => hprof.le) hE.value ht
  by_contra hcon
  push Not at hcon
  obtain ⟨t1, ht1, hne⟩ := hcon
  have hlt1 : lam * η * v t1 < 1 := lt_of_le_of_ne (hE.free_entry t1 ht1) hne
  have hcont : ∀ b, ContinuousOn v (Icc t1 b) := fun b x hx => by
    rcases eq_or_lt_of_le (ht1.trans hx.1) with h0 | hpos
    · refine ((qualityLadder_hjb hE (ht1.trans hx.1)).1.continuousWithinAt).mono fun y hy => ?_
      rw [← h0]
      exact Set.mem_Ici.mpr (ht1.trans hy.1)
    · exact ((qualityLadder_hjb hE (ht1.trans hx.1)).2 hpos).continuousAt.continuousWithinAt
  set ε := 1 / (lam * η) - v t1 with hεdef
  have hε : 0 < ε := by
    have : v t1 < 1 / (lam * η) := by rw [lt_div_iff₀' hle]; exact hlt1
    linarith
  have hprofbd : ρ * (1 / (lam * η)) < β * L := by
    rw [mul_one_div, div_lt_iff₀ hle]
    linarith
  have hslack : ∀ s, 0 ≤ s → v s < 1 / (lam * η) → r s = ρ ∧ z s = 0 := fun s hs h =>
    qualityLadder_rate_no_entry hE hθ hs (by rwa [lt_div_iff₀' hle] at h)
  have hstay : ∀ x, t1 ≤ x → v x ≤ 1 / (lam * η) - ε := by
    intro x hx
    refine image_le_of_deriv_right_lt_deriv_boundary
      (f' := fun s => (r s + z s) * v s - β * L)
      (hcont x) (fun s hs => (qualityLadder_hjb hE (ht1.trans hs.1)).1)
      (B := fun _ => 1 / (lam * η) - ε) (B' := fun _ => 0) (by simp [hεdef])
      (fun _ => hasDerivAt_const _ _) ?_ (right_mem_Icc.mpr hx)
    intro s hs heq
    have hs0 : 0 ≤ s := ht1.trans hs.1
    have heq' : v s = 1 / (lam * η) - ε := heq
    obtain ⟨hr, hz⟩ := hslack s hs0 (by linarith)
    rw [hr, hz, heq']
    nlinarith
  set δ := β * L - ρ * (1 / (lam * η) - ε) with hδdef
  have hδ : 0 < δ := by nlinarith
  have hdec : ∀ x, t1 ≤ x → v x ≤ v t1 - δ * (x - t1) := by
    intro x hx
    refine image_le_of_deriv_right_le_deriv_boundary
      (f' := fun s => (r s + z s) * v s - β * L)
      (hcont x) (fun s hs => (qualityLadder_hjb hE (ht1.trans hs.1)).1)
      (B := fun y => v t1 - δ * (y - t1)) (B' := fun _ => -δ) (by simp) (by fun_prop)
      (fun s _ => ?_) (fun s hs => ?_) (right_mem_Icc.mpr hx)
    · have := ((hasDerivAt_id' s).sub_const t1).const_mul δ |>.const_sub (v t1)
      simpa using this.hasDerivWithinAt
    · have hs0 : 0 ≤ s := ht1.trans hs.1
      have hVs := hstay s hs.1
      obtain ⟨hr, hz⟩ := hslack s hs0 (by linarith)
      rw [hr, hz]
      nlinarith
  have hx : t1 ≤ t1 + v t1 / δ + 1 := by
    have : 0 ≤ v t1 / δ := div_nonneg (hV0 t1 ht1) hδ.le
    linarith
  have h1 := hdec _ hx
  have h2 := hV0 _ (ht1.trans hx)
  have h3 : δ * (t1 + v t1 / δ + 1 - t1) = v t1 + δ := by field_simp; ring
  linarith

/-- Acemoglu, (14.16)–(14.18), MS p. 512: **if free entry binds at every date, then
`r + z = ληβL`** at every date: `v ≡ 1/(λη)` is constant, so (14.12) gives `(r + z)v = βL`. -/
theorem qualityLadder_rate_of_entry {β lam η L ρ θ Q0 : ℝ} {Q C z r v : ℝ → ℝ}
    (hE : QualityLadderEquilibrium β lam η L ρ θ Q0 Q C z r v) (hlam : 0 < lam) (hη : 0 < η)
    (hent : ∀ t, 0 ≤ t → lam * η * v t = 1) {t : ℝ} (ht : 0 ≤ t) :
    r t + z t = lam * η * β * L := by
  have hVv : ∀ s, 0 ≤ s → v s = 1 / (lam * η) := fun s hs => by
    rw [eq_div_iff (mul_pos hlam hη).ne', mul_comm]; exact hent s hs
  have hc : HasDerivWithinAt v 0 (Ici t) t :=
    (hasDerivWithinAt_const t (Ici t) (1 / (lam * η))).congr_of_mem
      (fun y hy => hVv y (ht.trans hy)) (Set.mem_Ici.mpr le_rfl)
  have h := (uniqueDiffWithinAt_Ici t).eq_deriv _ (qualityLadder_hjb hE ht).1 hc
  rw [hVv t ht] at h
  field_simp at h
  linarith

/-- Acemoglu, Proposition 14.2 and Exercise 14.4, MS pp. 513, 556: **the equilibrium path once
free entry binds**. If `ληv ≡ 1` on `[0, ∞)` and the TVC condition holds, then `C = c*Q`,
`z ≡ z*`, `r ≡ r*` and `Q(t) = Q(0)e^{g*t}`. The ratio `w = Q/C` solves
`ẇ = Bc*(w − 1/c*)`, `B = η(λ − 1 + 1/θ)`; `w(0) < 1/c*` would make `w` negative, and
`w(0) > 1/c*` would keep `e^{−∫r}Q` bounded away from `0`, against the TVC. -/
theorem qualityLadder_path_of_entry {β lam η L ρ θ Q0 : ℝ} {Q C z r v : ℝ → ℝ}
    (hE : QualityLadderEquilibrium β lam η L ρ θ Q0 Q C z r v) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 1 < lam) (hη : 0 < η) (hL : 0 < L) (hθ : 0 < θ) (hQ0 : 0 < Q0)
    (hent : ∀ t, 0 ≤ t → lam * η * v t = 1)
    (htvc : (1 - θ) * (lam - 1) * (η * β * L) < ρ) :
    ∀ t, 0 ≤ t → C t = qualityLadder_c β lam η L ρ θ * Q t ∧
      z t = qualityLadder_z β lam η L ρ θ ∧ r t = qualityLadder_r β lam η L ρ θ ∧
      Q t = Q0 * Real.exp (qualityLadder_g β lam η L ρ θ * t) := by
  have hl : 0 < lam - 1 := by linarith
  have hlam0 : 0 < lam := by linarith
  obtain ⟨hid1, hid2, hid3⟩ :=
    qualityLadder_bgp_identities (β := β) (η := η) (L := L) (ρ := ρ) hlam hθ
  obtain ⟨-, hcs⟩ := qualityLadder_c_pos hβ0 hβ1 hlam hη hL hθ htvc
  set K := qualityLadder_kappa β L with hKdef
  set zs := qualityLadder_z β lam η L ρ θ with hzsdef
  set cs := qualityLadder_c β lam η L ρ θ with hcsdef
  set B := η * (lam - 1 + 1 / θ) with hBdef
  have hB : 0 < B := by positivity
  have hA : 0 < B * cs := mul_pos hB hcs
  have hcsK : cs = K - zs / η := rfl
  have hQ : ∀ t, 0 ≤ t → 0 < Q t := fun t ht => (qualityLadder_Q_formula hE hQ0 ht).2
  have hrz : ∀ t, 0 ≤ t → r t + z t = lam * η * β * L := fun t ht =>
    qualityLadder_rate_of_entry hE hlam0 hη hent ht
  have hzeq : ∀ t, 0 ≤ t → z t = η * (K - C t / Q t) := fun t ht => by
    have h := hE.resource t ht
    have hQt := hQ t ht
    field_simp
    field_simp at h
    linarith
  -- the linear equation for `f = Q/C − 1/c*`
  set f := fun s => Q s / C s - 1 / cs with hfdef
  have hf : ∀ t, 0 ≤ t → HasDerivAt f (B * cs * f t) t := by
    intro t ht
    have hCt := hE.c_pos t ht
    have hQt := hQ t ht
    have h := ((hE.qdot t ht).div (hE.euler t ht) hCt.ne').sub_const (1 / cs)
    convert h using 1
    have hr : r t = lam * η * β * L - η * (K - C t / Q t) := by
      have := hrz t ht; rw [hzeq t ht] at this; linarith
    have hcs' : zs = η * (K - cs) := by rw [hcsK]; field_simp; ring
    rw [hr, hzeq t ht]
    have e1 : ((lam - 1) * (η * (K - C t / Q t)) * Q t * C t - Q t * (C t *
        ((lam * η * β * L - η * (K - C t / Q t) - ρ) / θ))) / C t ^ 2 =
        Q t / C t * ((lam - 1 + 1 / θ) * η * K - (lam * η * β * L - ρ) / θ) -
          (lam - 1 + 1 / θ) * η := by
      field_simp
      ring
    rw [e1]
    have e2 : (lam - 1 + 1 / θ) * η * K - (lam * η * β * L - ρ) / θ =
        η * (lam - 1 + 1 / θ) * cs := by
      rw [← hid1, hcs']
      field_simp
      ring
    rw [e2]
    simp only [hfdef, hBdef]
    field_simp
  have hfsol : ∀ T, 0 ≤ T → f T = f 0 * Real.exp (B * cs * T) := by
    intro T hT
    have h := Acemoglu.NeoclassicalGrowth.household_linear_ode (b := fun _ => B * cs)
      continuous_const (y := f) hf hT
    rw [h, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm T]
  have hf0 : f 0 = 0 := by
    rcases lt_trichotomy (f 0) 0 with hneg | h0 | hpos
    · -- `Q/C` would turn negative
      exfalso
      set T := (1 / cs) / (-f 0 * (B * cs)) with hTdef
      have hT : 0 ≤ T := by
        have : 0 < -f 0 * (B * cs) := mul_pos (by linarith) hA
        positivity
      have hexp : B * cs * T + 1 ≤ Real.exp (B * cs * T) := Real.add_one_le_exp _
      have hBT : B * cs * T = (1 / cs) / (-f 0) := by
        simp only [hTdef]
        have : -f 0 ≠ 0 := by linarith
        field_simp
      have h1 : f T ≤ f 0 * (B * cs * T + 1) := by
        rw [hfsol T hT]; exact mul_le_mul_of_nonpos_left hexp hneg.le
      have h2 : f 0 * (B * cs * T + 1) = -(1 / cs) + f 0 := by
        rw [hBT]
        have : f 0 ≠ 0 := hneg.ne
        field_simp
      have h3 : 0 < Q T / C T := div_pos (hQ T hT) (hE.c_pos T hT)
      have h4 : f T = Q T / C T - 1 / cs := rfl
      linarith
    · exact h0
    · -- the market value stays bounded away from zero, against the TVC
      exfalso
      set A := B * cs
      set K' := lam * η / (f 0 * A) with hK'def
      have hK' : 0 < K' := by positivity
      have hratio : ∀ t, 0 ≤ t → C t / Q t ≤ Real.exp (-A * t) / f 0 := by
        intro t ht
        have hw : f 0 * Real.exp (A * t) ≤ Q t / C t := by
          have h := hfsol t ht
          have : Q t / C t = f t + 1 / cs := by simp only [hfdef]; ring
          rw [this, h]
          have : 0 < 1 / cs := by positivity
          linarith
        have hpos : 0 < f 0 * Real.exp (A * t) := by positivity
        have hinv := one_div_le_one_div_of_le hpos hw
        rw [one_div_div] at hinv
        calc C t / Q t ≤ 1 / (f 0 * Real.exp (A * t)) := hinv
          _ = Real.exp (-A * t) / f 0 := by
            rw [neg_mul, Real.exp_neg]; field_simp
      set M := fun t => Real.exp (-∫ s in (0 : ℝ)..t, r s) * Q t with hMdef
      set Φ := fun t => M t * Real.exp (-K' * Real.exp (-A * t)) with hΦdef
      have hMd : ∀ t, 0 ≤ t → HasDerivAt M (M t * ((lam - 1) * z t - r t)) t := by
        intro t ht
        have h := ((qualityLadder_cum_hasDerivAt hE.r_cont t).neg.exp).mul (hE.qdot t ht)
        convert h using 1
        simp only [hMdef, Pi.neg_apply]
        ring
      have hΦd : ∀ t, 0 ≤ t → HasDerivAt Φ
          (Φ t * ((lam - 1) * z t - r t + K' * A * Real.exp (-A * t))) t := by
        intro t ht
        have he : HasDerivAt (fun s => Real.exp (-A * s)) (-A * Real.exp (-A * t)) t := by
          have := ((hasDerivAt_id' t).const_mul (-A)).exp
          convert this using 1; ring
        have h := (hMd t ht).mul ((he.const_mul (-K')).exp)
        convert h using 1
        simp only [hΦdef]
        ring
      have hΦmono : MonotoneOn Φ (Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t ht => (hΦd t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hΦd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          (fun t ht => ?_)
        have ht0 : 0 ≤ t := interior_subset ht
        rw [(hΦd t ht0).deriv]
        have hΦpos : 0 < Φ t := by
          simp only [hΦdef, hMdef]
          have := hQ t ht0
          positivity
        refine mul_nonneg hΦpos.le ?_
        have hz1 : (lam - 1) * z t - r t = lam * η * (K - C t / Q t) - lam * η * β * L := by
          have := hrz t ht0; rw [hzeq t ht0] at this ⊢; linarith
        have hK'A : K' * A = lam * η / f 0 := by
          simp only [hK'def]; field_simp
        rw [hz1, hK'A]
        have hb := hratio t ht0
        have hκ : β * L < K := qualityLadder_profit_lt_kappa hβ0 hβ1 hL
        have hle : lam * η * (C t / Q t) ≤ lam * η / f 0 * Real.exp (-A * t) := by
          calc lam * η * (C t / Q t) ≤ lam * η * (Real.exp (-A * t) / f 0) :=
                mul_le_mul_of_nonneg_left hb (by positivity)
            _ = lam * η / f 0 * Real.exp (-A * t) := by ring
        nlinarith [mul_pos (mul_pos hlam0 hη) (sub_pos.mpr hκ)]
      have hlow : ∀ t, 0 ≤ t → Q0 * Real.exp (-K') ≤ M t := by
        intro t ht
        have h1 := hΦmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
        have hΦ0 : Φ 0 = Q0 * Real.exp (-K') := by
          simp only [hΦdef, hMdef, intervalIntegral.integral_same, neg_zero, Real.exp_zero,
            one_mul, mul_zero, mul_one, hE.init]
        have hle1 : Real.exp (-K' * Real.exp (-A * t)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have := Real.exp_pos (-A * t)
          nlinarith
        have hMpos : 0 < M t := by simp only [hMdef]; have := hQ t ht; positivity
        have : Φ t ≤ M t := by
          simp only [hΦdef]
          calc M t * Real.exp (-K' * Real.exp (-A * t)) ≤ M t * 1 :=
                mul_le_mul_of_nonneg_left hle1 hMpos.le
            _ = M t := mul_one _
        linarith
      have hvv : ∀ t, 0 ≤ t → v t = 1 / (lam * η) := fun t ht => by
        rw [eq_div_iff (mul_pos hlam0 hη).ne', mul_comm]; exact hent t ht
      set δ := Q0 * Real.exp (-K') / (lam * η) with hδdef
      have hδ : 0 < δ := by positivity
      have hev := (hE.tvc.eventually (gt_mem_nhds hδ))
      obtain ⟨T, hT⟩ := (hev.and (eventually_ge_atTop (0 : ℝ))).exists
      have hlowT := hlow T hT.2
      have : δ ≤ Real.exp (-∫ s in (0 : ℝ)..T, r s) * (Q T * v T) := by
        rw [hvv T hT.2]
        have e : Real.exp (-∫ s in (0 : ℝ)..T, r s) * (Q T * (1 / (lam * η))) =
            M T / (lam * η) := by simp only [hMdef]; ring
        rw [e, hδdef]
        exact div_le_div_of_nonneg_right hlowT (mul_pos hlam0 hη).le
      linarith [hT.1]
  have hall : ∀ t, 0 ≤ t → C t = cs * Q t ∧ z t = zs := by
    intro t ht
    have hft : f t = 0 := by rw [hfsol t ht, hf0, zero_mul]
    have hCt := hE.c_pos t ht
    have hQt := hQ t ht
    have hwt : Q t / C t = 1 / cs := by simp only [hfdef] at hft; linarith
    have hC : C t = cs * Q t := by
      field_simp at hwt
      linarith
    refine ⟨hC, ?_⟩
    rw [hzeq t ht, hC, mul_div_assoc, div_self hQt.ne', mul_one, hcsK]
    field_simp
    ring
  intro t ht
  obtain ⟨hC, hz⟩ := hall t ht
  refine ⟨hC, hz, ?_, ?_⟩
  · have := hrz t ht
    rw [hz] at this
    linarith
  · rw [(qualityLadder_Q_formula hE hQ0 ht).1]
    congr 1
    rw [intervalIntegral.integral_congr (g := fun _ => (lam - 1) * zs) (fun s hs => by
      rw [uIcc_of_le ht] at hs
      simp only [(hall s hs.1).2]), intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      hid2]
    ring_nf

/-- On the balanced path, `z* > 0` and `g* > 0` when `ρ < ληβL`. -/
theorem qualityLadder_g_pos {β lam η L ρ θ : ℝ} (hlam : 1 < lam) (hθ : 0 < θ)
    (hgrow : ρ < lam * η * β * L) :
    0 < qualityLadder_z β lam η L ρ θ ∧ 0 < qualityLadder_g β lam η L ρ θ := by
  obtain ⟨h1, h2, -⟩ := qualityLadder_bgp_identities (β := β) (η := η) (L := L) (ρ := ρ) hlam hθ
  have hl : 0 < lam - 1 := by linarith
  have hD : 0 < (lam - 1) * θ + 1 := by positivity
  have hz : 0 < qualityLadder_z β lam η L ρ θ := by
    by_contra hc
    push Not at hc
    nlinarith
  exact ⟨hz, by rw [h2]; positivity⟩

/-- Acemoglu, §14.1.3, MS pp. 511–513: **the balanced growth path is an equilibrium**. Under
`ρ < ληβL` and the TVC condition `(1−θ)(λ−1)ηβL < ρ`, the path `Q = Q(0)e^{g*t}`, `C = c*Q`,
`z ≡ z*`, `r ≡ r*`, `v ≡ 1/(λη)` satisfies every equilibrium condition. -/
theorem qualityLadder_bgp_equilibrium {β lam η L ρ θ Q0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 1 < lam) (hη : 0 < η) (hL : 0 < L) (hθ : 0 < θ) (hQ0 : 0 < Q0)
    (hgrow : ρ < lam * η * β * L) (htvc : (1 - θ) * (lam - 1) * (η * β * L) < ρ) :
    QualityLadderEquilibrium β lam η L ρ θ Q0
      (fun t => Q0 * Real.exp (qualityLadder_g β lam η L ρ θ * t))
      (fun t => qualityLadder_c β lam η L ρ θ * (Q0 * Real.exp (qualityLadder_g β lam η L ρ θ * t)))
      (fun _ => qualityLadder_z β lam η L ρ θ) (fun _ => qualityLadder_r β lam η L ρ θ)
      (fun _ => 1 / (lam * η)) := by
  have hlam0 : 0 < lam := by linarith
  have hle : 0 < lam * η := mul_pos hlam0 hη
  obtain ⟨hid1, hid2, hid3⟩ :=
    qualityLadder_bgp_identities (β := β) (η := η) (L := L) (ρ := ρ) hlam hθ
  obtain ⟨-, hcs⟩ := qualityLadder_c_pos hβ0 hβ1 hlam hη hL hθ htvc
  obtain ⟨hzpos, -⟩ := qualityLadder_g_pos (β := β) (η := η) (L := L) hlam hθ hgrow
  have hgr := (qualityLadder_tvc_iff (β := β) (η := η) (L := L) (ρ := ρ) hlam hθ).mpr htvc
  set g := qualityLadder_g β lam η L ρ θ with hgdef
  set zs := qualityLadder_z β lam η L ρ θ with hzsdef
  set rs := qualityLadder_r β lam η L ρ θ with hrsdef
  set cs := qualityLadder_c β lam η L ρ θ with hcsdef
  have hexpd : ∀ t, HasDerivAt (fun s => Real.exp (g * s)) (g * Real.exp (g * t)) t := fun t => by
    have := ((hasDerivAt_id' t).const_mul g).exp
    convert this using 1; ring
  have hd : rs + zs = lam * η * β * L := hid3
  have hdpos : 0 < rs + zs := by rw [hd]; positivity
  refine ⟨by simp, continuous_const, continuous_const, fun t _ => ?_, fun t _ => hzpos.le,
    fun t _ => ?_, fun t _ => by positivity, fun t _ => ?_, fun t ht => ?_, fun t _ => ?_,
    fun t _ => ?_, ?_⟩
  · convert (hexpd t).const_mul Q0 using 1
    rw [hid2]; ring
  · simp only [hcsdef, qualityLadder_c]
    field_simp
    ring
  · convert (hexpd t).const_mul (cs * Q0) using 1
    · funext s; ring
    · simp only [hrsdef, qualityLadder_r]
      field_simp
      ring
  · refine qualityLadder_pv_of_hjb (d := fun s => rs + zs) (prof := fun _ => β * L)
      (V := fun _ => 1 / (lam * η)) continuous_const continuous_const
      (fun s _ => ?_) (fun s _ => ?_) ht
    · have : (rs + zs) * (1 / (lam * η)) - β * L = 0 := by rw [hd]; field_simp; ring
      rw [this]
      exact hasDerivAt_const s _
    · have h : Tendsto (fun T => 1 / (lam * η) * Real.exp ((-(rs + zs)) * T) *
          Real.exp ((rs + zs) * s)) atTop (𝓝 0) := by
        have := ((AKMM.Growth.istc_exp_tendsto_zero_iff (C := 1 / (lam * η))
          (b := -(rs + zs)) (by positivity)).mpr (by linarith)).mul_const
          (Real.exp ((rs + zs) * s))
        simpa using this
      refine h.congr fun T => ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_assoc, ← Real.exp_add]
      ring_nf
  · rw [mul_one_div_cancel hle.ne']
  · rw [mul_one_div_cancel hle.ne', sub_self, zero_mul]
  · have h := (AKMM.Growth.istc_exp_tendsto_zero_iff (C := Q0 * (1 / (lam * η)))
      (b := g - rs) (by positivity)).mpr (by linarith)
    refine h.congr fun t => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have : Real.exp (-(t * rs)) * Real.exp (g * t) = Real.exp ((g - rs) * t) := by
      rw [← Real.exp_add]; ring_nf
    rw [← this]
    ring

/-- Acemoglu, Proposition 14.2 and Exercise 14.4, MS pp. 513, 556, general statement: **existence
and uniqueness, no transitional dynamics**. If `0 < β < 1`, `λ > 1`, `η, L, ρ, θ > 0`,
`Q(0) > 0`, `ρ < ληβL` and `(1−θ)(λ−1)ηβL < ρ`, then an equilibrium exists, and every
equilibrium has, at every `t ≥ 0`, binding free entry `ληv = 1`, `r = r*`, `z = z*`,
`Q(t) = Q(0)e^{g*t}` and `C = c*Q`: the economy is on the balanced path from `t = 0`. -/
theorem proposition_14_2 {β lam η L ρ θ Q0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 1 < lam)
    (hη : 0 < η) (hL : 0 < L) (hρ : 0 < ρ) (hθ : 0 < θ) (hQ0 : 0 < Q0)
    (hgrow : ρ < lam * η * β * L) (htvc : (1 - θ) * (lam - 1) * (η * β * L) < ρ) :
    (∃ Q C z r v : ℝ → ℝ, QualityLadderEquilibrium β lam η L ρ θ Q0 Q C z r v) ∧
    ∀ Q C z r v : ℝ → ℝ, QualityLadderEquilibrium β lam η L ρ θ Q0 Q C z r v →
      ∀ t, 0 ≤ t → lam * η * v t = 1 ∧ r t = qualityLadder_r β lam η L ρ θ ∧
        z t = qualityLadder_z β lam η L ρ θ ∧
        Q t = Q0 * Real.exp (qualityLadder_g β lam η L ρ θ * t) ∧
        C t = qualityLadder_c β lam η L ρ θ * Q t := by
  refine ⟨⟨_, _, _, _, _, qualityLadder_bgp_equilibrium hβ0 hβ1 hlam hη hL hθ hQ0 hgrow htvc⟩,
    fun Q C z r v hE t ht => ?_⟩
  have hlam0 : 0 < lam := by linarith
  have hent := qualityLadder_free_entry_binds hE hlam0 hη hρ hθ (by positivity) hgrow
  obtain ⟨hC, hz, hr, hQ⟩ :=
    qualityLadder_path_of_entry hE hβ0 hβ1 hlam hη hL hθ hQ0 hent htvc t ht
  exact ⟨hent t ht, hr, hz, hQ, hC⟩

/-- Acemoglu, Exercise 14.4, MS p. 556: Proposition 14.2 (`proposition_14_2`): from any
`Q(0) > 0` every equilibrium grows at the constant rate `g*` from `t = 0`; output
`Y = QL/(1−β)` (14.8) and consumption grow at `g*` too. -/
theorem exercise_14_4 {β lam η L ρ θ Q0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 1 < lam)
    (hη : 0 < η) (hL : 0 < L) (hρ : 0 < ρ) (hθ : 0 < θ) (hQ0 : 0 < Q0)
    (hgrow : ρ < lam * η * β * L) (htvc : (1 - θ) * (lam - 1) * (η * β * L) < ρ)
    {Q C z r v : ℝ → ℝ} (hE : QualityLadderEquilibrium β lam η L ρ θ Q0 Q C z r v) :
    ∀ t, 0 ≤ t → Q t * L / (1 - β) = Q0 * L / (1 - β) *
        Real.exp (qualityLadder_g β lam η L ρ θ * t) ∧
      C t = C 0 * Real.exp (qualityLadder_g β lam η L ρ θ * t) := by
  intro t ht
  have h := (proposition_14_2 hβ0 hβ1 hlam hη hL hρ hθ hQ0 hgrow htvc).2 Q C z r v hE
  obtain ⟨-, -, -, hQ, hC⟩ := h t ht
  obtain ⟨-, -, -, hQ0', hC0⟩ := h 0 le_rfl
  refine ⟨by rw [hQ]; ring, ?_⟩
  rw [hC, hC0, hQ, hQ0']
  simp only [mul_zero, Real.exp_zero, mul_one]
  ring

/-- Acemoglu, Proposition 14.1, MS p. 513: **the balanced growth path**. Under (14.22),
`ληβL > ρ > (1−θ)ληβL` (with `0 < β < 1`, `λ > 1`, `η, L, ρ, θ > 0`, `Q(0) > 0`), there is an
equilibrium on which average quality, output and consumption grow at the rate `g* > 0` of
(14.21), with rate of innovation `z* = g*/(λ−1)`, and every equilibrium is this balanced path.
(The book also maintains (14.5), which only governs the monopoly price (14.6).) -/
theorem proposition_14_1 {β lam η L ρ θ Q0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 1 < lam)
    (hη : 0 < η) (hL : 0 < L) (hρ : 0 < ρ) (hθ : 0 < θ) (hQ0 : 0 < Q0)
    (h1 : ρ < lam * η * β * L) (h2 : (1 - θ) * (lam * η * β * L) < ρ) :
    0 < qualityLadder_g β lam η L ρ θ ∧
      qualityLadder_z β lam η L ρ θ = qualityLadder_g β lam η L ρ θ / (lam - 1) ∧
      QualityLadderEquilibrium β lam η L ρ θ Q0
        (fun t => Q0 * Real.exp (qualityLadder_g β lam η L ρ θ * t))
        (fun t => qualityLadder_c β lam η L ρ θ *
          (Q0 * Real.exp (qualityLadder_g β lam η L ρ θ * t)))
        (fun _ => qualityLadder_z β lam η L ρ θ) (fun _ => qualityLadder_r β lam η L ρ θ)
        (fun _ => 1 / (lam * η)) ∧
      ∀ Q C z r v : ℝ → ℝ, QualityLadderEquilibrium β lam η L ρ θ Q0 Q C z r v →
        ∀ t, 0 ≤ t → Q t = Q0 * Real.exp (qualityLadder_g β lam η L ρ θ * t) ∧
          C t = qualityLadder_c β lam η L ρ θ * Q t ∧ z t = qualityLadder_z β lam η L ρ θ := by
  have htvc : (1 - θ) * (lam - 1) * (η * β * L) < ρ :=
    equation_14_22_sufficient hlam hρ (by positivity) (by linarith)
  have hP := proposition_14_2 hβ0 hβ1 hlam hη hL hρ hθ hQ0 h1 htvc
  refine ⟨(qualityLadder_g_pos (β := β) (η := η) (L := L) hlam hθ h1).2, rfl,
    qualityLadder_bgp_equilibrium hβ0 hβ1 hlam hη hL hθ hQ0 h1 htvc,
    fun Q C z r v hE t ht => ?_⟩
  obtain ⟨-, -, hz, hQ, hC⟩ := hP.2 Q C z r v hE t ht
  exact ⟨hQ, hC, hz⟩

/-- Acemoglu, (14.22), MS p. 513: **the printed condition is not necessary**. At `β = θ = 1/2`,
`λ = 2`, `η = L = 1`, `ρ = 3/10`, the drastic condition (14.5) holds (`(1/(1−β))^{(1−β)/β} = 2`),
`ρ < ληβL = 1` and the TVC condition `(1−θ)(λ−1)ηβL = 1/4 < ρ` hold, so an equilibrium exists
(`proposition_14_2`), while the printed `ρ > (1−θ)ληβL = 1/2` fails. -/
theorem equation_14_22_not_necessary :
    (1 / (1 - 1 / 2 : ℝ)) ^ ((1 - 1 / 2 : ℝ) / (1 / 2)) ≤ 2 ∧
      (3 / 10 : ℝ) < 2 * 1 * (1 / 2) * 1 ∧
      (1 - 1 / 2 : ℝ) * (2 - 1) * (1 * (1 / 2) * 1) < 3 / 10 ∧
      ¬ ((1 - 1 / 2 : ℝ) * (2 * 1 * (1 / 2) * 1) < 3 / 10) ∧
      ∃ Q C z r v : ℝ → ℝ, QualityLadderEquilibrium (1 / 2) 2 1 1 (3 / 10) (1 / 2) 1 Q C z r v := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, ?_⟩
  · rw [show (1 - 1 / 2 : ℝ) / (1 / 2) = 1 by norm_num, Real.rpow_one]; norm_num
  · exact (proposition_14_2 (by norm_num) (by norm_num) (by norm_num) one_pos one_pos
      (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)).1

/-- Acemoglu, Exercise 14.3, MS p. 555: **completing the proof of Proposition 14.1**. Under
`ρ < ληβL` and the TVC condition (implied by (14.22)), with `θ ≠ 1`: the growth rate is unique
(`proposition_14_2`) and strictly positive, `g* < r*` (the TVC (14.15) on the balanced path, an
equivalence: `qualityLadder_tvc_iff`), and the household with CRRA utility, assets
`a = ∫V = Q/(λη)`, interest rate `r*` and wage income `wL = βQL/(1−β)` (14.11), satisfies the
budget `ȧ = r*a + wL − C` and the Hamiltonian conditions with its TVC, so the equilibrium
consumption plan is optimal for it (Chapter 8's `household_sufficiency`). -/
theorem exercise_14_3 {β lam η L ρ θ Q0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 1 < lam)
    (hη : 0 < η) (hL : 0 < L) (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hQ0 : 0 < Q0)
    (hgrow : ρ < lam * η * β * L) (htvc : (1 - θ) * (lam - 1) * (η * β * L) < ρ) :
    0 < qualityLadder_g β lam η L ρ θ ∧
      qualityLadder_g β lam η L ρ θ < qualityLadder_r β lam η L ρ θ ∧
      Acemoglu.NeoclassicalGrowth.HouseholdOptimal ρ 0 (AKMM.ContinuousTime.crraUtility θ)
        (fun _ => qualityLadder_r β lam η L ρ θ)
        (fun t => β / (1 - β) * (Q0 * Real.exp (qualityLadder_g β lam η L ρ θ * t)) * L)
        (Q0 / (lam * η))
        (fun t => Q0 * Real.exp (qualityLadder_g β lam η L ρ θ * t) / (lam * η))
        (fun t => qualityLadder_c β lam η L ρ θ *
          (Q0 * Real.exp (qualityLadder_g β lam η L ρ θ * t))) := by
  have hlam0 : 0 < lam := by linarith
  have hle : 0 < lam * η := mul_pos hlam0 hη
  have h1β : (1 - β) ≠ 0 := by linarith
  obtain ⟨-, hid2, hid3⟩ := qualityLadder_bgp_identities (β := β) (η := η) (L := L) (ρ := ρ) hlam hθ
  obtain ⟨-, hcs⟩ := qualityLadder_c_pos hβ0 hβ1 hlam hη hL hθ htvc
  have hgr := (qualityLadder_tvc_iff (β := β) (η := η) (L := L) (ρ := ρ) hlam hθ).mpr htvc
  have hgpos := (qualityLadder_g_pos (β := β) (η := η) (L := L) hlam hθ hgrow).2
  refine ⟨hgpos, hgr, ?_⟩
  set g := qualityLadder_g β lam η L ρ θ with hgdef
  set zs := qualityLadder_z β lam η L ρ θ with hzsdef
  set rs := qualityLadder_r β lam η L ρ θ with hrsdef
  set cs := qualityLadder_c β lam η L ρ θ with hcsdef
  set C0 := cs * Q0 with hC0def
  have hC0 : 0 < C0 := by positivity
  have hθg : θ * g = rs - ρ := by simp only [hrsdef, qualityLadder_r]; ring
  have hexpd : ∀ t, HasDerivAt (fun s => Real.exp (g * s)) (g * Real.exp (g * t)) t := fun t => by
    have := ((hasDerivAt_id' t).const_mul g).exp
    convert this using 1; ring
  have hμ : ∀ t, (cs * (Q0 * Real.exp (g * t))) ^ (-θ) = C0 ^ (-θ) * Real.exp (-θ * g * t) :=
    fun t => by
      rw [show cs * (Q0 * Real.exp (g * t)) = C0 * Real.exp (g * t) by ring,
        Real.mul_rpow hC0.le (Real.exp_pos _).le, ← Real.exp_mul]
      ring_nf
  have hcrra := AKMM.Growth.istc_crra_concave hθ hθ1
  refine (Acemoglu.NeoclassicalGrowth.household_sufficiency (u' := fun y => y ^ (-θ))
    (μ := fun t => C0 ^ (-θ) * Real.exp (-θ * g * t)) continuous_const hcrra.1 hcrra.2
    (fun y hy => Real.rpow_pos_of_pos hy _) (by simp) (fun t _ => by positivity)
    (by fun_prop) (fun t _ => ?_) (fun t _ => (hμ t).symm) (fun t _ => ?_) ?_).2
  · have h := ((hexpd t).const_mul Q0).div_const (lam * η)
    convert h using 1
    have hcsK : cs = qualityLadder_kappa β L - zs / η := rfl
    rw [hcsK, hid2]
    have e3 : rs = lam * η * β * L - zs := by linarith
    rw [e3]
    unfold qualityLadder_kappa
    field_simp
    ring
  · have := (((hasDerivAt_id' t).const_mul (-θ * g)).exp).const_mul (C0 ^ (-θ))
    convert this using 1
    linear_combination (C0 ^ (-θ) * Real.exp (-θ * g * t)) * hθg
  · have h := (AKMM.Growth.istc_exp_tendsto_zero_iff (C := C0 ^ (-θ) * (Q0 / (lam * η)))
      (b := g - rs) (by positivity)).mpr (by linarith)
    refine h.congr fun t => ?_
    have e : Real.exp (-(ρ - 0) * t) * Real.exp (-θ * g * t) * Real.exp (g * t) =
        Real.exp ((g - rs) * t) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      linear_combination (-t) * hθg
    rw [← e]
    ring

end QualityLadderEquilibrium

end Acemoglu.Schumpeterian
