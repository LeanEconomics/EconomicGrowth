/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import RamseyCassKoopmans
import AcemogluOptimalControl.LinearSaddle

/-!
# The q-theory of investment (Acemoglu §7.8, Exercise 7.24)

Acemoglu, *Introduction to Modern Economic Growth*, §7.8, MS pp. 292–297, and Exercise 7.24,
MS p. 306. The firm maximises `∫ e^{-rt} [f(k) - i - φ(i)] dt` subject to `k̇ = i - δk` (7.61).

* Hamiltonian and necessary conditions: `qTheoryHamiltonian`,
  `qTheory_hamiltonian_hasDerivAt_i`, `qTheory_hamiltonian_hasDerivAt_k`; (7.62) `equation_7_62`,
  (7.63) `equation_7_63`, (7.64) `equation_7_64`.
* Steady state (`QTheoryModel`, instance `qTheoryExample`): a unique `k* > 0` with
  `f'(k*) = (r + δ)(1 + φ'(δk*))` (`qTheory_steady_state`), the only rest point
  (`qTheory_rest_point`), Tobin's `q* = f'(k*)/(r + δ) > 1` (`qTheory_tobin_q`).
* Exercise 7.24(2): the `i̇ = 0` locus is strictly decreasing everywhere (`exercise_7_24_2`) with
  slope `f''/((r + δ)φ'') < 0` at the steady state (`exercise_7_24_2_slope`).
* Exercise 7.24(3): the Jacobian (`exercise_7_24_3_jacobian`), one negative and one positive
  eigenvalue with a downward-sloping stable arm spanning the stable subspace (`exercise_7_24_3`),
  and convergence of the linearisation exactly on the arm (`exercise_7_24_3_saddle`, from
  `theorem_7_18_hyperbolic`).
* Exercise 7.24(4) (nonlinear): along a convergent solution with `k(0) < k*`, `i(0) > i*`,
  `i(t) ↓ i*` and `k(t) ↑ k*` (`exercise_7_24_4`; hypotheses bundled in `QTheoryPath`, instance
  `exercise_7_24_4_instance`). Proof: `k̇` and `φ''(i) i̇` solve a linear cooperative system
  (`QTheoryPath.hasDerivAt_h`, `QTheoryPath.hasDerivAt_g`), whose positive cone is forward
  invariant (`qTheory_cone_invariant`, barrier `qTheory_pair_barrier`); a convergent path enters
  either cone only at the steady state (`QTheoryPath.steady_of_cone`).
* Paths off the arm: above it the transversality condition fails (`qTheory_tvc_violation`,
  instance `qTheory_tvc_violation_instance`); below it a spell of zero investment contradicts the
  costate equation (`qTheory_below_arm`).
* Exercise 7.24(1): with `φ' = 0` the necessary conditions force `k(t) = k̂` for all `t ≥ 0`, so
  no admissible path exists from `k(0) ≠ k̂` (`exercise_7_24_1`, `exercise_7_24_1_no_path`).
* Exercise 7.24(5): `φ(i/k)` adjustment costs (`exercise_7_24_5_hamiltonian`,
  `exercise_7_24_5`: `f'(k*) = r + δ + rφ'(δ)/k*`).
* Exercise 7.24(6) (read as `i ≥ 0`): the constrained maximiser of the Hamiltonian
  (`exercise_7_24_6`).
* Printed inconsistency: `φ` strictly increasing with `φ'(0) = 0` and strictly convex
  (`qTheory_phi_strictMono_printed_false`).
-/

namespace Acemoglu.OptimalControl

open Filter Topology Set Matrix Module

section QTheoryBarrier

/-- Two-function barrier on `[a, b]`: if `f, g ≤ B` at `a` and, at a first contact of either
with `B` (the other still below), it crosses `B` strictly downwards, then `f, g ≤ B` on
`[a, b]`. Derivatives are needed only on `[a, b]`. -/
theorem qTheory_pair_barrier {f g df dg B dB : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (df t) t) (hg : ∀ t ∈ Icc a b, HasDerivAt g (dg t) t)
    (hB : ∀ t ∈ Icc a b, HasDerivAt B (dB t) t) (hf0 : f a ≤ B a) (hg0 : g a ≤ B a)
    (hb1 : ∀ t ∈ Ico a b, f t = B t → g t ≤ B t → df t < dB t)
    (hb2 : ∀ t ∈ Ico a b, g t = B t → f t ≤ B t → dg t < dB t) :
    ∀ t ∈ Icc a b, f t ≤ B t ∧ g t ≤ B t := by
  let S : Set ℝ := {t | f t ≤ B t ∧ g t ≤ B t}
  have hcont : ContinuousOn (fun t => (f t - B t, g t - B t)) (Icc a b) := by
    intro t ht
    exact (((hf t ht).continuousAt.sub (hB t ht).continuousAt).prodMk
      ((hg t ht).continuousAt.sub (hB t ht).continuousAt)).continuousWithinAt
  have hclosed : IsClosed (S ∩ Icc a b) := by
    have hC : IsClosed {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≤ 0} :=
      (isClosed_le continuous_fst continuous_const).inter
        (isClosed_le continuous_snd continuous_const)
    have := hcont.preimage_isClosed_of_isClosed isClosed_Icc hC
    convert this using 1
    ext t
    simp only [S, mem_inter_iff, mem_preimage]
    change (f t ≤ B t ∧ g t ≤ B t) ∧ t ∈ Icc a b ↔ t ∈ Icc a b ∧ (f t - B t ≤ 0 ∧ g t - B t ≤ 0)
    rw [sub_nonpos, sub_nonpos]
    tauto
  have hsub := hclosed.Icc_subset_of_forall_exists_gt (a := a) (b := b) ⟨hf0, hg0⟩ ?_
  · exact fun t ht => hsub ht
  rintro t ⟨htS, ht⟩ y hy
  have htI : t ∈ Icc a b := Ico_subset_Icc_self ht
  have h1 := RamseyCassKoopmans.ODE.eventually_below_right (hf t htI) (hB t htI) htS.1
    (fun heq => hb1 t ht heq htS.2)
  have h2 := RamseyCassKoopmans.ODE.eventually_below_right (hg t htI) (hB t htI) htS.2
    (fun heq => hb2 t ht heq htS.1)
  obtain ⟨u, hu1, hu2, huy⟩ := (h1.and (h2.and (Ioc_mem_nhdsGT hy))).exists
  exact ⟨u, ⟨hu1, hu2⟩, huy⟩

/-- The positive cone is forward invariant for the linear cooperative system
`ḣ = a(t) g - δ h`, `ġ = ρ g + c(t) h` with `a, c ≥ 0` continuous. -/
theorem qTheory_cone_invariant {h g a c : ℝ → ℝ} {δ ρ t0 : ℝ}
    (ha : ∀ t, t0 ≤ t → 0 ≤ a t) (hc : ∀ t, t0 ≤ t → 0 ≤ c t)
    (hac : ContinuousOn a (Ici t0)) (hcc : ContinuousOn c (Ici t0))
    (hh : ∀ t, t0 ≤ t → HasDerivAt h (a t * g t - δ * h t) t)
    (hg : ∀ t, t0 ≤ t → HasDerivAt g (ρ * g t + c t * h t) t)
    (hh0 : 0 ≤ h t0) (hg0 : 0 ≤ g t0) : ∀ t, t0 ≤ t → 0 ≤ h t ∧ 0 ≤ g t := by
  intro T hT
  obtain ⟨Ka, hKa⟩ := isCompact_Icc.exists_bound_of_continuousOn (hac.mono
    (Icc_subset_Ici_self : Icc t0 T ⊆ Ici t0))
  obtain ⟨Kc, hKc⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcc.mono
    (Icc_subset_Ici_self : Icc t0 T ⊆ Ici t0))
  set L := |δ| + |ρ| + |Ka| + |Kc| + 1 with hLdef
  have hbar : ∀ ε > 0, -h T ≤ ε * Real.exp (L * (T - t0)) ∧ -g T ≤ ε * Real.exp (L * (T - t0)) := by
    intro ε hε
    set B := fun t => ε * Real.exp (L * (t - t0))
    have hBd : ∀ t, HasDerivAt B (L * B t) t := by
      intro t
      have := (((hasDerivAt_id t).sub_const t0).const_mul L).exp.const_mul ε
      refine this.congr_deriv ?_
      simp only [B, id]
      ring
    have hBpos : ∀ t, 0 < B t := fun t => mul_pos hε (Real.exp_pos _)
    have hres := qTheory_pair_barrier (a := t0) (b := T) (f := fun t => -h t)
      (g := fun t => -g t) (fun t ht => (hh t ht.1).neg) (fun t ht => (hg t ht.1).neg)
      (fun t _ => hBd t) (by simp [B]; linarith) (by simp [B]; linarith) ?_ ?_ T ⟨hT, le_rfl⟩
    · exact hres
    · intro t ht h1 h2
      have hat := ha t ht.1
      have hKat : a t ≤ |Ka| := (le_abs_self _).trans ((hKa t (Ico_subset_Icc_self ht)).trans
        (le_abs_self _))
      have hB := hBpos t
      have e1 : -(a t * g t - δ * h t) = a t * (-g t) - δ * (-h t) := by ring
      rw [e1, h1]
      have i1 : a t * (-g t) ≤ a t * B t := mul_le_mul_of_nonneg_left h2 hat
      have i2 : a t * B t ≤ |Ka| * B t := mul_le_mul_of_nonneg_right hKat hB.le
      have i3 : -δ * B t ≤ |δ| * B t := mul_le_mul_of_nonneg_right (by
        have := neg_abs_le δ; linarith) hB.le
      have i4 : (|δ| + |Ka|) * B t < L * B t := by
        apply mul_lt_mul_of_pos_right _ hB
        have := abs_nonneg ρ
        have := abs_nonneg Kc
        linarith
      nlinarith
    · intro t ht h1 h2
      have hct := hc t ht.1
      have hKct : c t ≤ |Kc| := (le_abs_self _).trans ((hKc t (Ico_subset_Icc_self ht)).trans
        (le_abs_self _))
      have hB := hBpos t
      have e1 : -(ρ * g t + c t * h t) = ρ * (-g t) + c t * (-h t) := by ring
      rw [e1, h1]
      have i1 : c t * (-h t) ≤ c t * B t := mul_le_mul_of_nonneg_left h2 hct
      have i2 : c t * B t ≤ |Kc| * B t := mul_le_mul_of_nonneg_right hKct hB.le
      have i3 : ρ * B t ≤ |ρ| * B t := mul_le_mul_of_nonneg_right (le_abs_self ρ) hB.le
      have i4 : (|ρ| + |Kc|) * B t < L * B t := by
        apply mul_lt_mul_of_pos_right _ hB
        have := abs_nonneg δ
        have := abs_nonneg Ka
        linarith
      nlinarith
  constructor
  · by_contra hneg
    have hpos : 0 < -h T := by linarith [not_le.mp hneg]
    have := (hbar (-h T / (2 * Real.exp (L * (T - t0)))) (by positivity)).1
    rw [div_mul_eq_mul_div, mul_comm 2, ← div_div,
      mul_div_cancel_right₀ _ (Real.exp_pos _).ne'] at this
    linarith
  · by_contra hneg
    have hpos : 0 < -g T := by linarith [not_le.mp hneg]
    have := (hbar (-g T / (2 * Real.exp (L * (T - t0)))) (by positivity)).2
    rw [div_mul_eq_mul_div, mul_comm 2, ← div_div,
      mul_div_cancel_right₀ _ (Real.exp_pos _).ne'] at this
    linarith

end QTheoryBarrier

section QTheoryPathDef

/-- A solution `(k, i)` on `[0, ∞)` of the q-theory dynamics (7.61), (7.64),
`k̇ = i - δk`, `i̇ = [(r + δ)(1 + φ'(i)) - f'(k)] / φ''(i)`, with the regularity used in
Exercise 7.24: `f'' < 0` and `φ'' > 0` continuous, `r + δ > 0`, `k > 0`. -/
structure QTheoryPath (r δ : ℝ) (f' f'' φ' φ'' k i : ℝ → ℝ) : Prop where
  hf' : ∀ x, 0 < x → HasDerivAt f' (f'' x) x
  hf'' : ∀ x, 0 < x → f'' x < 0
  hf''c : ContinuousOn f'' (Ioi 0)
  hφ' : ∀ x, HasDerivAt φ' (φ'' x) x
  hφ'' : ∀ x, 0 < φ'' x
  hφ''c : Continuous φ''
  hrδ : 0 < r + δ
  hkpos : ∀ t, 0 ≤ t → 0 < k t
  hk : ∀ t, 0 ≤ t → HasDerivAt k (i t - δ * k t) t
  hi : ∀ t, 0 ≤ t → HasDerivAt i (((r + δ) * (1 + φ' (i t)) - f' (k t)) / φ'' (i t)) t

end QTheoryPathDef

section QTheoryPathLemmas

variable {r δ : ℝ} {f' f'' φ' φ'' k i : ℝ → ℝ}

/-- `ḣ` for `h = i - δk` (the `k̇ = 0` locus is `h = 0`). -/
theorem QTheoryPath.hasDerivAt_h (P : QTheoryPath r δ f' f'' φ' φ'' k i) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => i s - δ * k s)
      ((1 / φ'' (i t)) * ((r + δ) * (1 + φ' (i t)) - f' (k t)) - δ * (i t - δ * k t)) t := by
  refine ((P.hi t ht).sub ((P.hk t ht).const_mul δ)).congr_deriv ?_
  rw [div_eq_inv_mul, one_div]

/-- `ġ` for `g = (r + δ)(1 + φ'(i)) - f'(k)` (the `i̇ = 0` locus is `g = 0`). -/
theorem QTheoryPath.hasDerivAt_g (P : QTheoryPath r δ f' f'' φ' φ'' k i) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => (r + δ) * (1 + φ' (i s)) - f' (k s))
      ((r + δ) * ((r + δ) * (1 + φ' (i t)) - f' (k t)) + (-f'' (k t)) * (i t - δ * k t)) t := by
  have h1 := (((P.hφ' (i t)).comp t (P.hi t ht)).const_add 1).const_mul (r + δ)
  have h2 := (P.hf' (k t) (P.hkpos t ht)).comp t (P.hk t ht)
  refine (h1.sub h2).congr_deriv ?_
  have := (P.hφ'' (i t)).ne'
  field_simp
  ring

theorem QTheoryPath.i_continuousOn (P : QTheoryPath r δ f' f'' φ' φ'' k i) :
    ContinuousOn i (Ici 0) :=
  fun t ht => (P.hi t ht).continuousAt.continuousWithinAt

theorem QTheoryPath.k_continuousOn (P : QTheoryPath r δ f' f'' φ' φ'' k i) :
    ContinuousOn k (Ici 0) :=
  fun t ht => (P.hk t ht).continuousAt.continuousWithinAt

theorem QTheoryPath.f'_strictAntiOn (P : QTheoryPath r δ f' f'' φ' φ'' k i) :
    StrictAntiOn f' (Ioi 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := f'') (convex_Ioi 0)
    (fun x hx => (P.hf' x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) (fun x hx => ?_)
  · rw [interior_Ioi] at hx
    exact (P.hf' x hx).hasDerivWithinAt
  · rw [interior_Ioi] at hx
    exact P.hf'' x hx

/-- Forward invariance of `{h ≥ 0, g ≥ 0}` and of `{h ≤ 0, g ≤ 0}` along the path. -/
theorem QTheoryPath.cone (P : QTheoryPath r δ f' f'' φ' φ'' k i) {t0 : ℝ} (ht0 : 0 ≤ t0)
    (σ : ℝ) (h0 : 0 ≤ σ * (i t0 - δ * k t0))
    (g0 : 0 ≤ σ * ((r + δ) * (1 + φ' (i t0)) - f' (k t0))) :
    ∀ t, t0 ≤ t → 0 ≤ σ * (i t - δ * k t) ∧
      0 ≤ σ * ((r + δ) * (1 + φ' (i t)) - f' (k t)) := by
  refine qTheory_cone_invariant (a := fun t => 1 / φ'' (i t)) (c := fun t => -f'' (k t))
    (δ := δ) (ρ := r + δ) (fun t _ => (one_div_pos.2 (P.hφ'' _)).le)
    (fun t ht => by linarith [P.hf'' (k t) (P.hkpos t (ht0.trans ht))]) ?_ ?_ ?_ ?_ h0 g0
  · refine ContinuousOn.div continuousOn_const
      (P.hφ''c.comp_continuousOn (P.i_continuousOn.mono (Ici_subset_Ici.2 ht0)))
      fun t _ => (P.hφ'' _).ne'
  · refine (P.hf''c.comp (P.k_continuousOn.mono (Ici_subset_Ici.2 ht0))
      fun t ht => P.hkpos t (ht0.trans ht)).neg
  · intro t ht
    refine ((P.hasDerivAt_h (ht0.trans ht)).const_mul σ).congr_deriv ?_
    ring
  · intro t ht
    refine ((P.hasDerivAt_g (ht0.trans ht)).const_mul σ).congr_deriv ?_
    ring

/-- A convergent path that enters a closed cone `{h, g ≥ 0}` or `{h, g ≤ 0}` is at the steady
state at that moment. -/
theorem QTheoryPath.steady_of_cone (P : QTheoryPath r δ f' f'' φ' φ'' k i) {ks : ℝ}
    (hks : 0 < ks) (hss : f' ks = (r + δ) * (1 + φ' (δ * ks)))
    (hklim : Tendsto k atTop (𝓝 ks)) (hilim : Tendsto i atTop (𝓝 (δ * ks)))
    {t0 : ℝ} (ht0 : 0 ≤ t0) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (h0 : 0 ≤ σ * (i t0 - δ * k t0)) (g0 : 0 ≤ σ * ((r + δ) * (1 + φ' (i t0)) - f' (k t0))) :
    k t0 = ks ∧ i t0 = δ * ks := by
  have hcone := P.cone ht0 σ h0 g0
  have hφmono : StrictMono φ' := strictMono_of_hasDerivAt_pos P.hφ' P.hφ''
  have hfanti : StrictAntiOn f' (Ioi 0) := P.f'_strictAntiOn
  have hderivk : ∀ t, t0 < t → HasDerivWithinAt k (i t - δ * k t) (Ioi t0) t :=
    fun t ht => (P.hk t (ht0.trans ht.le)).hasDerivWithinAt
  have hderivi : ∀ t, t0 < t → HasDerivWithinAt i
      (((r + δ) * (1 + φ' (i t)) - f' (k t)) / φ'' (i t)) (Ioi t0) t :=
    fun t ht => (P.hi t (ht0.trans ht.le)).hasDerivWithinAt
  have hkc : ContinuousOn k (Ici t0) := P.k_continuousOn.mono (Ici_subset_Ici.2 ht0)
  have hic : ContinuousOn i (Ici t0) := P.i_continuousOn.mono (Ici_subset_Ici.2 ht0)
  rcases hσ with rfl | rfl
  · have hkm : MonotoneOn k (Ici t0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t0) hkc
        (by rw [interior_Ici]; exact hderivk)
        (by rw [interior_Ici]; intro t ht; simpa using (hcone t ht.le).1)
    have him : MonotoneOn i (Ici t0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t0) hic
        (by rw [interior_Ici]; exact hderivi)
        (by rw [interior_Ici]; intro t ht
            exact div_nonneg (by simpa using (hcone t ht.le).2) (P.hφ'' _).le)
    have hk1 : k t0 ≤ ks := ge_of_tendsto hklim (eventually_atTop.2 ⟨t0, fun s hs =>
      hkm self_mem_Ici hs hs⟩)
    have hi1 : i t0 ≤ δ * ks := ge_of_tendsto hilim (eventually_atTop.2 ⟨t0, fun s hs =>
      him self_mem_Ici hs hs⟩)
    have hg := g0
    simp only [one_mul] at hg
    have hf1 : f' ks ≤ f' (k t0) := hfanti.antitoneOn (P.hkpos t0 ht0) hks hk1
    have hφ1 : φ' (δ * ks) ≤ φ' (i t0) := by
      have := P.hrδ
      nlinarith
    have hi2 : i t0 = δ * ks := le_antisymm hi1 (hφmono.le_iff_le.1 hφ1)
    refine ⟨le_antisymm hk1 ?_, hi2⟩
    by_contra hlt
    have := hfanti (P.hkpos t0 ht0) hks (not_le.1 hlt)
    rw [hi2] at hg
    linarith
  · have hka : AntitoneOn k (Ici t0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t0) hkc
        (by rw [interior_Ici]; exact hderivk)
        (by rw [interior_Ici]; intro t ht; linarith [(hcone t ht.le).1])
    have hia : AntitoneOn i (Ici t0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t0) hic
        (by rw [interior_Ici]; exact hderivi)
        (by rw [interior_Ici]; intro t ht
            exact div_nonpos_of_nonpos_of_nonneg (by linarith [(hcone t ht.le).2])
              (P.hφ'' _).le)
    have hk1 : ks ≤ k t0 := le_of_tendsto hklim (eventually_atTop.2 ⟨t0, fun s hs =>
      hka self_mem_Ici hs hs⟩)
    have hi1 : δ * ks ≤ i t0 := le_of_tendsto hilim (eventually_atTop.2 ⟨t0, fun s hs =>
      hia self_mem_Ici hs hs⟩)
    have hg : (r + δ) * (1 + φ' (i t0)) ≤ f' (k t0) := by linarith
    have hf1 : f' (k t0) ≤ f' ks := hfanti.antitoneOn hks (P.hkpos t0 ht0) hk1
    have hφ1 : φ' (i t0) ≤ φ' (δ * ks) := by
      have := P.hrδ
      nlinarith
    have hi2 : i t0 = δ * ks := le_antisymm (hφmono.le_iff_le.1 hφ1) hi1
    refine ⟨le_antisymm ?_ hk1, hi2⟩
    by_contra hlt
    have := hfanti hks (P.hkpos t0 ht0) (not_le.1 hlt)
    rw [hi2] at hg
    linarith


/-- Acemoglu, Exercise 7.24(4), MS p. 306 (and the claim on p. 296): along a solution of the
q-theory dynamics converging to the steady state `(k*, i* = δk*)`, if `k(0) < k*` then
`i(0) > i*`, investment falls monotonically towards `i*` (`i(t) ↓ i*`), and capital rises
monotonically towards `k*`. Proof: `h = k̇` and `g = φ''(i) i̇` satisfy a linear cooperative
system, so the cones `{h, g ≥ 0}` and `{h, g ≤ 0}` are forward invariant; a convergent path can
enter them only at the steady state, so `h g < 0` until the steady state is reached. -/
theorem exercise_7_24_4 (P : QTheoryPath r δ f' f'' φ' φ'' k i) {ks : ℝ}
    (hks : 0 < ks) (hss : f' ks = (r + δ) * (1 + φ' (δ * ks)))
    (hklim : Tendsto k atTop (𝓝 ks)) (hilim : Tendsto i atTop (𝓝 (δ * ks)))
    (hk0 : k 0 < ks) :
    δ * ks < i 0 ∧ AntitoneOn i (Ici 0) ∧ MonotoneOn k (Ici 0) ∧
      ∀ t, 0 ≤ t → δ * ks ≤ i t ∧ k t ≤ ks := by
  set H := fun s => i s - δ * k s with hHdef
  set G := fun s => (r + δ) * (1 + φ' (i s)) - f' (k s) with hGdef
  have hHc : ∀ t, 0 ≤ t → ContinuousAt H t := fun t ht => (P.hasDerivAt_h ht).continuousAt
  have hGc : ∀ t, 0 ≤ t → ContinuousAt G t := fun t ht => (P.hasDerivAt_g ht).continuousAt
  have hss' : ∀ t, 0 ≤ t → (0 ≤ H t ∧ 0 ≤ G t ∨ H t ≤ 0 ∧ G t ≤ 0) → k t = ks ∧ i t = δ * ks := by
    intro t ht hc
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact P.steady_of_cone hks hss hklim hilim ht 1 (Or.inl rfl)
        (by rw [one_mul]; exact h1) (by rw [one_mul]; exact h2)
    · exact P.steady_of_cone hks hss hklim hilim ht (-1) (Or.inr rfl)
        (by rw [neg_one_mul, neg_nonneg]; exact h1) (by rw [neg_one_mul, neg_nonneg]; exact h2)
  have hnot0 : ¬ (0 ≤ H 0 ∧ 0 ≤ G 0 ∨ H 0 ≤ 0 ∧ G 0 ≤ 0) := by
    intro hc
    have := (hss' 0 le_rfl hc).1
    linarith
  -- the derivative of `i` has the sign of `G`
  have hdi : ∀ t, 0 ≤ t → HasDerivAt i (G t / φ'' (i t)) t := fun t ht => P.hi t ht
  have hdk : ∀ t, 0 ≤ t → HasDerivAt k (H t) t := fun t ht => P.hk t ht
  -- at a steady-state moment both cones apply, so `H = G = 0` afterwards
  have hafter : ∀ T, 0 ≤ T → k T = ks → i T = δ * ks → ∀ t, T ≤ t → H t = 0 ∧ G t = 0 := by
    intro T hT hkT hiT t ht
    have hH0 : H T = 0 := by simp [H, hkT, hiT]
    have hG0 : G T = 0 := by simp [G, hkT, hiT, hss]
    have h1 := P.cone hT 1 (by rw [one_mul]; exact hH0.ge) (by rw [one_mul]; exact hG0.ge) t ht
    have h2 := P.cone hT (-1) (by rw [neg_one_mul, neg_nonneg]; exact hH0.le)
      (by rw [neg_one_mul, neg_nonneg]; exact hG0.le) t ht
    simp only [one_mul, neg_one_mul, neg_nonneg] at h1 h2
    exact ⟨le_antisymm h2.1 h1.1, le_antisymm h2.2 h1.2⟩
  -- monotonicity on an interval from the sign of the derivative
  have hmonoIcc : ∀ a b, 0 ≤ a → (∀ t ∈ Icc a b, 0 ≤ H t) → MonotoneOn k (Icc a b) := by
    intro a b ha hpos
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht => (hdk t (ha.trans ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (hdk t (ha.trans (interior_subset ht).1)).hasDerivWithinAt)
      (fun t ht => hpos t (interior_subset ht))
  have hantiI : ∀ a b, 0 ≤ a → (∀ t ∈ Icc a b, G t ≤ 0) → AntitoneOn i (Icc a b) := by
    intro a b ha hneg
    exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun t ht => (hdi t (ha.trans ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (hdi t (ha.trans (interior_subset ht).1)).hasDerivWithinAt)
      (fun t ht => div_nonpos_of_nonpos_of_nonneg (hneg t (interior_subset ht))
        (P.hφ'' _).le)
  rcases lt_trichotomy (H 0) 0 with hH0 | hH0 | hH0
  · -- `k̇(0) < 0` is impossible
    exfalso
    set Z := Ici (0 : ℝ) ∩ H ⁻¹' Ici 0
    have hZc : IsClosed Z := ContinuousOn.preimage_isClosed_of_isClosed
      (fun t ht => (hHc t ht).continuousWithinAt) isClosed_Ici isClosed_Ici
    by_cases hZ : Z.Nonempty
    · set T := sInf Z
      have hTZ : T ∈ Z := hZc.csInf_mem hZ ⟨0, fun t ht => ht.1⟩
      have hbefore : ∀ t, 0 ≤ t → t < T → H t < 0 := by
        intro t ht htT
        by_contra hc
        have hmem : t ∈ Z := ⟨ht, not_lt.1 hc⟩
        have hbdd : BddBelow Z := ⟨0, fun s hs => hs.1⟩
        exact absurd (csInf_le hbdd hmem) (not_le.2 htT)
      have hT0 : 0 < T := by
        rcases (show (0 : ℝ) ≤ T from hTZ.1).lt_or_eq with h | h
        · exact h
        · have := hTZ.2
          rw [← h] at this
          exact absurd (this : 0 ≤ H 0) (not_le.2 hH0)
      have hHT : H T ≤ 0 := by
        refine le_of_tendsto ((hHc T hTZ.1).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio T))) ?_
        filter_upwards [Ioo_mem_nhdsLT hT0] with t ht
        exact (hbefore t ht.1.le ht.2).le
      have hHT0 : H T = 0 := le_antisymm hHT hTZ.2
      have hkT := (hss' T hTZ.1 ((le_total 0 (G T)).elim (fun h => Or.inl ⟨hHT0.ge, h⟩)
        (fun h => Or.inr ⟨hHT0.le, h⟩))).1
      have hanti : AntitoneOn k (Icc 0 T) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
          (fun t ht => (hdk t ht.1).continuousAt.continuousWithinAt)
          (fun t ht => (hdk t (interior_subset ht).1).hasDerivWithinAt) (fun t ht => ?_)
        rw [interior_Icc] at ht
        exact (hbefore t ht.1.le ht.2).le
      have := hanti ⟨le_rfl, hT0.le⟩ ⟨hT0.le, le_rfl⟩ hT0.le
      linarith
    · have hneg : ∀ t, 0 ≤ t → H t < 0 := fun t ht => not_le.1 fun h => hZ ⟨t, ht, h⟩
      have hanti : AntitoneOn k (Ici 0) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
          (fun t ht => (hdk t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hdk t (interior_subset ht)).hasDerivWithinAt)
          (fun t ht => (hneg t (interior_subset ht)).le)
      have : ks ≤ k 0 := le_of_tendsto hklim (eventually_atTop.2 ⟨0, fun s hs =>
        hanti self_mem_Ici hs hs⟩)
      linarith
  · exact absurd (le_total 0 (G 0) |>.elim (fun h => Or.inl ⟨hH0.ge, h⟩)
      (fun h => Or.inr ⟨hH0.le, h⟩)) hnot0
  · have hG0 : G 0 < 0 := not_le.1 fun h => hnot0 (Or.inl ⟨hH0.le, h⟩)
    -- it suffices to prove the monotonicity and `i(0) > i*`
    suffices hsuff : δ * ks < i 0 ∧ AntitoneOn i (Ici 0) ∧ MonotoneOn k (Ici 0) by
      refine ⟨hsuff.1, hsuff.2.1, hsuff.2.2, fun t ht => ⟨?_, ?_⟩⟩
      · exact le_of_tendsto hilim (eventually_atTop.2 ⟨t, fun s hs =>
          hsuff.2.1 (show (0 : ℝ) ≤ t from ht) (show (0 : ℝ) ≤ s from ht.trans hs) hs⟩)
      · exact ge_of_tendsto hklim (eventually_atTop.2 ⟨t, fun s hs =>
          hsuff.2.2 (show (0 : ℝ) ≤ t from ht) (show (0 : ℝ) ≤ s from ht.trans hs) hs⟩)
    have hstrictI : ∀ a b, 0 ≤ a → (∀ t ∈ Ioo a b, G t < 0) → StrictAntiOn i (Icc a b) := by
      intro a b ha hneg
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a b)
        (fun t ht => (hdi t (ha.trans ht.1)).continuousAt.continuousWithinAt)
        (fun t ht => (hdi t (ha.trans (interior_subset ht).1)).hasDerivWithinAt) (fun t ht => ?_)
      rw [interior_Icc] at ht
      exact div_neg_of_neg_of_pos (hneg t ht) (P.hφ'' _)
    set Z := Ici (0 : ℝ) ∩ ((H ⁻¹' Iic 0) ∪ (G ⁻¹' Ici 0))
    have hZc : IsClosed Z := by
      change IsClosed (Ici (0 : ℝ) ∩ ((H ⁻¹' Iic 0) ∪ (G ⁻¹' Ici 0)))
      rw [inter_union_distrib_left]
      exact (ContinuousOn.preimage_isClosed_of_isClosed
        (fun t ht => (hHc t ht).continuousWithinAt) isClosed_Ici isClosed_Iic).union
        (ContinuousOn.preimage_isClosed_of_isClosed
        (fun t ht => (hGc t ht).continuousWithinAt) isClosed_Ici isClosed_Ici)
    by_cases hZ : Z.Nonempty
    · set T := sInf Z
      have hbdd : BddBelow Z := ⟨0, fun s hs => hs.1⟩
      have hTZ : T ∈ Z := hZc.csInf_mem hZ hbdd
      have hT0' : (0 : ℝ) ≤ T := hTZ.1
      have hbefore : ∀ t, 0 ≤ t → t < T → 0 < H t ∧ G t < 0 := by
        intro t ht htT
        by_contra hc
        have hmem : t ∈ Z := ⟨ht, by
          rcases not_and_or.1 hc with h | h
          · exact Or.inl (not_lt.1 h)
          · exact Or.inr (not_lt.1 h)⟩
        exact absurd (csInf_le hbdd hmem) (not_le.2 htT)
      have hT0 : 0 < T := by
        rcases hT0'.lt_or_eq with h | h
        · exact h
        · have := hTZ.2
          rw [← h] at this
          rcases this with h1 | h1
          · exact absurd (h1 : H 0 ≤ 0) (not_le.2 hH0)
          · exact absurd (h1 : 0 ≤ G 0) (not_le.2 hG0)
      have hHT : 0 ≤ H T := by
        refine ge_of_tendsto ((hHc T hT0').tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio T))) ?_
        filter_upwards [Ioo_mem_nhdsLT hT0] with t ht
        exact (hbefore t ht.1.le ht.2).1.le
      have hGT : G T ≤ 0 := by
        refine le_of_tendsto ((hGc T hT0').tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio T))) ?_
        filter_upwards [Ioo_mem_nhdsLT hT0] with t ht
        exact (hbefore t ht.1.le ht.2).2.le
      have hTss : k T = ks ∧ i T = δ * ks := by
        refine hss' T hT0' ?_
        rcases hTZ.2 with h | h
        · exact Or.inr ⟨h, hGT⟩
        · exact Or.inl ⟨hHT, h⟩
      have haft := hafter T hT0' hTss.1 hTss.2
      have hiconst : ∀ t, T ≤ t → i t = δ * ks := by
        intro t ht
        have h1 := hantiI T t hT0' (fun s hs => (haft s hs.1).2.le) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
        have h2 : MonotoneOn i (Icc T t) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc T t)
            (fun s hs => (hdi s (hT0'.trans hs.1)).continuousAt.continuousWithinAt)
            (fun s hs => (hdi s (hT0'.trans (interior_subset hs).1)).hasDerivWithinAt)
            (fun s hs => by rw [(haft s (interior_subset hs).1).2, zero_div])
        have h3 := h2 ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
        rw [← hTss.2]
        exact le_antisymm h1 h3
      have hkconst : ∀ t, T ≤ t → k t = ks := by
        intro t ht
        have h1 := hmonoIcc T t hT0' (fun s hs => (haft s hs.1).1.ge) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
        have h2 : AntitoneOn k (Icc T t) :=
          antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc T t)
            (fun s hs => (hdk s (hT0'.trans hs.1)).continuousAt.continuousWithinAt)
            (fun s hs => (hdk s (hT0'.trans (interior_subset hs).1)).hasDerivWithinAt)
            (fun s hs => (haft s (interior_subset hs).1).1.le)
        have h3 := h2 ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
        rw [← hTss.1]
        exact le_antisymm h3 h1
      have hGle : ∀ t ∈ Icc 0 T, G t ≤ 0 := by
        intro t ht
        rcases ht.2.lt_or_eq with h | h
        · exact (hbefore t ht.1 h).2.le
        · rw [h]; exact hGT
      have hHge : ∀ t ∈ Icc 0 T, 0 ≤ H t := by
        intro t ht
        rcases ht.2.lt_or_eq with h | h
        · exact (hbefore t ht.1 h).1.le
        · rw [h]; exact hHT
      have hA0 := hantiI 0 T le_rfl hGle
      have hM0 := hmonoIcc 0 T le_rfl hHge
      refine ⟨?_, ?_, ?_⟩
      · have := hstrictI 0 T le_rfl (fun t ht => (hbefore t ht.1.le ht.2).2)
          ⟨le_rfl, hT0'⟩ ⟨hT0', le_rfl⟩ hT0
        rw [hTss.2] at this
        exact this
      · intro s (hs : (0 : ℝ) ≤ s) t (ht : (0 : ℝ) ≤ t) hst
        rcases le_or_gt t T with htT | htT
        · exact hA0 ⟨hs, hst.trans htT⟩ ⟨ht, htT⟩ hst
        · rw [hiconst t htT.le]
          rcases le_or_gt T s with hsT | hsT
          · rw [hiconst s hsT]
          · rw [← hTss.2]
            exact hA0 ⟨hs, hsT.le⟩ ⟨hT0', le_rfl⟩ hsT.le
      · intro s (hs : (0 : ℝ) ≤ s) t (ht : (0 : ℝ) ≤ t) hst
        rcases le_or_gt t T with htT | htT
        · exact hM0 ⟨hs, hst.trans htT⟩ ⟨ht, htT⟩ hst
        · rw [hkconst t htT.le]
          rcases le_or_gt T s with hsT | hsT
          · rw [hkconst s hsT]
          · rw [← hTss.1]
            exact hM0 ⟨hs, hsT.le⟩ ⟨hT0', le_rfl⟩ hsT.le
    · have hall : ∀ t, 0 ≤ t → 0 < H t ∧ G t < 0 := by
        intro t ht
        by_contra hc
        refine hZ ⟨t, ht, ?_⟩
        rcases not_and_or.1 hc with h | h
        · exact Or.inl (not_lt.1 h)
        · exact Or.inr (not_lt.1 h)
      have hSA : StrictAntiOn i (Ici 0) := by
        refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
          (fun t ht => (hdi t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hdi t (interior_subset ht)).hasDerivWithinAt) (fun t ht => ?_)
        exact div_neg_of_neg_of_pos (hall t (interior_subset ht)).2 (P.hφ'' _)
      have hM : MonotoneOn k (Ici 0) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
          (fun t ht => (hdk t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hdk t (interior_subset ht)).hasDerivWithinAt)
          (fun t ht => (hall t (interior_subset ht)).1.le)
      refine ⟨?_, hSA.antitoneOn, hM⟩
      have h1 : i 1 < i 0 := hSA (show (0 : ℝ) ≤ 0 from le_rfl) (show (0 : ℝ) ≤ 1 from zero_le_one)
        zero_lt_one
      have h2 : δ * ks ≤ i 1 := le_of_tendsto hilim (eventually_atTop.2 ⟨1, fun s hs =>
        hSA.antitoneOn (show (0 : ℝ) ≤ 1 from zero_le_one) (show (0 : ℝ) ≤ s by linarith) hs⟩)
      linarith

end QTheoryPathLemmas


section QTheoryModel

/-- The current-value Hamiltonian of the firm's problem in §7.8,
`Ĥ(k, i, q) = f(k) - i - φ(i) + q (i - δk)`. -/
def qTheoryHamiltonian (f φ : ℝ → ℝ) (δ k i q : ℝ) : ℝ := f k - i - φ i + q * (i - δ * k)

/-- Acemoglu, §7.8, MS p. 293: `Ĥ_i = -1 - φ'(i) + q`. -/
theorem qTheory_hamiltonian_hasDerivAt_i (f φ : ℝ → ℝ) {φ'i δ k i q : ℝ}
    (hφ : HasDerivAt φ φ'i i) :
    HasDerivAt (fun i => qTheoryHamiltonian f φ δ k i q) (-1 - φ'i + q) i := by
  have := ((((hasDerivAt_const i (f k)).sub (hasDerivAt_id i)).sub hφ).add
    (((hasDerivAt_id i).sub_const (δ * k)).const_mul q))
  refine this.congr_deriv ?_
  simp

/-- Acemoglu, §7.8, MS p. 293: `Ĥ_k = f'(k) - δ q`. -/
theorem qTheory_hamiltonian_hasDerivAt_k (f φ : ℝ → ℝ) {f'k δ k i q : ℝ}
    (hf : HasDerivAt f f'k k) :
    HasDerivAt (fun k => qTheoryHamiltonian f φ δ k i q) (f'k - δ * q) k := by
  have := ((hf.sub_const i).sub_const (φ i)).add
    ((((hasDerivAt_id k).const_mul δ).const_sub i).const_mul q)
  refine this.congr_deriv ?_
  simp
  ring

/-- Acemoglu, (7.62), MS p. 293: the first-order condition `Ĥ_i = 0` is `q = 1 + φ'(i)`. -/
theorem equation_7_62 {φ'i q : ℝ} : -1 - φ'i + q = 0 ↔ q = 1 + φ'i := by
  constructor <;> intro h <;> linarith

/-- Acemoglu, (7.63), MS p. 293: differentiating `q(t) = 1 + φ'(i(t))` gives
`q̇ = φ''(i) i̇`. -/
theorem equation_7_63 {φ' q i : ℝ → ℝ} {φ''i di t : ℝ} (hq : ∀ s, q s = 1 + φ' (i s))
    (hφ' : HasDerivAt φ' φ''i (i t)) (hi : HasDerivAt i di t) : HasDerivAt q (φ''i * di) t := by
  have hfun : q = fun s => 1 + φ' (i s) := funext hq
  rw [hfun]
  exact ((hφ'.comp t hi).const_add 1).congr_deriv (by ring)

/-- Acemoglu, (7.64), MS p. 293: with (7.62), (7.63) and the costate condition
`Ĥ_k = f'(k) - δq = rq - q̇`, investment obeys
`i̇ = [(r + δ)(1 + φ'(i)) - f'(k)] / φ''(i)`. -/
theorem equation_7_64 {φ' q i k f' : ℝ → ℝ} {φ''i di qd r δ t : ℝ}
    (hq : ∀ s, q s = 1 + φ' (i s)) (hφ' : HasDerivAt φ' φ''i (i t)) (hφ'' : φ''i ≠ 0)
    (hi : HasDerivAt i di t) (hqd : HasDerivAt q qd t)
    (hcostate : f' (k t) - δ * q t = r * q t - qd) :
    di = ((r + δ) * (1 + φ' (i t)) - f' (k t)) / φ''i := by
  have h1 := hqd.unique (equation_7_63 hq hφ' hi)
  rw [eq_div_iff hφ'', ← hq t]
  linarith

/-- The firm's primitives in §7.8 as used for the steady state: the marginal product `f'` is
continuous, strictly decreasing and satisfies the Inada conditions on `(0, ∞)` (Assumptions 1–2),
the marginal adjustment cost `φ'` is continuous and strictly increasing (strict convexity of `φ`)
with `φ'(0) = 0`, and `r, δ > 0`. -/
structure QTheoryModel where
  r : ℝ
  δ : ℝ
  f' : ℝ → ℝ
  φ' : ℝ → ℝ
  hr : 0 < r
  hδ : 0 < δ
  f'_cont : ContinuousOn f' (Ioi 0)
  f'_anti : StrictAntiOn f' (Ioi 0)
  inada0 : Tendsto f' (𝓝[>] 0) atTop
  inadaTop : Tendsto f' atTop (𝓝 0)
  φ'_cont : Continuous φ'
  φ'_mono : StrictMono φ'
  φ'_zero : φ' 0 = 0

/-- A concrete model: `f'(k) = 1/k` (`f = log`), `φ'(i) = i` (`φ(i) = i²/2`), `r = δ = 1`. -/
noncomputable def qTheoryExample : QTheoryModel where
  r := 1
  δ := 1
  f' := fun k => k⁻¹
  φ' := id
  hr := one_pos
  hδ := one_pos
  f'_cont := continuousOn_inv₀.mono fun _ hx => ne_of_gt hx
  f'_anti := fun _ ha _ _ hab => inv_strictAnti₀ ha hab
  inada0 := tendsto_inv_nhdsGT_zero
  inadaTop := tendsto_inv_atTop_zero
  φ'_cont := continuous_id
  φ'_mono := strictMono_id
  φ'_zero := rfl

/-- Acemoglu, §7.8, MS pp. 293–294: there is exactly one steady-state capital stock `k* > 0`,
characterised by `f'(k*) = (r + δ)(1 + φ'(δk*))`. -/
theorem qTheory_steady_state (Q : QTheoryModel) :
    ∃! ks : ℝ, 0 < ks ∧ Q.f' ks = (Q.r + Q.δ) * (1 + Q.φ' (Q.δ * ks)) := by
  set D := fun k => Q.f' k - (Q.r + Q.δ) * (1 + Q.φ' (Q.δ * k)) with hD
  have hrd : 0 < Q.r + Q.δ := add_pos Q.hr Q.hδ
  have hDanti : StrictAntiOn D (Ioi 0) := by
    intro a ha b hb hab
    have h1 := Q.f'_anti ha hb hab
    have h2 := Q.φ'_mono (mul_lt_mul_of_pos_left hab Q.hδ)
    simp only [D]
    nlinarith
  have hDcont : ContinuousOn D (Ioi 0) := Q.f'_cont.sub (continuousOn_const.mul
    (continuousOn_const.add ((Q.φ'_cont.comp (continuous_const.mul continuous_id)).continuousOn)))
  -- `D > 0` near `0`
  have hnear0 : ∀ᶠ k in 𝓝[>] (0 : ℝ), 0 < D k := by
    have hφlim : Tendsto (fun k => (Q.r + Q.δ) * (1 + Q.φ' (Q.δ * k))) (𝓝[>] (0 : ℝ))
        (𝓝 ((Q.r + Q.δ) * (1 + Q.φ' (Q.δ * 0)))) :=
      ((continuous_const.mul (continuous_const.add (Q.φ'_cont.comp
        (continuous_const.mul continuous_id)))).tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [(Q.inada0.atTop_add hφlim.neg).eventually_gt_atTop 0] with k hk
    simpa [D, sub_eq_add_neg] using hk
  -- `D < 0` for large `k`
  have hfar : ∀ᶠ k in atTop, 0 < k ∧ D k < 0 := by
    filter_upwards [Q.inadaTop.eventually (gt_mem_nhds hrd), eventually_gt_atTop 0] with k hk hk0
    refine ⟨hk0, ?_⟩
    have hφ : 0 ≤ Q.φ' (Q.δ * k) := by
      rw [← Q.φ'_zero]
      exact Q.φ'_mono.monotone (mul_nonneg Q.hδ.le hk0.le)
    simp only [D]
    nlinarith
  obtain ⟨a, haD, ha⟩ := (hnear0.and self_mem_nhdsWithin).exists
  have ha : (0 : ℝ) < a := ha
  obtain ⟨b, hb, hbD⟩ := hfar.exists
  have hab : a ≤ b := by
    by_contra h
    have := hDanti hb ha (not_le.1 h)
    linarith
  obtain ⟨ks, hks, hDks⟩ := intermediate_value_Icc' hab
    (hDcont.mono fun x hx => lt_of_lt_of_le ha hx.1) ⟨hbD.le, haD.le⟩
  have hks0 : 0 < ks := lt_of_lt_of_le ha hks.1
  refine ⟨ks, ⟨hks0, by simp only [D] at hDks; linarith⟩, fun y ⟨hy0, hy⟩ => ?_⟩
  have hDy : D y = 0 := by simp only [D]; linarith
  exact hDanti.injOn hy0 hks0 (hDy.trans hDks.symm)

/-- Acemoglu, §7.8, MS p. 297: at the steady state Tobin's `q* = 1 + φ'(δk*)` equals
`f'(k*)/(r + δ)`, and `q* > 1`. -/
theorem qTheory_tobin_q (Q : QTheoryModel) {ks : ℝ} (hks : 0 < ks)
    (hss : Q.f' ks = (Q.r + Q.δ) * (1 + Q.φ' (Q.δ * ks))) :
    1 + Q.φ' (Q.δ * ks) = Q.f' ks / (Q.r + Q.δ) ∧ 1 < 1 + Q.φ' (Q.δ * ks) := by
  have hrd : 0 < Q.r + Q.δ := add_pos Q.hr Q.hδ
  refine ⟨by rw [hss, mul_div_cancel_left₀ _ hrd.ne'], ?_⟩
  have := Q.φ'_mono (mul_pos Q.hδ hks)
  rw [Q.φ'_zero] at this
  linarith

/-- Acemoglu, §7.8, MS p. 293: the steady state `(k*, i* = δk*)` is the only rest point of
(7.61), (7.64) with `k > 0` (`k̇ = 0` and `i̇ = 0`). -/
theorem qTheory_rest_point (Q : QTheoryModel) {ks : ℝ} (hks : 0 < ks)
    (hss : Q.f' ks = (Q.r + Q.δ) * (1 + Q.φ' (Q.δ * ks))) {k i : ℝ} (hk : 0 < k) :
    (i - Q.δ * k = 0 ∧ (Q.r + Q.δ) * (1 + Q.φ' i) - Q.f' k = 0) ↔ (k = ks ∧ i = Q.δ * ks) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hi : i = Q.δ * k := by linarith
    rw [hi] at h2
    have hk' : k = ks := (qTheory_steady_state Q).unique ⟨hk, by linarith⟩ ⟨hks, hss⟩
    exact ⟨hk', by rw [hi, hk']⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by ring, by rw [hss]; ring⟩

/-- Acemoglu, Exercise 7.24(2), MS p. 306: the `i̇ = 0` locus `(r + δ)(1 + φ'(i)) = f'(k)` is
downward sloping. In fact it is strictly decreasing everywhere (not only near the steady state;
the text's remark that it "can be nonmonotonic" does not apply to adjustment costs `φ(i)`). -/
theorem exercise_7_24_2 (Q : QTheoryModel) {k1 k2 i1 i2 : ℝ} (hk1 : 0 < k1) (hk12 : k1 < k2)
    (h1 : (Q.r + Q.δ) * (1 + Q.φ' i1) = Q.f' k1) (h2 : (Q.r + Q.δ) * (1 + Q.φ' i2) = Q.f' k2) :
    i2 < i1 := by
  have hrd : 0 < Q.r + Q.δ := add_pos Q.hr Q.hδ
  have hf := Q.f'_anti hk1 (hk1.trans hk12) hk12
  rw [← Q.φ'_mono.lt_iff_lt]
  nlinarith

/-- Acemoglu, Exercise 7.24(2), MS p. 306, slope: if the `i̇ = 0` locus is the graph of a
function `ψ` differentiable at `k*`, then `ψ'(k*) = f''(k*)/((r + δ) φ''(i*)) < 0`. -/
theorem exercise_7_24_2_slope {r δ ks f''ks φ''is ψ' : ℝ} {f' φ' ψ : ℝ → ℝ}
    (hrd : 0 < r + δ) (hf'' : f''ks < 0) (hφ'' : 0 < φ''is)
    (hf' : HasDerivAt f' f''ks ks) (hφ' : HasDerivAt φ' φ''is (ψ ks)) (hψ : HasDerivAt ψ ψ' ks)
    (hlocus : ∀ᶠ k in 𝓝 ks, (r + δ) * (1 + φ' (ψ k)) = f' k) :
    ψ' = f''ks / ((r + δ) * φ''is) ∧ ψ' < 0 := by
  have h1 : HasDerivAt (fun k => (r + δ) * (1 + φ' (ψ k))) ((r + δ) * (φ''is * ψ')) ks :=
    ((hφ'.comp ks hψ).const_add 1).const_mul (r + δ)
  have h2 : HasDerivAt (fun k => (r + δ) * (1 + φ' (ψ k))) f''ks ks :=
    hf'.congr_of_eventuallyEq hlocus
  have heq := h1.unique h2
  have hpos : 0 < (r + δ) * φ''is := mul_pos hrd hφ''
  refine ⟨by rw [eq_div_iff hpos.ne', ← heq]; ring, ?_⟩
  have : ψ' * ((r + δ) * φ''is) = f''ks := by rw [← heq]; ring
  nlinarith


/-- Acemoglu, Exercise 7.24(3), MS p. 306, linearisation: at the steady state the partial
derivatives of the right-hand side of (7.64) are `∂/∂k = -f''(k*)/φ''(i*)` and
`∂/∂i = r + δ` (the numerator vanishes there); those of (7.61) are `-δ` and `1`. -/
theorem exercise_7_24_3_jacobian {r δ ks f''ks φ''is φ3 : ℝ} {f' φ' φ'' : ℝ → ℝ}
    (hss : f' ks = (r + δ) * (1 + φ' (δ * ks))) (hf' : HasDerivAt f' f''ks ks)
    (hφ' : HasDerivAt φ' φ''is (δ * ks)) (hφ''v : φ'' (δ * ks) = φ''is)
    (hφ''d : HasDerivAt φ'' φ3 (δ * ks)) (hφ''pos : 0 < φ''is) :
    HasDerivAt (fun k => ((r + δ) * (1 + φ' (δ * ks)) - f' k) / φ'' (δ * ks))
      (-f''ks / φ''is) ks ∧
    HasDerivAt (fun i => ((r + δ) * (1 + φ' i) - f' ks) / φ'' i) (r + δ) (δ * ks) ∧
    HasDerivAt (fun k => δ * ks - δ * k) (-δ) ks ∧
    HasDerivAt (fun i => i - δ * ks) 1 (δ * ks) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := (hf'.const_sub ((r + δ) * (1 + φ' (δ * ks)))).div_const (φ'' (δ * ks))
    rw [hφ''v] at this ⊢
    simpa [neg_div] using this
  · have hN := ((hφ'.const_add 1).const_mul (r + δ)).sub_const (f' ks)
    have := hN.div hφ''d (by rw [hφ''v]; exact hφ''pos.ne')
    refine this.congr_deriv ?_
    rw [hφ''v, ← hss, sub_self, zero_mul, sub_zero]
    field_simp
  · simpa using ((hasDerivAt_id ks).const_mul δ).const_sub (δ * ks)
  · simpa using (hasDerivAt_id (δ * ks)).sub_const (δ * ks)

/-- Acemoglu, Exercise 7.24(3), MS p. 306: the linearisation of (7.61), (7.64) at the steady
state, `J = [[-δ, 1], [a, r + δ]]` with `a = -f''(k*)/φ''(i*) > 0`, has negative determinant,
hence one negative and one positive eigenvalue (`stableEigenCount J = 1`, hyperbolic). The
stable eigenvalue satisfies `l₁ < -δ`, so the stable arm (spanned by `(1, l₁ + δ)`) is downward
sloping, and it is the whole stable subspace of `J`. -/
theorem exercise_7_24_3 {r δ a : ℝ} (hδ : 0 < δ) (hrd : 0 < r + δ) (ha : 0 < a) :
    (!![-δ, 1; a, r + δ] : Matrix (Fin 2) (Fin 2) ℝ).det < 0 ∧
      stableEigenCount (!![-δ, 1; a, r + δ] : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∧
      DifferentialEquations.IsHyperbolic (!![-δ, 1; a, r + δ] : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ∃ l1 l2 : ℝ, l1 < -δ ∧ 0 < l2 ∧
        (!![-δ, 1; a, r + δ] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, l1 + δ] = l1 • ![1, l1 + δ] ∧
        (!![-δ, 1; a, r + δ] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, l2 + δ] = l2 • ![1, l2 + δ] ∧
        saddleStableSpace (!![-δ, 1; a, r + δ] : Matrix (Fin 2) (Fin 2) ℝ) =
          Submodule.span ℝ {![1, l1 + δ]} := by
  set J : Matrix (Fin 2) (Fin 2) ℝ := !![-δ, 1; a, r + δ]
  have hdet : J.det < 0 := by
    rw [Matrix.det_fin_two]
    simp [J]
    nlinarith
  obtain ⟨l1, l2, h1, h2, hsum, hprod, -⟩ := saddle2_eigen J hdet
  rw [Matrix.trace_fin_two] at hsum
  rw [Matrix.det_fin_two] at hprod
  have hJ00 : J 0 0 = -δ := rfl
  have hJ01 : J 0 1 = 1 := rfl
  have hJ10 : J 1 0 = a := rfl
  have hJ11 : J 1 1 = r + δ := rfl
  rw [hJ00, hJ11] at hsum
  rw [hJ00, hJ01, hJ10, hJ11] at hprod
  have hev : ∀ l, l * l - r * l + (-(δ * (r + δ)) - a) = 0 →
      J *ᵥ ![1, l + δ] = l • ![1, l + δ] := by
    intro l hl
    funext i
    fin_cases i
    · simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linarith
  have hr1 : l1 * l1 - r * l1 + (-(δ * (r + δ)) - a) = 0 := by nlinarith
  have hr2 : l2 * l2 - r * l2 + (-(δ * (r + δ)) - a) = 0 := by nlinarith
  have hl1 : l1 < -δ := by
    have : (l1 + δ) * (l2 + δ) = -a := by nlinarith
    by_contra h
    have : 0 ≤ (l1 + δ) * (l2 + δ) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hv1 := hev l1 hr1
  have hv0 : (![1, l1 + δ] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
  refine ⟨hdet, saddle2_stableEigenCount J hdet, saddle2_hyperbolic J hdet, l1, l2, hl1, h2, hv1,
    hev l2 hr2, ?_⟩
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact saddle_eigenvector_mem J h1 hv1
  · rw [finrank_span_singleton hv0, saddle_finrank_real, saddle_finrank_complex,
      saddle2_stableEigenCount J hdet]

/-- Acemoglu, Exercise 7.24(3), MS p. 306, consequence: for the linearised system
`ẏ = J y` (`y = (k - k*, i - i*)`) a solution converges to the steady state if and only if it
starts on the stable arm `y₁ = s y₀` with slope `s = l₁ + δ < 0`. So for each `k(0)` exactly one
`i(0)` is consistent with convergence, and `k(0) < k*` forces `i(0) > i*`. -/
theorem exercise_7_24_3_saddle {r δ a : ℝ} (hδ : 0 < δ) (hrd : 0 < r + δ) (ha : 0 < a) :
    ∃ s : ℝ, s < 0 ∧ ∀ y : ℝ → Fin 2 → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt y ((!![-δ, 1; a, r + δ] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y t) t) →
      (Tendsto y atTop (𝓝 0) ↔ y 0 1 = s * y 0 0) := by
  obtain ⟨-, -, hhyp, l1, -, hl1, -, -, -, hspan⟩ := exercise_7_24_3 hδ hrd ha
  refine ⟨l1 + δ, by linarith, fun y hy => ?_⟩
  have h := theorem_7_18_hyperbolic _ hhyp (b := 0) (xs := 0) (by simp)
    (y := y) (fun t ht => by simpa using hy t ht)
  rw [h, sub_zero, hspan, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    rw [← hc]
    simp
    ring
  · intro h1
    refine ⟨y 0 0, ?_⟩
    funext i
    fin_cases i
    · simp
    · simp [h1]
      ring

/-- Acemoglu, §7.8, MS p. 296, the transversality argument above the stable arm (corrected
form): if `q ≥ 1`, `q̇ = (r + δ) q - F` with `F(t) = f'(k(t)) → 0` (capital grows without
bound), `δ > 0` and capital is nondecreasing and positive, then `e^{-rt} q(t) k(t) → ∞`, so the
transversality condition `lim e^{-rt} q k = 0` fails. (The printed chain asserts
`lim e^{-rt} q k ≥ lim e^{δt}`; the proof here uses growth rate `r + δ/2` eventually.) -/
theorem qTheory_tvc_violation {r δ : ℝ} (hδ : 0 < δ) {q k F : ℝ → ℝ}
    (hq : ∀ t, 0 ≤ t → HasDerivAt q ((r + δ) * q t - F t) t) (hq1 : ∀ t, 0 ≤ t → 1 ≤ q t)
    (hk : MonotoneOn k (Ici 0)) (hk0 : 0 < k 0) (hF : Tendsto F atTop (𝓝 0)) :
    Tendsto (fun t => Real.exp (-r * t) * q t * k t) atTop atTop := by
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 (hF.eventually (gt_mem_nhds (half_pos hδ)))
  set T := max T0 0
  have hT : 0 ≤ T := le_max_right _ _
  set c := r + δ / 2
  -- `q e^{-ct}` is nondecreasing on `[T, ∞)`
  have hmono : MonotoneOn (fun t => q t * Real.exp (-c * t)) (Ici T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
      (f' := fun t => ((r + δ) * q t - F t - c * q t) * Real.exp (-c * t))
      (fun t ht => ((hq t (hT.trans ht)).continuousAt.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt)
          |>.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ici] at ht
      have h1 := (hq t (hT.trans ht.out.le)).mul ((hasDerivAt_id t).const_mul (-c)).exp
      refine (h1.congr_deriv ?_).hasDerivWithinAt
      simp only [id]
      ring
    · rw [interior_Ici] at ht
      have ht' : T0 ≤ t := (le_max_left _ _).trans ht.out.le
      have hFt := hT0 t ht'
      have hqt := hq1 t (hT.trans ht.out.le)
      refine mul_nonneg ?_ (Real.exp_pos _).le
      simp only [c]
      nlinarith
  have hbound : ∀ t, T ≤ t → q T * Real.exp (-c * T) * k 0 * Real.exp (δ / 2 * t) ≤
      Real.exp (-r * t) * q t * k t := by
    intro t ht
    have h1 := hmono (self_mem_Ici) ht ht
    have h2 : k 0 ≤ k t := hk self_mem_Ici (show (0 : ℝ) ≤ t from hT.trans ht) (hT.trans ht)
    have hqt : 0 ≤ q t := by linarith [hq1 t (hT.trans ht)]
    have e : Real.exp (-r * t) = Real.exp (-c * t) * Real.exp (δ / 2 * t) := by
      rw [← Real.exp_add]; congr 1; simp only [c]; ring
    rw [e]
    have hE := Real.exp_pos (δ / 2 * t)
    have hE2 := Real.exp_pos (-c * t)
    calc q T * Real.exp (-c * T) * k 0 * Real.exp (δ / 2 * t)
        ≤ q t * Real.exp (-c * t) * k 0 * Real.exp (δ / 2 * t) := by
          have := mul_le_mul_of_nonneg_right h1 hk0.le
          exact mul_le_mul_of_nonneg_right this hE.le
      _ ≤ q t * Real.exp (-c * t) * k t * Real.exp (δ / 2 * t) := by
          apply mul_le_mul_of_nonneg_right _ hE.le
          exact mul_le_mul_of_nonneg_left h2 (mul_nonneg hqt hE2.le)
      _ = Real.exp (-c * t) * Real.exp (δ / 2 * t) * q t * k t := by ring
  have hC : 0 < q T * Real.exp (-c * T) * k 0 :=
    mul_pos (mul_pos (by linarith [hq1 T hT]) (Real.exp_pos _)) hk0
  have hlim : Tendsto (fun t => q T * Real.exp (-c * T) * k 0 * Real.exp (δ / 2 * t)) atTop
      atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (half_pos hδ))).const_mul_atTop hC
  exact tendsto_atTop_mono' atTop (eventually_atTop.2 ⟨T, hbound⟩) hlim

/-- Non-vacuity of `qTheory_tvc_violation`: `q = e^{(r+δ)t}`, `k = 1`, `F = 0`. -/
theorem qTheory_tvc_violation_instance {r δ : ℝ} (hrd : 0 ≤ r + δ) :
    (∀ t, 0 ≤ t → HasDerivAt (fun t => Real.exp ((r + δ) * t))
      ((r + δ) * Real.exp ((r + δ) * t) - (fun _ => (0 : ℝ)) t) t) ∧
    (∀ t, 0 ≤ t → 1 ≤ Real.exp ((r + δ) * t)) := by
  refine ⟨fun t _ => ?_, fun t ht => Real.one_le_exp (mul_nonneg hrd ht)⟩
  have := ((hasDerivAt_id t).const_mul (r + δ)).exp
  refine this.congr_deriv ?_
  simp only [id]
  ring

/-- Acemoglu, §7.8, MS p. 297, below the stable arm: no solution of the necessary conditions can
have investment `i = 0` on a time interval. There `q = 1 + φ'(0) = 1` is constant, so the costate
condition `q̇ = (r + δ) q - f'(k)` forces `f'(k(t)) = r + δ`, so `k` is constant, contradicting
`k̇ = -δk < 0`. -/
theorem qTheory_below_arm {r δ a b : ℝ} (hδ : 0 < δ) (hab : a < b) {q k f' : ℝ → ℝ}
    (hf' : StrictAntiOn f' (Ioi 0)) (hq : ∀ t ∈ Ioo a b, q t = 1)
    (hqd : ∀ t ∈ Ioo a b, HasDerivAt q ((r + δ) * q t - f' (k t)) t)
    (hk : ∀ t ∈ Ioo a b, HasDerivAt k (0 - δ * k t) t) (hkpos : ∀ t ∈ Ioo a b, 0 < k t) :
    False := by
  have hfk : ∀ t ∈ Ioo a b, f' (k t) = r + δ := by
    intro t ht
    have h0 : HasDerivAt q 0 t := (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => hq s hs)
    have := (hqd t ht).unique h0
    rw [hq t ht] at this
    linarith
  set m := (a + b) / 2
  have hm : m ∈ Ioo a b := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have hconst : ∀ t ∈ Ioo a b, k t = k m := fun t ht =>
    hf'.injOn (hkpos t ht) (hkpos m hm) ((hfk t ht).trans (hfk m hm).symm)
  have h0 : HasDerivAt k 0 m := (hasDerivAt_const m (k m)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds hm.1 hm.2) fun s hs => hconst s hs)
  have := (hk m hm).unique h0
  have := mul_pos hδ (hkpos m hm)
  linarith

/-- Acemoglu, Exercise 7.24(1), MS p. 306: with `φ'' = 0` (so `φ' = 0` given `φ'(0) = 0`), the
first-order condition gives `q = 1`, and the costate condition then forces `f'(k(t)) = r + δ`,
i.e. `k(t) = k̂` (the modified golden rule `f'(k̂) = r + δ`) at every `t ≥ 0`: capital must sit at
its steady state from the start. Hence when `k(0) ≠ k̂` no (continuous) path satisfies the
necessary conditions; the "jump" of the text is not an admissible path (the exercise is
ill-posed within the model's class of paths, `exercise_7_24_1_no_path`). -/
theorem exercise_7_24_1 {r δ kg : ℝ} {q k i f' : ℝ → ℝ} (hkg : 0 < kg)
    (hfkg : f' kg = r + δ) (hf' : StrictAntiOn f' (Ioi 0))
    {φ' : ℝ → ℝ} (hφ'0 : ∀ x, φ' x = 0) (hq : ∀ t, 0 ≤ t → q t = 1 + φ' (i t))
    (hqd : ∀ t, 0 < t → HasDerivAt q ((r + δ) * q t - f' (k t)) t)
    (hkc : ContinuousWithinAt k (Ici 0) 0) (hkpos : ∀ t, 0 ≤ t → 0 < k t) :
    ∀ t, 0 ≤ t → k t = kg := by
  have hpos : ∀ t, 0 < t → k t = kg := by
    intro t ht
    have h0 : HasDerivAt q 0 t := (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => by
        rw [hq s (le_of_lt hs), hφ'0, add_zero])
    have := (hqd t ht).unique h0
    rw [hq t ht.le, hφ'0, add_zero, mul_one] at this
    exact hf'.injOn (hkpos t ht.le) hkg (by linarith)
  intro t ht
  rcases ht.lt_or_eq with h | h
  · exact hpos t h
  · subst h
    have hlim : Tendsto k (𝓝[>] 0) (𝓝 (k 0)) := hkc.tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hlim2 : Tendsto k (𝓝[>] 0) (𝓝 kg) := tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun s hs => (hpos s hs).symm)
    exact tendsto_nhds_unique hlim hlim2

/-- Acemoglu, Exercise 7.24(1), MS p. 306: when `k(0) ≠ k̂` no path satisfies the necessary
conditions with `φ' = 0`. -/
theorem exercise_7_24_1_no_path {r δ kg : ℝ} {q k i f' : ℝ → ℝ} (hkg : 0 < kg)
    (hfkg : f' kg = r + δ) (hf' : StrictAntiOn f' (Ioi 0))
    {φ' : ℝ → ℝ} (hφ'0 : ∀ x, φ' x = 0) (hq : ∀ t, 0 ≤ t → q t = 1 + φ' (i t))
    (hqd : ∀ t, 0 < t → HasDerivAt q ((r + δ) * q t - f' (k t)) t)
    (hkc : ContinuousWithinAt k (Ici 0) 0) (hkpos : ∀ t, 0 ≤ t → 0 < k t) (hk0 : k 0 ≠ kg) :
    False :=
  hk0 (exercise_7_24_1 hkg hfkg hf' hφ'0 hq hqd hkc hkpos 0 le_rfl)


/-- Support inequality for a differentiable function with nondecreasing derivative (convexity):
`φ(x) + φ'(x)(y - x) ≤ φ(y)` (mean value theorem). -/
theorem qTheory_convex_support {φ φ' : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (hmono : Monotone φ') (x y : ℝ) : φ x + φ' x * (y - x) ≤ φ y := by
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope φ φ' hxy
      (fun z _ => (hφ z).continuousAt.continuousWithinAt) (fun z _ => hφ z)
    have h1 : φ' x ≤ φ' c := hmono hc.1.le
    rw [hcd, eq_div_iff (sub_ne_zero.2 hxy.ne')] at *
    have : φ' x * (y - x) ≤ (φ y - φ x) := by
      rw [← hcd]
      exact mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hxy.le)
    linarith
  · simp
  · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope φ φ' hxy
      (fun z _ => (hφ z).continuousAt.continuousWithinAt) (fun z _ => hφ z)
    have h1 : φ' c ≤ φ' x := hmono hc.2.le
    have hpos : 0 < x - y := sub_pos.2 hxy
    have e : φ x - φ y = φ' c * (x - y) := by rw [hcd]; field_simp
    nlinarith

/-- Acemoglu, Exercise 7.24(6), MS p. 306, with the irreversibility constraint read as `i ≥ 0`
(printed `i̇ ≥ 0`): maximising the Hamiltonian over `i ≥ 0`, investment is zero when `q ≤ 1`
and is the interior solution `φ'(i) = q - 1 > 0` when `q > 1`. -/
theorem exercise_7_24_6 (f : ℝ → ℝ) {φ φ' : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (hmono : StrictMono φ') (h0 : φ' 0 = 0) (δ k q : ℝ) :
    (q ≤ 1 → ∀ i, 0 ≤ i → qTheoryHamiltonian f φ δ k i q ≤ qTheoryHamiltonian f φ δ k 0 q) ∧
    (∀ i0, φ' i0 = q - 1 → 1 < q →
      0 < i0 ∧ ∀ i, qTheoryHamiltonian f φ δ k i q ≤ qTheoryHamiltonian f φ δ k i0 q) := by
  refine ⟨fun hq i hi => ?_, fun i0 hi0 hq => ⟨?_, fun i => ?_⟩⟩
  · have := qTheory_convex_support hφ hmono.monotone 0 i
    rw [h0] at this
    simp only [qTheoryHamiltonian]
    nlinarith
  · rw [← hmono.lt_iff_lt, h0, hi0]
    linarith
  · have := qTheory_convex_support hφ hmono.monotone i0 i
    rw [hi0] at this
    simp only [qTheoryHamiltonian]
    nlinarith

/-- The current-value Hamiltonian with adjustment cost `φ(i/k)` (Exercise 7.24(5)). -/
noncomputable def qTheoryHamiltonianRatio (f φ : ℝ → ℝ) (δ k i q : ℝ) : ℝ :=
  f k - i - φ (i / k) + q * (i - δ * k)

/-- Acemoglu, Exercise 7.24(5), MS p. 306: with adjustment cost `φ(i/k)`,
`Ĥ_i = -1 - φ'(i/k)/k + q` and `Ĥ_k = f'(k) + φ'(i/k) i/k² - δq`. -/
theorem exercise_7_24_5_hamiltonian (f φ : ℝ → ℝ) {f'k φ'x δ k i q : ℝ} (hk : k ≠ 0)
    (hf : HasDerivAt f f'k k) (hφ : HasDerivAt φ φ'x (i / k)) :
    HasDerivAt (fun i => qTheoryHamiltonianRatio f φ δ k i q) (-1 - φ'x / k + q) i ∧
    HasDerivAt (fun k => qTheoryHamiltonianRatio f φ δ k i q)
      (f'k + φ'x * i / k ^ 2 - δ * q) k := by
  constructor
  · have h1 := hφ.comp i ((hasDerivAt_id i).div_const k)
    have := (((hasDerivAt_const i (f k)).sub (hasDerivAt_id i)).sub h1).add
      (((hasDerivAt_id i).sub_const (δ * k)).const_mul q)
    refine this.congr_deriv ?_
    ring
  · have hdiv : HasDerivAt (fun k => i / k) (-(i / k ^ 2)) k := by
      have := (hasDerivAt_inv hk).const_mul i
      simpa [div_eq_mul_inv] using this
    have h1 := hφ.comp k hdiv
    have := ((hf.sub_const i).sub h1).add
      ((((hasDerivAt_id k).const_mul δ).const_sub i).const_mul q)
    refine this.congr_deriv ?_
    ring

/-- Acemoglu, Exercise 7.24(5), MS p. 306: at a steady state of the `φ(i/k)` model
(`i = δk`, so `i/k = δ`, and `q̇ = 0`), the first-order condition `q = 1 + φ'(δ)/k` and the
costate condition `Ĥ_k = rq` give `f'(k*) = r + δ + r φ'(δ)/k*`: the marginal product exceeds
`r + δ` exactly when `φ'(δ) > 0`. -/
theorem exercise_7_24_5 {r δ k q f'k φ'δ : ℝ} (hk : 0 < k) (hfoc : -1 - φ'δ / k + q = 0)
    (hcostate : f'k + φ'δ * (δ * k) / k ^ 2 - δ * q = r * q) :
    f'k = r + δ + r * φ'δ / k := by
  have hq : q = 1 + φ'δ / k := by linarith
  rw [hq] at hcostate
  field_simp at hcostate ⊢
  linarith

/-- Acemoglu, §7.8, MS p. 292, as printed: `φ` "strictly increasing", strictly convex
(`φ'` strictly increasing) with `φ'(0) = 0` is inconsistent: such a `φ` decreases on `i < 0`. -/
theorem qTheory_phi_strictMono_printed_false :
    ¬ ∃ φ φ' : ℝ → ℝ, (∀ x, HasDerivAt φ (φ' x) x) ∧ StrictMono φ' ∧ φ' 0 = 0 ∧ StrictMono φ := by
  rintro ⟨φ, φ', hφ, hmono, h0, hinc⟩
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope φ φ' (show (-1 : ℝ) < 0 by norm_num)
    (fun z _ => (hφ z).continuousAt.continuousWithinAt) (fun z _ => hφ z)
  have h1 : φ' c < 0 := by rw [← h0]; exact hmono hc.2
  have h2 := hinc (show (-1 : ℝ) < 0 by norm_num)
  rw [hcd] at h1
  norm_num at h1
  linarith

end QTheoryModel

section QTheoryInstance

/-- Non-vacuity of `QTheoryPath` and of the hypotheses of `exercise_7_24_4`: with `r = δ = 1`,
`f'(k) = 6 - 2k`, `φ'(i) = i` the steady state is `k* = i* = 1`, and with
`λ = (1 - √17)/2 < 0` the stable-arm solution `k = 1 - e^{λt}/2`,
`i = 1 - ((λ + 1)/2) e^{λt}` starts at `k(0) = 1/2 < k*` and converges. -/
theorem exercise_7_24_4_instance :
    ∃ k i : ℝ → ℝ, QTheoryPath 1 1 (fun x => 6 - 2 * x) (fun _ => -2) id (fun _ => 1) k i ∧
      (fun x : ℝ => 6 - 2 * x) 1 = (1 + 1) * (1 + id (1 * 1)) ∧
      Tendsto k atTop (𝓝 1) ∧ Tendsto i atTop (𝓝 (1 * 1)) ∧ k 0 < 1 := by
  set l := (1 - Real.sqrt 17) / 2 with hl
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 17 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlneg : l < 0 := by simp only [l]; linarith
  have hlq : l * l = l + 4 := by simp only [l]; nlinarith
  set E := fun t : ℝ => Real.exp (l * t)
  have hE : ∀ t, HasDerivAt E (l * E t) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul l).exp
    refine this.congr_deriv ?_
    simp only [E, id]
    ring
  have hEle : ∀ t, 0 ≤ t → E t ≤ 1 := fun t ht =>
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hlneg.le ht)
  have hElim : Tendsto E atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hlneg)
  refine ⟨fun t => 1 - E t / 2, fun t => 1 - (l + 1) / 2 * E t, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩, by norm_num, ?_, ?_, ?_⟩
  · intro x _
    simpa using ((hasDerivAt_id x).const_mul 2).const_sub 6
  · intro x _
    norm_num
  · exact continuousOn_const
  · intro x
    simpa using hasDerivAt_id x
  · intro x
    norm_num
  · exact continuous_const
  · norm_num
  · intro t ht
    have := hEle t ht
    have := Real.exp_pos (l * t)
    simp only [E] at *
    linarith
  · intro t _
    refine ((hE t).div_const 2).const_sub 1 |>.congr_deriv ?_
    ring
  · intro t _
    refine ((hE t).const_mul ((l + 1) / 2)).const_sub 1 |>.congr_deriv ?_
    simp only [id, div_one]
    linear_combination (-(E t) / 2) * hlq
  · simpa using (hElim.div_const 2).const_sub 1
  · simpa using (hElim.const_mul ((l + 1) / 2)).const_sub 1
  · simp only [E, mul_zero, Real.exp_zero]
    norm_num

end QTheoryInstance

end Acemoglu.OptimalControl
