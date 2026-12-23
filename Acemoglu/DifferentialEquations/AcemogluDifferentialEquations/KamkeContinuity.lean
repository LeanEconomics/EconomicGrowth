/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDifferentialEquations.ODECompactness

/-! # Kamke's continuous dependence theorem (Acemoglu, Theorem B.13 with uniqueness)

Acemoglu, *Introduction to Modern Economic Growth*, Appendix B, §B.7, MS pp. 1174–1175. As
printed (continuity of `g` only) Theorem B.13 is false (`theorem_B_13_printed_false`); the
first pass proved it under a Lipschitz condition (`theorem_B_13`). Here it is proved under the
weaker hypothesis that the unperturbed problem has a unique solution (Kamke's theorem), which
is what Walter's §12 (the book's reference) uses.

Hypothesis (`KamkeUniqueness g x₀ t₀ a b x`): every solution of `ẋ = g(x, t)`, `x(t₀) = x₀` on a
subinterval `[c, d] ∋ t₀` of `[a, b]` agrees there with the given solution `x`.

Proof by compactness: if the conclusion failed for some `ε`, take perturbed solutions `x̃ₙ` with
`‖g̃ₙ − g‖, ‖x̃₀ₙ − x₀‖ < δₙ → 0` and a first time `eₙ` (counted from `t₀`) where
`‖x̃ₙ − x‖ = ε` (`kamke_exists_exit`); clamp `x̃ₙ` to the segment between `t₀` and `eₙ`
(`kamkeClamp`), so all curves are uniformly Lipschitz in a compact tube; Arzelà–Ascoli and the
limit lemmas of `ODECompactness` give a solution `w` of the unperturbed problem on the segment
`[t₀, e]` with `‖w(e) − x(e)‖ ≥ ε`, contradicting uniqueness.

* General theorem (finite-dimensional `E`): `kamke_continuous_dependence`.
* Book form: `theorem_B_13_kamke` (scalar), `theorem_B_13_kamke_system` (`ℝⁿ`).
* Non-vacuity: Lipschitz fields satisfy the hypothesis (`kamkeUniqueness_of_lipschitz`); a field
  that is not Lipschitz on `ℝ × D` (Definition B.1 fails, `existUniq_sqrt_not_lipschitz`) but
  satisfies it: `ẋ = 2√|x|`, `x(0) = 1` on `[0, 1]` (`kamkeUniqueness_sqrt`,
  `theorem_B_13_kamke_sqrt`).
-/

namespace Acemoglu.DifferentialEquations

open Set Metric Filter Topology
open scoped NNReal

section KamkeContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Kamke's uniqueness hypothesis for the solution `x` of `ẋ = g(x, t)`, `x(t₀) = x₀` on
`[a, b]`: on every subinterval `[c, d] ⊆ [a, b]` containing `t₀`, every solution agrees with
`x`. -/
def KamkeUniqueness (g : E → ℝ → E) (x₀ : E) (t₀ a b : ℝ) (x : ℝ → E) : Prop :=
  ∀ c d, t₀ ∈ Icc c d → Icc c d ⊆ Icc a b → ∀ y : ℝ → E,
    IsIVPSolutionOn g univ x₀ t₀ (Icc c d) y → EqOn y x (Icc c d)

/-- The projection of `t` onto the segment between `p` and `q`. -/
def kamkeClamp (p q t : ℝ) : ℝ := max (min p q) (min t (max p q))

theorem kamkeClamp_mem (p q t : ℝ) : kamkeClamp p q t ∈ uIcc p q := by
  rw [← Icc_min_max]
  exact ⟨le_max_left _ _, max_le min_le_max (min_le_right _ _)⟩

theorem kamkeClamp_of_mem {p q t : ℝ} (ht : t ∈ uIcc p q) : kamkeClamp p q t = t := by
  rw [← Icc_min_max] at ht
  rw [kamkeClamp, min_eq_left ht.2, max_eq_right ht.1]

theorem kamkeClamp_abs_sub_le (p q t s : ℝ) :
    |kamkeClamp p q t - kamkeClamp p q s| ≤ |t - s| := by
  unfold kamkeClamp
  rw [max_comm (min p q), max_comm (min p q)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  simp

theorem kamkeClamp_continuous (p t : ℝ) : Continuous fun q => kamkeClamp p q t := by
  unfold kamkeClamp
  exact (continuous_const.min continuous_id).max
    (continuous_const.min (continuous_const.max continuous_id))

/-- The first exit time from `t₀` towards `t₁`: if `h` is continuous on `[a, b]`,
`h(t₀) < ε ≤ h(t₁)`, there is `e` between `t₀` and `t₁` with `ε ≤ h(e)` and `h ≤ ε` on the
segment between `t₀` and `e`. -/
theorem kamke_exists_exit {h : ℝ → ℝ} {a b t₀ t₁ ε : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (ht₁ : t₁ ∈ Icc a b) (hc : ContinuousOn h (Icc a b)) (h0 : h t₀ < ε) (h1 : ε ≤ h t₁) :
    ∃ e ∈ uIcc t₀ t₁, ε ≤ h e ∧ ∀ r ∈ uIcc t₀ e, h r ≤ ε := by
  have hcs : ContinuousOn h (uIcc t₀ t₁) := hc.mono (uIcc_subset_Icc ht₀ ht₁)
  have hcl : IsClosed (uIcc t₀ t₁ ∩ h ⁻¹' Ici ε) :=
    hcs.preimage_isClosed_of_isClosed isCompact_uIcc.isClosed isClosed_Ici
  have hS : IsCompact (uIcc t₀ t₁ ∩ h ⁻¹' Ici ε) :=
    isCompact_uIcc.of_isClosed_subset hcl inter_subset_left
  obtain ⟨e, ⟨he, hεe⟩, hmin⟩ := hS.exists_isMinOn ⟨t₁, right_mem_uIcc, h1⟩
    (show ContinuousOn (fun r : ℝ => |r - t₀|) _ by fun_prop)
  refine ⟨e, he, hεe, ?_⟩
  have hne : e ≠ t₀ := fun h' => by
    rw [h', mem_preimage, mem_Ici] at hεe
    linarith
  have hsub : uIcc t₀ e ⊆ uIcc t₀ t₁ := uIcc_subset_uIcc left_mem_uIcc he
  have hlt : ∀ r ∈ uIcc t₀ e, |r - t₀| < |e - t₀| → h r ≤ ε := by
    intro r hr hrlt
    by_contra hcon
    have := hmin ⟨hsub hr, le_of_lt (not_le.1 hcon)⟩
    simp only [mem_ofPred_eq] at this
    linarith
  have hQ : IsClosed (uIcc t₀ e ∩ h ⁻¹' Iic ε) :=
    (hcs.mono hsub).preimage_isClosed_of_isClosed isCompact_uIcc.isClosed isClosed_Iic
  have hfin : ∀ (I : Set ℝ), I ⊆ uIcc t₀ e ∩ h ⁻¹' Iic ε → e ∈ closure I →
      ∀ r ∈ uIcc t₀ e, h r ≤ ε := by
    intro I hI heI r hr
    rcases eq_or_ne r e with rfl | hre
    · exact (hQ.closure_subset_iff.2 hI heI).2
    · refine hlt r hr ?_
      rw [← Icc_min_max] at hr
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · rw [min_eq_right hlt'.le, max_eq_left hlt'.le] at hr
        rw [abs_of_nonpos (by linarith [hr.2]), abs_of_neg (by linarith)]
        have : e < r := lt_of_le_of_ne hr.1 (Ne.symm hre)
        linarith
      · rw [min_eq_left hgt'.le, max_eq_right hgt'.le] at hr
        rw [abs_of_nonneg (by linarith [hr.1]), abs_of_pos (by linarith)]
        have : r < e := lt_of_le_of_ne hr.2 hre
        linarith
  rcases lt_or_gt_of_ne hne with hlt' | hgt'
  · refine hfin (Ioc e t₀) (fun r hr => ?_) (by rw [closure_Ioc hlt'.ne]; exact ⟨le_rfl, hlt'.le⟩)
    have hr' : r ∈ uIcc t₀ e := by
      rw [uIcc_comm, uIcc_of_le hlt'.le]
      exact Ioc_subset_Icc_self hr
    refine ⟨hr', hlt r hr' ?_⟩
    rw [abs_of_nonpos (by linarith [hr.2]), abs_of_neg (by linarith)]
    linarith [hr.1]
  · refine hfin (Ico t₀ e) (fun r hr => ?_) (by rw [closure_Ico hgt'.ne]; exact ⟨hgt'.le, le_rfl⟩)
    have hr' : r ∈ uIcc t₀ e := by
      rw [uIcc_of_le hgt'.le]
      exact Ico_subset_Icc_self hr
    refine ⟨hr', hlt r hr' ?_⟩
    rw [abs_of_nonneg (by linarith [hr.1]), abs_of_pos (by linarith)]
    linarith [hr.2]

/-- **Kamke's theorem** (continuous dependence under uniqueness; finite-dimensional `E`): let
`g` be continuous on `E × [a, b]`, `x` a solution of `ẋ = g(x, t)`, `x(t₀) = x₀` on `[a, b]`,
and assume Kamke's uniqueness hypothesis. Then for every `ε > 0` there is `δ > 0` such that
every solution `x̃` on `[a, b]` of any perturbed problem `ẋ = g̃(x, t)`, `x(t₀) = x̃₀`, with
`‖g̃ − g‖ < δ` on `E × [a, b]` and `‖x̃₀ − x₀‖ < δ`, satisfies `‖x̃ − x‖ < ε` on `[a, b]`. -/
theorem kamke_continuous_dependence [FiniteDimensional ℝ E] {g : E → ℝ → E} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hg : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (univ ×ˢ Icc a b))
    {x₀ : E} {x : ℝ → E} (hx : IsIVPSolutionOn g univ x₀ t₀ (Icc a b) x)
    (huniq : KamkeUniqueness g x₀ t₀ a b x) :
    ∀ ε > 0, ∃ δ > 0, ∀ (g' : E → ℝ → E) (x₀' : E),
      (∀ y, ∀ t ∈ Icc a b, ‖g' y t - g y t‖ < δ) → ‖x₀' - x₀‖ < δ →
      ∀ x' : ℝ → E, IsIVPSolutionOn g' univ x₀' t₀ (Icc a b) x' →
      ∀ t ∈ Icc a b, ‖x' t - x t‖ < ε := by
  intro ε hε
  by_contra hcon
  push Not at hcon
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  set δs : ℕ → ℝ := fun n => min ε 1 / ((n : ℝ) + 2) with hδsdef
  have hm1 : 0 < min ε 1 := lt_min hε one_pos
  have hδpos : ∀ n, 0 < δs n := fun n => div_pos hm1 (by positivity)
  have hδle : ∀ n, δs n ≤ min ε 1 / 2 := fun n =>
    div_le_div_of_nonneg_left hm1.le two_pos (by linarith [n.cast_nonneg (α := ℝ)])
  have hδε : ∀ n, δs n < ε := fun n => by
    have := hδle n
    have := min_le_left ε 1
    linarith
  have hδ1 : ∀ n, δs n ≤ 1 := fun n => by
    have := hδle n
    have := min_le_right ε 1
    linarith
  have hδlim : Tendsto δs atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    simpa [hδsdef, div_eq_mul_inv] using h1.inv_tendsto_atTop.const_mul (min ε 1)
  choose g' x₀' hg' hx₀' x' hx' t' ht' hεt using fun n => hcon (δs n) (hδpos n)
  -- bounds on the unperturbed solution and on `g` in a compact tube
  have hxc : ContinuousOn x (Icc a b) := fun t ht => (hx.2 t ht).1.continuousWithinAt
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  set K : Set E := closedBall 0 (R + ε) with hKdef
  have hK : IsCompact K := isCompact_closedBall _ _
  have hgK : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (K ×ˢ Icc a b) :=
    hg.mono (prod_mono (subset_univ _) subset_rfl)
  obtain ⟨M0, hM0⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hgK
  set M : ℝ := max M0 0 + 1 with hMdef
  have hM : 0 ≤ M := by
    have := le_max_right M0 0
    linarith
  have hx'c : ∀ n, ContinuousOn (x' n) (Icc a b) := fun n t ht =>
    ((hx' n).2 t ht).1.continuousWithinAt
  -- first exit times
  have hexit : ∀ n, ∃ e ∈ uIcc t₀ (t' n), ε ≤ ‖x' n e - x e‖ ∧
      ∀ r ∈ uIcc t₀ e, ‖x' n r - x r‖ ≤ ε := fun n =>
    kamke_exists_exit (h := fun r => ‖x' n r - x r‖) ht₀ (ht' n) ((hx'c n).sub hxc).norm
      (by
        rw [(hx' n).1, hx.1]
        exact (hx₀' n).trans (hδε n)) (hεt n)
  choose e he hεe hle using hexit
  have heab : ∀ n, e n ∈ Icc a b := fun n => uIcc_subset_Icc ht₀ (ht' n) (he n)
  have hseg : ∀ n, uIcc t₀ (e n) ⊆ Icc a b := fun n => uIcc_subset_Icc ht₀ (heab n)
  have hsegK : ∀ n, ∀ r ∈ uIcc t₀ (e n), x' n r ∈ K := fun n r hr => by
    rw [hKdef, mem_closedBall_zero_iff]
    have := norm_sub_norm_le (x' n r) (x r)
    linarith [hR r (hseg n hr), hle n r hr]
  have hsegd : ∀ n, ∀ r ∈ uIcc t₀ (e n), ‖g' n (x' n r) r‖ ≤ M := fun n r hr => by
    have h1 := hM0 (x' n r, r) ⟨hsegK n r hr, hseg n hr⟩
    have h2 := (hg' n (x' n r) r (hseg n hr)).le
    have h3 := norm_sub_norm_le (g' n (x' n r) r) (g (x' n r) r)
    have h4 := le_max_left M0 0
    have h5 := hδ1 n
    simp only at h1
    linarith
  have hseglip : ∀ n, ∀ t ∈ uIcc t₀ (e n), ∀ s ∈ uIcc t₀ (e n),
      ‖x' n t - x' n s‖ ≤ M * |t - s| := fun n =>
    odeCompact_norm_sub_le_of_deriv (convex_uIcc t₀ (e n))
      (fun r hr => ((hx' n).2 r (hseg n hr)).1.mono (hseg n)) (hsegd n)
  -- clamped curves
  set z : ℕ → ℝ → E := fun n t => x' n (kamkeClamp t₀ (e n) t) with hzdef
  have hzK : ∀ n t, z n t ∈ K := fun n t => hsegK n _ (kamkeClamp_mem _ _ _)
  have hzlip : ∀ n, ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ‖z n t - z n s‖ ≤ M * |t - s| :=
    fun n t _ s _ => (hseglip n _ (kamkeClamp_mem _ _ _) _ (kamkeClamp_mem _ _ _)).trans
      (mul_le_mul_of_nonneg_left (kamkeClamp_abs_sub_le _ _ _ _) hM)
  have hzapp : ∀ n, ∀ t ∈ Icc a b, ‖z n t - x₀' n -
      ∫ r in t₀..kamkeClamp t₀ (e n) t, g (z n r) r‖ ≤ δs n * (b - a) := by
    intro n t _
    set τ := kamkeClamp t₀ (e n) t
    have hτ : τ ∈ uIcc t₀ (e n) := kamkeClamp_mem _ _ _
    have hτab : τ ∈ Icc a b := hseg n hτ
    have happ := odeCompact_norm_sub_integral_le ht₀ hg (fun _ _ => mem_univ _)
      (fun r hr => ((hx' n).2 r hr).1) (fun r hr => (hg' n (x' n r) r hr).le) τ hτab
    rw [(hx' n).1] at happ
    have hcongr : ∫ r in t₀..τ, g (z n r) r = ∫ r in t₀..τ, g (x' n r) r := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      have hr' : r ∈ uIcc t₀ (e n) := uIcc_subset_uIcc left_mem_uIcc hτ hr
      simp only [hzdef, kamkeClamp_of_mem hr']
    have hzτ : z n t = x' n τ := rfl
    rw [hzτ, hcongr]
    refine happ.trans (mul_le_mul_of_nonneg_left ?_ (hδpos n).le)
    exact abs_sub_le_iff.2 ⟨by linarith [hτab.2, ht₀.1], by linarith [hτab.1, ht₀.2]⟩
  -- compactness
  obtain ⟨eL, heL, ψ, hψ, heψ⟩ := isCompact_Icc.tendsto_subseq heab
  obtain ⟨φ, hφ, w, hwK, hwlip, hconv⟩ := odeCompact_exists_tendstoUniformlyOn hK hM
    (u := fun n => z (ψ n)) (fun n => hzlip (ψ n)) (fun n t _ => hzK (ψ n) t)
  set m : ℕ → ℕ := fun n => ψ (φ n) with hmdef
  have hm : StrictMono m := hψ.comp hφ
  have hem : Tendsto (fun n => e (m n)) atTop (𝓝 eL) := heψ.comp hφ.tendsto_atTop
  have hconv' : TendstoUniformlyOn (fun n => z (m n)) w atTop (Icc a b) := hconv
  have hwc : ContinuousOn w (Icc a b) := odeCompact_continuousOn_of_le hM hwlip
  have hzc : ∀ n, ContinuousOn (z n) (Icc a b) := fun n =>
    odeCompact_continuousOn_of_le hM (hzlip n)
  have hx₀lim : Tendsto (fun n => x₀' (m n)) atTop (𝓝 x₀) := by
    have h1 : Tendsto x₀' atTop (𝓝 x₀) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hx₀' n).le) hδlim
    exact h1.comp hm.tendsto_atTop
  have hδm : Tendsto (fun n => δs (m n) * (b - a)) atTop (𝓝 0) := by
    simpa using (hδlim.comp hm.tendsto_atTop).mul_const (b - a)
  -- the limit solves the integral equation up to the clamped time
  have hweq : ∀ t ∈ Icc a b, w t = x₀ + ∫ r in t₀..kamkeClamp t₀ eL t, g (w r) r := by
    intro t ht
    have hs : Tendsto (fun n => kamkeClamp t₀ (e (m n)) t) atTop (𝓝 (kamkeClamp t₀ eL t)) :=
      ((kamkeClamp_continuous t₀ t).tendsto eL).comp hem
    have hI := odeCompact_tendsto_integral hK hgK ht₀ (fun n => hzc (m n)) hwc
      (fun n t _ => hzK (m n) t) hwK hconv' (fun n => hseg (m n) (kamkeClamp_mem _ _ _)) hs
    have hA := ((hconv'.tendsto_at ht).sub hx₀lim).sub hI
    have hle' := le_of_tendsto_of_tendsto' hA.norm hδm fun n => hzapp (m n) t ht
    have h0 := norm_le_zero_iff.1 hle'
    rw [sub_sub, sub_eq_zero] at h0
    exact h0
  -- `w` solves the unperturbed problem on the segment between `t₀` and `eL`
  have hsegL : Icc (min t₀ eL) (max t₀ eL) ⊆ Icc a b := by
    rw [Icc_min_max]
    exact uIcc_subset_Icc ht₀ heL
  have ht₀seg : t₀ ∈ Icc (min t₀ eL) (max t₀ eL) := by
    rw [Icc_min_max]
    exact left_mem_uIcc
  have heLseg : eL ∈ Icc (min t₀ eL) (max t₀ eL) := by
    rw [Icc_min_max]
    exact right_mem_uIcc
  have hwsol : IsIVPSolutionOn g univ x₀ t₀ (Icc (min t₀ eL) (max t₀ eL)) w := by
    refine odeCompact_isIVPSolutionOn ht₀seg (hgK.mono (prod_mono subset_rfl hsegL))
      (hwc.mono hsegL) (fun t ht => hwK t (hsegL ht)) (subset_univ _) fun t ht => ?_
    have := hweq t (hsegL ht)
    rwa [kamkeClamp_of_mem (by rwa [← Icc_min_max])] at this
  have hweqx := huniq _ _ ht₀seg hsegL w hwsol heLseg
  -- but `w` is at distance at least `ε` from `x` at `eL`
  have hwithin : Tendsto (fun n => e (m n)) atTop (𝓝[Icc a b] eL) :=
    tendsto_nhdsWithin_iff.2 ⟨hem, Eventually.of_forall fun n => heab (m n)⟩
  have hz1 : Tendsto (fun n => z (m n) (e (m n))) atTop (𝓝 (w eL)) :=
    hconv'.tendsto_comp (hwc eL heL) hwithin
  have hx1 : Tendsto (fun n => x (e (m n))) atTop (𝓝 (x eL)) :=
    (hxc eL heL).tendsto.comp hwithin
  have hge : ∀ n, ε ≤ ‖z (m n) (e (m n)) - x (e (m n))‖ := fun n => by
    simp only [hzdef, kamkeClamp_of_mem (right_mem_uIcc : e (m n) ∈ uIcc t₀ (e (m n)))]
    exact hεe (m n)
  have hlim := ge_of_tendsto' (hz1.sub hx1).norm hge
  rw [hweqx, sub_self, norm_zero] at hlim
  linarith

/-- Lipschitz fields satisfy Kamke's uniqueness hypothesis (Grönwall, `existUniq_eqOn`). -/
theorem kamkeUniqueness_of_lipschitz {g : E → ℝ → E} {a b t₀ : ℝ} {K : ℝ≥0}
    (hlip : ∀ t ∈ Icc a b, LipschitzWith K (fun x => g x t)) {x₀ : E} {x : ℝ → E}
    (hx : IsIVPSolutionOn g univ x₀ t₀ (Icc a b) x) : KamkeUniqueness g x₀ t₀ a b x := by
  intro c d hcd hsub y hy
  have hxr : IsIVPSolutionOn g univ x₀ t₀ (Icc c d) x :=
    ⟨hx.1, fun t ht => ⟨(hx.2 t (hsub ht)).1.mono hsub, mem_univ _⟩⟩
  exact existUniq_eqOn hcd (fun t ht => (hlip t (hsub ht)).lipschitzOnWith) hy hxr

end KamkeContinuity

section KamkeBook

/-- Acemoglu, Theorem B.13 (Continuity of Solutions), MS pp. 1174–1175, corrected with Kamke's
uniqueness hypothesis in place of a Lipschitz condition (as printed it is false,
`theorem_B_13_printed_false`): let `g` be continuous on `ℝ × D`, `D = [a, b]` with `0 ∈ D`, and
let `x` be a solution of `ẋ = g(x, t)`, `x(0) = x₀` on `D` such that every solution through
`(x₀, 0)` on a subinterval of `D` agrees with `x`. Then for every `ε > 0` there is `δ > 0` such
that `|g̃ − g| < δ` on `ℝ × D` and `|x̃₀ − x₀| < δ` force every solution `x̃` of the perturbed
problem on `D` to satisfy `|x̃(t) − x(t)| < ε` on `D`. (Continuity of `g̃` is not needed.) -/
theorem theorem_B_13_kamke (g : ℝ → ℝ → ℝ) {a b : ℝ} (h0 : (0 : ℝ) ∈ Icc a b)
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (univ ×ˢ Icc a b)) {x₀ : ℝ} {x : ℝ → ℝ}
    (hx : IsIVPSolutionOn g univ x₀ 0 (Icc a b) x) (huniq : KamkeUniqueness g x₀ 0 a b x) :
    ∀ ε > 0, ∃ δ > 0, ∀ (g' : ℝ → ℝ → ℝ) (x₀' : ℝ),
      (∀ y, ∀ t ∈ Icc a b, |g' y t - g y t| < δ) → |x₀' - x₀| < δ →
      ∀ x' : ℝ → ℝ, IsIVPSolutionOn g' univ x₀' 0 (Icc a b) x' →
      ∀ t ∈ Icc a b, |x' t - x t| < ε := by
  simpa only [Real.norm_eq_abs] using kamke_continuous_dependence h0 hg hx huniq

/-- Acemoglu, Theorem B.13, MS pp. 1174–1175, for systems in `ℝⁿ` ("can also be extended to
systems"), with Kamke's uniqueness hypothesis. -/
theorem theorem_B_13_kamke_system {n : ℕ} (G : (Fin n → ℝ) → ℝ → Fin n → ℝ) {a b : ℝ}
    (h0 : (0 : ℝ) ∈ Icc a b)
    (hG : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => G p.1 p.2) (univ ×ˢ Icc a b))
    {x₀ : Fin n → ℝ} {x : ℝ → Fin n → ℝ} (hx : IsIVPSolutionOn G univ x₀ 0 (Icc a b) x)
    (huniq : KamkeUniqueness G x₀ 0 a b x) :
    ∀ ε > 0, ∃ δ > 0, ∀ (G' : (Fin n → ℝ) → ℝ → Fin n → ℝ) (x₀' : Fin n → ℝ),
      (∀ y, ∀ t ∈ Icc a b, ‖G' y t - G y t‖ < δ) → ‖x₀' - x₀‖ < δ →
      ∀ x' : ℝ → Fin n → ℝ, IsIVPSolutionOn G' univ x₀' 0 (Icc a b) x' →
      ∀ t ∈ Icc a b, ‖x' t - x t‖ < ε :=
  kamke_continuous_dependence h0 hG hx huniq

/-- Acemoglu, Theorem B.13 with uniqueness, instance with a Lipschitz field: Definition B.1 on
`ℝ × D` (with continuity) gives Kamke's hypothesis, so `theorem_B_13_kamke` contains the
continuous Lipschitz case. -/
theorem kamkeUniqueness_of_definition_B_1 (g : ℝ → ℝ → ℝ) {a b : ℝ}
    (hlip : definition_B_1 g univ (Icc a b)) {x₀ : ℝ} {x : ℝ → ℝ}
    (hx : IsIVPSolutionOn g univ x₀ 0 (Icc a b) x) : KamkeUniqueness g x₀ 0 a b x := by
  obtain ⟨K, hK⟩ := existUniq_lipschitzOnWith_of_bound (g := g) (X := univ) (D := Icc a b)
    (by simpa only [Real.norm_eq_abs, definition_B_1] using hlip)
  exact kamkeUniqueness_of_lipschitz (fun t ht => lipschitzOnWith_univ.1 (hK t ht)) hx

/-- On `[1, ∞)` the field `x ↦ 2√|x|` is `1`-Lipschitz: `|2√x − 2√y| ≤ |x − y|`. -/
theorem kamke_sqrt_lipschitzOnWith :
    LipschitzOnWith 1 (fun x : ℝ => 2 * Real.sqrt |x|) (Ici 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  have hx1 : (1 : ℝ) ≤ x := hx
  have hy1 : (1 : ℝ) ≤ y := hy
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x),
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ y), NNReal.coe_one, one_mul]
  have hp : 1 ≤ Real.sqrt x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1
  have hq : 1 ≤ Real.sqrt y := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hy1
  have hxp : x = Real.sqrt x ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hyq : y = Real.sqrt y ^ 2 := (Real.sq_sqrt (by linarith)).symm
  set p := Real.sqrt x
  set q := Real.sqrt y
  have e1 : 2 * p - 2 * q = 2 * (p - q) := by ring
  have e2 : x - y = (p - q) * (p + q) := by rw [hxp, hyq]; ring
  rw [e1, e2, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (by linarith : 0 < p + q)]
  nlinarith [abs_nonneg (p - q)]

/-- `x(t) = (t + 1)²` solves `ẋ = 2√|x|`, `x(0) = 1` on `[0, 1]`. -/
theorem kamke_sqrt_solution :
    IsIVPSolutionOn (fun x _ => 2 * Real.sqrt |x|) univ 1 0 (Icc 0 1) (fun t => (t + 1) ^ 2) := by
  refine ⟨by norm_num, fun t ht => ⟨?_, mem_univ _⟩⟩
  have hd : HasDerivAt (fun t : ℝ => (t + 1) ^ 2) (2 * (t + 1)) t := by
    simpa using ((hasDerivAt_id t).add_const (1 : ℝ)).fun_pow 2
  have hs : Real.sqrt |(t + 1) ^ 2| = t + 1 := by
    rw [abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (by linarith [ht.1])]
  change HasDerivWithinAt _ (2 * Real.sqrt |(t + 1) ^ 2|) _ t
  rw [hs]
  exact hd.hasDerivWithinAt

/-- Kamke's hypothesis holds for `ẋ = 2√|x|`, `x(0) = 1` on `[0, 1]` (a field that is not
Lipschitz on `ℝ × [0, 1]`): solutions are nondecreasing, so they stay in `[1, ∞)`, where the
field is Lipschitz. -/
theorem kamkeUniqueness_sqrt :
    KamkeUniqueness (fun x _ => 2 * Real.sqrt |x|) 1 0 0 1 (fun t => (t + 1) ^ 2) := by
  intro c d hcd hsub y hy
  have hc : c = 0 := le_antisymm hcd.1 (hsub ⟨le_rfl, hcd.1.trans hcd.2⟩).1
  subst hc
  have hyc : ContinuousOn y (Icc 0 d) := fun t ht => (hy.2 t ht).1.continuousWithinAt
  have hmono : MonotoneOn y (Icc 0 d) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => 2 * Real.sqrt |y t|)
      (convex_Icc 0 d) hyc (fun t ht => ?_)
      (fun t _ => mul_nonneg zero_le_two (Real.sqrt_nonneg _))
    exact (hy.2 t (interior_subset ht)).1.mono interior_subset
  have hy1 : ∀ t ∈ Icc 0 d, y t ∈ Ici (1 : ℝ) := fun t ht => by
    have := hmono hcd ht ht.1
    rw [hy.1] at this
    exact this
  have hyX : IsIVPSolutionOn (fun x _ => 2 * Real.sqrt |x|) (Ici 1) 1 0 (Icc 0 d) y :=
    ⟨hy.1, fun t ht => ⟨(hy.2 t ht).1, hy1 t ht⟩⟩
  have hxX : IsIVPSolutionOn (fun x _ => 2 * Real.sqrt |x|) (Ici 1) 1 0 (Icc 0 d)
      (fun t => (t + 1) ^ 2) :=
    ⟨kamke_sqrt_solution.1, fun t ht => ⟨(kamke_sqrt_solution.2 t (hsub ht)).1.mono hsub, by
      change (1 : ℝ) ≤ (t + 1) ^ 2
      nlinarith [ht.1]⟩⟩
  exact existUniq_eqOn hcd (fun _ _ => kamke_sqrt_lipschitzOnWith) hyX hxX

/-- Acemoglu, Theorem B.13 with uniqueness (Kamke), MS pp. 1174–1175, applied beyond the
Lipschitz case: for `ẋ = 2√|x|`, `x(0) = 1` on `D = [0, 1]` the Lipschitz condition of
Definition B.1 fails on `ℝ × D`, yet solutions depend continuously on `g` and `x₀`. -/
theorem theorem_B_13_kamke_sqrt :
    ¬ definition_B_1 (fun x _ => 2 * Real.sqrt |x|) univ (Icc 0 1) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ (g' : ℝ → ℝ → ℝ) (x₀' : ℝ),
      (∀ y, ∀ t ∈ Icc (0 : ℝ) 1, |g' y t - 2 * Real.sqrt (abs y)| < δ) → |x₀' - 1| < δ →
      ∀ x' : ℝ → ℝ, IsIVPSolutionOn g' univ x₀' 0 (Icc 0 1) x' →
      ∀ t ∈ Icc (0 : ℝ) 1, |x' t - (t + 1) ^ 2| < ε := by
  refine ⟨existUniq_sqrt_not_lipschitz univ_mem ⟨0, by norm_num⟩, ?_⟩
  have hcont : ContinuousOn (fun p : ℝ × ℝ => 2 * Real.sqrt |p.1|) (univ ×ˢ Icc 0 1) :=
    Continuous.continuousOn
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_abs.comp continuous_fst)))
  exact theorem_B_13_kamke (fun x _ => 2 * Real.sqrt |x|) ⟨le_rfl, zero_le_one⟩ hcont
    kamke_sqrt_solution kamkeUniqueness_sqrt

end KamkeBook

end Acemoglu.DifferentialEquations
