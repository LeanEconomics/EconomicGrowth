/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDifferentialEquations.PeanoExistence
import AcemogluDifferentialEquations.KamkeContinuity

/-! # Solutions on all of a compact interval (Acemoglu, Theorems B.9 and B.11 on a subset `X`)

Acemoglu, *Introduction to Modern Economic Growth*, Appendix B, §B.6, MS pp. 1173–1174. As
printed (a Lipschitz condition on `X × D` for any subset `X`), Theorems B.9 and B.11 are false,
because the solution can leave `X` (`theorem_B_9_printed_false`, `theorem_B_11_printed_false`).
`theorem_B_9` and `theorem_B_11` take `X` to be the whole space. Here `X` is a proper subset and
the solution is shown to stay in it.

* `peano_global_of_bounded`: a bounded continuous field on `E × [a, b]` (finite-dimensional `E`)
  has a solution on all of `[a, b]` through every point (Peano, no Lipschitz condition).
* `peano_exists_of_apriori`: `X` open, `g` continuous on `X × [a, b]`, and every solution in `X`
  on a subinterval stays in one compact `K ⊆ X`; then a solution exists on all of `[a, b]`.
* `theorem_B_9_open`, `theorem_B_11_open`: with the Lipschitz condition on `X × D`, `X` open, a
  solution on all of `D` staying in `X` exists **if and only if** there is such a compact `K`,
  and it is then unique.
* `theorem_B_9_invariant_interval`: `X = [l, u]`, `D = [0, b]`, `g(l, t) ≥ 0 ≥ g(u, t)`: the
  hypothesis can be read off from the field.
* Instances: the logistic field `x(1 − x)` on `X = (1/4, 3)` and on the corresponding open box
  in `ℝⁿ` (`theorem_B_9_open_logistic`, `theorem_B_11_open_logistic`), and on `X = [1/2, 2]`
  (`theorem_B_9_invariant_interval_logistic`).
-/

namespace Acemoglu.DifferentialEquations

open Set Metric Filter Topology
open scoped NNReal

section PeanoGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Peano's theorem on a whole compact interval (finite-dimensional `E`): if `g` is continuous
and bounded on `E × [a, b]`, a solution of `ẋ = g(x, t)`, `x(t₀) = x₀` exists on all of
`[a, b]`, for every `x₀` and every `t₀ ∈ [a, b]`. -/
theorem peano_global_of_bounded [FiniteDimensional ℝ E] {g : E → ℝ → E} {a b t₀ M : ℝ}
    (x₀ : E) (ht₀ : t₀ ∈ Icc a b)
    (hg : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (univ ×ˢ Icc a b))
    (hM : ∀ y, ∀ t ∈ Icc a b, ‖g y t‖ ≤ M) :
    ∃ x : ℝ → E, IsIVPSolutionOn g univ x₀ t₀ (Icc a b) x := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  set L : ℝ := max M 0 + 1 with hLdef
  have hL : 0 < L := by
    have := le_max_right M 0
    linarith
  set ρ : ℝ := L * (b - a) + 1 with hρdef
  have hρ : 0 < ρ := by
    have := mul_nonneg hL.le (sub_nonneg.2 hab)
    linarith
  have hwin : b - a ≤ ρ / L := by
    rw [le_div_iff₀ hL]
    linarith
  have hlo : max a (t₀ - ρ / L) = a := max_eq_left (by linarith [ht₀.2])
  have hhi : min b (t₀ + ρ / L) = b := min_eq_left (by linarith [ht₀.1])
  set C := closedBall x₀ ρ ×ˢ Icc a b with hCdef
  have hC : IsCompact C := (isCompact_closedBall x₀ ρ).prod isCompact_Icc
  have hCconv : Convex ℝ C := (convex_closedBall x₀ ρ).prod (convex_Icc a b)
  -- a continuous extension of `g` to `E × ℝ`
  set G : E × ℝ → E := fun p => g p.1 (max a (min b p.2)) with hGdef
  have hGc : Continuous G := hg.comp_continuous
    (continuous_fst.prodMk (continuous_const.max (continuous_const.min continuous_snd)))
    fun p => ⟨mem_univ _, le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hGeq : ∀ y, ∀ t ∈ Icc a b, G (y, t) = g y t := fun y t ht => by
    simp only [hGdef, min_eq_right ht.2, max_eq_right ht.1]
  have happrox : ∀ n : ℕ, ∃ H : E × ℝ → E, ContDiff ℝ 1 H ∧
      ∀ p ∈ C, ‖H p - G p‖ ≤ 1 / ((n : ℝ) + 1) := fun n =>
    peano_smooth_approx hGc hC (by positivity)
  choose H hHc hHG using happrox
  have hHbd : ∀ n, ∀ x ∈ closedBall x₀ ρ, ∀ t ∈ Icc a b, ‖H n (x, t)‖ ≤ L := by
    intro n x hx t ht
    have h1 := hHG n (x, t) ⟨hx, ht⟩
    have h2 := hM x t ht
    rw [hGeq x t ht] at h1
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    have h4 := norm_sub_norm_le (H n (x, t)) (g x t)
    have h5 := le_max_left M 0
    linarith
  have hHlip : ∀ n, ∃ K : ℝ≥0, ∀ t ∈ Icc a b,
      LipschitzOnWith K (fun x => H n (x, t)) (closedBall x₀ ρ) := by
    intro n
    obtain ⟨K, hK⟩ := (hHc n).contDiffOn.exists_lipschitzOnWith one_ne_zero hCconv hC
    exact ⟨K * 1, fun t ht =>
      hK.comp (LipschitzWith.prodMk_right t).lipschitzOnWith fun x hx => ⟨hx, ht⟩⟩
  choose K hK using hHlip
  have hsol : ∀ n, ∃ x : ℝ → E, IsIVPSolutionOn (fun x t => H n (x, t)) (closedBall x₀ ρ) x₀ t₀
      (Icc a b) x := fun n => by
    have := peano_picard_window _ ht₀ hρ hL (hHc n).continuous.continuousOn (hK n) (hHbd n)
    rwa [hlo, hhi] at this
  choose x hx using hsol
  have hmemx : ∀ n, ∀ t ∈ Icc a b, x n t ∈ closedBall x₀ ρ := fun n t ht => ((hx n).2 t ht).2
  have hlipx : ∀ n, ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ‖x n t - x n s‖ ≤ L * |t - s| := fun n =>
    odeCompact_norm_sub_le_of_deriv (convex_Icc a b) (fun t ht => ((hx n).2 t ht).1)
      (fun t ht => hHbd n _ (hmemx n t ht) t ht)
  have hxcont : ∀ n, ContinuousOn (x n) (Icc a b) := fun n t ht =>
    ((hx n).2 t ht).1.continuousWithinAt
  obtain ⟨φ, hφ, y, hymem, hylip, hconv⟩ :=
    odeCompact_exists_tendstoUniformlyOn (isCompact_closedBall x₀ ρ) hL.le hlipx hmemx
  have hycont : ContinuousOn y (Icc a b) := odeCompact_continuousOn_of_le hL.le hylip
  have hgI : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (closedBall x₀ ρ ×ˢ Icc a b) :=
    hg.mono (prod_mono (subset_univ _) subset_rfl)
  have happ : ∀ n, ∀ t ∈ Icc a b,
      ‖x n t - x₀ - ∫ r in t₀..t, g (x n r) r‖ ≤ 1 / ((n : ℝ) + 1) * |t - t₀| := by
    intro n t ht
    have hη : ∀ t ∈ Icc a b, ‖H n (x n t, t) - g (x n t) t‖ ≤ 1 / ((n : ℝ) + 1) :=
      fun t ht => by
        have := hHG n (x n t, t) ⟨hmemx n t ht, ht⟩
        rwa [hGeq _ t ht] at this
    have := odeCompact_norm_sub_integral_le ht₀ hgI (hmemx n) (fun t ht => ((hx n).2 t ht).1)
      hη t ht
    rwa [(hx n).1] at this
  have hyeq : ∀ t ∈ Icc a b, y t = x₀ + ∫ r in t₀..t, g (y r) r := by
    intro t ht
    have hI := odeCompact_tendsto_integral (isCompact_closedBall x₀ ρ) hgI ht₀
      (u := fun n => x (φ n)) (fun n => hxcont (φ n)) hycont (fun n => hmemx (φ n)) hymem hconv
      (s := fun _ => t) (fun _ => ht) tendsto_const_nhds
    have hA := ((hconv.tendsto_at ht).sub (tendsto_const_nhds (x := x₀))).sub hI
    have hb : Tendsto (fun n => 1 / ((φ n : ℝ) + 1) * |t - t₀|) atTop (𝓝 0) := by
      simpa using
        ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).mul_const |t - t₀|)
    have hle := le_of_tendsto_of_tendsto' hA.norm hb fun n => happ (φ n) t ht
    have h0 : y t - x₀ - ∫ r in t₀..t, g (y r) r = 0 := norm_le_zero_iff.1 hle
    rw [sub_sub, sub_eq_zero] at h0
    exact h0
  exact ⟨y, odeCompact_isIVPSolutionOn ht₀ hgI hycont hymem (subset_univ _) hyeq⟩

/-- A solution on a set of times restricts to a solution on any subset of times. -/
theorem peanoGlobal_restrict {g : E → ℝ → E} {X : Set E} {x₀ : E} {t₀ : ℝ} {I J : Set ℝ}
    {x : ℝ → E} (hx : IsIVPSolutionOn g X x₀ t₀ I x) (hJ : J ⊆ I) :
    IsIVPSolutionOn g X x₀ t₀ J x :=
  ⟨hx.1, fun t ht => ⟨(hx.2 t (hJ ht)).1.mono hJ, (hx.2 t (hJ ht)).2⟩⟩

/-- Existence on all of `[a, b]` from an a-priori compact set (finite-dimensional `E`, no
Lipschitz condition): let `X` be open, `g` continuous on `X × [a, b]`, `K ⊆ X` compact with
`x₀ ∈ K`, and suppose every solution of `ẋ = g(x, t)`, `x(t₀) = x₀` in `X` on a subinterval
`[c, d] ∋ t₀` of `[a, b]` stays in `K`. Then a solution exists on all of `[a, b]`, in `K`. -/
theorem peano_exists_of_apriori [FiniteDimensional ℝ E] {g : E → ℝ → E} {X K : Set E}
    {a b t₀ : ℝ} {x₀ : E} (hX : IsOpen X) (hK : IsCompact K) (hKX : K ⊆ X) (hx₀ : x₀ ∈ K)
    (ht₀ : t₀ ∈ Icc a b) (hg : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (X ×ˢ Icc a b))
    (hapr : ∀ c d, t₀ ∈ Icc c d → Icc c d ⊆ Icc a b → ∀ y : ℝ → E,
      IsIVPSolutionOn g X x₀ t₀ (Icc c d) y → ∀ t ∈ Icc c d, y t ∈ K) :
    ∃ x : ℝ → E, IsIVPSolutionOn g K x₀ t₀ (Icc a b) x := by
  obtain ⟨η, hη, hηX⟩ := hK.exists_cthickening_subset_open hX hKX
  have hthick : ∀ y, infDist y K ≤ η → y ∈ cthickening η K := fun y hy => by
    obtain ⟨z, hz, hyz⟩ := hK.exists_infDist_eq_dist ⟨x₀, hx₀⟩ y
    exact mem_cthickening_of_dist_le y z η K hz (hyz ▸ hy)
  -- the field cut off outside a compact neighbourhood of `K`
  set φ : E → ℝ := fun y => max 0 (min 1 (2 - 2 / η * infDist y K)) with hφdef
  have hφc : Continuous φ := continuous_const.max (continuous_const.min
    (continuous_const.sub (continuous_const.mul (continuous_infDist_pt K))))
  have hφ1 : ∀ y, φ y ≤ 1 := fun y => max_le zero_le_one (min_le_left _ _)
  have hφ0 : ∀ y, 0 ≤ φ y := fun y => le_max_left _ _
  have hφout : ∀ y, η ≤ infDist y K → φ y = 0 := fun y hy => by
    refine max_eq_left ((min_le_right _ _).trans ?_)
    have : 2 / η * η ≤ 2 / η * infDist y K := mul_le_mul_of_nonneg_left hy (by positivity)
    rw [div_mul_cancel₀ _ hη.ne'] at this
    linarith
  have hφin : ∀ y, infDist y K ≤ η / 2 → φ y = 1 := fun y hy => by
    have : 2 / η * infDist y K ≤ 2 / η * (η / 2) := mul_le_mul_of_nonneg_left hy (by positivity)
    have h2 : 2 / η * (η / 2) = 1 := by field_simp
    simp only [hφdef]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  obtain ⟨M, hM⟩ := (hK.cthickening.prod isCompact_Icc).exists_bound_of_continuousOn
    (hg.mono (prod_mono hηX subset_rfl))
  set G : E → ℝ → E := fun y t => φ y • g y t with hGdef
  have hGc : ContinuousOn (fun p : E × ℝ => G p.1 p.2) (univ ×ˢ Icc a b) := by
    rintro ⟨y, t⟩ ⟨-, ht⟩
    rcases le_or_gt (infDist y K) η with hy | hy
    · have hyX : y ∈ X := hηX (hthick y hy)
      have hgy : ContinuousWithinAt (fun p : E × ℝ => g p.1 p.2) (univ ×ˢ Icc a b) (y, t) := by
        refine (hg (y, t) ⟨hyX, ht⟩).mono_of_mem_nhdsWithin ?_
        refine mem_nhdsWithin.2 ⟨X ×ˢ univ, hX.prod isOpen_univ, ⟨hyX, mem_univ _⟩, ?_⟩
        rintro p ⟨hp, hp'⟩
        exact ⟨hp.1, hp'.2⟩
      exact (hφc.comp continuous_fst).continuousWithinAt.smul hgy
    · have hev : (fun p : E × ℝ => G p.1 p.2) =ᶠ[𝓝 (y, t)] fun _ => 0 := by
        have hopen : IsOpen {p : E × ℝ | η < infDist p.1 K} :=
          isOpen_lt continuous_const ((continuous_infDist_pt K).comp continuous_fst)
        filter_upwards [hopen.mem_nhds hy] with p hp
        simp only [hGdef, hφout p.1 (le_of_lt hp), zero_smul]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  have hGM : ∀ y, ∀ t ∈ Icc a b, ‖G y t‖ ≤ max M 0 := fun y t ht => by
    rcases le_or_gt (infDist y K) η with hy | hy
    · have h1 := hM (y, t) ⟨hthick y hy, ht⟩
      rw [hGdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ0 y)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hφ1 y)).trans (h1.trans (le_max_left _ _))
    · simp only [hGdef, hφout y hy.le, zero_smul, norm_zero]
      exact le_max_right _ _
  obtain ⟨z, hz⟩ := peano_global_of_bounded x₀ ht₀ hGc hGM
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz.2 t ht).1.continuousWithinAt
  have hKc : ∀ y ∈ K, infDist y K = 0 := fun y hy => infDist_zero_of_mem hy
  -- while `z` is near `K` it solves the original problem
  have hzsol : ∀ c d, Icc c d ⊆ Icc a b → (∀ t ∈ Icc c d, infDist (z t) K ≤ η / 2) →
      IsIVPSolutionOn g X x₀ t₀ (Icc c d) z := by
    intro c d hcd hnear
    refine ⟨hz.1, fun t ht => ⟨?_, hηX (hthick _ (by linarith [hnear t ht]))⟩⟩
    have := (hz.2 t (hcd ht)).1.mono hcd
    simpa only [hGdef, hφin _ (hnear t ht), one_smul] using this
  have hnear : ∀ t ∈ Icc a b, infDist (z t) K ≤ η / 2 := by
    intro t ht
    by_contra hcon
    obtain ⟨e, he', hεe, hle⟩ := kamke_exists_exit (h := fun r => infDist (z r) K) ht₀ ht
      ((continuous_infDist_pt K).comp_continuousOn hzc)
      (by simpa only [hz.1, hKc x₀ hx₀] using half_pos hη) (not_le.1 hcon).le
    have he : e ∈ Icc a b := uIcc_subset_Icc ht₀ ht he'
    have hseg : Icc (min t₀ e) (max t₀ e) ⊆ Icc a b := by
      rw [Icc_min_max]
      exact uIcc_subset_Icc ht₀ he
    have hs := hzsol _ _ hseg fun r hr => hle r (by rwa [← Icc_min_max])
    have hzK := hapr _ _ (by rw [Icc_min_max]; exact left_mem_uIcc) hseg z hs e
      (by rw [Icc_min_max]; exact right_mem_uIcc)
    rw [hKc _ hzK] at hεe
    linarith
  have hs := hzsol a b subset_rfl hnear
  exact ⟨z, hz.1, fun t ht => ⟨(hs.2 t ht).1, hapr a b ht₀ subset_rfl z hs t ht⟩⟩

/-- Existence and uniqueness on a compact interval for an open state set `X` (finite-dimensional
`E`, `g` continuous and Lipschitz in `x` on `X × [a, b]`): a solution on all of `[a, b]` staying
in `X` exists if and only if some compact `K ⊆ X` contains `x₀` and every solution in `X` on a
subinterval; and such a solution is unique. -/
theorem peanoGlobal_open_iff [FiniteDimensional ℝ E] {g : E → ℝ → E} {X : Set E}
    {a b t₀ : ℝ} {x₀ : E} (hX : IsOpen X) (ht₀ : t₀ ∈ Icc a b)
    (hg : ContinuousOn (fun p : E × ℝ => g p.1 p.2) (X ×ˢ Icc a b))
    (hlip : ∃ L : ℝ, ∀ x ∈ X, ∀ x' ∈ X, ∀ t ∈ Icc a b, ‖g x t - g x' t‖ ≤ L * ‖x - x'‖) :
    (∃ x : ℝ → E, IsIVPSolutionOn g X x₀ t₀ (Icc a b) x ∧
      ∀ y, IsIVPSolutionOn g X x₀ t₀ (Icc a b) y → EqOn x y (Icc a b)) ↔
    ∃ K ⊆ X, IsCompact K ∧ x₀ ∈ K ∧ ∀ c d, t₀ ∈ Icc c d → Icc c d ⊆ Icc a b → ∀ y : ℝ → E,
      IsIVPSolutionOn g X x₀ t₀ (Icc c d) y → ∀ t ∈ Icc c d, y t ∈ K := by
  obtain ⟨L, hL⟩ := existUniq_lipschitzOnWith_of_bound hlip
  constructor
  · rintro ⟨x, hx, -⟩
    refine ⟨x '' Icc a b, ?_, ?_, ⟨t₀, ht₀, hx.1⟩, fun c d hcd hsub y hy t ht => ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact (hx.2 t ht).2
    · exact isCompact_Icc.image_of_continuousOn fun t ht => (hx.2 t ht).1.continuousWithinAt
    · rw [existUniq_eqOn hcd (fun s hs => hL s (hsub hs)) hy (peanoGlobal_restrict hx hsub) ht]
      exact mem_image_of_mem x (hsub ht)
  · rintro ⟨K, hKX, hK, hx₀, hapr⟩
    obtain ⟨x, hx⟩ := peano_exists_of_apriori hX hK hKX hx₀ ht₀ hg hapr
    exact ⟨x, existUniq_isIVPSolutionOn_mono hx hKX, fun y hy =>
      existUniq_eqOn ht₀ hL (existUniq_isIVPSolutionOn_mono hx hKX) hy⟩

/-- A lower barrier: if `z(c) ≥ l` and `ż(t) ≥ 0` whenever `z(t) ≤ l`, then `z ≥ l` on
`[c, d]`. -/
theorem peanoGlobal_lower_barrier {z v : ℝ → ℝ} {c d l : ℝ}
    (hz : ∀ t ∈ Icc c d, HasDerivWithinAt z (v t) (Icc c d) t) (h0 : l ≤ z c)
    (hv : ∀ t ∈ Icc c d, z t ≤ l → 0 ≤ v t) : ∀ t ∈ Icc c d, l ≤ z t := by
  intro t₁ ht₁
  by_contra hcon
  have hlt : z t₁ < l := not_le.1 hcon
  have hzc : ContinuousOn z (Icc c d) := fun t ht => (hz t ht).continuousWithinAt
  have hsub : Icc c t₁ ⊆ Icc c d := Icc_subset_Icc_right ht₁.2
  have hS : IsCompact (Icc c t₁ ∩ z ⁻¹' Ici l) := isCompact_Icc.of_isClosed_subset
    ((hzc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨s, ⟨hs, hsl⟩, hmax⟩ := hS.exists_isMaxOn ⟨c, ⟨le_rfl, ht₁.1⟩, h0⟩ continuousOn_id
  have hbelow : ∀ r ∈ Ioo s t₁, z r ≤ l := fun r hr => by
    by_contra h'
    have hr' : r ∈ Icc c t₁ := ⟨hs.1.trans hr.1.le, hr.2.le⟩
    have : r ≤ s := hmax ⟨hr', (not_le.1 h').le⟩
    linarith [hr.1]
  have hsub' : Icc s t₁ ⊆ Icc c d := (Icc_subset_Icc_left hs.1).trans hsub
  have hmono : MonotoneOn z (Icc s t₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := v) (convex_Icc s t₁) (hzc.mono hsub')
      (fun t ht => (hz t (hsub' (interior_subset ht))).mono (interior_subset.trans hsub'))
      (fun t ht => hv t (hsub' (interior_subset ht)) ?_)
    rw [interior_Icc] at ht
    exact hbelow t ht
  have := hmono ⟨le_rfl, hs.2⟩ ⟨hs.2, le_rfl⟩ hs.2
  have h3 : l ≤ z s := hsl
  linarith

/-- An upper barrier: if `z(c) ≤ u` and `ż(t) ≤ 0` whenever `z(t) ≥ u`, then `z ≤ u` on
`[c, d]`. -/
theorem peanoGlobal_upper_barrier {z v : ℝ → ℝ} {c d u : ℝ}
    (hz : ∀ t ∈ Icc c d, HasDerivWithinAt z (v t) (Icc c d) t) (h0 : z c ≤ u)
    (hv : ∀ t ∈ Icc c d, u ≤ z t → v t ≤ 0) : ∀ t ∈ Icc c d, z t ≤ u := fun t ht => by
  have := peanoGlobal_lower_barrier (z := fun s => -z s) (v := fun s => -v s) (l := -u)
    (fun s hs => (hz s hs).neg) (neg_le_neg h0)
    (fun s hs h => neg_nonneg.2 (hv s hs (neg_le_neg_iff.1 h))) t ht
  exact neg_le_neg_iff.1 this

end PeanoGlobal

section CompactIntervalBook

/-- Acemoglu, Theorem B.9 (Existence and Uniqueness on Compact Sets I), MS p. 1173, for an open
state set `X ⊆ ℝ`, with the missing hypothesis made explicit: `g` continuous on `X × D` and
Lipschitz there (Definition B.1), `D = [a, b] ∋ 0`. A solution on all of `D` staying in `X`,
unique among such solutions, exists if and only if the solutions through `(x₀, 0)` on
subintervals of `D` all stay in one compact `K ⊆ X`. (Without this the printed statement is
false: `theorem_B_9_printed_false`.) -/
theorem theorem_B_9_open (g : ℝ → ℝ → ℝ) {X : Set ℝ} {a b x₀ : ℝ} (hX : IsOpen X)
    (h0 : (0 : ℝ) ∈ Icc a b)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (X ×ˢ Icc a b))
    (hlip : definition_B_1 g X (Icc a b)) :
    (∃ x : ℝ → ℝ, IsIVPSolutionOn g X x₀ 0 (Icc a b) x ∧
      ∀ y, IsIVPSolutionOn g X x₀ 0 (Icc a b) y → EqOn x y (Icc a b)) ↔
    ∃ K ⊆ X, IsCompact K ∧ x₀ ∈ K ∧ ∀ c d, 0 ∈ Icc c d → Icc c d ⊆ Icc a b → ∀ y : ℝ → ℝ,
      IsIVPSolutionOn g X x₀ 0 (Icc c d) y → ∀ t ∈ Icc c d, y t ∈ K :=
  peanoGlobal_open_iff hX h0 hcont (by simpa only [Real.norm_eq_abs, definition_B_1] using hlip)

/-- Acemoglu, Theorem B.11 (Existence and Uniqueness on Compact Sets II), MS p. 1174, for an
open state set `X ⊆ ℝⁿ`: as `theorem_B_9_open`, for systems (Definition B.2). -/
theorem theorem_B_11_open {n : ℕ} (G : (Fin n → ℝ) → ℝ → Fin n → ℝ) {X : Set (Fin n → ℝ)}
    {a b : ℝ} {x₀ : Fin n → ℝ} (hX : IsOpen X) (h0 : (0 : ℝ) ∈ Icc a b)
    (hcont : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => G p.1 p.2) (X ×ˢ Icc a b))
    (hlip : definition_B_2 G X (Icc a b)) :
    (∃ x : ℝ → Fin n → ℝ, IsIVPSolutionOn G X x₀ 0 (Icc a b) x ∧
      ∀ y, IsIVPSolutionOn G X x₀ 0 (Icc a b) y → EqOn x y (Icc a b)) ↔
    ∃ K ⊆ X, IsCompact K ∧ x₀ ∈ K ∧ ∀ c d, 0 ∈ Icc c d → Icc c d ⊆ Icc a b →
      ∀ y : ℝ → Fin n → ℝ, IsIVPSolutionOn G X x₀ 0 (Icc c d) y → ∀ t ∈ Icc c d, y t ∈ K :=
  peanoGlobal_open_iff hX h0 hcont hlip

/-- Acemoglu, Theorem B.9, MS p. 1173, for the proper compact subset `X = [l, u]` and
`D = [0, b]`, when the field does not point out of `X`: `g(l, t) ≥ 0` and `g(u, t) ≤ 0`. With
`g` continuous and Lipschitz (Definition B.1) on `X × D`, a unique solution exists on all of `D`
with values in `X`. -/
theorem theorem_B_9_invariant_interval (g : ℝ → ℝ → ℝ) {l u b x₀ : ℝ} (hb : 0 ≤ b)
    (hx₀ : x₀ ∈ Icc l u)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc l u ×ˢ Icc 0 b))
    (hlip : definition_B_1 g (Icc l u) (Icc 0 b)) (hl : ∀ t ∈ Icc 0 b, 0 ≤ g l t)
    (hu : ∀ t ∈ Icc 0 b, g u t ≤ 0) :
    ∃ x : ℝ → ℝ, IsIVPSolutionOn g (Icc l u) x₀ 0 (Icc 0 b) x ∧
      ∀ y, IsIVPSolutionOn g (Icc l u) x₀ 0 (Icc 0 b) y → EqOn x y (Icc 0 b) := by
  have hlu : l ≤ u := hx₀.1.trans hx₀.2
  have hclamp : ∀ y, max l (min u y) ∈ Icc l u := fun y =>
    ⟨le_max_left _ _, max_le hlu (min_le_left _ _)⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  have hGc : ContinuousOn (fun p : ℝ × ℝ => g (max l (min u p.1)) p.2) (univ ×ˢ Icc 0 b) :=
    hcont.comp ((continuous_const.max (continuous_const.min continuous_fst)).prodMk
      continuous_snd).continuousOn fun p hp => ⟨hclamp p.1, hp.2⟩
  obtain ⟨z, hz⟩ := peano_global_of_bounded (g := fun y t => g (max l (min u y)) t) x₀
    (⟨le_rfl, hb⟩ : (0 : ℝ) ∈ Icc 0 b) hGc (fun y t ht => hM (max l (min u y), t) ⟨hclamp y, ht⟩)
  have hzl := peanoGlobal_lower_barrier (fun t ht => (hz.2 t ht).1) (hz.1 ▸ hx₀.1)
    fun t ht h => by
      beta_reduce
      rw [max_eq_left ((min_le_right _ _).trans h)]
      exact hl t ht
  have hzu := peanoGlobal_upper_barrier (fun t ht => (hz.2 t ht).1) (hz.1 ▸ hx₀.2)
    fun t ht h => by
      beta_reduce
      rw [min_eq_left h, max_eq_right hlu]
      exact hu t ht
  have hsol : IsIVPSolutionOn g (Icc l u) x₀ 0 (Icc 0 b) z := by
    refine ⟨hz.1, fun t ht => ⟨?_, hzl t ht, hzu t ht⟩⟩
    have := (hz.2 t ht).1
    beta_reduce at this
    rwa [min_eq_right (hzu t ht), max_eq_right (hzl t ht)] at this
  obtain ⟨K, hK⟩ := existUniq_lipschitzOnWith_of_bound (g := g) (X := Icc l u) (D := Icc 0 b)
    (by simpa only [Real.norm_eq_abs, definition_B_1] using hlip)
  exact ⟨z, hsol, fun y hy => existUniq_eqOn ⟨le_rfl, hb⟩ hK hsol hy⟩

/-- The logistic field `x(1 − x)` is Lipschitz on `[1/4, 3]` with constant `5`. -/
theorem peanoGlobal_logistic_lipschitz {x y : ℝ} (hx : x ∈ Icc (1 / 4 : ℝ) 3)
    (hy : y ∈ Icc (1 / 4 : ℝ) 3) : |x * (1 - x) - y * (1 - y)| ≤ 5 * |x - y| := by
  rw [show x * (1 - x) - y * (1 - y) = (1 - x - y) * (x - y) by ring, abs_mul]
  refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) <;>
    linarith [hx.1, hx.2, hy.1, hy.2]

/-- Solutions of `ż = z(1 − z)` starting in `[1/2, 2]` that stay in `(1/4, 3)` stay in
`[1/2, 2]`. -/
theorem peanoGlobal_logistic_apriori {z : ℝ → ℝ} {d : ℝ} (h0 : z 0 ∈ Icc (1 / 2 : ℝ) 2)
    (hz : ∀ t ∈ Icc 0 d, HasDerivWithinAt z (z t * (1 - z t)) (Icc 0 d) t)
    (hX : ∀ t ∈ Icc 0 d, z t ∈ Ioo (1 / 4 : ℝ) 3) : ∀ t ∈ Icc 0 d, z t ∈ Icc (1 / 2 : ℝ) 2 :=
  fun t ht => ⟨peanoGlobal_lower_barrier hz h0.1
    (fun s hs h => mul_nonneg (by linarith [(hX s hs).1]) (by linarith)) t ht,
    peanoGlobal_upper_barrier hz h0.2
    (fun s _ h => mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) t ht⟩

/-- `theorem_B_11_open` applied with a proper open subset `X ⊂ ℝⁿ`: the logistic system
`ẋᵢ = xᵢ(1 − xᵢ)` on the box `X = {x | 1/4 < xᵢ < 3}` with `x₀ ∈ [1/2, 2]ⁿ` has, for every
`b ≥ 0`, a unique solution on `[0, b]` staying in `X`. -/
theorem theorem_B_11_open_logistic {n : ℕ} {b : ℝ} (hb : 0 ≤ b) {x₀ : Fin n → ℝ}
    (hx₀ : ∀ i, x₀ i ∈ Icc (1 / 2 : ℝ) 2) :
    ∃ x : ℝ → Fin n → ℝ, IsIVPSolutionOn (fun x _ i => x i * (1 - x i))
        (univ.pi fun _ => Ioo (1 / 4 : ℝ) 3) x₀ 0 (Icc 0 b) x ∧
      ∀ y, IsIVPSolutionOn (fun x _ i => x i * (1 - x i))
        (univ.pi fun _ => Ioo (1 / 4 : ℝ) 3) x₀ 0 (Icc 0 b) y → EqOn x y (Icc 0 b) := by
  refine (theorem_B_11_open (fun x _ i => x i * (1 - x i))
    (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo) ⟨le_rfl, hb⟩
    (Continuous.continuousOn (by fun_prop)) ⟨5, fun x hx y hy t _ => ?_⟩).2
    ⟨univ.pi fun _ => Icc (1 / 2 : ℝ) 2, ?_, isCompact_univ_pi fun _ => isCompact_Icc,
      fun i _ => hx₀ i, fun c d hcd hsub y hy t ht i _ => ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine (peanoGlobal_logistic_lipschitz (Ioo_subset_Icc_self (hx i (mem_univ i)))
      (Ioo_subset_Icc_self (hy i (mem_univ i)))).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) i) (by norm_num)
  · exact pi_mono fun i _ x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · have hc : c = 0 := le_antisymm hcd.1 (hsub ⟨le_rfl, hcd.1.trans hcd.2⟩).1
    subst hc
    refine peanoGlobal_logistic_apriori (z := fun s => y s i) (by rw [hy.1]; exact hx₀ i)
      (fun s hs => (hasDerivWithinAt_pi.1 (hy.2 s hs).1) i)
      (fun s hs => (hy.2 s hs).2 i (mem_univ i)) t ht

/-- `theorem_B_9_open` applied with a proper open subset: the logistic equation
`ẋ = x(1 − x)`, `X = (1/4, 3)`, `x₀ ∈ [1/2, 2]`, has for every `b ≥ 0` a unique solution on
`[0, b]` staying in `X`. -/
theorem theorem_B_9_open_logistic {b x₀ : ℝ} (hb : 0 ≤ b) (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 2) :
    ∃ x : ℝ → ℝ, IsIVPSolutionOn (fun x _ => x * (1 - x)) (Ioo (1 / 4) 3) x₀ 0 (Icc 0 b) x ∧
      ∀ y, IsIVPSolutionOn (fun x _ => x * (1 - x)) (Ioo (1 / 4) 3) x₀ 0 (Icc 0 b) y →
        EqOn x y (Icc 0 b) := by
  refine (theorem_B_9_open (fun x _ => x * (1 - x)) isOpen_Ioo ⟨le_rfl, hb⟩
    (Continuous.continuousOn (by fun_prop)) ⟨5, fun x hx y hy t _ =>
      peanoGlobal_logistic_lipschitz (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)⟩).2
    ⟨Icc (1 / 2) 2, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, isCompact_Icc, hx₀,
      fun c d hcd hsub y hy t ht => ?_⟩
  have hc : c = 0 := le_antisymm hcd.1 (hsub ⟨le_rfl, hcd.1.trans hcd.2⟩).1
  subst hc
  exact peanoGlobal_logistic_apriori (by rw [hy.1]; exact hx₀) (fun s hs => (hy.2 s hs).1)
    (fun s hs => (hy.2 s hs).2) t ht

/-- `theorem_B_9_invariant_interval` applied: the logistic equation on `X = [1/2, 2]`. -/
theorem theorem_B_9_invariant_interval_logistic {b x₀ : ℝ} (hb : 0 ≤ b)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 2) :
    ∃ x : ℝ → ℝ, IsIVPSolutionOn (fun x _ => x * (1 - x)) (Icc (1 / 2) 2) x₀ 0 (Icc 0 b) x ∧
      ∀ y, IsIVPSolutionOn (fun x _ => x * (1 - x)) (Icc (1 / 2) 2) x₀ 0 (Icc 0 b) y →
        EqOn x y (Icc 0 b) := by
  have hsub : Icc (1 / 2 : ℝ) 2 ⊆ Icc (1 / 4) 3 := Icc_subset_Icc (by norm_num) (by norm_num)
  exact theorem_B_9_invariant_interval (fun x _ => x * (1 - x)) hb hx₀
    (Continuous.continuousOn (by fun_prop))
    ⟨5, fun x hx y hy t _ => peanoGlobal_logistic_lipschitz (hsub hx) (hsub hy)⟩
    (fun _ _ => by norm_num) (fun _ _ => by norm_num)

end CompactIntervalBook

end Acemoglu.DifferentialEquations
