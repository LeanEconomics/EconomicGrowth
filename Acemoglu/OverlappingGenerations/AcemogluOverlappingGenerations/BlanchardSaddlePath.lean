/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOverlappingGenerations.BlanchardExamples
import RamseyCassKoopmans.NonescapingDynamics
import RamseyCassKoopmans.CooperativeShooting
import RamseyCassKoopmans.CompactExtension

/-! # Proposition 9.10: global saddle-path convergence (Acemoglu §9.8.2)

Acemoglu, Proposition 9.10 and Figure 9.3, MS pp. 372–373. The aggregate system is
(9.43) `k̇ = f(k) − mk − c` and (9.49) `ċ = (f'(k) − d)c − Ak` with `m = n − ν + δ`,
`d = ρ + δ`, `A = (ρ + ν)n`. There is no planner problem behind it, so the proof is a direct
phase-plane argument.

Method. In the coordinates `(k, p)` with `p = M − c` (`M` a large constant) the system is
*cooperative*: `k̇` increases with `p` and `ṗ` increases with `k` (because `c > 0` and `f'` is
decreasing). Clipping `k` to `[k_l, k_h]` and `p` to `[0, M − c_l]` gives a globally Lipschitz,
bounded cooperative field (`blanchard_field`) that agrees with the true one on the box. The
shooting theorem of EconomicGrowth `RamseyCassKoopmans.ODE.exists_solution_avoiding_quadrants`
then gives an initial consumption whose trajectory never enters the two escape quadrants
(`k < k*, c > c*` and `k > k*, c < c*`). New phase-plane lemmas (`blanchard_saddle_lower_velocity`,
`blanchard_saddle_upper_velocity`) show such a trajectory is strictly monotone in both
coordinates; it stays in the box (so it solves the true system), converges, and its limit is the
unique steady state.

* `blanchard_saddle_below`, `blanchard_saddle_above`: below `k*` the `ċ = 0` locus lies under the
  `k̇ = 0` locus, above `k*` over it.
* `proposition_9_10`: for every `k(0) > 0` there is a solution of (9.43), (9.49) with `k, c > 0`
  converging to `(k*, c*)`, with `k` and `c` strictly increasing if `k(0) < k*` and strictly
  decreasing if `k(0) > k*` (constant if `k(0) = k*`).
* `exercise_9_25_saddle`: the same with labour-augmenting progress (`δ + g` for `δ`).
* `blanchard_sqrt_smooth`, `proposition_9_10_instance`: the hypotheses hold for `f(k) = √k`.

Not proved: uniqueness of the stable arm (that every other initial consumption violates
feasibility or the TVC), see the notes.
-/

namespace Acemoglu.OverlappingGenerations

open Filter Topology Set RamseyCassKoopmans RamseyCassKoopmans.ODE
open scoped NNReal

section SaddlePath

/-- `f'(k) > 0` for `k > 0` (strictly decreasing with limit `0`). -/
theorem blanchard_df_pos (T : BlanchardTechnology) {k : ℝ} (hk : 0 < k) : 0 < T.df k := by
  have h0 : 0 ≤ T.df (k + 1) := by
    refine le_of_tendsto T.df_top ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with y hy
    exact T.df_anti.antitoneOn (by simp only [mem_Ioi]; linarith)
      (by simp only [mem_Ioi]; linarith) hy
  exact h0.trans_lt (T.df_anti hk (by simp only [mem_Ioi]; linarith) (by linarith))

/-- `f` is strictly increasing on `(0, ∞)`. -/
theorem blanchard_f_strictMonoOn (T : BlanchardTechnology) : StrictMonoOn T.f (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0) (blanchard_f_continuousOn T)
  intro k hk
  rw [interior_Ioi] at hk
  rw [(T.hasDerivAt k hk).deriv]
  exact blanchard_df_pos T hk

/-- `F(k) = f(k) − mk` is concave on `(0, ∞)`. -/
theorem blanchard_F_concaveOn (T : BlanchardTechnology) (m : ℝ) :
    ConcaveOn ℝ (Ioi 0) (fun k => T.f k - m * k) := by
  have hd : ∀ k ∈ Ioi (0 : ℝ), HasDerivAt (fun k => T.f k - m * k) (T.df k - m) k := by
    intro k hk
    simpa using (T.hasDerivAt k hk).fun_sub ((hasDerivAt_id' k).const_mul m)
  apply AntitoneOn.concaveOn_of_deriv (convex_Ioi 0)
  · exact fun k hk => (hd k hk).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun k hk => (hd k hk).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(hd x hx).deriv, (hd y hy).deriv]
    linarith [T.df_anti.antitoneOn hx hy hxy]

/-- Below the steady state the `ċ = 0` locus lies under the `k̇ = 0` locus:
`Ak < (f'(k) − d)(f(k) − mk)` for `0 < k < k*`. -/
theorem blanchard_saddle_below (T : BlanchardTechnology) {m d A ks cs : ℝ} (hA : 0 < A)
    (hks : 0 < ks) (hcs : 0 < cs) (hF : T.f ks - m * ks = cs)
    (hN : (T.df ks - d) * cs = A * ks) {k : ℝ} (hk : 0 < k) (hkk : k < ks) :
    A * k < (T.df k - d) * (T.f k - m * k) := by
  have hds : d < T.df ks := by
    by_contra h
    push Not at h
    have : (T.df ks - d) * cs ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hcs.le
    nlinarith
  have hdk : T.df ks < T.df k := T.df_anti hk hks hkk
  have havg : T.f ks / ks < T.f k / k := blanchard_avg_strictAnti T hk hks hkk
  have e1 : (T.f k - m * k) / k = T.f k / k - m := by field_simp
  have e2 : cs / ks = T.f ks / ks - m := by rw [← hF]; field_simp
  have e3 : cs / ks = A / (T.df ks - d) := by
    rw [div_eq_div_iff hks.ne' (by linarith)]; linarith
  have h1 : A / (T.df k - d) < A / (T.df ks - d) :=
    div_lt_div_of_pos_left hA (by linarith) (by linarith)
  have h2 : A / (T.df k - d) < (T.f k - m * k) / k := by rw [e1]; linarith
  rw [div_lt_div_iff₀ (by linarith) hk] at h2
  linarith

/-- Above the steady state, at any `0 < c ≤ f(k) − mk`, consumption falls:
`(f'(k) − d)c < Ak` for `k > k*`. -/
theorem blanchard_saddle_above (T : BlanchardTechnology) {m d A ks cs : ℝ} (hA : 0 < A)
    (hks : 0 < ks) (hF : T.f ks - m * ks = cs)
    (hN : (T.df ks - d) * cs = A * ks) {k c : ℝ} (hkk : ks < k) (hc : 0 < c)
    (hcF : c ≤ T.f k - m * k) : (T.df k - d) * c < A * k := by
  have hk : 0 < k := hks.trans hkk
  by_cases hdk : T.df k ≤ d
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (show T.df k - d ≤ 0 by linarith) hc.le]
  push Not at hdk
  have hds : T.df k < T.df ks := T.df_anti hks hk hkk
  have havg : T.f k / k < T.f ks / ks := blanchard_avg_strictAnti T hks hk hkk
  have e1 : (T.f k - m * k) / k = T.f k / k - m := by field_simp
  have e2 : cs / ks = T.f ks / ks - m := by rw [← hF]; field_simp
  have e3 : cs / ks = A / (T.df ks - d) := by
    rw [div_eq_div_iff hks.ne' (by linarith)]; linarith
  have h1 : A / (T.df ks - d) < A / (T.df k - d) :=
    div_lt_div_of_pos_left hA (by linarith) (by linarith)
  have h2 : (T.f k - m * k) / k < A / (T.df k - d) := by rw [e1]; linarith
  rw [div_lt_div_iff₀ hk (by linarith)] at h2
  nlinarith

/-- The clipped Blanchard field in the coordinates `(k, p)`, `p = M − c`: capital clipped to
`[k_l, k_h]`, `p` to `[0, p_h]`. -/
noncomputable def blanchard_field (T : BlanchardTechnology) (m d A kl kh ph M : ℝ) :
    ℝ × ℝ → ℝ × ℝ := fun x =>
  (T.f (clip kl kh x.1) - m * clip kl kh x.1 - (M - clip 0 ph x.2),
    (T.df (clip kl kh x.1) - d) * (clip 0 ph x.2 - M) + A * clip kl kh x.1)

/-- The clipped field is cooperative. -/
theorem blanchard_field_cooperative (T : BlanchardTechnology) {m d A kl kh ph M : ℝ}
    (hA : 0 ≤ A) (hkl : 0 < kl) (hklh : kl ≤ kh) (hph0 : 0 ≤ ph) (hph : ph < M) :
    Cooperative (blanchard_field T m d A kl kh ph M) := by
  constructor
  · intro k q₁ q₂ hq
    simp only [blanchard_field]
    linarith [monotone_clip 0 ph hq]
  · intro q k₁ k₂ hk
    simp only [blanchard_field]
    have h1 := monotone_clip kl kh hk
    have hm1 := (clip_mem hklh k₁).1
    have hP : clip 0 ph q - M < 0 := by linarith [(clip_mem hph0 q).2]
    have hdf : T.df (clip kl kh k₂) ≤ T.df (clip kl kh k₁) :=
      T.df_anti.antitoneOn (show (0 : ℝ) < clip kl kh k₁ by linarith)
        (show (0 : ℝ) < clip kl kh k₂ by linarith) h1
    nlinarith [mul_le_mul_of_nonneg_left h1 hA]

/-- The clipped field is bounded and globally Lipschitz (`f'` continuously differentiable). -/
theorem blanchard_field_boundedLip (T : BlanchardTechnology) {m d A kl kh ph M : ℝ}
    (hkl : 0 < kl) (hklh : kl ≤ kh) (hph0 : 0 ≤ ph)
    (hdf : ∀ k, 0 < k → DifferentiableAt ℝ T.df k) (hdfc : ContinuousOn (deriv T.df) (Ioi 0)) :
    BoundedLip (blanchard_field T m d A kl kh ph M) := by
  have hsub : Icc kl kh ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hkl hx.1
  have hfd : ∀ x ∈ Icc kl kh, DifferentiableAt ℝ T.f x :=
    fun x hx => (T.hasDerivAt x (hsub hx)).differentiableAt
  have hfc : ContinuousOn (deriv T.f) (Icc kl kh) :=
    (T.df_cont.mono hsub).congr fun x hx => (T.hasDerivAt x (hsub hx)).deriv
  have hκ : BoundedLip (fun x : ℝ × ℝ => clip kl kh x.1) :=
    (boundedLip_clip hklh).comp LipschitzWith.prod_fst
  have hπ : BoundedLip (fun x : ℝ × ℝ => clip 0 ph x.2) :=
    (boundedLip_clip hph0).comp LipschitzWith.prod_snd
  have hfκ : BoundedLip (fun x : ℝ × ℝ => T.f (clip kl kh x.1)) :=
    (boundedLip_comp_clip hklh hfd hfc).comp LipschitzWith.prod_fst
  have hdfκ : BoundedLip (fun x : ℝ × ℝ => T.df (clip kl kh x.1)) :=
    (boundedLip_comp_clip hklh (fun x hx => hdf x (hsub hx)) (hdfc.mono hsub)).comp
      LipschitzWith.prod_fst
  have h1 : BoundedLip (fun x : ℝ × ℝ =>
      T.f (clip kl kh x.1) - m * clip kl kh x.1 - (M - clip 0 ph x.2)) :=
    (hfκ.sub ((BoundedLip.const m).mul hκ)).sub ((BoundedLip.const M).sub hπ)
  have h2' : BoundedLip (fun x : ℝ × ℝ =>
      (T.df (clip kl kh x.1) - d) * (clip 0 ph x.2 - M) - (0 - A * clip kl kh x.1)) :=
    ((hdfκ.sub (BoundedLip.const d)).mul (hπ.sub (BoundedLip.const M))).sub
      ((BoundedLip.const 0).sub ((BoundedLip.const A).mul hκ))
  have h2 : BoundedLip (fun x : ℝ × ℝ =>
      (T.df (clip kl kh x.1) - d) * (clip 0 ph x.2 - M) + A * clip kl kh x.1) := by
    convert h2' using 2 with x
    ring
  exact h1.prodMk h2

/-- On the box `[k_l, k_h] × [0, p_h]` the clipped field is the true field in `(k, p)`. -/
theorem blanchard_field_eq (T : BlanchardTechnology) {m d A kl kh ph M : ℝ} {x : ℝ × ℝ}
    (hx1 : x.1 ∈ Icc kl kh) (hx2 : x.2 ∈ Icc 0 ph) :
    blanchard_field T m d A kl kh ph M x =
      (T.f x.1 - m * x.1 - (M - x.2), (T.df x.1 - d) * (x.2 - M) + A * x.1) := by
  simp only [blanchard_field, clip_eq hx1, clip_eq hx2]

/-- The steady state `(k*, M − c*)` is an equilibrium of the clipped field. -/
theorem blanchard_field_steady (T : BlanchardTechnology) {m d A ks cs kl kh ph M : ℝ}
    (hF : T.f ks - m * ks = cs) (hN : (T.df ks - d) * cs = A * ks) (hkls : kl ≤ ks)
    (hksh : ks ≤ kh) (hcsM : cs ≤ M) (hpstar : M - cs ≤ ph) :
    blanchard_field T m d A kl kh ph M (ks, M - cs) = 0 := by
  rw [blanchard_field_eq T (x := (ks, M - cs)) ⟨hkls, hksh⟩ ⟨by simp only; linarith, hpstar⟩]
  simp only [Prod.mk_eq_zero]
  constructor <;> linarith

/-- On the line `k = k*` capital moves left below `p*` and right above it. -/
theorem blanchard_field_axis (T : BlanchardTechnology) {m d A ks cs kl kh ph M : ℝ}
    (hF : T.f ks - m * ks = cs) (hkls : kl ≤ ks) (hksh : ks ≤ kh) (hcsM : cs < M)
    (hpstar : M - cs < ph) (x : ℝ × ℝ) (hx : x.1 = (ks, M - cs).1) :
    (x.2 < (ks, M - cs).2 → (blanchard_field T m d A kl kh ph M x).1 < 0) ∧
      ((ks, M - cs).2 < x.2 → 0 < (blanchard_field T m d A kl kh ph M x).1) := by
  simp only at hx ⊢
  simp only [blanchard_field, hx, clip_eq (show ks ∈ Icc kl kh from ⟨hkls, hksh⟩), hF]
  constructor
  · intro h
    have : clip 0 ph x.2 < M - cs := by
      simp only [clip]
      exact max_lt (by linarith) ((min_le_right _ _).trans_lt h)
    linarith
  · intro h
    have : M - cs < clip 0 ph x.2 := by
      simp only [clip]
      exact lt_max_of_lt_right (lt_min hpstar h)
    linarith

/-- An equilibrium of the clipped field in the box is the steady state. -/
theorem blanchard_field_equilibrium (T : BlanchardTechnology) {m d A ks cs kl kh ph M : ℝ}
    (huniq : ∀ k c, 0 < k → 0 < c → T.f k - m * k - c = 0 → (T.df k - d) * c - A * k = 0 →
      k = ks ∧ c = cs)
    (hkl : 0 < kl) (hph : ph < M) {b : ℝ × ℝ} (hb1 : b.1 ∈ Icc kl kh) (hb2 : b.2 ∈ Icc 0 ph)
    (hb : blanchard_field T m d A kl kh ph M b = 0) : b = (ks, M - cs) := by
  rw [blanchard_field_eq T hb1 hb2, Prod.mk_eq_zero] at hb
  obtain ⟨h1, h2⟩ := huniq b.1 (M - b.2) (lt_of_lt_of_le hkl hb1.1) (by linarith [hb2.2])
    (by linarith [hb.1]) (by linarith [hb.2])
  ext
  · exact h1
  · simp only; linarith

/-- The second component of the clipped field is bounded by `(f'(k_l) + d)M + Ak_h`. -/
theorem blanchard_field_bound_snd (T : BlanchardTechnology) {m d A kl kh ph M : ℝ}
    (hA : 0 ≤ A) (hd : 0 ≤ d) (hkl : 0 < kl) (hklh : kl ≤ kh) (hph0 : 0 ≤ ph) (hph : ph < M)
    (x : ℝ × ℝ) :
    (blanchard_field T m d A kl kh ph M x).2 ≤ (T.df kl + d) * M + A * kh := by
  simp only [blanchard_field]
  have hK := clip_mem hklh x.1
  have hP := clip_mem hph0 x.2
  have hK0 : 0 < clip kl kh x.1 := lt_of_lt_of_le hkl hK.1
  have hdfK := blanchard_df_pos T hK0
  have hdfle : T.df (clip kl kh x.1) ≤ T.df kl := T.df_anti.antitoneOn hkl hK0 hK.1
  have habs : |T.df (clip kl kh x.1) - d| ≤ T.df kl + d := by
    rw [abs_le]; constructor <;> linarith
  have habs2 : |clip 0 ph x.2 - M| ≤ M := by
    rw [abs_le]; constructor <;> linarith [hP.1, hP.2]
  have h1 : (T.df (clip kl kh x.1) - d) * (clip 0 ph x.2 - M) ≤ (T.df kl + d) * M := by
    calc (T.df (clip kl kh x.1) - d) * (clip 0 ph x.2 - M)
        ≤ |(T.df (clip kl kh x.1) - d) * (clip 0 ph x.2 - M)| := le_abs_self _
      _ = |T.df (clip kl kh x.1) - d| * |clip 0 ph x.2 - M| := abs_mul _ _
      _ ≤ (T.df kl + d) * M := mul_le_mul habs habs2 (abs_nonneg _) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hK.2 hA]

/-- The first component is at most `f(k_h) − M + max(0, p)`. -/
theorem blanchard_field_bound_fst (T : BlanchardTechnology) {m d A kl kh ph M : ℝ}
    (hm : 0 ≤ m) (hkl : 0 < kl) (hklh : kl ≤ kh) (x : ℝ × ℝ) :
    (blanchard_field T m d A kl kh ph M x).1 ≤ T.f kh - M + max 0 x.2 := by
  simp only [blanchard_field]
  have hK := clip_mem hklh x.1
  have hK0 : 0 < clip kl kh x.1 := lt_of_lt_of_le hkl hK.1
  have hf : T.f (clip kl kh x.1) ≤ T.f kh :=
    (blanchard_f_strictMonoOn T).monotoneOn hK0 (lt_of_lt_of_le hkl hklh) hK.2
  have hP : clip 0 ph x.2 ≤ max 0 x.2 := max_le_max_left _ (min_le_right _ _)
  nlinarith [mul_nonneg hm hK0.le]

/-- Shooting endpoint on the low-capital side: from `k ≤ k*` with `p ≥ p_h` (consumption at the
floor `c_l = M − p_h`) every solution of the clipped field enters the quadrant `k > k*, c < c*`. -/
theorem blanchard_saddle_enter_upper (T : BlanchardTechnology) {m d A ks cs kl kh ph M ε : ℝ}
    {K : ℝ≥0} (hA : 0 ≤ A) (hkl : 0 < kl) (hkls : kl ≤ ks) (hksh : ks ≤ kh) (hph0 : 0 ≤ ph)
    (hph : ph < M) (hpstar : M - cs < ph) (hε : 0 < ε)
    (hcl1 : ∀ k ∈ Icc kl ks, ε ≤ T.f k - m * k - (M - ph))
    (hcl2 : ∀ k ∈ Icc kl ks, (T.df k - d) * (M - ph) < A * k)
    (hl : LipschitzWith K (blanchard_field T m d A kl kh ph M)) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (blanchard_field T m d A kl kh ph M (γ t)) t)
    (h01 : (γ 0).1 ≤ ks) (h02 : ph ≤ (γ 0).2) :
    ∃ t, 0 ≤ t ∧ γ t ∈ upperQuadrant (ks, M - cs) := by
  have hklh : kl ≤ kh := hkls.trans hksh
  have hcoop := blanchard_field_cooperative T (m := m) (d := d) hA hkl hklh hph0 hph
  have key : ∀ x : ℝ × ℝ, x.1 ≤ ks → ph ≤ x.2 →
      ε ≤ (blanchard_field T m d A kl kh ph M x).1 ∧
        0 < (blanchard_field T m d A kl kh ph M x).2 := by
    intro x hx1 hx2
    have hK : clip kl kh x.1 ∈ Icc kl ks :=
      ⟨(clip_mem hklh x.1).1, max_le hkls ((min_le_right _ _).trans hx1)⟩
    have hP : clip 0 ph x.2 = ph := by
      simp only [clip, min_eq_left hx2, max_eq_right hph0]
    simp only [blanchard_field, hP]
    have h2 := hcl2 _ hK
    exact ⟨hcl1 _ hK, by nlinarith⟩
  have hb := key (γ 0) h01 h02
  have hge := solution_ge_subsolution hcoop hl ⟨hb.1.trans' hε.le, hb.2.le⟩ hγ ⟨le_rfl, le_rfl⟩
  by_contra hno
  push Not at hno
  have hk : ∀ t, 0 ≤ t → (γ t).1 ≤ ks := by
    intro t ht
    by_contra h
    push Not at h
    exact hno t ht ⟨h, by simp only; linarith [(hge t ht).2]⟩
  exact not_bounded_above_of_positive_drift (fun t => hasDerivAt_fst (hγ t)) hε
    (fun t ht => (key (γ t) (hk t ht) (h02.trans (hge t ht).2)).1) hk

/-- Shooting endpoint on the high-capital side (quantitative): if `p(0) ≤ 0` (consumption at the
ceiling `M`) and `M` is large, every solution of the clipped field reaches `k < k*, c > c*` by
the time `τ = G/(2B)`, `G = M − f(k_h)`, `B` the bound on `|ṗ|`. -/
theorem blanchard_saddle_enter_lower (T : BlanchardTechnology) {m d A ks cs kl kh ph M : ℝ}
    (hA : 0 ≤ A) (hd : 0 ≤ d) (hm : 0 ≤ m) (hkl : 0 < kl) (hklh : kl ≤ kh) (hph0 : 0 ≤ ph)
    (hph : ph < M) (hG : 0 < M - T.f kh) (hGc : (M - T.f kh) / 2 < M - cs)
    (hB : 0 < (T.df kl + d) * M + A * kh) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (blanchard_field T m d A kl kh ph M (γ t)) t)
    (hE : 4 * ((T.df kl + d) * M + A * kh) * ((γ 0).1 - ks) < (M - T.f kh) ^ 2)
    (h02 : (γ 0).2 ≤ 0) :
    ∃ t, 0 ≤ t ∧ γ t ∈ lowerQuadrant (ks, M - cs) := by
  set B := (T.df kl + d) * M + A * kh with hBdef
  set G := M - T.f kh with hGdef
  set τ := G / (2 * B) with hτdef
  have hτ : 0 < τ := div_pos hG (by linarith)
  have hBτ : B * τ = G / 2 := by simp only [hτdef]; field_simp
  have hp : ∀ t ∈ Icc 0 τ, (γ t).2 ≤ G / 2 := by
    intro t ht
    have h := linear_upper_bound_on (fun u => hasDerivAt_snd (hγ u)) ht.1
      (c := B) (fun u _ => blanchard_field_bound_snd T hA hd hkl hklh hph0 hph (γ u))
    have : B * (t - 0) ≤ B * τ := mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by linarith)
    linarith
  have hk := linear_upper_bound_on (fun u => hasDerivAt_fst (hγ u)) hτ.le (c := -(G / 2))
    (fun u hu => by
      have h1 := blanchard_field_bound_fst T (d := d) (A := A) (ph := ph) (M := M) hm hkl hklh
        (γ u)
      have h2 : max 0 (γ u).2 ≤ G / 2 := max_le (by linarith) (hp u hu)
      simp only [hGdef] at h2 ⊢
      linarith)
  refine ⟨τ, hτ.le, ?_, ?_⟩
  · simp only
    have h3 : G / 2 * τ = G ^ 2 / (4 * B) := by simp only [hτdef]; field_simp; ring
    have h4 : (γ 0).1 - ks < G ^ 2 / (4 * B) := by
      rw [lt_div_iff₀ (by linarith)]; linarith
    nlinarith
  · simp only
    linarith [hp τ ⟨hτ.le, le_rfl⟩]

/-- **Lower branch.** A trajectory of the clipped field that avoids both escape quadrants and stays
at `k < k*` has `k̇ > 0` and `ṗ < 0` (`ċ > 0`) at every `t ≥ 0`. A wrong sign of `ṗ` would trap
the future above that point (comparison) where capital grows at a uniform rate; a wrong sign of
`k̇` would trap it below, where `p` falls at a uniform rate. -/
theorem blanchard_saddle_lower_velocity (T : BlanchardTechnology) {m d A ks cs kl kh ph M : ℝ}
    {K : ℝ≥0} (hA : 0 < A) (hks : 0 < ks) (hcs : 0 < cs) (hF : T.f ks - m * ks = cs)
    (hN : (T.df ks - d) * cs = A * ks) (hkl : 0 < kl) (hkls : kl < ks) (hksh : ks ≤ kh)
    (hph0 : 0 ≤ ph) (hph : ph < M) (hpstar : M - cs < ph)
    (hl : LipschitzWith K (blanchard_field T m d A kl kh ph M)) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (blanchard_field T m d A kl kh ph M (γ t)) t)
    (hk : ∀ t, 0 ≤ t → (γ t).1 < ks) (havoid : Avoids γ (ks, M - cs)) :
    ∀ t, 0 ≤ t → 0 < (blanchard_field T m d A kl kh ph M (γ t)).1 ∧
      (blanchard_field T m d A kl kh ph M (γ t)).2 < 0 := by
  set v := blanchard_field T m d A kl kh ph M with hvdef
  have hklh : kl ≤ kh := hkls.le.trans hksh
  have hcoop := blanchard_field_cooperative T (m := m) (d := d) hA.le hkl hklh hph0 hph
  have hds : d < T.df ks := by
    by_contra h
    push Not at h
    have : (T.df ks - d) * cs ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hcs.le
    nlinarith
  have hq : ∀ t, 0 ≤ t → M - cs ≤ (γ t).2 := by
    intro t ht
    by_contra h
    exact havoid t ht (Or.inl ⟨hk t ht, lt_of_not_ge h⟩)
  -- the clipped coordinates of a point of the trajectory
  have hKb : ∀ x : ℝ × ℝ, x.1 < ks → 0 < clip kl kh x.1 ∧ clip kl kh x.1 < ks := fun x hx =>
    ⟨lt_of_lt_of_le hkl (clip_mem hklh x.1).1, max_lt hkls ((min_le_right _ _).trans_lt hx)⟩
  have hPb : ∀ x : ℝ × ℝ, M - cs ≤ x.2 → M - cs ≤ clip 0 ph x.2 ∧ clip 0 ph x.2 ≤ ph :=
    fun x hx => ⟨le_max_of_le_right (le_min hpstar.le hx), (clip_mem hph0 x.2).2⟩
  have hv1 : ∀ x : ℝ × ℝ, (v x).1 =
      T.f (clip kl kh x.1) - m * clip kl kh x.1 - (M - clip 0 ph x.2) := fun x => rfl
  have hv2 : ∀ x : ℝ × ℝ, (v x).2 =
      A * clip kl kh x.1 - (T.df (clip kl kh x.1) - d) * (M - clip 0 ph x.2) :=
    fun x => by simp only [hvdef, blanchard_field]; ring
  -- step 1: `ṗ < 0`
  have hstep1 : ∀ t, 0 ≤ t → (v (γ t)).2 < 0 := by
    intro t ht
    by_contra h
    push Not at h
    set b := γ t with hbdef
    obtain ⟨hK0, hKs⟩ := hKb b (hk t ht)
    obtain ⟨hP1, hP2⟩ := hPb b (hq t ht)
    set Kb := clip kl kh b.1
    set cb := M - clip 0 ph b.2
    have hcb0 : 0 < cb := by simp only [cb]; linarith
    have hdK : T.df ks < T.df Kb := T.df_anti hK0 hks hKs
    have h2 : (T.df Kb - d) * cb ≤ A * Kb := by rw [hv2] at h; linarith
    have hcbs : cb < cs := by
      by_contra hc
      push Not at hc
      have : (T.df Kb - d) * cs ≤ (T.df Kb - d) * cb := mul_le_mul_of_nonneg_left hc (by linarith)
      have : (T.df ks - d) * cs < (T.df Kb - d) * cs := mul_lt_mul_of_pos_right (by linarith) hcs
      nlinarith
    have hbelow := blanchard_saddle_below T hA hks hcs hF hN hK0 hKs
    have hcbF : cb < T.f Kb - m * Kb := by
      by_contra hc
      push Not at hc
      have := mul_le_mul_of_nonneg_left hc (show 0 ≤ T.df Kb - d by linarith)
      linarith
    have h1 : 0 ≤ (v b).1 := by rw [hv1]; simp only [cb] at hcbF; linarith
    have hs := trajectory_shift hγ t
    have hge := solution_ge_subsolution hcoop hl (a := b) ⟨h1, h⟩ hs
      (by simp only [zero_add]; exact ⟨le_rfl, le_rfl⟩)
    set ε := min (T.f Kb - m * Kb) cs - cb with hεdef
    have hε : 0 < ε := by simp only [hεdef]; exact sub_pos.mpr (lt_min hcbF hcbs)
    refine not_bounded_above_of_positive_drift (fun s => hasDerivAt_fst (hs s)) hε ?_
      (fun s hs0 => (hk (s + t) (by linarith)).le)
    intro s hs0
    set x := γ (s + t)
    have hxk := hk (s + t) (by linarith)
    have hK : clip kl kh x.1 ∈ Icc Kb ks :=
      ⟨monotone_clip kl kh (hge s hs0).1, (hKb x hxk).2.le⟩
    have hP : clip 0 ph b.2 ≤ clip 0 ph x.2 := monotone_clip 0 ph (hge s hs0).2
    have hmin := (blanchard_F_concaveOn T m).min_le_of_mem_Icc (show Kb ∈ Ioi 0 from hK0)
      (show ks ∈ Ioi 0 from hks) hK
    simp only [hF] at hmin
    change ε ≤ (v x).1
    rw [hv1]
    simp only [hεdef, cb] at hmin ⊢
    linarith
  -- step 2: `k̇ > 0`
  intro t ht
  refine ⟨?_, hstep1 t ht⟩
  by_contra h
  push Not at h
  set b := γ t with hbdef
  obtain ⟨hK0, hKs⟩ := hKb b (hk t ht)
  obtain ⟨hP1, hP2⟩ := hPb b (hq t ht)
  set Kb := clip kl kh b.1
  set cb := M - clip 0 ph b.2
  have hcb0 : 0 < cb := by simp only [cb]; linarith
  have hdK : T.df ks < T.df Kb := T.df_anti hK0 hks hKs
  have hs := trajectory_shift hγ t
  have hle := solution_le_supersolution hcoop hl (a := b) ⟨h, (hstep1 t ht).le⟩ hs
    (by simp only [zero_add]; exact ⟨le_rfl, le_rfl⟩)
  have hε : 0 < -(v b).2 := by linarith [hstep1 t ht]
  refine not_bounded_below_of_negative_drift (fun s => hasDerivAt_snd (hs s)) hε ?_
    (fun s hs0 => hq (s + t) (by linarith))
  intro s hs0
  set x := γ (s + t)
  have hK1 : clip kl kh x.1 ≤ Kb := monotone_clip kl kh (hle s hs0).1
  have hK0' : 0 < clip kl kh x.1 := lt_of_lt_of_le hkl (clip_mem hklh x.1).1
  have hP : clip 0 ph x.2 ≤ clip 0 ph b.2 := monotone_clip 0 ph (hle s hs0).2
  have hdf : T.df Kb ≤ T.df (clip kl kh x.1) := T.df_anti.antitoneOn hK0' hK0 hK1
  have hprod : (T.df Kb - d) * cb ≤ (T.df (clip kl kh x.1) - d) * (M - clip 0 ph x.2) :=
    mul_le_mul (by linarith) (by simp only [cb]; linarith) hcb0.le (by linarith)
  change (v x).2 ≤ -(-(v b).2)
  rw [neg_neg, hv2, hv2]
  nlinarith [mul_le_mul_of_nonneg_left hK1 hA.le]

/-- **Upper branch.** A trajectory of the clipped field that avoids both escape quadrants, starts
at `k(0) ≤ k_h` and stays at `k > k*` has `k̇ < 0` and `ṗ > 0` (`ċ < 0`) at every `t ≥ 0`. Here
`M` is large: `f(k_h) − M ≤ −1`. -/
theorem blanchard_saddle_upper_velocity (T : BlanchardTechnology) {m d A ks cs kl kh ph M : ℝ}
    {K : ℝ≥0} (hA : 0 < A) (hm : 0 ≤ m) (hks : 0 < ks) (hcs : 0 < cs)
    (hF : T.f ks - m * ks = cs) (hN : (T.df ks - d) * cs = A * ks) (hkl : 0 < kl)
    (hkls : kl ≤ ks) (hksh : ks < kh) (hph0 : 0 ≤ ph) (hph : ph < M) (hcsM : cs < M)
    (hpstar : M - cs < ph) (hM1 : T.f kh - M ≤ -1)
    (hl : LipschitzWith K (blanchard_field T m d A kl kh ph M)) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (blanchard_field T m d A kl kh ph M (γ t)) t)
    (hk : ∀ t, 0 ≤ t → ks < (γ t).1) (h0 : (γ 0).1 ≤ kh) (havoid : Avoids γ (ks, M - cs)) :
    ∀ t, 0 ≤ t → (blanchard_field T m d A kl kh ph M (γ t)).1 < 0 ∧
      0 < (blanchard_field T m d A kl kh ph M (γ t)).2 := by
  set v := blanchard_field T m d A kl kh ph M with hvdef
  have hklh : kl ≤ kh := hkls.trans hksh.le
  have hcoop := blanchard_field_cooperative T (m := m) (d := d) hA.le hkl hklh hph0 hph
  have hq : ∀ t, 0 ≤ t → (γ t).2 ≤ M - cs := by
    intro t ht
    by_contra h
    exact havoid t ht (Or.inr ⟨hk t ht, lt_of_not_ge h⟩)
  have hKb : ∀ x : ℝ × ℝ, ks < x.1 → ks < clip kl kh x.1 := fun x hx =>
    lt_max_of_lt_right (lt_min hksh hx)
  have hPb : ∀ x : ℝ × ℝ, x.2 ≤ M - cs → clip 0 ph x.2 ≤ M - cs := fun x hx =>
    max_le (by linarith) ((min_le_right _ _).trans hx)
  have hv1 : ∀ x : ℝ × ℝ, (v x).1 =
      T.f (clip kl kh x.1) - m * clip kl kh x.1 - (M - clip 0 ph x.2) := fun x => rfl
  have hv2 : ∀ x : ℝ × ℝ, (v x).2 =
      A * clip kl kh x.1 - (T.df (clip kl kh x.1) - d) * (M - clip 0 ph x.2) :=
    fun x => by simp only [hvdef, blanchard_field]; ring
  -- step 1: `k̇ < 0`
  have hstep1 : ∀ t, 0 ≤ t → (v (γ t)).1 < 0 := by
    intro t ht
    by_contra h
    push Not at h
    set b := γ t with hbdef
    have hKs := hKb b (hk t ht)
    have hP1 := hPb b (hq t ht)
    set Kb := clip kl kh b.1
    set cb := M - clip 0 ph b.2
    have hcb0 : 0 < cb := by simp only [cb]; linarith
    have hK0 : 0 < Kb := hks.trans hKs
    have hcF : cb ≤ T.f Kb - m * Kb := by rw [hv1] at h; simp only [cb]; linarith
    have habove := blanchard_saddle_above T hA hks hF hN hKs hcb0 hcF
    have h2 : 0 < (v b).2 := by rw [hv2]; simp only [cb] at habove; linarith
    have hs := trajectory_shift hγ t
    have hge := solution_ge_subsolution hcoop hl (a := b) ⟨h, h2.le⟩ hs
      (by simp only [zero_add]; exact ⟨le_rfl, le_rfl⟩)
    set ε := A * Kb - max 0 (T.df Kb - d) * cb with hεdef
    have hε : 0 < ε := by
      simp only [hεdef]
      rcases le_total (T.df Kb - d) 0 with hd0 | hd0
      · rw [max_eq_left hd0, zero_mul, sub_zero]; exact mul_pos hA hK0
      · rw [max_eq_right hd0]; linarith
    refine not_bounded_above_of_positive_drift (fun s => hasDerivAt_snd (hs s)) hε ?_
      (fun s hs0 => hq (s + t) (by linarith))
    intro s hs0
    set x := γ (s + t)
    have hK1 : Kb ≤ clip kl kh x.1 := monotone_clip kl kh (hge s hs0).1
    have hK0' : 0 < clip kl kh x.1 := lt_of_lt_of_le hK0 hK1
    have hP : clip 0 ph b.2 ≤ clip 0 ph x.2 := monotone_clip 0 ph (hge s hs0).2
    have hcx0 : 0 < M - clip 0 ph x.2 := by linarith [(clip_mem hph0 x.2).2]
    have hdf : T.df (clip kl kh x.1) ≤ T.df Kb := T.df_anti.antitoneOn hK0 hK0' hK1
    have hprod : (T.df (clip kl kh x.1) - d) * (M - clip 0 ph x.2) ≤ max 0 (T.df Kb - d) * cb := by
      calc (T.df (clip kl kh x.1) - d) * (M - clip 0 ph x.2)
          ≤ max 0 (T.df (clip kl kh x.1) - d) * (M - clip 0 ph x.2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hcx0.le
        _ ≤ max 0 (T.df Kb - d) * (M - clip 0 ph x.2) :=
            mul_le_mul_of_nonneg_right (max_le_max_left _ (by linarith)) hcx0.le
        _ ≤ max 0 (T.df Kb - d) * cb :=
            mul_le_mul_of_nonneg_left (by simp only [cb]; linarith) (le_max_left _ _)
    change ε ≤ (v x).2
    rw [hv2]
    nlinarith [mul_le_mul_of_nonneg_left hK1 hA.le]
  -- capital is strictly decreasing, hence below `k_h`
  have hanti : StrictAntiOn (fun t => (γ t).1) (Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 0)
      (HasDerivAt.continuousOn (fun t _ => hasDerivAt_fst (hγ t)))
    intro t ht
    rw [(hasDerivAt_fst (hγ t)).deriv]
    exact hstep1 t (interior_subset ht)
  have hkh : ∀ t, 0 ≤ t → (γ t).1 ≤ kh := fun t ht =>
    (hanti.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht).trans h0
  -- step 2: `ṗ > 0`
  intro t ht
  refine ⟨hstep1 t ht, ?_⟩
  by_contra h
  push Not at h
  set b := γ t with hbdef
  have hP1 := hPb b (hq t ht)
  have hbbox : b.1 ∈ Icc kl kh := ⟨hkls.trans (hk t ht).le, hkh t ht⟩
  set cb := M - clip 0 ph b.2
  have hcb0 : 0 < cb := by simp only [cb]; linarith
  have hb0 : 0 < b.1 := hks.trans (hk t ht)
  have h2 : A * b.1 ≤ (T.df b.1 - d) * cb := by
    rw [hv2, clip_eq hbbox] at h; simp only [cb]; linarith
  have hs := trajectory_shift hγ t
  have hle := solution_le_supersolution hcoop hl (a := b) ⟨(hstep1 t ht).le, h⟩ hs
    (by simp only [zero_add]; exact ⟨le_rfl, le_rfl⟩)
  set K₁ := (γ (1 + t)).1 with hK₁def
  have hK₁b : K₁ < b.1 := hanti (mem_Ici.mpr ht) (mem_Ici.mpr (by linarith)) (by linarith)
  have hK₁0 : 0 < K₁ := hks.trans (hk (1 + t) (by linarith))
  have hdf1 : T.df b.1 < T.df K₁ := T.df_anti hK₁0 hb0 hK₁b
  set η := (T.df K₁ - d) * cb - A * K₁ with hηdef
  have hη : 0 < η := by
    simp only [hηdef]
    nlinarith [mul_lt_mul_of_pos_right hdf1 hcb0]
  -- after time `1`, `p` falls at rate at least `η`
  have hdrift : ∀ s, 1 ≤ s → (v (γ (s + t))).2 ≤ -η := by
    intro s hs1
    set x := γ (s + t)
    have hx1 : x.1 ≤ K₁ :=
      hanti.antitoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) (by linarith)
    have hxbox : x.1 ∈ Icc kl kh :=
      ⟨hkls.trans (hk (s + t) (by linarith)).le, hkh (s + t) (by linarith)⟩
    have hx0 : 0 < x.1 := hks.trans (hk (s + t) (by linarith))
    have hP : clip 0 ph x.2 ≤ clip 0 ph b.2 := monotone_clip 0 ph (hle s (by linarith)).2
    have hdf : T.df K₁ ≤ T.df x.1 := T.df_anti.antitoneOn hx0 hK₁0 hx1
    have hprod : (T.df K₁ - d) * cb ≤ (T.df x.1 - d) * (M - clip 0 ph x.2) :=
      mul_le_mul (by linarith) (by simp only [cb]; linarith) hcb0.le
        (by nlinarith [mul_lt_mul_of_pos_right hdf1 hcb0])
    rw [hv2, clip_eq hxbox]
    simp only [hηdef]
    nlinarith [mul_le_mul_of_nonneg_left hx1 hA.le]
  set s₀ := 1 + max 0 (γ (1 + t)).2 / η with hs₀def
  have hs₀ : 1 ≤ s₀ := by
    simp only [hs₀def]; linarith [div_nonneg (le_max_left 0 (γ (1 + t)).2) hη.le]
  have hp0 : ∀ s, s₀ ≤ s → (γ (s + t)).2 ≤ 0 := by
    intro s hss
    have hlin := linear_upper_bound (f := fun u => (γ (u + t)).2)
      (fun u => hasDerivAt_snd (hs u)) (show (1 : ℝ) ≤ s by linarith) (c := -η)
      (fun u hu => hdrift u hu)
    have hmul : max 0 (γ (1 + t)).2 ≤ η * (s - 1) := by
      have : max 0 (γ (1 + t)).2 / η ≤ s - 1 := by simp only [hs₀def] at hss; linarith
      rwa [div_le_iff₀ hη, mul_comm] at this
    linarith [le_max_right 0 (γ (1 + t)).2]
  have hs' := trajectory_shift hγ (s₀ + t)
  refine not_bounded_below_of_negative_drift (fun u => hasDerivAt_fst (hs' u)) one_pos ?_
    (fun u hu => (hk (u + (s₀ + t)) (by linarith)).le)
  intro u hu
  have hx2 : (γ (u + (s₀ + t))).2 ≤ 0 := by
    have := hp0 (u + s₀) (by linarith)
    rwa [add_assoc] at this
  have hb := blanchard_field_bound_fst T (d := d) (A := A) (ph := ph) (M := M) hm hkl hklh
    (γ (u + (s₀ + t)))
  rw [max_eq_left hx2] at hb
  linarith

/-- Acemoglu, **Proposition 9.10**, MS pp. 372–373 (dynamics). Let `(k*, c*)` be the steady state
(`proposition_9_10_steady_state`) and let `f'` be continuously differentiable. For every
`k(0) > 0` there are paths `k, c` with `k, c > 0` satisfying (9.43)
`k̇ = f(k) − (n − ν + δ)k − c` and (9.49) `ċ = (f'(k) − δ − ρ)c − (ρ + ν)nk` for `t ≥ 0`,
converging to `(k*, c*)`; if `k(0) < k*` both `k` and `c` are strictly increasing, if
`k(0) > k*` both are strictly decreasing. -/
theorem proposition_9_10 (T : BlanchardTechnology)
    (hdf : ∀ k, 0 < k → DifferentiableAt ℝ T.df k) (hdfc : ContinuousOn (deriv T.df) (Ioi 0))
    {ρ ν n δ : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hn : ν < n) (hδ : 0 ≤ δ) {ks cs : ℝ}
    (hks : 0 < ks) (hcs : 0 < cs) (h943s : T.f ks - (n - ν + δ) * ks - cs = 0)
    (h949s : (T.df ks - δ - ρ) * cs - (ρ + ν) * n * ks = 0) {k₀ : ℝ} (hk₀ : 0 < k₀) :
    ∃ k c : ℝ → ℝ, k 0 = k₀ ∧ (∀ t, 0 ≤ t → 0 < k t ∧ 0 < c t) ∧
      (∀ t, 0 ≤ t → HasDerivAt k (T.f (k t) - (n - ν + δ) * k t - c t) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt c ((T.df (k t) - δ - ρ) * c t - (ρ + ν) * n * k t) t) ∧
      Tendsto k atTop (𝓝 ks) ∧ Tendsto c atTop (𝓝 cs) ∧
      (k₀ < ks → StrictMonoOn k (Ici 0) ∧ StrictMonoOn c (Ici 0)) ∧
      (ks < k₀ → StrictAntiOn k (Ici 0) ∧ StrictAntiOn c (Ici 0)) := by
  set m := n - ν + δ with hmdef
  set d := δ + ρ with hddef
  set A := (ρ + ν) * n with hAdef
  have hm : 0 ≤ m := by simp only [hmdef]; linarith
  have hd : 0 ≤ d := by simp only [hddef]; linarith
  have hA : 0 < A := mul_pos (by linarith) (by linarith)
  have hF : T.f ks - m * ks = cs := by linarith
  have hN : (T.df ks - d) * cs = A * ks := by simp only [hddef, hAdef]; linarith
  have huniq : ∀ k c, 0 < k → 0 < c → T.f k - m * k - c = 0 →
      (T.df k - d) * c - A * k = 0 → k = ks ∧ c = cs := by
    intro k c hk hc h1 h2
    obtain ⟨p, _, hp⟩ := proposition_9_10_steady_state T hρ hν hn hδ
    have e1 := hp (k, c) ⟨hk, hc, h1, by simp only [hddef, hAdef] at h2; simp only; linarith⟩
    have e2 := hp (ks, cs) ⟨hks, hcs, h943s, h949s⟩
    rw [← e2] at e1
    exact ⟨congrArg Prod.fst e1, congrArg Prod.snd e1⟩
  have hds : d < T.df ks := by
    by_contra h
    push Not at h
    have : (T.df ks - d) * cs ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hcs.le
    nlinarith
  -- the true field in `(k, c)` from the clipped field on the box
  have htrue : ∀ {kl kh ph M : ℝ} {γ : ℝ → ℝ × ℝ},
      (∀ t, HasDerivAt γ (blanchard_field T m d A kl kh ph M (γ t)) t) →
      (∀ t, 0 ≤ t → (γ t).1 ∈ Icc kl kh ∧ (γ t).2 ∈ Icc 0 ph) →
      (∀ t, 0 ≤ t → HasDerivAt (fun s => (γ s).1)
        (T.f (γ t).1 - (n - ν + δ) * (γ t).1 - (M - (γ t).2)) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt (fun s => M - (γ s).2)
        ((T.df (γ t).1 - δ - ρ) * (M - (γ t).2) - (ρ + ν) * n * (γ t).1) t) := by
    intro kl kh ph M γ hγ hbox
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have h := hasDerivAt_fst (hγ t)
      rw [blanchard_field_eq T (hbox t ht).1 (hbox t ht).2] at h
      exact h
    · have h := (hasDerivAt_snd (hγ t)).const_sub M
      rw [blanchard_field_eq T (hbox t ht).1 (hbox t ht).2] at h
      convert h using 1
      simp only [hddef, hAdef]
      ring
  rcases lt_trichotomy k₀ ks with hlt | heq | hgt
  · ------------------------------------------------------------ lower branch, `k₀ < k*`
    have hFk₀ : 0 < T.f k₀ - m * k₀ := by
      have hb := blanchard_saddle_below T hA hks hcs hF hN hk₀ hlt
      have : d < T.df k₀ := (hds.trans (T.df_anti hk₀ hks hlt))
      by_contra h
      push Not at h
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ T.df k₀ - d by linarith) h]
    set Fmin := min (T.f k₀ - m * k₀) cs with hFmin
    have hFmin0 : 0 < Fmin := lt_min hFk₀ hcs
    set D := T.df k₀ + d with hDdef
    have hD : 0 < D := by simp only [hDdef]; linarith [blanchard_df_pos T hk₀]
    set cl := min Fmin (A * k₀ / (D + 1)) / 2 with hcldef
    have hAkl : 0 < A * k₀ / (D + 1) := div_pos (mul_pos hA hk₀) (by linarith)
    have hcl0 : 0 < cl := by simp only [hcldef]; exact half_pos (lt_min hFmin0 hAkl)
    have hclF : cl ≤ Fmin / 2 := by
      simp only [hcldef]; linarith [min_le_left Fmin (A * k₀ / (D + 1))]
    have hclA : cl ≤ A * k₀ / (D + 1) / 2 := by
      simp only [hcldef]; linarith [min_le_right Fmin (A * k₀ / (D + 1))]
    have hclcs : cl < cs := by linarith [min_le_right (T.f k₀ - m * k₀) cs]
    set M := cs + 1 with hMdef
    set ph := M - cl with hphdef
    have hph0 : 0 ≤ ph := by simp only [hphdef, hMdef]; linarith
    have hph : ph < M := by simp only [hphdef]; linarith
    have hpstar : M - cs < ph := by simp only [hphdef]; linarith
    have hcsM : cs < M := by simp only [hMdef]; linarith
    set v := blanchard_field T m d A k₀ ks ph M with hvdef
    obtain ⟨K, L, hl, hbound⟩ :=
      blanchard_field_boundedLip T (m := m) (d := d) (A := A) (M := M) hk₀ hlt.le hph0 hdf hdfc
    have hcoop := blanchard_field_cooperative T (m := m) (d := d) hA.le hk₀ hlt.le hph0 hph
    have hsteady := blanchard_field_steady T (A := A) (ph := ph) hF hN hlt.le le_rfl hcsM.le
      hpstar.le
    -- shooting
    have hleft : ∀ γ : ℝ → ℝ × ℝ, γ 0 = (fun q => (k₀, q)) (M - cs) →
        (∀ t, HasDerivAt γ (v (γ t)) t) → ∃ t, 0 ≤ t ∧ γ t ∈ lowerQuadrant (ks, M - cs) := by
      intro γ h0 hγ
      have hv : (v (γ 0)).2 < 0 := by
        rw [h0, hvdef, blanchard_field_eq T (x := (k₀, M - cs)) ⟨le_rfl, hlt.le⟩
          ⟨by simp only; linarith, hpstar.le⟩]
        have e : (T.df k₀ - d) * (M - cs - M) + A * k₀ = A * k₀ - (T.df k₀ - d) * cs := by ring
        change (T.df k₀ - d) * (M - cs - M) + A * k₀ < 0
        rw [e]
        have h1 := mul_lt_mul_of_pos_right (T.df_anti hk₀ hks hlt) hcs
        have h2 : A * k₀ < A * ks := mul_lt_mul_of_pos_left hlt hA
        linarith
      obtain ⟨t, ht, hmem⟩ := enters_lower_at_boundary (a := (ks, M - cs)) (hγ 0)
        (by rw [h0]; exact hlt) (by rw [h0]) hv
      exact ⟨t, ht.le, hmem⟩
    have hright : ∀ γ : ℝ → ℝ × ℝ, γ 0 = (fun q => (k₀, q)) ph →
        (∀ t, HasDerivAt γ (v (γ t)) t) → ∃ t, 0 ≤ t ∧ γ t ∈ upperQuadrant (ks, M - cs) := by
      intro γ h0 hγ
      refine blanchard_saddle_enter_upper T (ε := Fmin / 2) hA.le hk₀ hlt.le le_rfl hph0 hph
        hpstar (half_pos hFmin0) ?_ ?_ hl hγ (by rw [h0]; exact hlt.le) (by rw [h0])
      · intro k hk
        have hmin := (blanchard_F_concaveOn T m).min_le_of_mem_Icc (show k₀ ∈ Ioi 0 from hk₀)
          (show ks ∈ Ioi 0 from hks) hk
        simp only [hF] at hmin
        linarith
      · intro k hk
        have hk0 : 0 < k := lt_of_lt_of_le hk₀ hk.1
        have hdfk : T.df k ≤ T.df k₀ := T.df_anti.antitoneOn hk₀ hk0 hk.1
        have hdfk0 := blanchard_df_pos T hk0
        have hMp : M - ph = cl := by linarith
        rw [hMp]
        have h1 : (T.df k - d) * cl ≤ D * cl := mul_le_mul_of_nonneg_right (by linarith) hcl0.le
        have h2 : D * cl ≤ D * (A * k₀ / (D + 1) / 2) := mul_le_mul_of_nonneg_left hclA hD.le
        have h3 : D * (A * k₀ / (D + 1) / 2) < A * k₀ := by
          rw [show D * (A * k₀ / (D + 1) / 2) = A * k₀ * (D / (2 * (D + 1))) by field_simp]
          apply mul_lt_of_lt_one_right (mul_pos hA hk₀)
          rw [div_lt_one (by linarith)]; linarith
        nlinarith [mul_le_mul_of_nonneg_left hk.1 hA.le]
    obtain ⟨q, hq, γ, h0, hγ, havoid⟩ := exists_solution_avoiding_quadrants hcoop hl hbound
      hsteady (fun q => (k₀, q)) (continuous_const.prodMk continuous_id) hpstar.le hleft hright
    have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
    have hne : γ 0 ≠ (ks, M - cs) := by
      intro h; have := congrArg Prod.fst h; rw [h0] at this; simp only at this; linarith
    have hkne := avoids_first_ne hl hsteady
      (blanchard_field_axis T hF hlt.le le_rfl hcsM hpstar) hγ hne havoid
    have hk : ∀ t, 0 ≤ t → (γ t).1 < ks :=
      first_stays_below hγc (by rw [h0]; exact hlt) hkne
    have hqs : ∀ t, 0 ≤ t → M - cs ≤ (γ t).2 := by
      intro t ht
      by_contra h
      exact havoid t ht (Or.inl ⟨hk t ht, lt_of_not_ge h⟩)
    have hvel := blanchard_saddle_lower_velocity T hA hks hcs hF hN hk₀ hlt le_rfl hph0 hph
      hpstar hl hγ hk havoid
    obtain ⟨hmono, hanti⟩ := lower_branch_monotone hγ hvel
    have hbox : ∀ t, 0 ≤ t → (γ t).1 ∈ Icc k₀ ks ∧ (γ t).2 ∈ Icc 0 ph := by
      intro t ht
      have h1 := hmono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
      have h2 := hanti.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
      rw [h0] at h1 h2
      exact ⟨⟨h1, (hk t ht).le⟩, ⟨by linarith [hqs t ht], h2.trans hq.2⟩⟩
    obtain ⟨b, hlim, hvb, hb1, hb2⟩ := lower_branch_limit (a := (ks, M - cs)) hl.continuous hγ
      (fun t ht => (hk t ht).le) hqs hmono.monotoneOn hanti.antitoneOn
    have hbeq : b = (ks, M - cs) := by
      rw [h0] at hb1 hb2
      exact blanchard_field_equilibrium T huniq hk₀ hph ⟨hb1.1, hb1.2⟩
        ⟨by linarith [hb2.1], hb2.2.trans hq.2⟩ hvb
    rw [hbeq] at hlim
    obtain ⟨hdk, hdc⟩ := htrue hγ hbox
    refine ⟨fun s => (γ s).1, fun s => M - (γ s).2, by change (γ 0).1 = k₀; rw [h0],
      fun t ht => ⟨?_, ?_⟩, hdk,
      hdc, ?_, ?_, fun _ => ⟨hmono, ?_⟩, fun h => absurd h (not_lt.mpr hlt.le)⟩
    · exact lt_of_lt_of_le hk₀ (hbox t ht).1.1
    · simp only; linarith [(hbox t ht).2.2]
    · exact (continuous_fst.tendsto _).comp hlim
    · have := ((continuous_snd.tendsto _).comp hlim).const_sub M
      simpa using this
    · intro x hx y hy hxy
      simp only
      linarith [hanti hx hy hxy]
  · ------------------------------------------------------------ at the steady state
    refine ⟨fun _ => ks, fun _ => cs, heq.symm, fun _ _ => ⟨hks, hcs⟩, fun t _ => ?_,
      fun t _ => ?_, tendsto_const_nhds, tendsto_const_nhds, fun h => absurd heq h.ne,
      fun h => absurd heq.symm h.ne⟩
    · convert hasDerivAt_const t ks using 1
    · convert hasDerivAt_const t cs using 1
  · ------------------------------------------------------------ upper branch, `k₀ > k*`
    set D := T.df ks + d with hDdef
    have hD : 0 < D := by simp only [hDdef]; linarith [blanchard_df_pos T hks]
    have hfkh : 0 < T.f k₀ := by
      have := T.df_lt_avg k₀ hk₀
      have h2 := blanchard_df_pos T hk₀
      have : 0 < T.f k₀ / k₀ := h2.trans this
      exact (div_pos_iff_of_pos_right hk₀).mp this
    set E := k₀ - ks with hEdef
    have hE0 : 0 < E := by simp only [hEdef]; linarith
    set C₀ := D * T.f k₀ + A * k₀ with hC₀
    have hC₀0 : 0 < C₀ := by
      simp only [hC₀]; exact add_pos (mul_pos hD hfkh) (mul_pos hA hk₀)
    set G := 1 + 2 * cs + 4 * E * D + 4 * E * C₀ with hGdef
    have hED := mul_pos hE0 hD
    have hEC := mul_pos hE0 hC₀0
    have hG1 : 1 ≤ G := by simp only [hGdef]; linarith
    set M := T.f k₀ + G with hMdef
    set ph := M - cs / 2 with hphdef
    have hcsM : cs < M := by simp only [hMdef, hGdef]; linarith
    have hph0 : 0 ≤ ph := by simp only [hphdef]; linarith
    have hph : ph < M := by simp only [hphdef]; linarith
    have hpstar : M - cs < ph := by simp only [hphdef]; linarith
    set v := blanchard_field T m d A ks k₀ ph M with hvdef
    obtain ⟨K, L, hl, hbound⟩ :=
      blanchard_field_boundedLip T (m := m) (d := d) (A := A) (M := M) hks hgt.le hph0 hdf hdfc
    have hcoop := blanchard_field_cooperative T (m := m) (d := d) hA.le hks hgt.le hph0 hph
    have hsteady := blanchard_field_steady T (A := A) (ph := ph) hF hN le_rfl hgt.le hcsM.le
      hpstar.le
    have hleft : ∀ γ : ℝ → ℝ × ℝ, γ 0 = (fun q => (k₀, q)) 0 →
        (∀ t, HasDerivAt γ (v (γ t)) t) → ∃ t, 0 ≤ t ∧ γ t ∈ lowerQuadrant (ks, M - cs) := by
      intro γ h0 hγ
      have hGM : M - T.f k₀ = G := by simp only [hMdef]; ring
      refine blanchard_saddle_enter_lower T hA.le hd hm hks hgt.le hph0 hph (by linarith)
        (by rw [hGM]; simp only [hMdef]; linarith)
        (by have := mul_pos hD (show 0 < M by linarith); have := mul_pos hA hk₀; linarith) hγ ?_
        (by rw [h0])
      rw [hGM, h0]
      simp only
      have hB : (T.df ks + d) * M + A * k₀ = D * G + C₀ := by
        simp only [hDdef, hMdef, hC₀]; ring
      rw [hB]
      have h1 : 4 * E * D + 1 + 4 * E * C₀ ≤ G := by simp only [hGdef]; linarith
      have h2 : G * (4 * E * D + 1 + 4 * E * C₀) ≤ G * G :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have h3 : 1 + 4 * E * C₀ ≤ G * (1 + 4 * E * C₀) := le_mul_of_one_le_left (by linarith) hG1
      have e1 : 4 * (D * G + C₀) * E = G * (4 * E * D) + 4 * E * C₀ := by ring
      have e2 : G * (4 * E * D + 1 + 4 * E * C₀) = G * (4 * E * D) + G * (1 + 4 * E * C₀) := by
        ring
      rw [sq, e1]
      linarith
    have hright : ∀ γ : ℝ → ℝ × ℝ, γ 0 = (fun q => (k₀, q)) (M - cs) →
        (∀ t, HasDerivAt γ (v (γ t)) t) → ∃ t, 0 ≤ t ∧ γ t ∈ upperQuadrant (ks, M - cs) := by
      intro γ h0 hγ
      have hv : 0 < (v (γ 0)).2 := by
        rw [h0, hvdef, blanchard_field_eq T (x := (k₀, M - cs)) ⟨hgt.le, le_rfl⟩
          ⟨by simp only; linarith, hpstar.le⟩]
        have e : (T.df k₀ - d) * (M - cs - M) + A * k₀ = A * k₀ - (T.df k₀ - d) * cs := by ring
        change 0 < (T.df k₀ - d) * (M - cs - M) + A * k₀
        rw [e]
        have h1 := mul_lt_mul_of_pos_right (T.df_anti hks hk₀ hgt) hcs
        have h2 : A * ks < A * k₀ := mul_lt_mul_of_pos_left hgt hA
        linarith
      obtain ⟨t, ht, hmem⟩ := enters_upper_at_boundary (a := (ks, M - cs)) (hγ 0)
        (by rw [h0]; exact hgt) (by rw [h0]) hv
      exact ⟨t, ht.le, hmem⟩
    obtain ⟨q, hq, γ, h0, hγ, havoid⟩ := exists_solution_avoiding_quadrants hcoop hl hbound
      hsteady (fun q => (k₀, q)) (continuous_const.prodMk continuous_id) (by linarith) hleft
      hright
    have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
    have hne : γ 0 ≠ (ks, M - cs) := by
      intro h; have := congrArg Prod.fst h; rw [h0] at this; simp only at this; linarith
    have hkne := avoids_first_ne hl hsteady
      (blanchard_field_axis T hF le_rfl hgt.le hcsM hpstar) hγ hne havoid
    have hk : ∀ t, 0 ≤ t → ks < (γ t).1 :=
      first_stays_above hγc (by rw [h0]; exact hgt) hkne
    have hqs : ∀ t, 0 ≤ t → (γ t).2 ≤ M - cs := by
      intro t ht
      by_contra h
      exact havoid t ht (Or.inr ⟨hk t ht, lt_of_not_ge h⟩)
    have hM1 : T.f k₀ - M ≤ -1 := by simp only [hMdef]; linarith
    have hvel := blanchard_saddle_upper_velocity T hA hm hks hcs hF hN hks le_rfl hgt hph0 hph
      hcsM hpstar hM1 hl hγ hk (by rw [h0]) havoid
    obtain ⟨hanti, hmono⟩ := upper_branch_monotone hγ hvel
    have hbox : ∀ t, 0 ≤ t → (γ t).1 ∈ Icc ks k₀ ∧ (γ t).2 ∈ Icc 0 ph := by
      intro t ht
      have h1 := hanti.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
      have h2 := hmono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
      rw [h0] at h1 h2
      exact ⟨⟨(hk t ht).le, h1⟩, ⟨hq.1.trans h2, (hqs t ht).trans hpstar.le⟩⟩
    obtain ⟨b, hlim, hvb, hb1, hb2⟩ := upper_branch_limit (a := (ks, M - cs)) hl.continuous hγ
      (fun t ht => (hk t ht).le) hqs hanti.antitoneOn hmono.monotoneOn
    have hbeq : b = (ks, M - cs) := by
      rw [h0] at hb1 hb2
      exact blanchard_field_equilibrium T huniq hks hph ⟨hb1.1, hb1.2⟩
        ⟨hq.1.trans hb2.1, hb2.2.trans hpstar.le⟩ hvb
    rw [hbeq] at hlim
    obtain ⟨hdk, hdc⟩ := htrue hγ hbox
    refine ⟨fun s => (γ s).1, fun s => M - (γ s).2, by change (γ 0).1 = k₀; rw [h0],
      fun t ht => ⟨?_, ?_⟩, hdk,
      hdc, ?_, ?_, fun h => absurd h (not_lt.mpr hgt.le), fun _ => ⟨hanti, ?_⟩⟩
    · exact hks.trans (hk t ht)
    · simp only; linarith [hqs t ht]
    · exact (continuous_fst.tendsto _).comp hlim
    · have := ((continuous_snd.tendsto _).comp hlim).const_sub M
      simpa using this
    · intro x hx y hy hxy
      simp only
      linarith [hmono hx hy hxy]

/-- Acemoglu, Exercise 9.25, MS p. 380 (global saddle-path stability with labour-augmenting
progress at rate `g`): per effective worker the system is (9.43), (9.49) with `δ + g` in place
of `δ` (`exercise_9_25_euler`), so `proposition_9_10` applies whenever `δ + g ≥ 0`. -/
theorem exercise_9_25_saddle (T : BlanchardTechnology)
    (hdf : ∀ k, 0 < k → DifferentiableAt ℝ T.df k) (hdfc : ContinuousOn (deriv T.df) (Ioi 0))
    {ρ ν n δ g : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hn : ν < n) (hδg : 0 ≤ δ + g) {ks cs : ℝ}
    (hks : 0 < ks) (hcs : 0 < cs) (h943s : T.f ks - (n - ν + (δ + g)) * ks - cs = 0)
    (h949s : (T.df ks - (δ + g) - ρ) * cs - (ρ + ν) * n * ks = 0) {k₀ : ℝ} (hk₀ : 0 < k₀) :
    ∃ k c : ℝ → ℝ, k 0 = k₀ ∧ (∀ t, 0 ≤ t → 0 < k t ∧ 0 < c t) ∧
      (∀ t, 0 ≤ t → HasDerivAt k (T.f (k t) - (n - ν + (δ + g)) * k t - c t) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt c ((T.df (k t) - (δ + g) - ρ) * c t - (ρ + ν) * n * k t) t) ∧
      Tendsto k atTop (𝓝 ks) ∧ Tendsto c atTop (𝓝 cs) ∧
      (k₀ < ks → StrictMonoOn k (Ici 0) ∧ StrictMonoOn c (Ici 0)) ∧
      (ks < k₀ → StrictAntiOn k (Ici 0) ∧ StrictAntiOn c (Ici 0)) :=
  proposition_9_10 T hdf hdfc hρ hν hn hδg hks hcs h943s h949s hk₀

/-- The square-root technology has a continuously differentiable `f'` (hypotheses of
`proposition_9_10`). -/
theorem blanchard_sqrt_smooth :
    (∀ k, 0 < k → DifferentiableAt ℝ blanchard_sqrtTechnology.df k) ∧
      ContinuousOn (deriv blanchard_sqrtTechnology.df) (Ioi 0) := by
  have hd : ∀ k, 0 < k → HasDerivAt blanchard_sqrtTechnology.df
      (-(2 * (1 / (2 * Real.sqrt k))) / (2 * Real.sqrt k) ^ 2) k := by
    intro k hk
    have hs : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
    have h := ((Real.hasDerivAt_sqrt hk.ne').const_mul 2).inv (by positivity)
    have e : blanchard_sqrtTechnology.df = fun y => (2 * Real.sqrt y)⁻¹ := by
      funext y; simp [blanchard_sqrtTechnology]
    rw [e]
    exact h
  refine ⟨fun k hk => (hd k hk).differentiableAt, ?_⟩
  have hc : ContinuousOn (fun k : ℝ => -(2 * (1 / (2 * Real.sqrt k))) / (2 * Real.sqrt k) ^ 2)
      (Ioi 0) := by
    have hs : ContinuousOn (fun k : ℝ => 2 * Real.sqrt k) (Ioi 0) :=
      (continuous_const.mul Real.continuous_sqrt).continuousOn
    have hne : ∀ k ∈ Ioi (0 : ℝ), 2 * Real.sqrt k ≠ 0 :=
      fun k hk => (mul_pos two_pos (Real.sqrt_pos.mpr hk)).ne'
    exact ((continuousOn_const.mul (continuousOn_const.div hs hne)).neg).div (hs.pow 2)
      fun k hk => pow_ne_zero 2 (hne k hk)
  exact hc.congr fun k hk => (hd k hk).deriv

/-- Non-vacuity of `proposition_9_10`: in the square-root economy (`ρ = ν = 1/100`, `n = 1/20`,
`δ = 1/10`, steady state `(625/36, 125/72)`) every `k(0) > 0` has a convergent monotone path. -/
theorem proposition_9_10_instance {k₀ : ℝ} (hk₀ : 0 < k₀) :
    ∃ k c : ℝ → ℝ, k 0 = k₀ ∧ (∀ t, 0 ≤ t → 0 < k t ∧ 0 < c t) ∧
      (∀ t, 0 ≤ t → HasDerivAt k (blanchard_sqrtTechnology.f (k t) -
        (1 / 20 - 1 / 100 + 1 / 10) * k t - c t) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt c ((blanchard_sqrtTechnology.df (k t) - 1 / 10 - 1 / 100) * c t -
        (1 / 100 + 1 / 100) * (1 / 20) * k t) t) ∧
      Tendsto k atTop (𝓝 (625 / 36)) ∧ Tendsto c atTop (𝓝 (125 / 72)) ∧
      (k₀ < 625 / 36 → StrictMonoOn k (Ici 0) ∧ StrictMonoOn c (Ici 0)) ∧
      (625 / 36 < k₀ → StrictAntiOn k (Ici 0) ∧ StrictAntiOn c (Ici 0)) := by
  obtain ⟨h1, h2, _, _⟩ := blanchard_sqrt_steady_state
  exact proposition_9_10 blanchard_sqrtTechnology blanchard_sqrt_smooth.1 blanchard_sqrt_smooth.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 hk₀

end SaddlePath

end Acemoglu.OverlappingGenerations
