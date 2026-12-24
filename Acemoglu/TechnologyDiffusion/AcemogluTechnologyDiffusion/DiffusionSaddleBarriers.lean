/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluTechnologyDiffusion.SaddleODETools

/-! # Global saddle path of the diffusion Ramsey system: truncation, barriers, persistence

Acemoglu, *Introduction to Modern Economic Growth*, Proposition 18.3, MS pp. 709–710.

With `μ(t) = gⱼ(t) − g → 0`, `m = n + g + δ`, `r = ρ + δ + θg` and `q = ln c` the normalised
system is `k̇ = f(k) − e^q − (m + μ(t))k`, `q̇ = (f'(k) − r)/θ − μ(t)`. This module contains

* `gspField`: the system with `k` clamped to `[a, b]` inside `f, f'` and `q` capped at `Q` inside
  the exponential, and `gspField_lipschitz` (globally Lipschitz);
* `gsp_low_curve`, `gsp_up_curve`: two moving barriers `κ(t) = x₀e^{h(t)}` with
  `γ = f(κ) − (m + μ)κ − κ̇`, one near `k = 0` (consumption `γ` grows more slowly than the Euler
  equation requires) and one slightly above `k*` (faster);
* `gsp_low_persist`, `gsp_up_persist`: below the low barrier with `c > γ`, or above the upper
  barrier with `c < γ`, a path stays there for ever; `gsp_low_cross`: a path that crosses the low
  barrier does so with `c > γ`;
* `gsp_over`: too low consumption leads above the upper barrier; `gsp_under`: too high consumption
  leads below the low one.
-/

namespace Acemoglu.TechnologyDiffusion

open Set Filter Topology
open RamseyCassKoopmans
open scoped NNReal

section DiffusionSaddleBarriers

/-- Clamp of `k` to `[a, b]`. -/
noncomputable def gspClamp (a b k : ℝ) : ℝ := max a (min b k)

/-- The normalised diffusion Ramsey system in `(k, ln c)`, truncated: `k` is clamped to `[a, b]`
inside `f, f'`, and `ln c` is capped at `Q` inside the exponential. -/
noncomputable def gspField (f : ℝ → ℝ) (θ m r a b Q : ℝ) (μ : ℝ → ℝ) (x : ℝ × ℝ) (t : ℝ) :
    ℝ × ℝ :=
  (f (gspClamp a b x.1) - Real.exp (min x.2 Q) - (m + μ t) * x.1,
    (deriv f (gspClamp a b x.1) - r) / θ - μ t)

theorem gspClamp_ge (a b k : ℝ) : a ≤ gspClamp a b k := le_max_left _ _

theorem gspClamp_le {a b : ℝ} (hab : a ≤ b) (k : ℝ) : gspClamp a b k ≤ b :=
  max_le hab (min_le_left _ _)

theorem gspClamp_of_mem {a b k : ℝ} (h1 : a ≤ k) (h2 : k ≤ b) : gspClamp a b k = k := by
  unfold gspClamp; rw [min_eq_right h2, max_eq_right h1]

theorem gspClamp_abs_sub_le (a b x y : ℝ) : |gspClamp a b x - gspClamp a b y| ≤ |x - y| := by
  have := ((LipschitzWith.id.const_min b).const_max a).dist_le_mul x y
  simpa [Real.dist_eq, gspClamp] using this

theorem gsp_lip_of_deriv {φ φ' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s) {L : ℝ}
    (hd : ∀ x ∈ s, HasDerivAt φ (φ' x) x) (hL : ∀ x ∈ s, |φ' x| ≤ L) {x y : ℝ} (hx : x ∈ s)
    (hy : y ∈ s) : |φ x - φ y| ≤ L * |x - y| :=
  hs.norm_image_sub_le_of_norm_hasDerivWithin_le (fun z hz => (hd z hz).hasDerivWithinAt) hL hy hx

/-- The truncated field is Lipschitz in the state, uniformly in time. -/
theorem gspField_lipschitz {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {θ r a b Q B : ℝ} (hθ : 0 < θ) (ha : 0 < a) (hab : a ≤ b) {μ : ℝ → ℝ}
    (hB : ∀ t, |μ t| ≤ B) :
    ∃ K : ℝ≥0, ∀ t, LipschitzWith K fun x => gspField f θ m r a b Q μ x t := by
  have hsub : Icc a b ⊆ Ioi 0 := fun x hx => ha.trans_le hx.1
  obtain ⟨L1, hL1⟩ := isCompact_Icc.exists_bound_of_continuousOn (P.f_prime_cont.mono hsub)
  obtain ⟨L2, hL2⟩ := isCompact_Icc.exists_bound_of_continuousOn (P.f_second_cont.mono hsub)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hL10 : 0 ≤ L1 := (norm_nonneg _).trans (hL1 a ⟨le_rfl, hab⟩)
  have hL20 : 0 ≤ L2 := (norm_nonneg _).trans (hL2 a ⟨le_rfl, hab⟩)
  have hcl : ∀ x, gspClamp a b x ∈ Icc a b := fun x => ⟨gspClamp_ge _ _ _, gspClamp_le hab _⟩
  have h1 : ∀ x y, |f (gspClamp a b x) - f (gspClamp a b y)| ≤ L1 * |x - y| := fun x y =>
    (gsp_lip_of_deriv (convex_Icc a b) (fun z hz => (P.f_diff z (hsub hz)).hasDerivAt) hL1
      (hcl x) (hcl y)).trans (mul_le_mul_of_nonneg_left (gspClamp_abs_sub_le a b x y) hL10)
  have h2 : ∀ x y, |deriv f (gspClamp a b x) - deriv f (gspClamp a b y)| ≤ L2 * |x - y| :=
    fun x y =>
    (gsp_lip_of_deriv (convex_Icc a b) (fun z hz => (P.f_second z (hsub hz)).hasDerivAt) hL2
      (hcl x) (hcl y)).trans (mul_le_mul_of_nonneg_left (gspClamp_abs_sub_le a b x y) hL20)
  have h3 : ∀ x y, |Real.exp (min x Q) - Real.exp (min y Q)| ≤ Real.exp Q * |x - y| :=
    fun x y => by
    have a1 := gsp_lip_of_deriv (convex_Iic Q) (L := Real.exp Q)
      (fun z _ => Real.hasDerivAt_exp z)
      (fun z hz => by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 hz)
      (mem_Iic.2 (min_le_right x Q)) (mem_Iic.2 (min_le_right y Q))
    refine a1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    have := (LipschitzWith.id.min_const Q).dist_le_mul x y
    simpa [Real.dist_eq] using this
  refine ⟨Real.toNNReal (L1 + Real.exp Q + (|m| + B) + L2 / θ), fun t => ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hx1 : |x.1 - y.1| ≤ dist x y := by rw [← Real.dist_eq]; exact le_max_left _ _
  have hx2 : |x.2 - y.2| ≤ dist x y := by rw [← Real.dist_eq]; exact le_max_right _ _
  have hD : 0 ≤ dist x y := dist_nonneg
  have hE := Real.exp_pos Q
  have hθ2 : 0 ≤ L2 / θ := by positivity
  rw [Real.coe_toNNReal _ (by positivity)]
  refine max_le ?_ ?_
  · rw [Real.dist_eq]
    simp only [gspField]
    have hmμ : |m + μ t| ≤ |m| + B := (abs_add_le _ _).trans (by linarith [hB t])
    have e : f (gspClamp a b x.1) - Real.exp (min x.2 Q) - (m + μ t) * x.1 -
        (f (gspClamp a b y.1) - Real.exp (min y.2 Q) - (m + μ t) * y.1) =
        (f (gspClamp a b x.1) - f (gspClamp a b y.1)) -
          (Real.exp (min x.2 Q) - Real.exp (min y.2 Q)) - (m + μ t) * (x.1 - y.1) := by ring
    rw [e]
    have a1 := (h1 x.1 y.1).trans (mul_le_mul_of_nonneg_left hx1 hL10)
    have a2 := (h3 x.2 y.2).trans (mul_le_mul_of_nonneg_left hx2 hE.le)
    have a3 : |(m + μ t) * (x.1 - y.1)| ≤ (|m| + B) * dist x y := by
      rw [abs_mul]; exact mul_le_mul hmμ hx1 (abs_nonneg _) (by positivity)
    have a4 := mul_nonneg hθ2 hD
    calc _ ≤ |f (gspClamp a b x.1) - f (gspClamp a b y.1)| +
          |Real.exp (min x.2 Q) - Real.exp (min y.2 Q)| + |(m + μ t) * (x.1 - y.1)| :=
          (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
      _ ≤ _ := by linarith
  · rw [Real.dist_eq]
    simp only [gspField]
    have e : (deriv f (gspClamp a b x.1) - r) / θ - μ t -
        ((deriv f (gspClamp a b y.1) - r) / θ - μ t) =
        (deriv f (gspClamp a b x.1) - deriv f (gspClamp a b y.1)) / θ := by ring
    rw [e, abs_div, abs_of_pos hθ]
    have a1 := (h2 x.1 y.1).trans (mul_le_mul_of_nonneg_left hx1 hL20)
    have a2 : |deriv f (gspClamp a b x.1) - deriv f (gspClamp a b y.1)| / θ ≤
        L2 / θ * dist x y := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right a1 hθ.le
    have a3 : 0 ≤ (L1 + Real.exp Q + (|m| + B)) * dist x y := by positivity
    linarith

theorem gspField_continuous (f : ℝ → ℝ) (θ m r a b Q : ℝ) {μ : ℝ → ℝ} (hμ : Continuous μ)
    (x : ℝ × ℝ) : Continuous (gspField f θ m r a b Q μ x) := by
  unfold gspField; fun_prop

/-! ### Concavity facts -/

theorem gsp_deriv_anti {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m) :
    StrictAntiOn (deriv f) (Ioi 0) :=
  (P.f_conc.subset Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv P.f_diff

theorem gsp_deriv_anti_le {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) : deriv f y ≤ deriv f x :=
  (gsp_deriv_anti P).antitoneOn (mem_Ioi.2 hx) (mem_Ioi.2 (hx.trans_le hxy)) hxy

theorem gsp_f_mono {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) : f x ≤ f y := by
  have : MonotoneOn f (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun z hz => (P.f_diff z hz).continuousAt.continuousWithinAt)
      (fun z hz => ?_) fun z hz => ?_
    · rw [interior_Ioi] at hz; exact (P.f_diff z hz).differentiableWithinAt
    · rw [interior_Ioi] at hz; exact (P.f_prime_pos z hz).le
  exact this (mem_Ioi.2 hx) (mem_Ioi.2 (hx.trans_le hxy)) hxy

theorem gsp_tangent {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m) {k : ℝ} (hk : 0 < k) :
    deriv f k * k ≤ f k := by
  have := P.f_conc.concaveOn.deriv_le_slope (x := 0) (y := k) (mem_Ici.2 le_rfl)
    (mem_Ici.2 hk.le) hk (P.f_diff k hk)
  rwa [slope_def_field, P.f_zero, sub_zero, sub_zero, le_div_iff₀ hk] at this

theorem gsp_f_pos {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m) {k : ℝ} (hk : 0 < k) :
    0 < f k :=
  (mul_pos (P.f_prime_pos k hk) hk).trans_le (gsp_tangent P hk)

theorem gsp_chord {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m) {y K : ℝ} (hy : 0 < y)
    (hyK : y ≤ K) : y / K * f K ≤ f y := by
  have hK : 0 < K := hy.trans_le hyK
  have h1 : y / K ≤ 1 := (div_le_one hK).2 hyK
  have := P.f_conc.concaveOn.2 (mem_Ici.2 le_rfl : (0 : ℝ) ∈ Ici 0) (mem_Ici.2 hK.le)
    (sub_nonneg.2 h1) (by positivity : 0 ≤ y / K) (by ring)
  simpa [P.f_zero, div_mul_cancel₀ y hK.ne'] using this

/-! ### Barrier curves -/

/-- The derivatives along `κ = x₀e^h`, `ḣ = ν − μ`, and `γ = f(κ) − (m + ν)κ`. -/
theorem gsp_curve_deriv {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {μ h ν ν' : ℝ → ℝ} (hh : ∀ t, HasDerivAt h (ν t - μ t) t) (hν : ∀ t, HasDerivAt ν (ν' t) t)
    {x₀ : ℝ} (hx₀ : 0 < x₀) (t : ℝ) :
    HasDerivAt (fun s => x₀ * Real.exp (h s)) ((ν t - μ t) * (x₀ * Real.exp (h t))) t ∧
    HasDerivAt (fun s => f (x₀ * Real.exp (h s)) - (m + ν s) * (x₀ * Real.exp (h s)))
      (deriv f (x₀ * Real.exp (h t)) * ((ν t - μ t) * (x₀ * Real.exp (h t))) -
        (ν' t * (x₀ * Real.exp (h t)) +
          (m + ν t) * ((ν t - μ t) * (x₀ * Real.exp (h t))))) t := by
  have h1 : HasDerivAt (fun s => x₀ * Real.exp (h s)) ((ν t - μ t) * (x₀ * Real.exp (h t))) t :=
    ((hh t).exp.const_mul x₀).congr_deriv (by ring)
  refine ⟨h1, ?_⟩
  exact ((P.f_diff _ (mul_pos hx₀ (Real.exp_pos (h t)))).hasDerivAt.comp t h1).sub
    (((hν t).const_add m).mul h1)

/-- Near `k = 0` the marginal product is so high that `γ = f(κ) − (m + ν)κ` is positive and grows
more slowly than the Euler equation requires. -/
theorem gsp_low_curve {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m) {θ B : ℝ} (r : ℝ)
    (hθ : 0 < θ) (hB : 0 ≤ B) :
    ∃ κ₀, 0 < κ₀ ∧ ∀ κ, 0 < κ → κ ≤ κ₀ → ∀ μ ν ν' : ℝ, |μ| ≤ B → |ν| ≤ B → |ν'| ≤ 2 * B →
      0 < f κ - (m + ν) * κ ∧
      deriv f κ * ((ν - μ) * κ) - (ν' * κ + (m + ν) * ((ν - μ) * κ)) <
        (f κ - (m + ν) * κ) * ((deriv f κ - r) / θ - μ) := by
  have hm := P.m_pos
  obtain ⟨κ₀, hκ₀, hκ⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1
    (P.f_inada0.eventually (eventually_ge_atTop (max (2 * (m + B) + 1) (r + θ * (11 * B + 1)))))
  refine ⟨κ₀, hκ₀, fun κ h0 h1 μ ν ν' hμ hν hν' => ?_⟩
  have hp := hκ ⟨h0, h1⟩
  simp only [mem_ofPred_eq, max_le_iff] at hp
  obtain ⟨hp1, hp2⟩ := hp
  have hD := gsp_tangent P h0
  set p := deriv f κ
  set D := f κ
  obtain ⟨hμ1, hμ2⟩ := abs_le.1 hμ
  obtain ⟨hν1, hν2⟩ := abs_le.1 hν
  obtain ⟨hν3, hν4⟩ := abs_le.1 hν'
  have hpκ : (2 * (m + B) + 1) * κ ≤ D := (mul_le_mul_of_nonneg_right hp1 h0.le).trans hD
  have hγ : D / 2 ≤ D - (m + ν) * κ := by
    have : (m + ν) * κ ≤ (m + B) * κ := mul_le_mul_of_nonneg_right (by linarith) h0.le
    nlinarith
  have hDpos : 0 < D := gsp_f_pos P h0
  refine ⟨by linarith, ?_⟩
  have hBκ : 0 ≤ B * κ := by positivity
  have t1 : p * ((ν - μ) * κ) ≤ 2 * B * D := by
    have : p * κ * (ν - μ) ≤ p * κ * (2 * B) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_pos (P.f_prime_pos κ h0) h0).le
    nlinarith
  have t2 : -(ν' * κ) ≤ 2 * B * D := by
    have a1 : -(ν' * κ) ≤ 2 * (B * κ) := by nlinarith
    have a2 : κ ≤ D := by nlinarith [mul_nonneg (add_nonneg hm.le hB) h0.le]
    nlinarith
  have t3 : -((m + ν) * ((ν - μ) * κ)) ≤ B * D := by
    have a0 : |(m + ν) * (ν - μ)| ≤ (m + B) * (2 * B) := by
      rw [abs_mul]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
    have a1 : -((m + ν) * ((ν - μ) * κ)) ≤ (m + B) * (2 * B) * κ := by
      nlinarith [neg_abs_le ((m + ν) * (ν - μ))]
    have a2 : 2 * (m + B) * κ ≤ D := by nlinarith
    nlinarith
  have hrate : 10 * B < (p - r) / θ - μ := by
    have : 11 * B + 1 ≤ (p - r) / θ := by rw [le_div_iff₀ hθ]; linarith
    linarith
  have hfin : D / 2 * (10 * B) < (D - (m + ν) * κ) * ((p - r) / θ - μ) :=
    mul_lt_mul' hγ hrate (by positivity) (by linarith)
  linarith

/-- Slightly above `k*` a moving barrier whose consumption eventually grows faster than the Euler
equation requires, together with the bounds used later. -/
theorem gsp_up_curve {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m) {θ : ℝ}
    (hθ : 0 < θ) {μ h ν ν' : ℝ → ℝ} (hμ : Tendsto μ atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 0))
    (hν : Tendsto ν atTop (𝓝 0)) (hν' : Tendsto ν' atTop (𝓝 0)) :
    ∃ K₁ K₂ Γ m₂ T : ℝ, 0 < K₁ ∧ 0 < Γ ∧ m₂ * K₂ < f K₂ ∧ 0 < K₂ ∧ 0 ≤ T ∧ ∀ t, T ≤ t →
      0 < m + μ t ∧ m + μ t < m₂ ∧ K₁ * Real.exp (h t) < K₂ ∧
      Γ < f (K₁ * Real.exp (h t)) - (m + ν t) * (K₁ * Real.exp (h t)) ∧
      (f (K₁ * Real.exp (h t)) - (m + ν t) * (K₁ * Real.exp (h t))) *
          ((deriv f (K₁ * Real.exp (h t)) - (d + m)) / θ - μ t) <
        deriv f (K₁ * Real.exp (h t)) * ((ν t - μ t) * (K₁ * Real.exp (h t))) -
          (ν' t * (K₁ * Real.exp (h t)) +
            (m + ν t) * ((ν t - μ t) * (K₁ * Real.exp (h t)))) := by
  obtain ⟨hks, hks'⟩ := cassSteady_spec P
  set ks := cassSteady P
  have hcs : 0 < f ks - m * ks := cassSteadyConsumption_pos P
  have hcont : ContinuousAt (fun k => f k - m * k) ks :=
    (P.f_diff ks hks).continuousAt.sub (continuousAt_const.mul continuousAt_id)
  obtain ⟨K₂, hK₂c, hK₂⟩ := (((hcont.eventually (lt_mem_nhds hcs)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi ks ∈ 𝓝[>] ks)).exists
  have hK₂' : ks < K₂ := hK₂
  have hK₂0 : 0 < K₂ := hks.trans hK₂'
  set K₁ := (ks + K₂) / 2
  have hK₁ : ks < K₁ := by simp only [K₁]; linarith
  have hK₁2 : K₁ < K₂ := by simp only [K₁]; linarith
  have hK₁0 : 0 < K₁ := hks.trans hK₁
  have hΓ : 0 < f K₁ - m * K₁ := by
    have h1 := gsp_chord P hK₁0 hK₁2.le
    have h2 : m * K₁ < K₁ / K₂ * f K₂ := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hK₂0]; nlinarith
    linarith
  have hd1 : deriv f K₁ < d + m := by
    rw [← hks']; exact gsp_deriv_anti P (mem_Ioi.2 hks) (mem_Ioi.2 hK₁0) hK₁
  -- limits along the curve
  have hκ : Tendsto (fun t => K₁ * Real.exp (h t)) atTop (𝓝 K₁) := by
    have := ((Real.continuous_exp.tendsto 0).comp hh).const_mul K₁
    simpa [Function.comp_def] using this
  have hfκ : Tendsto (fun t => f (K₁ * Real.exp (h t))) atTop (𝓝 (f K₁)) :=
    (P.f_diff K₁ hK₁0).continuousAt.tendsto.comp hκ
  have hfκ' : Tendsto (fun t => deriv f (K₁ * Real.exp (h t))) atTop (𝓝 (deriv f K₁)) :=
    (P.f_second K₁ hK₁0).continuousAt.tendsto.comp hκ
  have hmν : Tendsto (fun t => m + ν t) atTop (𝓝 m) := by simpa using hν.const_add m
  have hmμ : Tendsto (fun t => m + μ t) atTop (𝓝 m) := by simpa using hμ.const_add m
  have hγ := hfκ.sub (hmν.mul hκ)
  have hdκ : Tendsto (fun t => (ν t - μ t) * (K₁ * Real.exp (h t))) atTop (𝓝 0) := by
    simpa using (hν.sub hμ).mul hκ
  have hdγ : Tendsto (fun t => deriv f (K₁ * Real.exp (h t)) * ((ν t - μ t) *
      (K₁ * Real.exp (h t))) - (ν' t * (K₁ * Real.exp (h t)) +
        (m + ν t) * ((ν t - μ t) * (K₁ * Real.exp (h t))))) atTop (𝓝 0) := by
    simpa using (hfκ'.mul hdκ).sub ((hν'.mul hκ).add (hmν.mul hdκ))
  have hrhs := hγ.mul (((hfκ'.sub_const (d + m)).div_const θ).sub hμ)
  have hneg : (f K₁ - m * K₁) * ((deriv f K₁ - (d + m)) / θ - 0) < 0 := by
    rw [sub_zero]
    exact mul_neg_of_pos_of_neg hΓ (div_neg_of_neg_of_pos (by linarith) hθ)
  have hm2 : m < (m + f K₂ / K₂) / 2 := by
    have : m < f K₂ / K₂ := by rw [lt_div_iff₀ hK₂0]; linarith
    linarith
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hmμ.eventually (lt_mem_nhds P.m_pos)).and
    ((hmμ.eventually (gt_mem_nhds hm2)).and ((hκ.eventually (gt_mem_nhds hK₁2)).and
      ((hγ.eventually (lt_mem_nhds (half_lt_self hΓ))).and
        (hrhs.eventually_lt hdγ hneg)))))
  refine ⟨K₁, K₂, (f K₁ - m * K₁) / 2, (m + f K₂ / K₂) / 2, max T 0, hK₁0, by linarith, ?_, hK₂0,
    le_max_right _ _, fun t ht => hT t ((le_max_left _ _).trans ht)⟩
  have : f K₂ / K₂ * K₂ = f K₂ := div_mul_cancel₀ _ hK₂0.ne'
  nlinarith

/-! ### Persistence beyond the barriers -/

/-- Below the low barrier with consumption above `e^ℓ` a path stays there. -/
theorem gsp_low_persist {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {θ r a b Q B : ℝ} (hθ : 0 < θ) (ha : 0 < a) {μ k q κ ℓ ℓ' : ℝ → ℝ}
    (hB : ∀ t, |μ t| ≤ B)
    (hk : ∀ t, HasDerivAt k
      (f (gspClamp a b (k t)) - Real.exp (min (q t) Q) - (m + μ t) * k t) t)
    (hq : ∀ t, HasDerivAt q ((deriv f (gspClamp a b (k t)) - r) / θ - μ t) t)
    (hκ : ∀ t, HasDerivAt κ (f (κ t) - Real.exp (ℓ t) - (m + μ t) * κ t) t)
    (hℓ : ∀ t, HasDerivAt ℓ (ℓ' t) t)
    (hℓ' : ∀ t, ℓ' t < (deriv f (κ t) - r) / θ - μ t) (hκa : ∀ t, a ≤ κ t)
    (hℓQ : ∀ t, ℓ t ≤ Q) {s t : ℝ} (hst : s ≤ t) (h1 : k s < κ s) (h2 : ℓ s < q s) :
    k t < κ t ∧ ℓ t < q t := by
  have hcl : ∀ u, 0 ≤ κ u - k u → gspClamp a b (k u) ≤ κ u := fun u hu =>
    max_le (hκa u) ((min_le_right _ _).trans (by linarith))
  have hcl0 : ∀ u, 0 < gspClamp a b (k u) := fun u => ha.trans_le (gspClamp_ge _ _ _)
  have H1 : ∀ u, s ≤ u → 0 ≤ κ u - k u →
      0 ≤ (deriv f (gspClamp a b (k u)) - r) / θ - μ u - ℓ' u := fun u _ hu => by
    have a1 := gsp_deriv_anti_le P (hcl0 u) (hcl u hu)
    have a2 : (deriv f (κ u) - r) / θ ≤ (deriv f (gspClamp a b (k u)) - r) / θ :=
      div_le_div_of_nonneg_right (by linarith) hθ.le
    linarith [hℓ' u]
  have H2 : ∀ u, s ≤ u → 0 ≤ κ u - k u → 0 ≤ q u - ℓ u → -(m + B) * (κ u - k u) ≤
      f (κ u) - Real.exp (ℓ u) - (m + μ u) * κ u -
        (f (gspClamp a b (k u)) - Real.exp (min (q u) Q) - (m + μ u) * k u) :=
    fun u _ hu hzu => by
    have a1 := gsp_f_mono P (hcl0 u) (hcl u hu)
    have a2 : Real.exp (ℓ u) ≤ Real.exp (min (q u) Q) :=
      Real.exp_le_exp.2 (le_min (by linarith) (hℓQ u))
    have a3 : (m + μ u) * (κ u - k u) ≤ (m + B) * (κ u - k u) :=
      mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (hB u)).2]) hu
    linarith
  have h3 := gsp_persist (w := fun u => κ u - k u) (z := fun u => q u - ℓ u)
    (fun u _ => (hκ u).sub (hk u)) (fun u _ => (hq u).sub (hℓ u)) H1 H2 (by linarith)
    (by linarith) hst
  exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

/-- A path that is below the low barrier at some date, having started above it, has consumption
above `e^ℓ` there. -/
theorem gsp_low_cross {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {θ r a b Q : ℝ} (hθ : 0 < θ) (ha : 0 < a) {μ k q κ ℓ ℓ' : ℝ → ℝ}
    (hk : ∀ t, HasDerivAt k
      (f (gspClamp a b (k t)) - Real.exp (min (q t) Q) - (m + μ t) * k t) t)
    (hq : ∀ t, HasDerivAt q ((deriv f (gspClamp a b (k t)) - r) / θ - μ t) t)
    (hκ : ∀ t, HasDerivAt κ (f (κ t) - Real.exp (ℓ t) - (m + μ t) * κ t) t)
    (hℓ : ∀ t, HasDerivAt ℓ (ℓ' t) t)
    (hℓ' : ∀ t, ℓ' t < (deriv f (κ t) - r) / θ - μ t) (hκa : ∀ t, a ≤ κ t)
    (hκb : ∀ t, κ t ≤ b) {s t : ℝ} (hst : s ≤ t) (h1 : κ s ≤ k s) (h2 : k t < κ t) :
    ℓ t < q t := by
  have hcl0 : ∀ u, 0 < gspClamp a b (k u) := fun u => ha.trans_le (gspClamp_ge _ _ _)
  have hw : ∀ u, HasDerivAt (fun u => κ u - k u) _ u := fun u => (hκ u).sub (hk u)
  obtain ⟨u, hsu, hut, hu0, hup⟩ := gsp_last_zero (w := fun u => κ u - k u) hst
    (continuous_iff_continuousAt.2 fun u => (hw u).continuousAt) (by linarith) (by linarith)
  have hku : k u = κ u := by linarith
  have h3 := gsp_deriv_nonneg_right hut (hw u) hu0 hup
  rw [hku, gspClamp_of_mem (hκa u) (hκb u)] at h3
  have h4 : ℓ u ≤ q u := (Real.exp_le_exp.1 (by linarith : Real.exp (ℓ u) ≤ _)).trans
    (min_le_left _ _)
  obtain ⟨v, hv, hve⟩ := exists_hasDerivAt_eq_slope (fun u => q u - ℓ u) _ hut
    (fun v _ => ((hq v).sub (hℓ v)).continuousAt.continuousWithinAt)
    fun v _ => (hq v).sub (hℓ v)
  have a0 : gspClamp a b (k v) ≤ κ v :=
    max_le (hκa v) ((min_le_right _ _).trans (by linarith [hup v hv.1 hv.2.le]))
  have a1 := gsp_deriv_anti_le P (hcl0 v) a0
  have a2 : (deriv f (κ v) - r) / θ ≤ (deriv f (gspClamp a b (k v)) - r) / θ :=
    div_le_div_of_nonneg_right (by linarith) hθ.le
  have h5 : 0 < (q t - ℓ t - (q u - ℓ u)) / (t - u) := by rw [← hve]; linarith [hℓ' v]
  have := (div_pos_iff_of_pos_right (sub_pos.2 hut)).1 h5
  linarith

/-- Above the upper barrier with consumption below `e^ℓ` a path stays there (from `T` on). -/
theorem gsp_up_persist {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {θ r a b Q B T : ℝ} (hθ : 0 < θ) {μ k q κ ℓ ℓ' : ℝ → ℝ} (hB : ∀ t, |μ t| ≤ B)
    (hk : ∀ t, HasDerivAt k
      (f (gspClamp a b (k t)) - Real.exp (min (q t) Q) - (m + μ t) * k t) t)
    (hq : ∀ t, HasDerivAt q ((deriv f (gspClamp a b (k t)) - r) / θ - μ t) t)
    (hκ : ∀ t, T ≤ t → HasDerivAt κ (f (κ t) - Real.exp (ℓ t) - (m + μ t) * κ t) t)
    (hℓ : ∀ t, T ≤ t → HasDerivAt ℓ (ℓ' t) t)
    (hℓ' : ∀ t, T ≤ t → (deriv f (κ t) - r) / θ - μ t < ℓ' t) (hκ0 : ∀ t, 0 < κ t)
    (hκb : ∀ t, T ≤ t → κ t ≤ b) {s t : ℝ} (hTs : T ≤ s) (hst : s ≤ t) (h1 : κ s < k s)
    (h2 : q s < ℓ s) : κ t < k t ∧ q t < ℓ t := by
  have hcl : ∀ u, s ≤ u → 0 ≤ k u - κ u → κ u ≤ gspClamp a b (k u) := fun u hsu hu =>
    (le_min (hκb u (hTs.trans hsu)) (by linarith)).trans (le_max_right _ _)
  have H1 : ∀ u, s ≤ u → 0 ≤ k u - κ u →
      0 ≤ ℓ' u - ((deriv f (gspClamp a b (k u)) - r) / θ - μ u) := fun u hsu hu => by
    have a1 := gsp_deriv_anti_le P (hκ0 u) (hcl u hsu hu)
    have a2 : (deriv f (gspClamp a b (k u)) - r) / θ ≤ (deriv f (κ u) - r) / θ :=
      div_le_div_of_nonneg_right (by linarith) hθ.le
    linarith [hℓ' u (hTs.trans hsu)]
  have H2 : ∀ u, s ≤ u → 0 ≤ k u - κ u → 0 ≤ ℓ u - q u → -(m + B) * (k u - κ u) ≤
      f (gspClamp a b (k u)) - Real.exp (min (q u) Q) - (m + μ u) * k u -
        (f (κ u) - Real.exp (ℓ u) - (m + μ u) * κ u) := fun u hsu hu hzu => by
    have a1 := gsp_f_mono P (hκ0 u) (hcl u hsu hu)
    have a2 : Real.exp (min (q u) Q) ≤ Real.exp (ℓ u) :=
      Real.exp_le_exp.2 ((min_le_left _ _).trans (by linarith))
    have a3 : (m + μ u) * (k u - κ u) ≤ (m + B) * (k u - κ u) :=
      mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (hB u)).2]) hu
    linarith
  have h3 := gsp_persist (w := fun u => k u - κ u) (z := fun u => ℓ u - q u)
    (fun u hu => (hk u).sub (hκ u (hTs.trans hu)))
    (fun u hu => (hℓ u (hTs.trans hu)).sub (hq u)) H1 H2 (by linarith)
    (by linarith) hst
  exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

/-! ### Too low and too high consumption -/

/-- From `T` on, a path with consumption below some threshold is later found above the upper
barrier with consumption below `e^ℓ`. The threshold does not depend on the path. -/
theorem gsp_over {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {a b Q R T K₂ m₂ Λ : ℝ} (ha : 0 < a) (haK : a ≤ K₂) (hKb : K₂ ≤ b) (hm₂ : m₂ * K₂ < f K₂)
    {μ κ ℓ : ℝ → ℝ} (hμ : ∀ t, T ≤ t → 0 < m + μ t ∧ m + μ t < m₂)
    (hκ : ∀ t, T ≤ t → κ t < K₂) (hℓ : ∀ t, T ≤ t → Λ ≤ ℓ t) (hR : 0 ≤ R) :
    ∃ q₀ : ℝ, ∀ k q q' : ℝ → ℝ, (∀ t, HasDerivAt k
        (f (gspClamp a b (k t)) - Real.exp (min (q t) Q) - (m + μ t) * k t) t) →
      (∀ t, HasDerivAt q (q' t) t) → (∀ t, |q' t| ≤ R) → ∀ t, T ≤ t → 0 ≤ k t → q t ≤ q₀ →
      ∃ s, T ≤ s ∧ κ s < k s ∧ q s < ℓ s := by
  have hK₂ : 0 < K₂ := ha.trans_le haK
  set a₀ := a / K₂ * (f K₂ - m₂ * K₂) / 2
  have ha₀ : 0 < a₀ := by
    have : 0 < f K₂ - m₂ * K₂ := by linarith
    positivity
  set L := K₂ / a₀
  have hL : 0 < L := by positivity
  have haL : a₀ * L = K₂ := mul_div_cancel₀ _ ha₀.ne'
  refine ⟨min (Real.log a₀) (Λ - 1) - R * L, fun k q q' hk hq hq' t ht hk0 hqt => ?_⟩
  by_contra hcon
  have hqs : ∀ s, t ≤ s → s ≤ t + L → q s ≤ min (Real.log a₀) (Λ - 1) := fun s h1 h2 => by
    have := gsp_growth_le hq h1 fun u _ _ => (abs_le.1 (hq' u)).2
    have : R * (s - t) ≤ R * L := mul_le_mul_of_nonneg_left (by linarith) hR
    linarith
  have hks : ∀ s, t ≤ s → s ≤ t + L → k s < K₂ := fun s h1 h2 => by
    have hTs := ht.trans h1
    have a1 : q s < ℓ s := by linarith [(hqs s h1 h2).trans (min_le_right _ _), hℓ s hTs]
    by_contra hn
    exact hcon ⟨s, hTs, by linarith [hκ s hTs, not_lt.1 hn], a1⟩
  have hgrow := gsp_growth (C := a₀) hk (by linarith : t ≤ t + L) fun s h1 h2 => by
    have hTs := ht.trans h1
    obtain ⟨hm1, hm2⟩ := hμ s hTs
    have hkK := hks s h1 h2
    set y := gspClamp a b (k s)
    have hy1 : a ≤ y := gspClamp_ge _ _ _
    have hyk : k s ≤ y := (le_min (by linarith) le_rfl).trans (le_max_right _ _)
    have hyK : y ≤ K₂ := max_le haK ((min_le_right _ _).trans hkK.le)
    have hy0 : 0 < y := ha.trans_le hy1
    have b1 := gsp_chord P hy0 hyK
    have b2 : (m + μ s) * k s ≤ m₂ * y := by
      have c1 : (m + μ s) * k s ≤ (m + μ s) * y := mul_le_mul_of_nonneg_left hyk hm1.le
      have c2 : (m + μ s) * y ≤ m₂ * y := mul_le_mul_of_nonneg_right hm2.le hy0.le
      linarith
    have b3 : Real.exp (min (q s) Q) ≤ a₀ := by
      rw [← Real.exp_log ha₀]
      exact Real.exp_le_exp.2 ((min_le_left _ _).trans ((hqs s h1 h2).trans (min_le_left _ _)))
    have b4 : 2 * a₀ ≤ y / K₂ * (f K₂ - m₂ * K₂) := by
      have : a / K₂ ≤ y / K₂ := div_le_div_of_nonneg_right hy1 hK₂.le
      have := mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ f K₂ - m₂ * K₂)
      simp only [a₀]
      linarith
    have b5 : y / K₂ * (m₂ * K₂) = m₂ * y := by field_simp
    linarith
  have := hks (t + L) (by linarith) le_rfl
  have e : a₀ * (t + L - t) = K₂ := by rw [← haL]; ring
  linarith

/-- A path whose log consumption reaches `Q₀` is within one unit of time found below the
low barrier with consumption above `e^ℓ`. -/
theorem gsp_under {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {a b Q Q₀ R B : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hQ : f b + B * b + b + 1 ≤ Real.exp (Q₀ - R)) (hQ₀ : Q₀ ≤ Q) (hR : 0 ≤ R)
    {μ κ ℓ k q q' : ℝ → ℝ} (hB : ∀ t, |μ t| ≤ B) (hκ : ∀ t, 0 < κ t)
    (hℓ : ∀ t, ℓ t < Q₀ - R) (hk : ∀ t, HasDerivAt k
        (f (gspClamp a b (k t)) - Real.exp (min (q t) Q) - (m + μ t) * k t) t)
    (hq : ∀ t, HasDerivAt q (q' t) t) (hq' : ∀ t, |q' t| ≤ R) {t : ℝ}
    (hkb : ∀ s, t ≤ s → k s ≤ b) (hqt : Q₀ ≤ q t) :
    ∃ s, t ≤ s ∧ k s < κ s ∧ ℓ s < q s := by
  by_contra hcon
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hm := P.m_pos
  have hqs : ∀ s, t ≤ s → s ≤ t + 1 → Q₀ - R ≤ q s := fun s h1 h2 => by
    have := gsp_growth hq h1 fun u _ _ => (abs_le.1 (hq' u)).1
    have : R * (s - t) ≤ R * 1 := mul_le_mul_of_nonneg_left (by linarith) hR
    linarith
  have hks : ∀ s, t ≤ s → s ≤ t + 1 → 0 < k s := fun s h1 h2 => by
    by_contra hn
    exact hcon ⟨s, h1, (not_lt.1 hn).trans_lt (hκ s), (hℓ s).trans_le (hqs s h1 h2)⟩
  have := gsp_growth_le (C := -b - 1) hk (by linarith : t ≤ t + 1) fun s h1 h2 => by
    have a1 : f (gspClamp a b (k s)) ≤ f b :=
      gsp_f_mono P (ha.trans_le (gspClamp_ge _ _ _)) (gspClamp_le hab _)
    have a2 : Real.exp (Q₀ - R) ≤ Real.exp (min (q s) Q) :=
      Real.exp_le_exp.2 (le_min (hqs s h1 h2) (by linarith))
    have a3 : -((m + μ s) * k s) ≤ B * b := by
      have c1 : -(m + μ s) * k s ≤ B * k s :=
        mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (hB s)).1]) (hks s h1 h2).le
      have c2 := mul_le_mul_of_nonneg_left (hkb s h1) hB0
      linarith
    linarith
  have h1 := hks (t + 1) (by linarith) le_rfl
  have h2 := hkb t le_rfl
  linarith

end DiffusionSaddleBarriers

end Acemoglu.TechnologyDiffusion
