/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

/-! # Community enforcement, migration and development (Acemoglu, §21.3.2, MS pp. 871–874)

Urban output `X F(L^U, Z)`, learning by doing `Ẋ = η L^U X^ζ`, costless migration and an urban
enforcement cost `ξ`. Write `φ̃(L) = ∂F(L,Z)/∂L` (strictly decreasing, positive, Inada at `0`).

* Labour-market equilibrium (`communityEnfEqm`): `L^U ∈ (0,1]`, net urban wage `Xφ̃(L^U) − ξ ≥ B^A`
  with equality when `L^U < 1`. It exists uniquely (`section_21_3_2_eqm_existsUnique`), is
  nondecreasing in `X` and nonincreasing in `ξ` (`section_21_3_2_eqm_mono`,
  `section_21_3_2_eqm_mono_X`, `section_21_3_2_eqm_anti_xi`).
* The printed `L^U = φ(X/(B^A+ξ))` (interior condition `Xφ̃(L^U) = B^A + ξ`) fails at the corner
  `L^U = 1`; the correct law is `min{φ(·), 1}`: `section_21_3_2_printed_false` (with
  `φ̃(L) = L^{−1/2}`, `section_21_3_2_sqrt_assumptions`, `section_21_3_2_sqrt_eqm`).
* Growth `Ẋ/X = ηL^U X^{ζ−1}` is lower for higher `ξ` (strictly at an interior equilibrium):
  `section_21_3_2_growth_anti_xi`.
* No development trap: every equilibrium path has `X` strictly increasing and unbounded, and the
  economy is fully urbanised in finite time: `section_21_3_2_no_trap`; the text's "may even lead to
  a development trap" is refuted: `section_21_3_2_trap_printed_false`.
* Higher `ξ` slows technological change pathwise (`X_{ξ₂}(t) ≤ X_{ξ₁}(t)` for `ξ₁ ≤ ξ₂`), by a
  time-to-reach comparison of scalar autonomous equations: `communityEnf_path_comparison`,
  `section_21_3_2_slower_with_xi`.
-/

namespace Acemoglu.DevelopmentTraps

open Set Filter Topology

section CommunityEnforcement

/-- Acemoglu, §21.3.2, MS pp. 872–873: urban employment `L` is an equilibrium given modern-sector
productivity `X`: `L ∈ (0,1]`, the net urban wage `X φ̃(L) − ξ` is at least the rural wage `B^A`,
with equality unless the whole population is urban. -/
def communityEnfEqm (φt : ℝ → ℝ) (BA ξ X L : ℝ) : Prop :=
  L ∈ Ioc 0 1 ∧ BA + ξ ≤ X * φt L ∧ (L < 1 → X * φt L = BA + ξ)

/-- Comparative statics of the labour-market equilibrium: a lower cost-to-productivity ratio
`(B^A+ξ)/X` gives (weakly) more urban employment. -/
theorem section_21_3_2_eqm_mono {φt : ℝ → ℝ} (hanti : StrictAntiOn φt (Ioc 0 1))
    {BA ξ1 ξ2 X1 X2 L1 L2 : ℝ} (hX1 : 0 < X1) (hX2 : 0 < X2)
    (hr : (BA + ξ2) / X2 ≤ (BA + ξ1) / X1) (h1 : communityEnfEqm φt BA ξ1 X1 L1)
    (h2 : communityEnfEqm φt BA ξ2 X2 L2) : L1 ≤ L2 := by
  by_contra hlt
  push Not at hlt
  have hL2 : L2 < 1 := hlt.trans_le h1.1.2
  have he := h2.2.2 hL2
  have hφ := hanti h2.1 h1.1 hlt
  have h1' := h1.2.1
  rw [div_le_div_iff₀ hX2 hX1] at hr
  nlinarith [mul_lt_mul_of_pos_left hφ hX1]

/-- Acemoglu, §21.3.2, MS p. 873: urban employment is nondecreasing in productivity `X`. -/
theorem section_21_3_2_eqm_mono_X {φt : ℝ → ℝ} (hanti : StrictAntiOn φt (Ioc 0 1))
    {BA ξ X1 X2 L1 L2 : ℝ} (hκ : 0 ≤ BA + ξ) (hX1 : 0 < X1) (hX : X1 ≤ X2)
    (h1 : communityEnfEqm φt BA ξ X1 L1) (h2 : communityEnfEqm φt BA ξ X2 L2) : L1 ≤ L2 :=
  section_21_3_2_eqm_mono hanti hX1 (hX1.trans_le hX)
    (div_le_div_of_nonneg_left hκ hX1 hX) h1 h2

/-- Acemoglu, §21.3.2, MS p. 874: urban employment is nonincreasing in the enforcement cost `ξ`. -/
theorem section_21_3_2_eqm_anti_xi {φt : ℝ → ℝ} (hanti : StrictAntiOn φt (Ioc 0 1))
    {BA ξ1 ξ2 X L1 L2 : ℝ} (hX : 0 < X) (hξ : ξ1 ≤ ξ2)
    (h1 : communityEnfEqm φt BA ξ1 X L1) (h2 : communityEnfEqm φt BA ξ2 X L2) : L2 ≤ L1 :=
  section_21_3_2_eqm_mono hanti hX hX (div_le_div_of_nonneg_right (by linarith) hX.le) h2 h1

/-- Acemoglu, §21.3.2, MS pp. 872–873: with `φ̃` continuous, strictly decreasing and Inada at `0`,
for every `X > 0` the equilibrium urban employment exists and is unique. -/
theorem section_21_3_2_eqm_existsUnique {φt : ℝ → ℝ} (hanti : StrictAntiOn φt (Ioc 0 1))
    (hcont : ContinuousOn φt (Ioc 0 1)) (hinada : Tendsto φt (𝓝[>] 0) atTop)
    {BA ξ X : ℝ} (hX : 0 < X) : ∃! L, communityEnfEqm φt BA ξ X L := by
  have huniq : ∀ L1 L2, communityEnfEqm φt BA ξ X L1 → communityEnfEqm φt BA ξ X L2 → L1 = L2 :=
    fun L1 L2 h1 h2 => le_antisymm (section_21_3_2_eqm_mono hanti hX hX le_rfl h1 h2)
      (section_21_3_2_eqm_mono hanti hX hX le_rfl h2 h1)
  suffices hex : ∃ L, communityEnfEqm φt BA ξ X L by
    obtain ⟨L, hL⟩ := hex
    exact ⟨L, hL, fun L' hL' => huniq L' L hL' hL⟩
  by_cases hcorner : BA + ξ ≤ X * φt 1
  · exact ⟨1, ⟨⟨one_pos, le_rfl⟩, hcorner, fun h => absurd h (lt_irrefl _)⟩⟩
  · push Not at hcorner
    -- a small employment level pays more than `B^A + ξ`
    have hev : ∀ᶠ L in 𝓝[>] (0 : ℝ), (BA + ξ) / X < φt L ∧ L ∈ Ioo 0 1 :=
      (hinada.eventually_gt_atTop _).and (Ioo_mem_nhdsGT one_pos)
    obtain ⟨e, hφe, he⟩ := hev.exists
    have hc : ContinuousOn (fun L => X * φt L) (Icc e 1) :=
      continuousOn_const.mul (hcont.mono fun x hx => ⟨he.1.trans_le hx.1, hx.2⟩)
    have hφe' : BA + ξ < X * φt e := by rwa [div_lt_iff₀' hX] at hφe
    obtain ⟨L, hLm, hLv⟩ := intermediate_value_Icc' he.2.le hc ⟨hcorner.le, hφe'.le⟩
    have hL0 : 0 < L := he.1.trans_le hLm.1
    exact ⟨L, ⟨⟨hL0, hLm.2⟩, hLv.ge, fun _ => hLv⟩⟩

/-- The example technology `F(L, Z) = 2√(LZ)` with `Z = 1`: `φ̃(L) = L^{−1/2}` satisfies the
assumptions used above. -/
theorem section_21_3_2_sqrt_assumptions :
    StrictAntiOn (fun L : ℝ => L ^ (-(1 / 2) : ℝ)) (Ioc 0 1) ∧
      ContinuousOn (fun L : ℝ => L ^ (-(1 / 2) : ℝ)) (Ioc 0 1) ∧
      Tendsto (fun L : ℝ => L ^ (-(1 / 2) : ℝ)) (𝓝[>] 0) atTop := by
  refine ⟨fun x hx y _ hxy => Real.rpow_lt_rpow_of_neg hx.1 hxy (by norm_num),
    fun x hx => (Real.continuousAt_rpow_const x _ (Or.inl hx.1.ne')).continuousWithinAt,
    tendsto_rpow_neg_nhdsGT_zero (by norm_num)⟩

/-- For `φ̃(L) = L^{−1/2}` the equilibrium is `L^U = min{(X/(B^A+ξ))², 1}`. -/
theorem section_21_3_2_sqrt_eqm {BA ξ X : ℝ} (hκ : 0 < BA + ξ) (hX : 0 < X) :
    communityEnfEqm (fun L : ℝ => L ^ (-(1 / 2) : ℝ)) BA ξ X (min ((X / (BA + ξ)) ^ 2) 1) := by
  have hq : 0 < X / (BA + ξ) := div_pos hX hκ
  rcases le_or_gt 1 (X / (BA + ξ)) with h | h
  · have hsq : 1 ≤ (X / (BA + ξ)) ^ 2 := one_le_pow₀ h
    rw [min_eq_right hsq]
    refine ⟨⟨one_pos, le_rfl⟩, ?_, fun h' => absurd h' (lt_irrefl _)⟩
    simp only [Real.one_rpow, mul_one]
    rwa [le_div_iff₀ hκ, one_mul] at h
  · have hsq : (X / (BA + ξ)) ^ 2 < 1 := by nlinarith
    rw [min_eq_left hsq.le]
    have hval : X * ((X / (BA + ξ)) ^ 2) ^ (-(1 / 2) : ℝ) = BA + ξ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
      norm_num
      rw [Real.rpow_neg_one]
      field_simp
    exact ⟨⟨by positivity, hsq.le⟩, hval.ge, fun _ => hval⟩

/-- Acemoglu, §21.3.2, MS p. 873: the printed `L^U = φ(X/(B^A+ξ))`, i.e. the interior condition
`Xφ̃(L^U) = B^A + ξ`, does not describe equilibrium once `X` is large: with `φ̃(L) = L^{−1/2}`,
`B^A = ξ = 1/2`, `X = 4` the unique equilibrium is the corner `L^U = 1` where
`Xφ̃(1) = 4 ≠ 1`. The correct law is `L^U = min{φ(X/(B^A+ξ)), 1}`. -/
theorem section_21_3_2_printed_false :
    ¬ ∀ X L : ℝ, 0 < X → communityEnfEqm (fun L : ℝ => L ^ (-(1 / 2) : ℝ)) (1 / 2) (1 / 2) X L →
      X * L ^ (-(1 / 2) : ℝ) = 1 / 2 + 1 / 2 := by
  intro h
  have he : communityEnfEqm (fun L : ℝ => L ^ (-(1 / 2) : ℝ)) (1 / 2) (1 / 2) 4 1 :=
    ⟨⟨one_pos, le_rfl⟩, by simp only [Real.one_rpow]; norm_num, fun h' => absurd h' (lt_irrefl _)⟩
  have := h 4 1 (by norm_num) he
  simp only [Real.one_rpow] at this
  norm_num at this

/-- Acemoglu, §21.3.2, MS p. 874: at every productivity level `X`, the growth rate
`Ẋ/X = ηL^U X^{ζ−1}` is lower for a higher enforcement cost `ξ`, strictly when the high-`ξ`
equilibrium is interior. -/
theorem section_21_3_2_growth_anti_xi {φt : ℝ → ℝ} (hanti : StrictAntiOn φt (Ioc 0 1))
    {BA ξ1 ξ2 X L1 L2 η ζ : ℝ} (hη : 0 < η) (hX : 0 < X) (hξ : ξ1 ≤ ξ2)
    (h1 : communityEnfEqm φt BA ξ1 X L1) (h2 : communityEnfEqm φt BA ξ2 X L2) :
    η * L2 * X ^ (ζ - 1) ≤ η * L1 * X ^ (ζ - 1) ∧
      (ξ1 < ξ2 → L2 < 1 → η * L2 * X ^ (ζ - 1) < η * L1 * X ^ (ζ - 1)) := by
  have hle := section_21_3_2_eqm_anti_xi hanti hX hξ h1 h2
  have hp : 0 < X ^ (ζ - 1) := Real.rpow_pos_of_pos hX _
  refine ⟨by gcongr, fun hξs hL2 => ?_⟩
  have hlt : L2 < L1 := by
    refine lt_of_le_of_ne hle fun heq => ?_
    have e2 := h2.2.2 hL2
    rw [heq] at hL2 e2
    have e1 := h1.2.2 hL2
    linarith
  gcongr

/-- Acemoglu, §21.3.2, MS pp. 873–874 (corrected): along any equilibrium path
`Ẋ = ηL^U(X)X^ζ` with `L^U(X)` the labour-market equilibrium, `X` is strictly increasing and
unbounded and the whole population is urban after finite time: there is no development trap. -/
theorem section_21_3_2_no_trap {φt : ℝ → ℝ} (hanti : StrictAntiOn φt (Ioc 0 1))
    (hcont : ContinuousOn φt (Ioc 0 1)) (hinada : Tendsto φt (𝓝[>] 0) atTop)
    (hφ1 : 0 < φt 1) {BA ξ η ζ : ℝ} (hκ : 0 < BA + ξ) (hη : 0 < η) (hζ : 0 ≤ ζ)
    {Lu X : ℝ → ℝ}
    (hLu : ∀ x, 0 < x → communityEnfEqm φt BA ξ x (Lu x)) (hX : ∀ t, 0 ≤ t → 0 < X t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt X (η * Lu (X t) * X t ^ ζ) t) :
    StrictMonoOn X (Ici 0) ∧ Tendsto X atTop atTop ∧ ∃ T, ∀ t, T ≤ t → Lu (X t) = 1 := by
  have hpos : ∀ t, 0 ≤ t → 0 < η * Lu (X t) * X t ^ ζ := fun t ht =>
    mul_pos (mul_pos hη (hLu _ (hX t ht)).1.1) (Real.rpow_pos_of_pos (hX t ht) _)
  have hmono : StrictMonoOn X (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hd t (le_of_lt ht)).deriv]
      exact hpos t (le_of_lt ht)
  set x0 := X 0
  have hx0 : 0 < x0 := hX 0 le_rfl
  set r := η * Lu x0 * x0 ^ ζ
  have hr : 0 < r := hpos 0 le_rfl
  -- the growth law is bounded below by its initial value
  have hrate : ∀ t, 0 ≤ t → r ≤ η * Lu (X t) * X t ^ ζ := by
    intro t ht
    have hXt : x0 ≤ X t := hmono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    have hL := section_21_3_2_eqm_mono_X hanti hκ.le hx0 hXt (hLu _ hx0) (hLu _ (hX t ht))
    have hp := Real.rpow_le_rpow hx0.le hXt hζ
    have hL0 : 0 < Lu x0 := (hLu _ hx0).1.1
    have := mul_le_mul hL hp (Real.rpow_pos_of_pos hx0 _).le (hLu _ (hX t ht)).1.1.le
    simp only [r]
    nlinarith
  have hlin : MonotoneOn (fun t => X t - r * t) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t ht => ((hd t ht).sub ((hasDerivAt_id t).const_mul r)).continuousAt
        |>.continuousWithinAt
    · exact fun t ht => ((hd t (interior_subset ht)).sub
        ((hasDerivAt_id t).const_mul r)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht' : 0 ≤ t := le_of_lt (mem_Ioi.mp ht)
      have hg : HasDerivAt (fun u => X u - r * u) (η * Lu (X t) * X t ^ ζ - r * 1) t :=
        (hd t ht').sub ((hasDerivAt_id t).const_mul r)
      rw [hg.deriv]
      linarith [hrate t ht']
  have hlow : ∀ t, 0 ≤ t → x0 + r * t ≤ X t := by
    intro t ht
    have := hlin (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    simp only [mul_zero, sub_zero] at this
    linarith
  have htop : Tendsto X atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_left atTop x0 (tendsto_id.const_mul_atTop hr))
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact hlow t ht
  refine ⟨hmono, htop, ?_⟩
  -- full urbanisation once `X φ̃(1) ≥ B^A + ξ`
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((htop.eventually_ge_atTop ((BA + ξ) / φt 1)).and
    (eventually_ge_atTop 0))
  refine ⟨T, fun t ht => ?_⟩
  have hXt := (hT t ht).1
  have hcorner : communityEnfEqm φt BA ξ (X t) 1 :=
    ⟨⟨one_pos, le_rfl⟩, by rwa [div_le_iff₀ hφ1] at hXt, fun h => absurd h (lt_irrefl _)⟩
  obtain ⟨L, -, hL⟩ := section_21_3_2_eqm_existsUnique hanti hcont hinada (hX t (hT t ht).2)
  exact (hL _ (hLu _ (hX t (hT t ht).2))).trans (hL _ hcorner).symm

/-- Acemoglu, §21.3.2, MS p. 872: "the community enforcement advantage … may even lead to a
development trap" — not in the stated model: no equilibrium path has bounded modern-sector
productivity. -/
theorem section_21_3_2_trap_printed_false {φt : ℝ → ℝ} (hanti : StrictAntiOn φt (Ioc 0 1))
    (hcont : ContinuousOn φt (Ioc 0 1)) (hinada : Tendsto φt (𝓝[>] 0) atTop)
    (hφ1 : 0 < φt 1) {BA ξ η ζ : ℝ} (hκ : 0 < BA + ξ) (hη : 0 < η) (hζ : 0 ≤ ζ) :
    ¬ ∃ Lu X : ℝ → ℝ, (∀ x, 0 < x → communityEnfEqm φt BA ξ x (Lu x)) ∧
      (∀ t, 0 ≤ t → 0 < X t) ∧ (∀ t, 0 ≤ t → HasDerivAt X (η * Lu (X t) * X t ^ ζ) t) ∧
      BddAbove (X '' Ici 0) := by
  rintro ⟨Lu, X, hLu, hX, hd, M, hM⟩
  obtain ⟨-, htop, -⟩ := section_21_3_2_no_trap hanti hcont hinada hφ1 hκ hη hζ hLu hX hd
  obtain ⟨t, ht⟩ := ((htop.eventually_gt_atTop M).and (eventually_ge_atTop 0)).exists
  exact absurd (hM ⟨t, ht.2, rfl⟩) (not_le.mpr ht.1)

/-- Comparison of scalar autonomous growth laws by time to reach a level: if `0 < g₂ ≤ g₁` with
`g₁` continuous on `(0,∞)`, solutions from the same `x₀ > 0` satisfy `X₂(t) ≤ X₁(t)` for `t ≥ 0`. -/
theorem communityEnf_path_comparison {g1 g2 X1 X2 : ℝ → ℝ} {x0 : ℝ} (hx0 : 0 < x0)
    (hg1c : ContinuousOn g1 (Ioi 0)) (hg1p : ∀ x, 0 < x → 0 < g1 x)
    (hle : ∀ x, 0 < x → g2 x ≤ g1 x) (h1 : X1 0 = x0) (h2 : X2 0 = x0)
    (hX1 : ∀ t, 0 ≤ t → 0 < X1 t ∧ HasDerivAt X1 (g1 (X1 t)) t)
    (hX2 : ∀ t, 0 ≤ t → 0 < X2 t ∧ HasDerivAt X2 (g2 (X2 t)) t) :
    ∀ t, 0 ≤ t → X2 t ≤ X1 t := by
  have hic : ContinuousOn (fun x => (g1 x)⁻¹) (Ioi 0) :=
    hg1c.inv₀ fun x hx => (hg1p x hx).ne'
  set T : ℝ → ℝ := fun x => ∫ y in x0..x, (g1 y)⁻¹
  have hTd : ∀ x, 0 < x → HasDerivAt T (g1 x)⁻¹ x := by
    intro x hx
    have hsub : uIcc x0 x ⊆ Ioi 0 := fun y hy => by
      rcases le_total x0 x with h | h
      · rw [uIcc_of_le h] at hy; exact hx0.trans_le hy.1
      · rw [uIcc_of_ge h] at hy; exact hx.trans_le hy.1
    exact intervalIntegral.integral_hasDerivAt_right ((hic.mono hsub).intervalIntegrable)
      (hic.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hic.continuousAt (Ioi_mem_nhds hx))
  have hTmono : StrictMonoOn T (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    · exact fun x hx => (hTd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hTd x hx).deriv]
      exact inv_pos.mpr (hg1p x hx)
  have hT0 : T x0 = 0 := intervalIntegral.integral_same
  -- `T(X₁(t)) − t` is nondecreasing, `T(X₂(t)) − t` is nonincreasing
  have hD : ∀ (X : ℝ → ℝ) (g : ℝ → ℝ), (∀ t, 0 ≤ t → 0 < X t ∧ HasDerivAt X (g (X t)) t) →
      ∀ t, 0 ≤ t → HasDerivAt (fun u => T (X u) - u) ((g1 (X t))⁻¹ * g (X t) - 1) t :=
    fun X g hX t ht => ((hTd _ (hX t ht).1).comp t (hX t ht).2).sub (hasDerivAt_id t)
  have hm1 : MonotoneOn (fun u => T (X1 u) - u) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t ht => (hD X1 g1 hX1 t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hD X1 g1 hX1 t (interior_subset ht)).differentiableAt
        |>.differentiableWithinAt
    · intro t ht
      rw [(hD X1 g1 hX1 t (interior_subset ht)).deriv,
        inv_mul_cancel₀ (hg1p _ (hX1 t (interior_subset ht)).1).ne']
      simp
  have ha2 : AntitoneOn (fun u => T (X2 u) - u) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t ht => (hD X2 g2 hX2 t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hD X2 g2 hX2 t (interior_subset ht)).differentiableAt
        |>.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hD X2 g2 hX2 t ht').deriv]
      have hp := hX2 t ht'
      have hg := hg1p _ hp.1
      have := hle _ hp.1
      rw [sub_nonpos, inv_mul_le_iff₀ hg, mul_one]
      exact this
  intro t ht
  have e1 := hm1 (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have e2 := ha2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [h1, h2, hT0, sub_zero] at e1 e2
  by_contra hcon
  push Not at hcon
  have := hTmono (hX1 t ht).1 (hX2 t ht).1 hcon
  linarith

/-- Acemoglu, §21.3.2, MS p. 874: "the greater is `ξ`, the slower is technological change and
migration into urban areas" — pathwise: for `ξ₁ ≤ ξ₂` and the same `X(0)`, `X_{ξ₂}(t) ≤ X_{ξ₁}(t)`
and urban employment `L^U(t)` is lower, given that the low-`ξ` equilibrium employment map is
continuous (as in `section_21_3_2_sqrt_eqm`). -/
theorem section_21_3_2_slower_with_xi {φt : ℝ → ℝ} (hanti : StrictAntiOn φt (Ioc 0 1))
    {BA ξ1 ξ2 η ζ x0 : ℝ} (hκ : 0 < BA + ξ1) (hξ : ξ1 ≤ ξ2) (hη : 0 < η) (hx0 : 0 < x0)
    {Lu1 Lu2 X1 X2 : ℝ → ℝ} (hLu1 : ∀ x, 0 < x → communityEnfEqm φt BA ξ1 x (Lu1 x))
    (hLu2 : ∀ x, 0 < x → communityEnfEqm φt BA ξ2 x (Lu2 x)) (hc : ContinuousOn Lu1 (Ioi 0))
    (h1 : X1 0 = x0) (h2 : X2 0 = x0)
    (hX1 : ∀ t, 0 ≤ t → 0 < X1 t ∧ HasDerivAt X1 (η * Lu1 (X1 t) * X1 t ^ ζ) t)
    (hX2 : ∀ t, 0 ≤ t → 0 < X2 t ∧ HasDerivAt X2 (η * Lu2 (X2 t) * X2 t ^ ζ) t) :
    ∀ t, 0 ≤ t → X2 t ≤ X1 t ∧ Lu2 (X2 t) ≤ Lu1 (X1 t) := by
  have hcomp := communityEnf_path_comparison (g1 := fun x => η * Lu1 x * x ^ ζ)
    (g2 := fun x => η * Lu2 x * x ^ ζ) hx0
    ((continuousOn_const.mul hc).mul fun x hx =>
      (Real.continuousAt_rpow_const x ζ (Or.inl (ne_of_gt hx))).continuousWithinAt)
    (fun x hx => mul_pos (mul_pos hη (hLu1 x hx).1.1) (Real.rpow_pos_of_pos hx _))
    (fun x hx => by
      have := section_21_3_2_eqm_anti_xi hanti hx hξ (hLu1 x hx) (hLu2 x hx)
      have hp := Real.rpow_pos_of_pos hx ζ
      gcongr) h1 h2 hX1 hX2
  intro t ht
  have hle := hcomp t ht
  refine ⟨hle, ?_⟩
  have hp1 := (hX1 t ht).1
  have hp2 := (hX2 t ht).1
  exact (section_21_3_2_eqm_anti_xi hanti hp2 hξ (hLu1 _ hp2) (hLu2 _ hp2)).trans
    (section_21_3_2_eqm_mono_X hanti hκ.le hp2 hle (hLu1 _ hp2) (hLu1 _ hp1))

/-- Non-vacuity of `section_21_3_2_no_trap` and `section_21_3_2_slower_with_xi`: with
`φ̃(L) = L^{−1/2}`, `B^A = ξ = 1/2`, `ζ = 0`, `X(0) = 1`, the equilibrium map
`L^U(X) = min{X², 1}` is continuous and `X(t) = 1 + ηt` is an equilibrium path. -/
theorem section_21_3_2_path_instance {η : ℝ} (hη : 0 < η) :
    (∀ x, 0 < x → communityEnfEqm (fun L : ℝ => L ^ (-(1 / 2) : ℝ)) (1 / 2) (1 / 2) x
        (min (x ^ 2) 1)) ∧ ContinuousOn (fun x : ℝ => min (x ^ 2) 1) (Ioi 0) ∧
      ∀ t, 0 ≤ t → 0 < 1 + η * t ∧
        HasDerivAt (fun u => 1 + η * u)
          (η * min ((1 + η * t) ^ 2) 1 * (1 + η * t) ^ (0 : ℝ)) t := by
  refine ⟨fun x hx => ?_, (continuous_pow 2 |>.min continuous_const).continuousOn,
    fun t ht => ⟨by nlinarith, ?_⟩⟩
  · have := section_21_3_2_sqrt_eqm (BA := 1 / 2) (ξ := 1 / 2) (by norm_num) hx
    rwa [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, div_one] at this
  · have h1 : 1 ≤ (1 + η * t) ^ 2 := one_le_pow₀ (by nlinarith)
    rw [min_eq_right h1, Real.rpow_zero, mul_one, mul_one]
    simpa using ((hasDerivAt_id t).const_mul η).const_add 1

end CommunityEnforcement

end Acemoglu.DevelopmentTraps
