/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.MatsuyamaClosed
import AcemogluExpandingVariety.LabEquipmentEquilibrium

/-! # Matsuyama's model with expanding-variety manufacturing (Exercise 20.19)

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 20.19 (MS pp. 847–848). The
manufacturing good is produced as in Chapter 13, `Y^M = (1−β)⁻¹(∫_0^N x^{1−β})(L^M)^β`, machines
cost `1 − β` units of the manufactured good, and new varieties are created with the
lab-equipment technology `Ṅ = χZ` (Chapter 13's `η`, renamed `χ` since `η` is the preference
weight here). Agriculture and preferences are as in §20.3; per-period utility is read as
`η log(c^A − γ^A) + log c^M` (the printed (20.71), `(c^A − γ^A)^η c^M`, has the same static
choice (20.77) but is not concave in spending; see the notes), so the Euler equation in units of
the manufactured good is `ċ^M/c^M = r − ρ` (Chapter 13 with `θ = 1`).

The manufacturing block is reused from Chapter 13: with a constant manufacturing labour input
`n`, the machine price is `1`, `x = n`, profits `βn`, the wage in manufacturing units is
`βN/(1−β)` (`Acemoglu.ExpandingVariety.equation_13_13`), and the dynamic block is the
lab-equipment equilibrium `LabEquipEquilibrium χ 1 (βn) κ(n) ρ 1` of Chapter 13, whose
existence and uniqueness are `labEquip_bgp_equilibrium` and `labEquip_equilibrium_unique`.

* The agricultural block (labour-market clearing, food market, (20.77)) pins `n` by
  `ψ(n) = G(1−n) − ηG'(1−n)(n + (1−β)ρ/(βχ)) = γ^A/B^A` (`matsuyamaVarPsi`,
  `matsuyama_variety_psi_eq`), the analogue of (20.78) with `F(n)/F'(n)` replaced by
  `n + (1−β)ρ/(βχ)`; `ψ` is strictly decreasing (`matsuyama_variety_psi_strictAnti`).
* `exercise_20_19`: under `γ^A/B^A < ψ(ρ/(βχ))` (positive growth; this replaces (20.76)) there is
  an equilibrium with constant manufacturing employment `n̂ ∈ (ρ/(βχ), 1)`; every equilibrium with
  constant employment and positive growth has `n = n̂`, `N`, `c^M` growing at
  `g = χβn̂ − ρ`, constant food output, and `p` falling at rate `g`; `n̂` and `g` are strictly
  increasing in `B^A` (`matsuyama_variety_nhat_strictMono`, `matsuyama_variety_growth_strictMono`).
  These are the qualitative features of Proposition 20.12.
* Not formalised: ruling out equilibria with time-varying manufacturing employment.
-/

namespace Acemoglu.StructuralChange

open Set
open Acemoglu.ExpandingVariety

section MatsuyamaVarietySection

variable {F G : ℝ → ℝ}

/-- Acemoglu, Exercise 20.19, MS p. 847: the analogue of `φ` in the expanding-variety model,
`ψ(n) = G(1−n) − ηG'(1−n)(n + (1−β)ρ/(βχ))`. -/
noncomputable def matsuyamaVarPsi (G : ℝ → ℝ) (η β ρ χ n : ℝ) : ℝ :=
  G (1 - n) - η * deriv G (1 - n) * (n + (1 - β) * ρ / (β * χ))

/-- `ψ` is strictly decreasing on `[0,1]`. -/
theorem matsuyama_variety_psi_strictAnti (hT : MatsuyamaTechnology F G) {η β ρ χ : ℝ}
    (hη : 0 < η) (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ) (hχ : 0 < χ) :
    StrictAntiOn (matsuyamaVarPsi G η β ρ χ) (Icc 0 1) := by
  intro a ha b hb hab
  have hc : 0 ≤ (1 - β) * ρ / (β * χ) := by
    apply div_nonneg (mul_nonneg (by linarith) hρ.le) (by positivity)
  have h1 : G (1 - b) < G (1 - a) :=
    matsuyama_G_strictMono hT (matsuyama_one_sub_mem hb) (matsuyama_one_sub_mem ha)
      (by linarith)
  have h2 : deriv G (1 - a) < deriv G (1 - b) :=
    matsuyama_G_deriv_anti hT (matsuyama_one_sub_mem hb) (matsuyama_one_sub_mem ha)
      (by linarith)
  have hGa := hT.G_deriv_pos _ (matsuyama_one_sub_mem ha)
  have h4 : deriv G (1 - a) * (a + (1 - β) * ρ / (β * χ)) ≤
      deriv G (1 - b) * (b + (1 - β) * ρ / (β * χ)) :=
    mul_le_mul h2.le (by linarith) (by linarith [ha.1]) (by linarith)
  have := mul_le_mul_of_nonneg_left h4 hη.le
  unfold matsuyamaVarPsi
  nlinarith

/-- The positive-growth threshold `ρ/(βχ)`: `χβn > ρ` iff `n > ρ/(βχ)`. -/
theorem matsuyama_variety_threshold {β ρ χ n : ℝ} (hβ0 : 0 < β) (hχ : 0 < χ) :
    ρ / (β * χ) < n ↔ ρ < χ * (β * n) := by
  rw [div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

open Classical in
/-- Acemoglu, Exercise 20.19, MS p. 847: the equilibrium manufacturing employment
`n̂ = ψ⁻¹(γ^A/B^A)` (the unique root in `(0,1)`; `0` if there is none). -/
noncomputable def matsuyamaVarNhat (G : ℝ → ℝ) (η β ρ χ γA BA : ℝ) : ℝ :=
  if h : ∃ n, n ∈ Ioo (0 : ℝ) 1 ∧ matsuyamaVarPsi G η β ρ χ n = γA / BA then h.choose else 0

/-- Existence of `n̂`: if `0 < γ^A/B^A < ψ(ρ/(βχ))` and `ρ/(βχ) < 1`, then
`n̂ ∈ (ρ/(βχ), 1)` and `ψ(n̂) = γ^A/B^A`; it is the only root in `(0,1)`. -/
theorem matsuyama_variety_nhat_spec (hT : MatsuyamaTechnology F G) {η β ρ χ γA BA : ℝ}
    (hη : 0 < η) (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ) (hχ : 0 < χ) (hγ : 0 < γA)
    (hB : 0 < BA) (hmin : ρ / (β * χ) < 1)
    (hroot : γA / BA < matsuyamaVarPsi G η β ρ χ (ρ / (β * χ))) :
    matsuyamaVarNhat G η β ρ χ γA BA ∈ Ioo (ρ / (β * χ)) 1 ∧
      matsuyamaVarPsi G η β ρ χ (matsuyamaVarNhat G η β ρ χ γA BA) = γA / BA ∧
      ∀ n ∈ Ioo (0 : ℝ) 1, matsuyamaVarPsi G η β ρ χ n = γA / BA →
        n = matsuyamaVarNhat G η β ρ χ γA BA := by
  set a := ρ / (β * χ) with had
  have ha0 : 0 < a := by positivity
  have hanti := matsuyama_variety_psi_strictAnti hT hη hβ0 hβ1 hρ hχ
  have hcont : ContinuousOn (matsuyamaVarPsi G η β ρ χ) (Icc a 1) := by
    have hG := (matsuyama_G_differentiable hT).continuous
    have hG' := hT.G_contDiff.continuous_deriv le_rfl
    have h1 : Continuous fun n : ℝ => 1 - n := continuous_const.sub continuous_id
    unfold matsuyamaVarPsi
    exact ((hG.comp h1).sub ((continuous_const.mul (hG'.comp h1)).mul
      (continuous_id.add continuous_const))).continuousOn
  have hpsi1 : matsuyamaVarPsi G η β ρ χ 1 < 0 := by
    have hG0 := hT.G_deriv_pos 0 ⟨le_rfl, zero_le_one⟩
    have hc : 0 < 1 + (1 - β) * ρ / (β * χ) := by
      have : 0 ≤ (1 - β) * ρ / (β * χ) :=
        div_nonneg (mul_nonneg (by linarith) hρ.le) (by positivity)
      linarith
    simp only [matsuyamaVarPsi, sub_self, hT.G_zero, zero_sub, neg_lt_zero]
    positivity
  have hy : γA / BA ∈ Icc (matsuyamaVarPsi G η β ρ χ 1) (matsuyamaVarPsi G η β ρ χ a) :=
    ⟨by linarith [div_pos hγ hB], hroot.le⟩
  obtain ⟨n, hn, hψ⟩ := intermediate_value_Icc' hmin.le hcont hy
  have hna : n ≠ a := by rintro rfl; linarith
  have hn1 : n ≠ 1 := by rintro rfl; linarith [div_pos hγ hB]
  have hnI : n ∈ Ioo a 1 := ⟨lt_of_le_of_ne hn.1 (Ne.symm hna), lt_of_le_of_ne hn.2 hn1⟩
  have hn01 : n ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hnI.1], hnI.2⟩
  have hex : ∃ n, n ∈ Ioo (0 : ℝ) 1 ∧ matsuyamaVarPsi G η β ρ χ n = γA / BA := ⟨n, hn01, hψ⟩
  have huniq : ∀ m ∈ Ioo (0 : ℝ) 1, matsuyamaVarPsi G η β ρ χ m = γA / BA → m = n :=
    fun m hm hψm => hanti.injOn (Ioo_subset_Icc_self hm) (Ioo_subset_Icc_self hn01)
      (hψm.trans hψ.symm)
  have hch : matsuyamaVarNhat G η β ρ χ γA BA = n := by
    unfold matsuyamaVarNhat
    split_ifs
    exact huniq _ hex.choose_spec.1 hex.choose_spec.2
  rw [hch]
  exact ⟨hnI, hψ, huniq⟩

/-- The growth rate `g = χβn̂ − ρ` (Chapter 13's `(r* − ρ)/θ` with `θ = 1`, `r* = χβn̂`). -/
theorem matsuyama_variety_g_eq (β ρ χ n : ℝ) :
    labEquip_g χ 1 (β * n) ρ 1 = χ * β * n - ρ := by
  unfold labEquip_g labEquip_rstar; ring

/-- The key identity: `((1−β)/β)(κ − g/χ) = n + (1−β)ρ/(βχ)`, with `κ = β(2−β)n/(1−β)` and
`g = χβn − ρ`. -/
theorem matsuyama_variety_identity {β ρ χ n : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hχ : 0 < χ) :
    (1 - β) / β * (labEquip_kappa β n - labEquip_g χ 1 (β * n) ρ 1 / χ) =
      n + (1 - β) * ρ / (β * χ) := by
  have h1β : (1 - β) ≠ 0 := by linarith
  rw [matsuyama_variety_g_eq]
  unfold labEquip_kappa
  field_simp
  ring

/-- Acemoglu, Exercise 20.19, MS pp. 847–848: **an equilibrium with constant manufacturing
employment `n`**. The manufacturing block is Chapter 13's lab-equipment equilibrium with labour
`n` (machine price `1`, `x = n`, profit `βn`, net output `κ(n)N`, `Ṅ = χZ`, free entry, the
Euler equation `ċ^M/c^M = r − ρ`, TVC); `p` is the price of the manufactured good in food units;
the wage `B^AG'(1−n)` equals `p` times the marginal product `βN/(1−β)` of manufacturing labour
(13.13); the household splits spending as in (20.77); food consumption equals food output. -/
structure MatsuyamaVarietyEquilibrium (G : ℝ → ℝ) (η γA BA β χ ρ N0 nM : ℝ)
    (N cM Z r V p cA : ℝ → ℝ) : Prop where
  interior : nM ∈ Ioo (0 : ℝ) 1
  manufacturing : LabEquipEquilibrium χ 1 (β * nM) (labEquip_kappa β nM) ρ 1 N0 N cM Z r V
  price_pos : ∀ t, 0 ≤ t → 0 < p t
  wage : ∀ t, 0 ≤ t → BA * deriv G (1 - nM) = p t * (β / (1 - β) * N t)
  household : ∀ t, 0 ≤ t →
    MatsuyamaHouseholdChoice η γA (p t) (cA t + p t * cM t) (cA t) (cM t)
  clearA : ∀ t, 0 ≤ t → cA t = BA * G (1 - nM)

/-- The wage condition is the value of the marginal product of manufacturing labour: at
`x = n`, `∂Y^M/∂L^M = βN/(1−β)` (Chapter 13, (13.13)). -/
theorem matsuyama_variety_marginal_product {β N n : ℝ} (hn : 0 < n) :
    HasDerivAt (fun l => labEquip_output β N n l) (β / (1 - β) * N) n :=
  equation_13_13 hn

variable {η γA BA β χ ρ N0 nM : ℝ} {N cM Z r V p cA : ℝ → ℝ}

/-- Acemoglu, Exercise 20.19: in an equilibrium with constant employment, positive growth
(`ρ < χβn`) and `ρ, χ > 0`, `0 < β < 1`, `N(0) > 0`, the manufacturing block grows at
`g = χβn − ρ` from `t = 0` (Chapter 13's `labEquip_equilibrium_unique`), and `ψ(n) = γ^A/B^A`. -/
theorem matsuyama_variety_psi_eq (hη : 0 < η) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hρ : 0 < ρ) (hχ : 0 < χ) (hN0 : 0 < N0) (hB : 0 < BA)
    (hE : MatsuyamaVarietyEquilibrium G η γA BA β χ ρ N0 nM N cM Z r V p cA)
    (hgrow : ρ < χ * (β * nM)) :
    matsuyamaVarPsi G η β ρ χ nM = γA / BA ∧
      cM 0 = (labEquip_kappa β nM - labEquip_g χ 1 (β * nM) ρ 1 / χ) * N0 ∧
      ∀ t, 0 ≤ t → r t = χ * β * nM ∧ N t = N0 * Real.exp ((χ * β * nM - ρ) * t) ∧
        cM t = cM 0 * Real.exp ((χ * β * nM - ρ) * t) := by
  have hn := hE.interior
  have hprof : 0 < β * nM := mul_pos hβ0 hn.1
  have h1β : 0 < 1 - β := by linarith
  have hκ : labEquip_rstar χ 1 (β * nM) ≤ χ * labEquip_kappa β nM := by
    unfold labEquip_rstar labEquip_kappa
    rw [div_one, mul_div_assoc', le_div_iff₀ h1β]
    have : 0 < χ * β * nM := mul_pos (mul_pos hχ hβ0) hn.1
    nlinarith
  have hg : labEquip_g χ 1 (β * nM) ρ 1 < labEquip_rstar χ 1 (β * nM) := by
    unfold labEquip_g; rw [div_one]; linarith
  obtain ⟨hC0, hpath⟩ := (labEquip_equilibrium_unique hχ one_pos hprof hρ one_pos hN0
    (by linarith) hg hκ).2 N cM Z r V hE.manufacturing
  rw [matsuyama_variety_g_eq] at hC0 hpath
  refine ⟨?_, by rw [matsuyama_variety_g_eq]; exact hC0, fun t ht => ⟨?_, (hpath t ht).2.2.1,
    (hpath t ht).2.2.2.1⟩⟩
  · -- the static block at `t = 0`
    have hp := hE.price_pos 0 le_rfl
    obtain ⟨ha, hm, hb, _⟩ := hE.household 0 le_rfl
    have hfoc := ((equation_20_77 hη hp (by nlinarith)).mp (hE.household 0 le_rfl)).1
    rw [hE.clearA 0 le_rfl] at hfoc
    have hw := hE.wage 0 le_rfl
    have hN00 : N 0 = N0 := hE.manufacturing.init
    rw [hN00] at hw
    have hp0 : p 0 = BA * deriv G (1 - nM) * (1 - β) / (β * N0) := by
      rw [eq_div_iff (by positivity), hw]; field_simp
    rw [hp0, hC0] at hfoc
    have hid := matsuyama_variety_identity (ρ := ρ) (n := nM) hβ0 hβ1 hχ
    rw [matsuyama_variety_g_eq] at hid
    unfold matsuyamaVarPsi
    rw [eq_div_iff hB.ne', ← hid]
    have : η * (BA * deriv G (1 - nM) * (1 - β) / (β * N0)) *
        ((labEquip_kappa β nM - (χ * β * nM - ρ) / χ) * N0) =
        η * deriv G (1 - nM) * ((1 - β) / β * (labEquip_kappa β nM - (χ * β * nM - ρ) / χ)) *
          BA := by
      field_simp
    linarith
  · have := (hpath t ht).1
    rw [this]; unfold labEquip_rstar; ring

/-- Acemoglu, Exercise 20.19, MS pp. 847–848: **Matsuyama with expanding varieties**. Suppose
`η, χ, ρ, N(0), γ^A, B^A > 0`, `0 < β < 1`, `ρ/(βχ) < 1` and `γ^A/B^A < ψ(ρ/(βχ))`. Then
(1) an equilibrium with constant manufacturing employment `n̂ = ψ⁻¹(γ^A/B^A)` exists;
(2) every equilibrium with constant employment `n` and positive growth has `n = n̂`, the number of
varieties and manufacturing consumption grow at `g = χβn̂ − ρ > 0` from `t = 0`, the interest rate
is `χβn̂`, food output is constant at `B^AG(1−n̂)`, and the price of manufactures falls at
rate `g`. (Comparative statics in `B^A`: `matsuyama_variety_nhat_strictMono`,
`matsuyama_variety_growth_strictMono`.) -/
theorem exercise_20_19 (hT : MatsuyamaTechnology F G) (hη : 0 < η) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hρ : 0 < ρ) (hχ : 0 < χ) (hN0 : 0 < N0) (hγ : 0 < γA) (hB : 0 < BA)
    (hmin : ρ / (β * χ) < 1) (hroot : γA / BA < matsuyamaVarPsi G η β ρ χ (ρ / (β * χ))) :
    (∃ N cM Z r V p cA : ℝ → ℝ, MatsuyamaVarietyEquilibrium G η γA BA β χ ρ N0
      (matsuyamaVarNhat G η β ρ χ γA BA) N cM Z r V p cA) ∧
    0 < χ * β * matsuyamaVarNhat G η β ρ χ γA BA - ρ ∧
    ∀ (n : ℝ) (N cM Z r V p cA : ℝ → ℝ),
      MatsuyamaVarietyEquilibrium G η γA BA β χ ρ N0 n N cM Z r V p cA → ρ < χ * (β * n) →
      n = matsuyamaVarNhat G η β ρ χ γA BA ∧ ∀ t, 0 ≤ t →
        r t = χ * β * n ∧ N t = N0 * Real.exp ((χ * β * n - ρ) * t) ∧
        cM t = cM 0 * Real.exp ((χ * β * n - ρ) * t) ∧ cA t = BA * G (1 - n) ∧
        p t = p 0 * Real.exp (-((χ * β * n - ρ) * t)) := by
  obtain ⟨hnI, hψ, huniq⟩ := matsuyama_variety_nhat_spec hT hη hβ0 hβ1 hρ hχ hγ hB hmin hroot
  set nh := matsuyamaVarNhat G η β ρ χ γA BA
  have hn01 : nh ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans (by positivity) hnI.1, hnI.2⟩
  have hgrow : ρ < χ * (β * nh) := (matsuyama_variety_threshold hβ0 hχ).mp hnI.1
  have h1β : 0 < 1 - β := by linarith
  refine ⟨?_, by nlinarith, fun n N cM Z r V p cA hE hgr => ?_⟩
  · -- existence: Chapter 13's balanced path with labour `n̂`, plus the agricultural block
    set g := labEquip_g χ 1 (β * nh) ρ 1 with hgd
    have hgeq : g = χ * β * nh - ρ := matsuyama_variety_g_eq β ρ χ nh
    have hprof : 0 < β * nh := mul_pos hβ0 hn01.1
    have hg0 : 0 ≤ g := by rw [hgeq]; nlinarith
    have hg : g < labEquip_rstar χ 1 (β * nh) := by
      rw [hgeq]; unfold labEquip_rstar; rw [div_one]; nlinarith
    have hκ : g < χ * labEquip_kappa β nh := by
      have : labEquip_rstar χ 1 (β * nh) ≤ χ * labEquip_kappa β nh := by
        unfold labEquip_rstar labEquip_kappa
        rw [div_one, mul_div_assoc', le_div_iff₀ h1β]
        have : 0 < χ * β * nh := mul_pos (mul_pos hχ hβ0) hn01.1
        nlinarith
      linarith
    have hM := labEquip_bgp_equilibrium hχ one_pos hprof hN0 hg0 hg hκ
    have hc : 0 < labEquip_kappa β nh - g / χ := by
      rw [sub_pos, div_lt_iff₀ hχ]; linarith
    have hGd := hT.G_deriv_pos (1 - nh) (matsuyama_one_sub_mem (Ioo_subset_Icc_self hn01))
    set Nf : ℝ → ℝ := fun t => N0 * Real.exp (g * t) with hNf
    have hNpos : ∀ t, 0 < Nf t := fun t => by positivity
    set pf : ℝ → ℝ := fun t => BA * deriv G (1 - nh) * (1 - β) / (β * Nf t) with hpf
    have hppos : ∀ t, 0 < pf t := fun t => by have := hNpos t; simp only [hpf]; positivity
    refine ⟨Nf, fun t => (labEquip_kappa β nh - g / χ) * N0 * Real.exp (g * t),
      fun t => g / χ * N0 * Real.exp (g * t), fun _ => labEquip_rstar χ 1 (β * nh),
      fun _ => 1 / χ, pf, fun _ => BA * G (1 - nh), hn01, hM, fun t _ => hppos t,
      fun t _ => ?_, fun t _ => ?_, fun _ _ => rfl⟩
    · simp only [hpf]; have := (hNpos t).ne'; field_simp
    · have hpc : pf t * ((labEquip_kappa β nh - g / χ) * N0 * Real.exp (g * t)) =
          BA * deriv G (1 - nh) * ((1 - β) / β * (labEquip_kappa β nh - g / χ)) := by
        simp only [hpf, hNf]; have := (Real.exp_pos (g * t)).ne'; field_simp
      have hfoc : BA * G (1 - nh) =
          γA + η * pf t * ((labEquip_kappa β nh - g / χ) * N0 * Real.exp (g * t)) := by
        rw [mul_assoc η, hpc, hgd, matsuyama_variety_identity hβ0 hβ1 hχ]
        unfold matsuyamaVarPsi at hψ
        rw [eq_div_iff hB.ne'] at hψ
        linarith
      have hpm : 0 < pf t * ((labEquip_kappa β nh - g / χ) * N0 * Real.exp (g * t)) := by
        have := hppos t; positivity
      exact (equation_20_77 hη (hppos t) (by nlinarith)).mpr ⟨hfoc, rfl⟩
  · obtain ⟨hψn, hC0, hpath⟩ := matsuyama_variety_psi_eq hη hβ0 hβ1 hρ hχ hN0 hB hE hgr
    have hn := huniq n hE.interior hψn
    refine ⟨hn, fun t ht => ⟨(hpath t ht).1, (hpath t ht).2.1, (hpath t ht).2.2,
      hE.clearA t ht, ?_⟩⟩
    have hw0 := hE.wage 0 le_rfl
    have hwt := hE.wage t ht
    have hN0' : N 0 = N0 := hE.manufacturing.init
    rw [(hpath t ht).2.1] at hwt
    rw [hN0'] at hw0
    have hp0 := hE.price_pos 0 le_rfl
    have hpt := hE.price_pos t ht
    have he := Real.exp_pos ((χ * β * n - ρ) * t)
    have hβ' : 0 < β / (1 - β) := div_pos hβ0 h1β
    -- `p(t)N(t) = p(0)N(0)`
    have hkey : p t * Real.exp ((χ * β * n - ρ) * t) = p 0 := by
      have : p t * (β / (1 - β) * (N0 * Real.exp ((χ * β * n - ρ) * t))) =
          p 0 * (β / (1 - β) * N0) := by rw [← hwt, ← hw0]
      have h2 : (β / (1 - β) * N0) * (p t * Real.exp ((χ * β * n - ρ) * t) - p 0) = 0 := by
        linarith
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h (by positivity)
      · linarith
    rw [Real.exp_neg, ← hkey]
    field_simp

/-- Acemoglu, Exercise 20.19: **`n̂` is strictly increasing in `B^A`** (on the set of `B^A > 0`
with `γ^A/B^A < ψ(ρ/(βχ))`). -/
theorem matsuyama_variety_nhat_strictMono (hT : MatsuyamaTechnology F G) {η β ρ χ γA : ℝ}
    (hη : 0 < η) (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ) (hχ : 0 < χ) (hγ : 0 < γA)
    (hmin : ρ / (β * χ) < 1) :
    StrictMonoOn (fun B => matsuyamaVarNhat G η β ρ χ γA B)
      {B | 0 < B ∧ γA / B < matsuyamaVarPsi G η β ρ χ (ρ / (β * χ))} := by
  intro B1 hB1 B2 hB2 hlt
  obtain ⟨hn1, hψ1, _⟩ := matsuyama_variety_nhat_spec hT hη hβ0 hβ1 hρ hχ hγ hB1.1 hmin hB1.2
  obtain ⟨hn2, hψ2, _⟩ := matsuyama_variety_nhat_spec hT hη hβ0 hβ1 hρ hχ hγ hB2.1 hmin hB2.2
  have ha : 0 < ρ / (β * χ) := by positivity
  have m1 : matsuyamaVarNhat G η β ρ χ γA B1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hn1.1], hn1.2.le⟩
  have m2 : matsuyamaVarNhat G η β ρ χ γA B2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hn2.1], hn2.2.le⟩
  by_contra hle
  push Not at hle
  have hanti := (matsuyama_variety_psi_strictAnti hT hη hβ0 hβ1 hρ hχ).antitoneOn m2 m1 hle
  rw [hψ1, hψ2] at hanti
  have : γA / B2 < γA / B1 := div_lt_div_of_pos_left hγ hB1.1 hlt
  linarith

/-- Acemoglu, Exercise 20.19: **the growth rate `χβn̂ − ρ` is strictly increasing in `B^A`**. -/
theorem matsuyama_variety_growth_strictMono (hT : MatsuyamaTechnology F G) {η β ρ χ γA : ℝ}
    (hη : 0 < η) (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ) (hχ : 0 < χ) (hγ : 0 < γA)
    (hmin : ρ / (β * χ) < 1) :
    StrictMonoOn (fun B => χ * β * matsuyamaVarNhat G η β ρ χ γA B - ρ)
      {B | 0 < B ∧ γA / B < matsuyamaVarPsi G η β ρ χ (ρ / (β * χ))} := by
  intro B1 hB1 B2 hB2 hlt
  have := matsuyama_variety_nhat_strictMono hT hη hβ0 hβ1 hρ hχ hγ hmin hB1 hB2 hlt
  simp only at this ⊢
  have hcb : 0 < χ * β := mul_pos hχ hβ0
  nlinarith

/-- Non-vacuity of `exercise_20_19`: `G = x − x²/4`, `η = 1`, `β = 1/2`, `ρ = 1/10`, `χ = 1`,
`γ^A = 1/10`, `B^A = 1`: `ρ/(βχ) = 1/5 < 1` and `γ^A/B^A = 1/10 < ψ(1/5) = 23/50`. -/
theorem exercise_20_19_instance :
    (1 / 10 : ℝ) / (1 / 2 * 1) < 1 ∧
      (1 / 10 : ℝ) / 1 <
        matsuyamaVarPsi (fun y : ℝ => y - y ^ 2 / 4) 1 (1 / 2) (1 / 10) 1
          ((1 / 10) / (1 / 2 * 1)) := by
  refine ⟨by norm_num, ?_⟩
  unfold matsuyamaVarPsi
  rw [matsuyama_example_deriv]
  norm_num

end MatsuyamaVarietySection

end Acemoglu.StructuralChange
