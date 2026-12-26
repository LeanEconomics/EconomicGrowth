/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluExpandingVariety.LabEquipmentBGP

/-! # The lab-equipment model: Exercises 13.6 and 13.8

Acemoglu, *Introduction to Modern Economic Growth*, Exercises 13.6 and 13.8 (MS p. 499).

* Exercise 13.6, the model in discrete time (`LabEquipDiscreteEqm`; discount factor written `δ`
  since the book reuses `β`): free entry binds at every date when `δ ≤ 1 < δ(1 + ηπ̄)`
  (`exercise_13_6_free_entry`); then `r = ηπ̄` (the same as in continuous time) and
  consumption grows by the factor `G = (δ(1+ηπ̄))^{1/θ}` (`exercise_13_6_rate`); the TVC kills the
  free constant, so from any `N(0) > 0` the economy grows by `G` from `t = 0`
  (`exercise_13_6_unique`), and the balanced path is an equilibrium (`exercise_13_6_bgp`).
* Exercise 13.8 (1)–(3), a world of closed economies with R&D cost `ζ_j`: each country is the
  model with `η_j/ζ_j`, so it grows at `g_j = (η_jβL_j/ζ_j − ρ_j)/θ` from `t = 0`
  (`exercise_13_8_2`); `g_i = g_j` only on the hyperplane
  `ρ_i − ρ_j = (η_i/ζ_i)βL_i − (η_j/ζ_j)βL_j` (`exercise_13_8_3`); and the mathematical part of
  (4): a country with a lower discount rate (otherwise identical) grows faster and its output
  relative to the other's diverges to infinity (`exercise_13_8_4`).
-/

namespace Acemoglu.ExpandingVariety

open Filter Topology Set

section LabEquipmentDiscrete

/-- Acemoglu, Exercise 13.6 (1), MS p. 499: **an equilibrium of the discrete-time model**.
Preferences `∑δ^t u(C_t)` (CRRA, `θ > 0`); `N_{t+1} = N_t + ηZ_t`, `Z_t ≥ 0`; resources
`C_t + Z_t = κN_t`; `C_t > 0`; the Euler equation `C_{t+1} = C_t(δ(1+r_{t+1}))^{1/θ}`; the value of
a patent `V_t(1 + r_{t+1}) = π̄ + V_{t+1}` (a patent bought at `t` earns from `t+1` on) with
`V_t ≥ 0` (a present value of positive profits); free entry `ηV_t ≤ 1`,
`(ηV_t − 1)Z_t = 0`; and the TVC `N_tV_t/∏_{s=1}^t(1 + r_s) → 0`. -/
structure LabEquipDiscreteEqm (η prof κ δ θ N0 : ℝ) (N C Z r V : ℕ → ℝ) : Prop where
  init : N 0 = N0
  law : ∀ t, N (t + 1) = N t + η * Z t
  z_nonneg : ∀ t, 0 ≤ Z t
  resource : ∀ t, C t + Z t = κ * N t
  c_pos : ∀ t, 0 < C t
  r_gt : ∀ t, 0 < 1 + r t
  euler : ∀ t, C (t + 1) = C t * (δ * (1 + r (t + 1))) ^ (1 / θ)
  value : ∀ t, V t * (1 + r (t + 1)) = prof + V (t + 1)
  value_nonneg : ∀ t, 0 ≤ V t
  free_entry : ∀ t, η * V t ≤ 1
  slack : ∀ t, (η * V t - 1) * Z t = 0
  tvc : Tendsto (fun t => N t * V t / ∏ s ∈ Finset.range t, (1 + r (s + 1))) atTop (𝓝 0)

/-- Acemoglu, Exercise 13.6 (3), MS p. 499: **free entry binds at every date** when
`δ ≤ 1` and `δ(1 + ηπ̄) > 1` (the discrete analogue of `ηβL > ρ`): if `ηV_t < 1`, then `Z_t = 0`, so
`C_{t+1} ≤ C_t`, the Euler equation gives `δ(1 + r_{t+1}) ≤ 1`, and the value falls by at least
`c = π̄ − (1/δ − 1)/η > 0`; it would become negative. -/
theorem exercise_13_6_free_entry {η prof κ δ θ N0 : ℝ} {N C Z r V : ℕ → ℝ}
    (hE : LabEquipDiscreteEqm η prof κ δ θ N0 N C Z r V) (hη : 0 < η) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hθ : 0 < θ) (hgrow : 1 < δ * (1 + η * prof)) : ∀ t, η * V t = 1 := by
  set c := prof - (1 / δ - 1) / η with hc
  have hcpos : 0 < c := by
    simp only [hc]
    rw [sub_pos, div_lt_iff₀ hη, show (1 / δ - 1) = (1 - δ) / δ by field_simp, div_lt_iff₀ hδ]
    nlinarith
  have step : ∀ t, η * V t < 1 → V (t + 1) ≤ V t - c := by
    intro t ht
    have hZ : Z t = 0 := by
      rcases mul_eq_zero.mp (hE.slack t) with h | h
      · linarith
      · exact h
    have hN : N (t + 1) = N t := by rw [hE.law t, hZ, mul_zero, add_zero]
    have hCt : C t = κ * N t := by have := hE.resource t; linarith
    have hC1 : C (t + 1) ≤ C t := by
      have := hE.resource (t + 1)
      have := hE.z_nonneg (t + 1)
      rw [hCt, ← hN]
      linarith
    have hx : δ * (1 + r (t + 1)) ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have h1 : 1 < (δ * (1 + r (t + 1))) ^ (1 / θ) :=
        Real.one_lt_rpow hgt (by positivity)
      have := hE.euler t
      have hCp := hE.c_pos t
      nlinarith
    have hv := hE.value t
    have hV0 := hE.value_nonneg t
    have hVlt : V t < 1 / η := by rw [lt_div_iff₀' hη]; exact ht
    -- `V_{t+1} = (1 + r_{t+1})V_t − π̄ ≤ V_t/δ − π̄ ≤ V_t − c`
    have h1r : 1 + r (t + 1) ≤ 1 / δ := by rw [le_div_iff₀' hδ]; exact hx
    have hA : V (t + 1) ≤ V t * (1 / δ) - prof := by nlinarith
    have hB : V t * (1 / δ) - prof ≤ V t - c := by
      simp only [hc]
      have : V t * (1 / δ - 1) ≤ 1 / η * (1 / δ - 1) := by
        have : 0 ≤ 1 / δ - 1 := by
          rw [sub_nonneg, le_div_iff₀ hδ]
          linarith
        exact mul_le_mul_of_nonneg_right hVlt.le this
      have e : 1 / η * (1 / δ - 1) = (1 / δ - 1) / η := by ring
      nlinarith
    linarith
  intro t0
  by_contra hne
  have hlt : η * V t0 < 1 := lt_of_le_of_ne (hE.free_entry t0) hne
  have hind : ∀ k : ℕ, η * V (t0 + k) < 1 ∧ V (t0 + k) ≤ V t0 - k * c := by
    intro k
    induction k with
    | zero => simpa using hlt
    | succ k ih =>
      have hs := step (t0 + k) ih.1
      rw [← add_assoc]
      refine ⟨?_, ?_⟩
      · have : V (t0 + k + 1) < V (t0 + k) := by linarith
        nlinarith
      · push_cast
        linarith [ih.2]
  obtain ⟨k, hk⟩ := exists_nat_gt (V t0 / c)
  have h1 := (hind k).2
  have h2 := hE.value_nonneg (t0 + k)
  have : V t0 < k * c := by rwa [div_lt_iff₀ hcpos] at hk
  linarith

/-- Acemoglu, Exercise 13.6 (2), MS p. 499: **with free entry binding, `r_{t+1} = ηπ̄`** (the
same interest rate as `r* = ηβL` in continuous time) and consumption grows by
`G = (δ(1 + ηπ̄))^{1/θ}`: `C_t = C_0G^t`. -/
theorem exercise_13_6_rate {η prof κ δ θ N0 : ℝ} {N C Z r V : ℕ → ℝ}
    (hE : LabEquipDiscreteEqm η prof κ δ θ N0 N C Z r V) (hη : 0 < η)
    (hent : ∀ t, η * V t = 1) :
    (∀ t, r (t + 1) = η * prof) ∧
      ∀ t, C t = C 0 * ((δ * (1 + η * prof)) ^ (1 / θ)) ^ t := by
  have hV : ∀ t, V t = 1 / η := fun t => by rw [eq_div_iff hη.ne', mul_comm]; exact hent t
  have hr : ∀ t, r (t + 1) = η * prof := by
    intro t
    have h := hE.value t
    rw [hV t, hV (t + 1)] at h
    field_simp at h
    linarith
  refine ⟨hr, fun t => ?_⟩
  induction t with
  | zero => simp
  | succ t ih => rw [hE.euler t, ih, hr t, pow_succ]; ring

/-- The general solution of `N_{t+1} = bN_t − cG^t` (`b ≠ G`):
`N_t = (N_0 − D)b^t + DG^t` with `D = c/(b − G)`. -/
theorem labEquip_discrete_solution {b c G : ℝ} {N : ℕ → ℝ} (hbG : b - G ≠ 0)
    (hN : ∀ t, N (t + 1) = b * N t - c * G ^ t) :
    ∀ t, N t = (N 0 - c / (b - G)) * b ^ t + c / (b - G) * G ^ t := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hN t, ih, pow_succ, pow_succ]
    field_simp
    ring

/-- Acemoglu, Exercise 13.6 (3), MS p. 499: **no transitional dynamics in discrete time**. If
`δ ≤ 1 < δ(1 + ηπ̄)`, `G = (δ(1+ηπ̄))^{1/θ} < 1 + ηπ̄` (the TVC condition) and `π̄ ≤ κ`, then
in every equilibrium `C_0 = (1 + ηκ − G)N_0/η` and `N_t = N_0G^t`, `C_t = C_0G^t`. -/
theorem exercise_13_6_unique {η prof κ δ θ N0 : ℝ} {N C Z r V : ℕ → ℝ}
    (hE : LabEquipDiscreteEqm η prof κ δ θ N0 N C Z r V) (hη : 0 < η) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hθ : 0 < θ) (hprof : 0 < prof) (hgrow : 1 < δ * (1 + η * prof))
    (htv : (δ * (1 + η * prof)) ^ (1 / θ) < 1 + η * prof) (hκ : prof ≤ κ) :
    C 0 = (1 + η * κ - (δ * (1 + η * prof)) ^ (1 / θ)) * N0 / η ∧
      ∀ t, N t = N0 * ((δ * (1 + η * prof)) ^ (1 / θ)) ^ t ∧
        C t = C 0 * ((δ * (1 + η * prof)) ^ (1 / θ)) ^ t := by
  set G := (δ * (1 + η * prof)) ^ (1 / θ) with hGdef
  set R := 1 + η * prof
  have hent := exercise_13_6_free_entry hE hη hδ hδ1 hθ hgrow
  obtain ⟨hr, hC⟩ := exercise_13_6_rate hE hη hent
  have hV : ∀ t, V t = 1 / η := fun t => by rw [eq_div_iff hη.ne', mul_comm]; exact hent t
  have hG0 : 0 < G := by positivity
  have hR : 0 < R := by positivity
  set b := 1 + η * κ
  have hbR : R ≤ b := by simp only [R, b]; nlinarith
  have hbG : 0 < b - G := by linarith
  have hlaw : ∀ t, N (t + 1) = b * N t - η * C 0 * G ^ t := by
    intro t
    have hz : Z t = κ * N t - C t := by have := hE.resource t; linarith
    rw [hE.law t, hz, hC t]
    simp only [b]
    ring
  have hsol := labEquip_discrete_solution hbG.ne' hlaw
  set D := η * C 0 / (b - G)
  set Ξ := N 0 - D
  have hD : 0 < D := by have := hE.c_pos 0; positivity
  have hprod : ∀ t, ∏ s ∈ Finset.range t, (1 + r (s + 1)) = R ^ t := fun t => by
    rw [Finset.prod_congr rfl (fun s _ => by rw [hr s]), Finset.prod_const, Finset.card_range]
  -- the TVC: `N_t/(ηR^t) = (Ξ/η)(b/R)^t + (D/η)(G/R)^t → 0`
  have hsecond : Tendsto (fun t : ℕ => D / η * (G / R) ^ t) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ G / R)
      (by rw [div_lt_one hR]; exact htv)).const_mul (D / η)
    simpa using this
  have hfirst : Tendsto (fun t : ℕ => Ξ / η * (b / R) ^ t) atTop (𝓝 0) := by
    have h := hE.tvc.sub hsecond
    rw [sub_zero] at h
    refine h.congr fun t => ?_
    rw [hprod t, hV t, hsol t, div_pow, div_pow]
    have : R ^ t ≠ 0 := by positivity
    field_simp
    ring
  have hΞ : Ξ = 0 := by
    have hle : |Ξ / η| ≤ 0 := by
      refine ge_of_tendsto (hfirst.abs.trans (by simp)) (Eventually.of_forall fun t => ?_)
      rw [abs_mul, abs_of_pos (pow_pos (div_pos (by linarith) hR) t)]
      have : 1 ≤ (b / R) ^ t := one_le_pow₀ (by rw [le_div_iff₀ hR]; linarith)
      nlinarith [abs_nonneg (Ξ / η)]
    have h0 : Ξ / η = 0 := abs_nonpos_iff.mp hle
    rcases div_eq_zero_iff.mp h0 with h | h
    · exact h
    · exact absurd h hη.ne'
  have hN0D : N0 = D := by rw [← hE.init]; simp only [Ξ] at hΞ; linarith
  refine ⟨?_, fun t => ⟨?_, hC t⟩⟩
  · rw [hN0D]; simp only [D]; field_simp
  · rw [hsol t, hΞ, hN0D]
    simp

/-- Acemoglu, Exercise 13.6 (2), MS p. 499: **the discrete balanced path is an equilibrium**:
with `1 ≤ G = (δ(1+ηπ̄))^{1/θ} < min(1 + ηπ̄, 1 + ηκ)`, `r ≡ ηπ̄`, `V ≡ 1/η`, `N_t = N_0G^t`,
`C_t = (1 + ηκ − G)N_t/η`, `Z_t = (G − 1)N_t/η`. -/
theorem exercise_13_6_bgp {η prof κ δ θ N0 : ℝ} (hη : 0 < η) (hprof : 0 < prof) (hN0 : 0 < N0)
    (hδ : 0 < δ) (hG1 : 1 ≤ (δ * (1 + η * prof)) ^ (1 / θ))
    (htv : (δ * (1 + η * prof)) ^ (1 / θ) < 1 + η * prof)
    (hκ : (δ * (1 + η * prof)) ^ (1 / θ) < 1 + η * κ) :
    LabEquipDiscreteEqm η prof κ δ θ N0
      (fun t => N0 * ((δ * (1 + η * prof)) ^ (1 / θ)) ^ t)
      (fun t => (1 + η * κ - (δ * (1 + η * prof)) ^ (1 / θ)) / η *
        (N0 * ((δ * (1 + η * prof)) ^ (1 / θ)) ^ t))
      (fun t => ((δ * (1 + η * prof)) ^ (1 / θ) - 1) / η *
        (N0 * ((δ * (1 + η * prof)) ^ (1 / θ)) ^ t))
      (fun _ => η * prof) (fun _ => 1 / η) := by
  set G := (δ * (1 + η * prof)) ^ (1 / θ)
  have hG : 0 < G := by linarith
  have hR : 0 < 1 + η * prof := by positivity
  refine ⟨by simp, fun t => ?_,
    fun t => mul_nonneg (div_nonneg (by linarith) hη.le) (by positivity), fun t => ?_,
    fun t => ?_, fun _ => hR, fun t => ?_, fun _ => ?_, fun _ => by positivity, fun _ => ?_,
    fun _ => ?_, ?_⟩
  · simp only [pow_succ]; field_simp; ring
  · field_simp; ring
  · have : 0 < 1 + η * κ - G := by linarith
    positivity
  · simp only [pow_succ]; ring
  · field_simp; ring
  · rw [mul_one_div_cancel hη.ne']
  · rw [mul_one_div_cancel hη.ne', sub_self, zero_mul]
  · have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ G / (1 + η * prof))
      (by rw [div_lt_one hR]; exact htv)).const_mul (N0 / η)
    rw [mul_zero] at h
    refine h.congr fun t => ?_
    rw [Finset.prod_const, Finset.card_range, div_pow]
    have : (1 + η * prof) ^ t ≠ 0 := by positivity
    field_simp

end LabEquipmentDiscrete

section LabEquipmentWorld

/-- Acemoglu, Exercise 13.8 (1)–(2), MS p. 499: **a world of closed economies**. Country `j`
(labour `L_j`, R&D productivity `η_j`, R&D cost `ζ_j` per unit, discount rate `ρ_j`) is the
lab-equipment model with R&D productivity `η_j/ζ_j`. Under (13.21) for each country, each
country's equilibrium exists and is unique, and its technology grows at the constant rate
`g_j = ((η_j/ζ_j)βL_j − ρ_j)/θ` from `t = 0`. -/
theorem exercise_13_8_2 {ι : Type*} {β θ : ℝ} {L η ζ ρ N0 : ι → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hθ : 0 < θ) (hL : ∀ j, 0 < L j) (hη : ∀ j, 0 < η j) (hζ : ∀ j, 0 < ζ j)
    (hρ : ∀ j, 0 < ρ j) (hN0 : ∀ j, 0 < N0 j)
    (h1 : ∀ j, ρ j < η j / ζ j * β * L j) (h2 : ∀ j, (1 - θ) * (η j / ζ j * β * L j) < ρ j) :
    ∀ j, (∃ N C Z r V : ℝ → ℝ,
        labEquipmentEquilibrium β (η j / ζ j) (L j) (ρ j) θ (N0 j) N C Z r V) ∧
      ∀ N C Z r V : ℝ → ℝ, labEquipmentEquilibrium β (η j / ζ j) (L j) (ρ j) θ (N0 j) N C Z r V →
        ∀ t, 0 ≤ t → N t = N0 j * Real.exp (labEquip_gstar β (η j / ζ j) (L j) (ρ j) θ * t) := by
  intro j
  have h := proposition_13_2 hβ0 hβ1 (div_pos (hη j) (hζ j)) (hL j) (hρ j) hθ (hN0 j) (h1 j) (h2 j)
  exact ⟨h.1, fun N C Z r V hE t ht => ((h.2 N C Z r V hE).2 t ht).2.2.1⟩

/-- Acemoglu, Exercise 13.8 (3), MS p. 499: **different growth rates except in knife-edge
cases**: `g_i = g_j` iff `ρ_i − ρ_j = (η_i/ζ_i)βL_i − (η_j/ζ_j)βL_j`, a single hyperplane in
parameter space (for given technologies, a single value of `ρ_i`). -/
theorem exercise_13_8_3 {β θ ηi Li ρi ηj Lj ρj : ℝ} (hθ : 0 < θ) :
    labEquip_gstar β ηi Li ρi θ = labEquip_gstar β ηj Lj ρj θ ↔
      ρi - ρj = ηi * β * Li - ηj * β * Lj := by
  unfold labEquip_gstar
  rw [div_left_inj' hθ.ne']
  constructor <;> intro h <;> linarith

/-- Acemoglu, Exercise 13.8 (4), MS p. 499, the mathematical claim: **arbitrarily small
differences in discount rates give unbounded income differences**. If two countries differ only
in `ρ_i < ρ_j`, then `g_i > g_j`, and the ratio of outputs `Y_i(t)/Y_j(t)` along their
equilibrium paths `N(0)e^{gt}` tends to infinity. -/
theorem exercise_13_8_4 {β θ η L ρi ρj Ni Nj : ℝ} (hβ1 : β < 1) (hL : 0 < L) (hθ : 0 < θ)
    (hNi : 0 < Ni) (hNj : 0 < Nj) (hρ : ρi < ρj) :
    labEquip_gstar β η L ρj θ < labEquip_gstar β η L ρi θ ∧
      Tendsto (fun t => (Ni * Real.exp (labEquip_gstar β η L ρi θ * t) * L / (1 - β)) /
        (Nj * Real.exp (labEquip_gstar β η L ρj θ * t) * L / (1 - β))) atTop atTop := by
  have hlt : labEquip_gstar β η L ρj θ < labEquip_gstar β η L ρi θ := by
    unfold labEquip_gstar
    exact div_lt_div_of_pos_right (by linarith) hθ
  refine ⟨hlt, ?_⟩
  set d := labEquip_gstar β η L ρi θ - labEquip_gstar β η L ρj θ
  have hd : 0 < d := by simp only [d]; linarith
  have h : Tendsto (fun t => Ni / Nj * Real.exp (d * t)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hd)).const_mul_atTop
      (by positivity)
  refine h.congr' (Eventually.of_forall fun t => ?_)
  have h1β : 0 < 1 - β := by linarith
  rw [show d * t = labEquip_gstar β η L ρi θ * t - labEquip_gstar β η L ρj θ * t by
    simp only [d]; ring, Real.exp_sub]
  have : 0 < Real.exp (labEquip_gstar β η L ρj θ * t) := Real.exp_pos _
  field_simp

end LabEquipmentWorld

end Acemoglu.ExpandingVariety
