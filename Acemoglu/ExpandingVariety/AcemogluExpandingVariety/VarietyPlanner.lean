/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluExpandingVariety.LabEquipmentBGP

/-! # The lab-equipment model: the Pareto optimum and Proposition 13.3

Acemoglu, *Introduction to Modern Economic Growth*, §13.1.5 (MS pp. 481–483) and Exercises
13.9–13.11 (MS p. 500). With `a = η(1−β)^{−1/β}βL`, the planner's problem is the AK problem
`Ṅ = aN − ηC`; writing `k = N/η` it is AKMM's AK planner `k̇ = ak − C`, so AKMM's `ak_optimal`
and `ak_footnote_24_unique` apply.

* The static problem: `x^S = (1−β)^{−1/β}L` maximises output net of machine costs
  (`varietyPlanner_static`, from AKMM `eq_13_A_16`), `Y^S = (1−β)^{−1/β}NL`, net output
  `Ỹ^S = (1−β)^{−1/β}βNL` (`varietyPlanner_output`); the equilibrium's machine use `x = L` gives
  strictly less net output, `κ < (1−β)^{−1/β}βL` (`varietyPlanner_kappa_lt`).
* (13.22) / Exercise 13.9: the Hamiltonian conditions give `Ċ/C = (a − ρ)/θ` (`equation_13_22`,
  from AKMM `eq_13_19`); `g^S > g*` (`varietyPlanner_gS_gt`).
* Proposition 13.3, **corrected**: with the missing hypothesis `ρ > (1−θ)a` the path
  `N = N(0)e^{g^S t}` is catching-up optimal from every `N(0) > 0` (`proposition_13_3`), and
  the equilibrium is Pareto suboptimal: along the equilibrium technology path the planner can give
  strictly more consumption at every date (`proposition_13_3_suboptimal`).
* Exercise 13.11: the planner's Euler path satisfying the planner's TVC is unique and grows at
  `g^S` from `t = 0` (`exercise_13_11`).
* Exercise 13.10 and the printed Proposition 13.3: if `(1−θ)a > ρ` no Euler path is feasible
  (`exercise_13_10_general`); at `β = θ = 1/2`, `η = L = 1`, `ρ = 2/5`, (13.21) holds, so the
  equilibrium exists and satisfies its TVC, but the planner's path does not exist
  (`exercise_13_10`, `proposition_13_3_printed_false`).
-/

namespace Acemoglu.ExpandingVariety

open Filter Topology Set MeasureTheory

section VarietyPlanner

/-- Acemoglu, MS p. 482: the planner's AK coefficient `a = η(1−β)^{−1/β}βL`. -/
noncomputable def varietyPlanner_a (β η L : ℝ) : ℝ := η * (1 - β) ^ (-(1 / β)) * β * L

/-- Acemoglu, (13.22), MS p. 482: the planner's growth rate `g^S = (a − ρ)/θ`. -/
noncomputable def varietyPlanner_gS (β η L ρ θ : ℝ) : ℝ := (varietyPlanner_a β η L - ρ) / θ

/-- Acemoglu, MS p. 481: **the planner's static problem**. Output net of machine costs per
variety, `(1−β)⁻¹L^βx^{1−β} − (1−β)x`, is maximised over `x ≥ 0` at `x^S = (1−β)^{−1/β}L`, where
`L^β(x^S)^{−β} = 1 − β`. From AKMM `eq_13_A_16` (`A = 1`, `φ = β`, `ψ = 1−β`). -/
theorem varietyPlanner_static {β L x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L)
    (hx : 0 ≤ x) :
    1 / (1 - β) * L ^ β * x ^ (1 - β) - (1 - β) * x ≤
        1 / (1 - β) * L ^ β * ((1 - β) ^ (-(1 / β)) * L) ^ (1 - β) -
          (1 - β) * ((1 - β) ^ (-(1 / β)) * L) ∧
      L ^ β * ((1 - β) ^ (-(1 / β)) * L) ^ (-β) = 1 - β := by
  have h1β : 0 < 1 - β := by linarith
  have h := AKMM.Growth.eq_13_A_16 (A := 1) one_pos hβ0 hβ1 h1β hL hx
  rw [labEquip_rpow_neg_inv h1β]
  simpa using h

/-- Acemoglu, MS pp. 481–482: with `x = x^S` for every variety, `Y^S = (1−β)^{−1/β}NL` and net
output `Y^S − (1−β)Nx^S = (1−β)^{−1/β}βNL`. -/
theorem varietyPlanner_output {β N L : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L) :
    labEquip_output β N ((1 - β) ^ (-(1 / β)) * L) L = (1 - β) ^ (-(1 / β)) * N * L ∧
      labEquip_output β N ((1 - β) ^ (-(1 / β)) * L) L -
          (1 - β) * (N * ((1 - β) ^ (-(1 / β)) * L)) =
        (1 - β) ^ (-(1 / β)) * β * N * L := by
  have h1β : 0 < 1 - β := by linarith
  have hY : labEquip_output β N ((1 - β) ^ (-(1 / β)) * L) L = (1 - β) ^ (-(1 / β)) * N * L := by
    unfold labEquip_output
    rw [Real.mul_rpow (by positivity) hL.le, ← Real.rpow_mul h1β.le]
    have e1 : L ^ (1 - β) * L ^ β = L := by
      rw [← Real.rpow_add hL, show 1 - β + β = 1 by ring, Real.rpow_one]
    have e2 : (1 - β) ^ (-(1 / β) * (1 - β)) = (1 - β) ^ (-(1 / β)) * (1 - β) := by
      rw [show -(1 / β) * (1 - β) = -(1 / β) + 1 by field_simp; ring, Real.rpow_add h1β,
        Real.rpow_one]
    rw [e2]
    calc 1 / (1 - β) * (N * ((1 - β) ^ (-(1 / β)) * (1 - β) * L ^ (1 - β))) * L ^ β
        = (1 - β) ^ (-(1 / β)) * N * (L ^ (1 - β) * L ^ β) * ((1 - β) * (1 / (1 - β))) := by
          ring
      _ = (1 - β) ^ (-(1 / β)) * N * L := by
          rw [e1, mul_one_div_cancel h1β.ne', mul_one]
  refine ⟨hY, ?_⟩
  rw [hY]
  ring

/-- Strict tangent inequality for `y^α`, `0 < α < 1`, at `x > 0`, for `y ≥ 0`, `y ≠ x`. -/
theorem varietyPlanner_rpow_tangent_strict {α x y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x)
    (hy : 0 ≤ y) (hne : y ≠ x) : y ^ α < x ^ α + α * x ^ (α - 1) * (y - x) := by
  have hs : y / x - 1 ≠ 0 := by
    intro h
    apply hne
    have : y / x = 1 := by linarith
    rwa [div_eq_one_iff_eq hx.ne'] at this
  have hb := rpow_one_add_lt_one_add_mul_self (s := y / x - 1) (by
    have : 0 ≤ y / x := div_nonneg hy hx.le
    linarith) hs hα0 hα1
  rw [show 1 + (y / x - 1) = y / x by ring, Real.div_rpow hy hx.le] at hb
  have hxa : 0 < x ^ α := by positivity
  rw [div_lt_iff₀ hxa] at hb
  rw [Real.rpow_sub_one hx.ne']
  have : x ^ α / x * (y - x) = x ^ α * (y / x - 1) := by field_simp
  rw [mul_assoc, this]
  linarith

/-- Acemoglu, MS p. 482: **the equilibrium wastes net output**. Using `x = L` instead of `x^S`,
net output per variety is `κ = β(2−β)L/(1−β)`, strictly below the planner's
`(1−β)^{−1/β}βL`. -/
theorem varietyPlanner_kappa_lt {β L : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L) :
    labEquip_kappa β L < (1 - β) ^ (-(1 / β)) * β * L := by
  have h1β : 0 < 1 - β := by linarith
  set xs := (1 - β) ^ (-(1 / β)) * L with hxs
  have hgt1 : 1 < (1 - β) ^ (-(1 / β)) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg h1β (by linarith) (by
      have : 0 < 1 / β := by positivity
      linarith)
  have hxpos : 0 < xs := by positivity
  have hne : L ≠ xs := by
    intro h
    have : 1 * L < (1 - β) ^ (-(1 / β)) * L := mul_lt_mul_of_pos_right hgt1 hL
    rw [← hxs] at this
    linarith
  have hfoc := (varietyPlanner_static hβ0 hβ1 hL hL.le).2
  rw [← hxs] at hfoc
  have htan := varietyPlanner_rpow_tangent_strict (α := 1 - β) h1β (by linarith) hxpos hL.le hne
  have hslope : 1 / (1 - β) * L ^ β * ((1 - β) * xs ^ (1 - β - 1)) = 1 - β := by
    rw [show 1 - β - 1 = -β by ring, ← hfoc]
    field_simp
  have hc : 0 < 1 / (1 - β) * L ^ β := by positivity
  have hlt : 1 / (1 - β) * L ^ β * L ^ (1 - β) - (1 - β) * L <
      1 / (1 - β) * L ^ β * xs ^ (1 - β) - (1 - β) * xs := by
    have := mul_lt_mul_of_pos_left htan hc
    nlinarith
  have hL1 : 1 / (1 - β) * L ^ β * L ^ (1 - β) - (1 - β) * L = labEquip_kappa β L := by
    rw [mul_assoc, ← Real.rpow_add hL, show β + (1 - β) = 1 by ring, Real.rpow_one]
    unfold labEquip_kappa
    field_simp
    ring
  have hxs1 : 1 / (1 - β) * L ^ β * xs ^ (1 - β) - (1 - β) * xs =
      (1 - β) ^ (-(1 / β)) * β * L := by
    have h := (varietyPlanner_output (N := 1) hβ0 hβ1 hL).2
    unfold labEquip_output at h
    rw [← hxs] at h
    linear_combination h
  linarith

/-- Acemoglu, (13.22) and Exercise 13.9, MS pp. 482, 500: **the planner's Euler equation**. With
the current-value Hamiltonian `u(C) + μ(aN − ηC)`, the conditions `C^{−θ} = ημ` (at all dates)
and `μ̇ = ρμ − aμ` give `Ċ/C = (a − ρ)/θ`. From AKMM `eq_13_19` with the present-value costate
`λ = e^{−ρt}ημ`. -/
theorem equation_13_22 {a η ρ θ t cdot : ℝ} {C μ : ℝ → ℝ} (hθ : 0 < θ) (hC : 0 < C t)
    (hcd : HasDerivAt C cdot t) (hfoc : ∀ s, C s ^ (-θ) = η * μ s)
    (hcost : HasDerivAt μ (ρ * μ t - a * μ t) t) :
    cdot / C t = (a - ρ) / θ := by
  have hlam : HasDerivAt (fun s => Real.exp (-ρ * s) * (η * μ s))
      (-((Real.exp (-ρ * t) * (η * μ t)) * (a - 0))) t := by
    have h := (((hasDerivAt_id' t).const_mul (-ρ)).exp).mul (hcost.const_mul η)
    convert h using 1
    ring
  have h := AKMM.Growth.eq_13_19 (A := a) (δ := 0) (ρ := ρ) (σ := θ) (n := 0) (c := C)
    (μ := fun s => Real.exp (-ρ * s) * (η * μ s)) hθ hC hcd
    (fun s => by rw [hfoc s]; simp) hlam
  rw [h]
  unfold AKMM.Growth.akG
  ring

/-- Acemoglu, MS pp. 482–483: `g^S > g*`, since `(1−β)^{−1/β} > 1`. -/
theorem varietyPlanner_gS_gt {β η L ρ θ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hL : 0 < L) (hθ : 0 < θ) : labEquip_gstar β η L ρ θ < varietyPlanner_gS β η L ρ θ := by
  have h1β : 0 < 1 - β := by linarith
  have hgt1 : 1 < (1 - β) ^ (-(1 / β)) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg h1β (by linarith) (by
      have : 0 < 1 / β := by positivity
      linarith)
  unfold labEquip_gstar varietyPlanner_gS varietyPlanner_a
  apply div_lt_div_of_pos_right _ hθ
  have : 0 < η * β * L := by positivity
  nlinarith

/-- Acemoglu, Proposition 13.3, MS p. 483, **corrected** (with the planner's boundedness
condition `ρ > (1−θ)a`, `a = η(1−β)^{−1/β}βL`, which the book states only in Exercise 13.10):
from any `N(0) > 0`, the path `N^S(t) = N(0)e^{g^S t}`, `C^S = (a − g^S)N^S/η` is catching-up
optimal against every feasible path (`Ṅ = aN − ηC`, `N ≥ 0`, `C > 0` continuous) for any concave
`u` with `u'(C) = C^{−θ}`; and `g^S > g*`. From AKMM `ak_optimal` with `k = N/η`. -/
theorem proposition_13_3 {β η L ρ θ N0 : ℝ} {u : ℝ → ℝ} {N' C' : ℝ → ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hη : 0 < η) (hL : 0 < L) (hθ : 0 < θ) (hN0 : 0 < N0)
    (hS : (1 - θ) * varietyPlanner_a β η L < ρ)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y)
    (hN'0 : N' 0 = N0) (hN' : ∀ t, 0 ≤ t → 0 ≤ N' t) (hC' : ∀ t, 0 ≤ t → 0 < C' t)
    (hCc' : ContinuousOn C' (Ici 0))
    (hNd' : ∀ t, 0 ≤ t → HasDerivAt N' (varietyPlanner_a β η L * N' t - η * C' t) t) :
    labEquip_gstar β η L ρ θ < varietyPlanner_gS β η L ρ θ ∧
    ∀ ε > 0, ∀ᶠ T in atTop, ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * u (C' t) ≤
      (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) *
        u ((varietyPlanner_a β η L - varietyPlanner_gS β η L ρ θ) *
          (N0 / η * Real.exp (varietyPlanner_gS β η L ρ θ * t)))) + ε := by
  refine ⟨varietyPlanner_gS_gt hβ0 hβ1 hη hL hθ, ?_⟩
  set a := varietyPlanner_a β η L
  have hg : AKMM.Growth.akG a 0 ρ θ = varietyPlanner_gS β η L ρ θ := by
    unfold AKMM.Growth.akG varietyPlanner_gS; simp [a]
  have h := AKMM.Growth.ak_optimal (A := a) (δ := 0) (ρ := ρ) (σ := θ) (n := 0) (k0 := N0 / η)
    (u := u) (k' := fun t => N' t / η) (c' := C') hθ (by positivity) (by nlinarith) hconc hu
    (fun t ht => div_nonneg (hN' t ht) hη.le) hC' hCc' (fun t ht => by
      have := (hNd' t ht).div_const η
      convert this using 1
      field_simp
      ring) (by simp [hN'0])
  rw [hg] at h
  simpa using h

/-- Acemoglu, Proposition 13.3, MS p. 483: **the equilibrium is Pareto suboptimal**. Along any
equilibrium of the book's model, `Ṅ = η(κN − C) = aN − ηC'` with
`C' = C + (a/η − κ)N > C`: the planner can follow the same technology path and give the
household strictly more consumption at every date. -/
theorem proposition_13_3_suboptimal {β η L ρ θ N0 : ℝ} {N C Z r V : ℝ → ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hη : 0 < η) (hL : 0 < L) (hN0 : 0 < N0)
    (hE : labEquipmentEquilibrium β η L ρ θ N0 N C Z r V) :
    ∀ t, 0 ≤ t →
      C t < C t + (varietyPlanner_a β η L / η - labEquip_kappa β L) * N t ∧
      HasDerivAt N (varietyPlanner_a β η L * N t -
        η * (C t + (varietyPlanner_a β η L / η - labEquip_kappa β L) * N t)) t := by
  have hNpos : ∀ t, 0 ≤ t → 0 < N t := by
    have hmono : MonotoneOn N (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t ht => (hE.ndot t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hE.ndot t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hE.ndot t (interior_subset ht)).deriv]
          exact mul_nonneg hη.le (hE.z_nonneg t (interior_subset ht)))
    intro t ht
    have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    rw [hE.init] at this
    linarith
  have hgap : 0 < varietyPlanner_a β η L / η - labEquip_kappa β L := by
    have := varietyPlanner_kappa_lt hβ0 hβ1 hL
    unfold varietyPlanner_a
    rw [show η * (1 - β) ^ (-(1 / β)) * β * L / η = (1 - β) ^ (-(1 / β)) * β * L by
      field_simp]
    linarith
  intro t ht
  refine ⟨by nlinarith [hNpos t ht], ?_⟩
  have h := hE.ndot t ht
  have hz : Z t = labEquip_kappa β L * N t - C t := by
    have := hE.resource t ht; linarith
  rw [hz] at h
  convert h using 1
  field_simp
  ring

/-- Acemoglu, Exercise 13.11, MS p. 500: **no transitional dynamics in the optimum**. If the
planner's consumption follows the Euler path `C = C(0)e^{g^S t}`, `C(0) > 0`, the state obeys
`Ṅ = aN − ηC`, and the planner's TVC `e^{−ρt}μ(t)N(t) → 0` holds with `μ = C^{−θ}/η`, then
under `ρ > (1−θ)a`, `C(0) = (a − g^S)N(0)/η` and `N(t) = N(0)e^{g^S t}`. From AKMM
`ak_footnote_24_unique`. -/
theorem exercise_13_11 {β η L ρ θ C0 : ℝ} {N : ℝ → ℝ} (hη : 0 < η) (hθ : 0 < θ) (hC0 : 0 < C0)
    (hS : (1 - θ) * varietyPlanner_a β η L < ρ)
    (hN : ∀ t, 0 ≤ t → HasDerivAt N (varietyPlanner_a β η L * N t -
      η * (C0 * Real.exp (varietyPlanner_gS β η L ρ θ * t))) t)
    (htvc : Tendsto (fun t => Real.exp (-ρ * t) *
      ((C0 * Real.exp (varietyPlanner_gS β η L ρ θ * t)) ^ (-θ) / η) * N t) atTop (𝓝 0)) :
    C0 = (varietyPlanner_a β η L - varietyPlanner_gS β η L ρ θ) * N 0 / η ∧
      ∀ t, 0 ≤ t → N t = N 0 * Real.exp (varietyPlanner_gS β η L ρ θ * t) := by
  set a := varietyPlanner_a β η L
  set gS := varietyPlanner_gS β η L ρ θ
  have hg : 0 + AKMM.Growth.akG a 0 ρ θ = gS := by
    unfold AKMM.Growth.akG; simp [gS, varietyPlanner_gS, a]
  have hθg : θ * gS = a - ρ := by simp only [gS, varietyPlanner_gS, a]; field_simp
  have h := AKMM.Growth.ak_footnote_24_unique (A := a) (δ := 0) (ρ := ρ) (σ := θ) (n := 0)
    (c0 := C0) (K := fun t => N t / η) hθ hC0 (by nlinarith) (fun t ht => by
      rw [hg]
      have := (hN t ht).div_const η
      convert this using 1
      field_simp
      ring) (by
      refine htvc.congr fun t => ?_
      rw [Real.mul_rpow hC0.le (Real.exp_pos _).le, ← Real.exp_mul]
      have e : Real.exp (-ρ * t) * Real.exp (gS * t * -θ) = Real.exp (-(a - 0) * t) := by
        rw [← Real.exp_add]; congr 1; linear_combination (-t) * hθg
      rw [← e]
      ring)
  rw [hg] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun t ht => ?_⟩
  · rw [h1]
    unfold AKMM.Growth.akG
    simp only [gS, varietyPlanner_gS, a]
    ring
  · have := h2 t ht
    field_simp at this
    linarith

/-- Acemoglu, Exercise 13.10, MS p. 500, general form: **if `(1−θ)a > ρ` the planner's Euler
path is infeasible**. Then `g^S > a`, and for every `C(0) > 0` the solution of
`Ṅ = aN − ηC(0)e^{g^S t}` from `N(0) > 0` becomes negative (so the planner's TVC also fails). -/
theorem exercise_13_10_general {a η ρ θ N0 C0 : ℝ} {N : ℝ → ℝ} (hη : 0 < η) (hθ : 0 < θ)
    (hC0 : 0 < C0) (hN0 : 0 ≤ N0) (hviol : ρ < (1 - θ) * a) (h0 : N 0 = N0)
    (hN : ∀ t, 0 ≤ t → HasDerivAt N (a * N t - η * (C0 * Real.exp ((a - ρ) / θ * t))) t) :
    ∃ t, 0 ≤ t ∧ N t < 0 := by
  set g := (a - ρ) / θ
  have hga : a < g := by simp only [g]; rw [lt_div_iff₀ hθ]; linarith
  have hsol := labEquip_resource_solution (η := 1) (κ := a) (g := g) (c0 := η * C0) ρ θ
    (by linarith) (N := N) (fun t ht => by
      convert hN t ht using 1; ring)
  set d := g - a
  have hd : 0 < d := by simp only [d]; linarith
  set D := η * C0 / d
  have hD : 0 < D := by positivity
  set t := N0 / (D * d) + 1
  have ht : 0 ≤ t := by positivity
  refine ⟨t, ht, ?_⟩
  rw [hsol t ht, h0]
  have e1 : 1 * a - g = -d := by simp only [d]; ring
  rw [e1, show η * C0 / -d = -D by rw [div_neg]]
  have he : Real.exp (g * t) = Real.exp (d * t) * Real.exp (1 * a * t) := by
    rw [← Real.exp_add]; congr 1; simp only [d]; ring
  rw [he]
  have hpos := Real.exp_pos (1 * a * t)
  have hlin : d * t + 1 ≤ Real.exp (d * t) := Real.add_one_le_exp _
  have hkey : N0 + D < D * Real.exp (d * t) := by
    have : D * (d * t + 1) ≤ D * Real.exp (d * t) := mul_le_mul_of_nonneg_left hlin hD.le
    have hDt : D * (d * t) = N0 + D * d := by simp only [t]; field_simp
    nlinarith [mul_pos hD hd]
  have := mul_lt_mul_of_pos_right hkey hpos
  nlinarith

/-- The parameters of Exercise 13.10: `β = θ = 1/2`, `η = L = 1`, `ρ = 2/5`; then `a = 2`. -/
theorem varietyPlanner_ex_13_10_a : varietyPlanner_a (1 / 2) 1 1 = 2 := by
  unfold varietyPlanner_a
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show -(1 / (1 / 2 : ℝ)) = ((-2 : ℤ) : ℝ) by
    norm_num, Real.rpow_intCast]
  norm_num

/-- Acemoglu, Exercise 13.10, MS p. 500: **the equilibrium satisfies its TVC while the planner's
solution does not exist**. At `β = θ = 1/2`, `η = L = 1`, `ρ = 2/5`, (13.21) holds
(`ηβL = 1/2 > 2/5`, `(1−θ)ηβL = 1/4 < 2/5`), so by Proposition 13.2 the equilibrium exists
from any `N(0) > 0` (and its TVC holds by definition); but `(1−θ)a = 1 > 2/5`, so every planner
Euler path from `N(0)` turns negative. -/
theorem exercise_13_10 {N0 : ℝ} (hN0 : 0 < N0) :
    (2 / 5 : ℝ) < 1 * (1 / 2) * 1 ∧ (1 - 1 / 2) * (1 * (1 / 2) * 1) < (2 / 5 : ℝ) ∧
    (∃ N C Z r V : ℝ → ℝ, labEquipmentEquilibrium (1 / 2) 1 1 (2 / 5) (1 / 2) N0 N C Z r V) ∧
    (2 / 5 : ℝ) < (1 - 1 / 2) * varietyPlanner_a (1 / 2) 1 1 ∧
    ∀ C0 : ℝ, 0 < C0 → ∀ N : ℝ → ℝ, N 0 = N0 →
      (∀ t, 0 ≤ t → HasDerivAt N (varietyPlanner_a (1 / 2) 1 1 * N t -
        1 * (C0 * Real.exp (varietyPlanner_gS (1 / 2) 1 1 (2 / 5) (1 / 2) * t))) t) →
      ∃ t, 0 ≤ t ∧ N t < 0 := by
  have h1 : (2 / 5 : ℝ) < 1 * (1 / 2) * 1 := by norm_num
  have h2 : (1 - 1 / 2) * (1 * (1 / 2) * 1) < (2 / 5 : ℝ) := by norm_num
  refine ⟨h1, h2, (proposition_13_2 (by norm_num) (by norm_num) one_pos one_pos (by norm_num)
    (by norm_num) hN0 h1 h2).1, by rw [varietyPlanner_ex_13_10_a]; norm_num, ?_⟩
  intro C0 hC0 N h0 hN
  exact exercise_13_10_general (a := varietyPlanner_a (1 / 2) 1 1) one_pos (by norm_num) hC0
    hN0.le (by rw [varietyPlanner_ex_13_10_a]; norm_num) h0 (fun t ht => hN t ht)

/-- Acemoglu, Proposition 13.3, MS p. 483, **as printed, false**: under (13.21) alone the book
claims that from any `N(0) > 0` the optimum grows at the constant rate `g^S`. At the parameters
of Exercise 13.10 (which satisfy (13.21)) no path with `C = C(0)e^{g^S t}`, `C(0) > 0`,
`Ṅ = aN − ηC` and `N ≥ 0` exists from `N(0) = 1`. -/
theorem proposition_13_3_printed_false :
    ¬ ∃ (C0 : ℝ) (N : ℝ → ℝ), 0 < C0 ∧ N 0 = 1 ∧ (∀ t, 0 ≤ t → 0 ≤ N t) ∧
      ∀ t, 0 ≤ t → HasDerivAt N (varietyPlanner_a (1 / 2) 1 1 * N t -
        1 * (C0 * Real.exp (varietyPlanner_gS (1 / 2) 1 1 (2 / 5) (1 / 2) * t))) t := by
  rintro ⟨C0, N, hC0, h0, hnn, hN⟩
  obtain ⟨t, ht, hneg⟩ := (exercise_13_10 one_pos).2.2.2.2 C0 hC0 N h0 hN
  linarith [hnn t ht]

end VarietyPlanner

end Acemoglu.ExpandingVariety
