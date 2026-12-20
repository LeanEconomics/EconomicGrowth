/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluExpandingVariety.KnowledgeSpillovers

/-! # Growth without scale effects (Acemoglu, §13.3)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 13, §13.3 (MS pp. 488–491), with
Exercises 13.18–13.20. The knowledge-spillover economy of §13.2 with population
`L(t) = L(0)e^{nt}`, preferences (13.32) `∫e^{−(ρ−n)t}u(c)` and limited spillovers
`Ṅ = ηN^φL_R` (13.33), `φ < 1`. This is AKMM's Jones model (§13.5.1), with AKMM's
`(φ, ε, σ)` equal to Acemoglu's `(β, φ, θ)`.

* (13.33) as a growth rate (`equation_13_33`); labour clearing (13.34) is built into the BGP.
* **Exercise 13.18 / (13.35)**: with profits `βL_E` growing at `n`, the value of a blueprint is
  `V = βL_E/(r* − n)`, the unique no-bubble solution of the HJB equation (`exercise_13_18`,
  from AKMM `eq_13_54`, `jones_value_unique`); with `w = βN/(1−β)` free entry reads
  `ηN^{φ−1}(1−β)L_E/(r* − n) = 1` (`equation_13_35`). The text prints `r*` for `r* − n`
  (`equation_13_35_printed_false`).
* (13.36): free entry at all dates forces `g_N = n/(1−φ)` (`equation_13_36`, AKMM
  `eq_13_56`); (13.37): output grows at `g_N + n`, consumption per capita at `g_N`
  (`equation_13_37`).
* The BGP interest rate: the Euler equation of the Ch 8 household (`ċ/c = (r − ρ)/θ`) gives
  `r* = θn/(1−φ) + ρ` (`semiEndog_r_star`); the printed `r* = θg_N* + ρ − n` is off by `n`, and
  its claim `r* > 0` can fail (`semiEndog_r_star_printed_false`).
* **Proposition 13.5** (corrected): under the missing hypothesis `(1−θ)n/(1−φ) + n < ρ`, the
  BGP exists and the household plan on it is optimal (`proposition_13_5`); the hypothesis is
  exactly the TVC (`proposition_13_5_tvc_iff`, `proposition_13_5_hypothesis_needed`); on any
  BGP the level `N(t)` is pinned down (`proposition_13_5_level_unique`, AKMM
  `jones_N_unique`), so a BGP from date 0 exists only for one `N(0)`
  (`proposition_13_5_initial_N_printed_false`); instance `proposition_13_5_instance`.
* **Exercise 13.19**: (2) the planner's BGP also grows at `n/(1−φ)` (`exercise_13_19_2`, AKMM
  `jones_planner_bgp`); (3) a research subsidy or Poisson patent expiry leaves growth at
  `n/(1−φ)` and only moves the research share (`exercise_13_19_3`,
  `exercise_13_19_3_shares`). Part (1) (transitional dynamics) is not formalised.
* **Exercise 13.20**: on the BGP income per capita is strictly increasing in the population
  level (`exercise_13_20`, AKMM `jones_level_effect`).
-/

namespace Acemoglu.ExpandingVariety

open Real Filter Topology Set AKMM.Growth Acemoglu.NeoclassicalGrowth

section SemiEndogBasics

/-- Acemoglu, (13.33), MS p. 489: with `Ṅ = ηN^φL_R` the growth rate is
`Ṅ/N = ηN^{φ−1}L_R`. -/
theorem equation_13_33 {η φ N LR : ℝ} (hN : 0 < N) :
    η * N ^ φ * LR / N = η * N ^ (φ - 1) * LR := by
  rw [Real.rpow_sub_one hN.ne']; ring

/-- Acemoglu, Exercise 13.18 and (13.35), MS pp. 490, 501: **the value of a blueprint**.
Profits are `π = βL_E(t) = βL_E(0)e^{nt}`. (i) `V(t) = βL_E(0)e^{nt}/(r − n)` solves the HJB
equation `V̇ = rV − π`; (ii) if `r > n` it is the only solution without a bubble
(`e^{−rT}V(T) → 0`). The denominator is `r − n` because profits grow at the rate `n`. From AKMM
`eq_13_54`, `jones_value_unique`. -/
theorem exercise_13_18 {β r n LE0 : ℝ} {V : ℝ → ℝ} (hrn : n < r)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (r * V t - β * LE0 * Real.exp (n * t)) t)
    (hnb : Tendsto (fun T => Real.exp (-r * T) * V T) atTop (𝓝 0)) :
    (∀ t, HasDerivAt (fun s => β * LE0 * Real.exp (n * s) / (r - n))
      (r * (β * LE0 * Real.exp (n * t) / (r - n)) - β * LE0 * Real.exp (n * t)) t) ∧
      ∀ t, 0 ≤ t → V t = β * (LE0 * Real.exp (n * t)) / (r - n) := by
  refine ⟨fun t => eq_13_54 hrn.ne', fun t ht => ?_⟩
  rw [jones_value_unique hrn hV hnb t ht]; ring

/-- Acemoglu, (13.35) and the display after it, MS p. 490: free entry
`ηN^φ·βL_E/(r − n) = w` with `w = βN/(1−β)` holds iff `ηN^{φ−1}(1−β)L_E/(r − n) = 1`, iff
(AKMM's (13.55)) `L_E/(r − n) = N^{1−φ}/(η(1−β))`. -/
theorem equation_13_35 {β η φ r n N LE : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hN : 0 < N) (hrn : n < r) :
    (η * N ^ φ * (β * LE / (r - n)) = β * N / (1 - β) ↔
        η * N ^ (φ - 1) * (1 - β) * LE / (r - n) = 1) ∧
      (η * N ^ (φ - 1) * (1 - β) * LE / (r - n) = 1 ↔
        LE / (r - n) = N ^ (1 - φ) / (η * (1 - β))) := by
  have h1β : 0 < 1 - β := by linarith
  have hrn' : 0 < r - n := by linarith
  have hNφ : 0 < N ^ φ := by positivity
  have hsub : N ^ (φ - 1) = N ^ φ / N := Real.rpow_sub_one hN.ne' φ
  have hsub2 : N ^ (1 - φ) = N / N ^ φ := by
    rw [Real.rpow_sub hN, Real.rpow_one]
  rw [hsub, hsub2]
  constructor
  · constructor <;> intro h <;> field_simp at h ⊢ <;> nlinarith [h]
  · constructor <;> intro h <;> field_simp at h ⊢ <;> nlinarith [h]

/-- Acemoglu, MS p. 490: **the printed free-entry condition is wrong**. The display after (13.35)
has `r*` where `r* − n` belongs: at `η = N = L_E = 1`, `β = 1/2`, `n = 1/2`, `r* = 1` (any `φ`),
(13.35) with `w = βN/(1−β)` holds, but `ηN^{φ−1}(1−β)L_E/r* = 1/2 ≠ 1`. -/
theorem equation_13_35_printed_false (φ : ℝ) :
    (1 : ℝ) * 1 ^ φ * (1 / 2 * 1 / (1 - 1 / 2)) = 1 / 2 * 1 / (1 - 1 / 2) ∧
      ¬ ((1 : ℝ) * 1 ^ (φ - 1) * (1 - 1 / 2) * 1 / 1 = 1) := by
  simp only [Real.one_rpow]; norm_num

/-- Acemoglu, (13.36), MS p. 490: **the growth rate of technology**. If `L_E(t) = L_E(0)e^{nt}`
(`L_E(0) > 0`), `r > n`, and free entry `L_E/(r − n) = N^{1−φ}/(η(1−β))` holds at every date,
then `Ṅ/N = n/(1−φ)`. AKMM `eq_13_56`. -/
theorem equation_13_36 {β η φ r n LE0 t Ndot : ℝ} {N : ℝ → ℝ} (hβ1 : β < 1) (hη : 0 < η)
    (hφ : φ < 1) (hrn : n < r) (hLE0 : 0 < LE0) (hN : ∀ s, 0 < N s)
    (hNd : HasDerivAt N Ndot t)
    (hfe : ∀ s, LE0 * Real.exp (n * s) / (r - n) = N s ^ (1 - φ) / (η * (1 - β))) :
    Ndot / N t = n / (1 - φ) :=
  eq_13_56 hβ1 hη hφ hrn hLE0 hN hNd hfe

/-- Acemoglu, (13.37), MS p. 490: on the BGP with `N(t) = N(0)e^{g_Nt}` and
`L_E(t) = L_E(0)e^{nt}`, output `Y = NL_E/(1−β)` grows at `g_N + n` and consumption per capita
`c = κNL_E/L` (constant `L_E/L = L_E(0)/L(0)`) grows at `g_N`. -/
theorem equation_13_37 {β gN n N0 LE0 L0 κ t : ℝ} (hL0 : L0 ≠ 0) :
    N0 * Real.exp (gN * t) * (LE0 * Real.exp (n * t)) / (1 - β) =
        N0 * LE0 / (1 - β) * Real.exp ((gN + n) * t) ∧
      κ * (N0 * Real.exp (gN * t)) * (LE0 * Real.exp (n * t)) / (L0 * Real.exp (n * t)) =
        κ * N0 * LE0 / L0 * Real.exp (gN * t) := by
  refine ⟨by rw [add_mul, Real.exp_add]; ring, ?_⟩
  have : Real.exp (n * t) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- The semi-endogenous growth rate `g_N* = n/(1−φ)` (13.36). -/
noncomputable def semiEndogG (φ n : ℝ) : ℝ := n / (1 - φ)

/-- The (corrected) BGP interest rate `r* = θg_N* + ρ` of §13.3. -/
noncomputable def semiEndogR (θ ρ φ n : ℝ) : ℝ := θ * semiEndogG φ n + ρ

/-- Acemoglu, MS p. 490: **the BGP interest rate, corrected**. The household of (13.32) has
per-capita Euler equation `ċ/c = (r − ρ)/θ` ((8.31); the discount `ρ − n` of the per-capita
objective cancels against the per-capita return `r − n`); with `ċ/c = g_N* = n/(1−φ)` (13.37)
this gives `r* = θn/(1−φ) + ρ`. -/
theorem semiEndog_r_star {θ ρ φ n r : ℝ} (hθ : 0 < θ) :
    (r - ρ) / θ = semiEndogG φ n ↔ r = semiEndogR θ ρ φ n := by
  unfold semiEndogR
  constructor <;> intro h
  · rw [← h]; field_simp; ring
  · rw [h]; field_simp; ring

/-- Acemoglu, MS p. 490: **the printed `r*` is off by `n`**. The two printed expressions agree,
`θg_N* + ρ − n = (φ − (1−θ))n/(1−φ) + ρ`, but they differ from the Euler-equation value
`θg_N* + ρ` whenever `n ≠ 0`; and the printed claim `r* > 0` fails at `φ = 0`, `θ = 1/2`,
`n = 1/10`, `ρ = 1/100` (printed value `−1/25`), while the corrected `r*` is positive whenever
`n ≥ 0`, `φ < 1`, `θ, ρ > 0`. -/
theorem semiEndog_r_star_printed_false {θ ρ φ n : ℝ} (hφ : φ < 1) :
    θ * semiEndogG φ n + ρ - n = (φ - (1 - θ)) * n / (1 - φ) + ρ ∧
      (n ≠ 0 → θ * semiEndogG φ n + ρ - n ≠ semiEndogR θ ρ φ n) ∧
      ((1 / 2 : ℝ) * semiEndogG 0 (1 / 10) + 1 / 100 - 1 / 10 = -1 / 25) ∧
      (0 < θ → 0 < ρ → 0 ≤ n → 0 < semiEndogR θ ρ φ n) := by
  have h1φ : 0 < 1 - φ := by linarith
  refine ⟨?_, fun hn h => hn ?_, ?_, fun hθ hρ hn => ?_⟩
  · unfold semiEndogG; field_simp; ring
  · unfold semiEndogR at h; linarith
  · unfold semiEndogG; norm_num
  · unfold semiEndogR semiEndogG; positivity

end SemiEndogBasics

section SemiEndogBGP

/-- The BGP level constant `K = ηL(0)/(g_N* + (r* − n)/(1−β))`, so that `N(t)^{1−φ} = Ke^{nt}`
on the BGP (AKMM `jones_N_unique`). -/
noncomputable def semiEndogK (β η θ ρ φ n L0 : ℝ) : ℝ :=
  η * L0 / (semiEndogG φ n + (semiEndogR θ ρ φ n - n) / (1 - β))

/-- Acemoglu, Proposition 13.5 (TVC), MS p. 490: on the BGP per-capita wealth grows at
`g_N* = n/(1−φ)`; the household's TVC `e^{−(r*−n)T}a(T) → 0` (`a(T) = a₀e^{g_N*T}`, `a₀ > 0`)
holds iff `(1−θ)n/(1−φ) + n < ρ`. -/
theorem proposition_13_5_tvc_iff {θ ρ φ n a0 : ℝ} (ha0 : 0 < a0) :
    Tendsto (fun T => Real.exp (-(semiEndogR θ ρ φ n - n) * T) *
        (a0 * Real.exp (semiEndogG φ n * T))) atTop (𝓝 0) ↔
      (1 - θ) * semiEndogG φ n + n < ρ := by
  have e : ∀ T, Real.exp (-(semiEndogR θ ρ φ n - n) * T) * (a0 * Real.exp (semiEndogG φ n * T))
      = a0 * Real.exp ((semiEndogG φ n - (semiEndogR θ ρ φ n - n)) * T) := fun T => by
    rw [mul_left_comm, ← Real.exp_add]; ring_nf
  simp only [e]
  rw [spillover_exp_tendsto_zero_iff ha0]
  unfold semiEndogR
  constructor <;> intro h <;> linarith

/-- Acemoglu, **Proposition 13.5** (corrected), MS p. 490. Let `0 < β < 1`, `η, θ, L(0) > 0`,
`φ < 1`, `n > 0`, and assume the hypothesis missing from the printed statement,
`(1−θ)n/(1−φ) + n < ρ`. With `g = n/(1−φ)`, `r* = θg + ρ`, `K = semiEndogK`, `N(0) = K^{1/(1−φ)}`
and, for all `t`, `N(t) = N(0)e^{gt}`, `L_E(t) = (r* − n)Ke^{nt}/(η(1−β))`,
`L_R(t) = gKe^{nt}/η`, `V(t) = βL_E(t)/(r* − n)`:
`r* − n > g > 0`, `K > 0`; labour clears, `L_E + L_R = L(0)e^{nt}`, with `L_E, L_R > 0`;
(13.33) `Ṅ = ηN^φL_R` holds; free entry `ηN^φV = βN/(1−β)` holds; `V` solves the HJB equation
`V̇ = r*V − βL_E`; and the per-capita household plan (assets `VN/L`, wage `βN/(1−β)`,
consumption `β(2−β)L_EN/((1−β)L)`, all growing at `g`) is optimal for the Ch 8 household of
(13.32) at the interest rate `r*`. So technology and consumption per capita grow at `g`, output
at `g + n` (`equation_13_37`). -/
theorem proposition_13_5 {β η θ ρ φ n L0 : ℝ} {u : ℝ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hη : 0 < η) (hφ : φ < 1) (hn : 0 < n) (hL0 : 0 < L0)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y)
    (hbound : (1 - θ) * semiEndogG φ n + n < ρ) :
    semiEndogG φ n < semiEndogR θ ρ φ n - n ∧ 0 < semiEndogG φ n ∧
      0 < semiEndogK β η θ ρ φ n L0 ∧
      (∀ t, (semiEndogR θ ρ φ n - n) * semiEndogK β η θ ρ φ n L0 * Real.exp (n * t) /
          (η * (1 - β)) + semiEndogG φ n * semiEndogK β η θ ρ φ n L0 * Real.exp (n * t) / η =
          L0 * Real.exp (n * t) ∧
        0 < (semiEndogR θ ρ φ n - n) * semiEndogK β η θ ρ φ n L0 * Real.exp (n * t) /
          (η * (1 - β)) ∧
        0 < semiEndogG φ n * semiEndogK β η θ ρ φ n L0 * Real.exp (n * t) / η) ∧
      (∀ t, HasDerivAt
        (fun s => semiEndogK β η θ ρ φ n L0 ^ (1 / (1 - φ)) * Real.exp (semiEndogG φ n * s))
        (η * (semiEndogK β η θ ρ φ n L0 ^ (1 / (1 - φ)) * Real.exp (semiEndogG φ n * t)) ^ φ *
          (semiEndogG φ n * semiEndogK β η θ ρ φ n L0 * Real.exp (n * t) / η)) t) ∧
      (∀ t, η * (semiEndogK β η θ ρ φ n L0 ^ (1 / (1 - φ)) *
          Real.exp (semiEndogG φ n * t)) ^ φ *
          (β * ((semiEndogR θ ρ φ n - n) * semiEndogK β η θ ρ φ n L0 * Real.exp (n * t) /
            (η * (1 - β))) / (semiEndogR θ ρ φ n - n)) =
        β * (semiEndogK β η θ ρ φ n L0 ^ (1 / (1 - φ)) * Real.exp (semiEndogG φ n * t)) /
          (1 - β)) ∧
      (∀ t, HasDerivAt
        (fun s => β * ((semiEndogR θ ρ φ n - n) * semiEndogK β η θ ρ φ n L0 / (η * (1 - β))) *
          Real.exp (n * s) / (semiEndogR θ ρ φ n - n))
        (semiEndogR θ ρ φ n *
          (β * ((semiEndogR θ ρ φ n - n) * semiEndogK β η θ ρ φ n L0 / (η * (1 - β))) *
            Real.exp (n * t) / (semiEndogR θ ρ φ n - n)) -
          β * ((semiEndogR θ ρ φ n - n) * semiEndogK β η θ ρ φ n L0 / (η * (1 - β))) *
            Real.exp (n * t)) t) ∧
      HouseholdOptimal ρ n u (fun _ => semiEndogR θ ρ φ n)
        (fun t => β * semiEndogK β η θ ρ φ n L0 ^ (1 / (1 - φ)) / (1 - β) *
          Real.exp (semiEndogG φ n * t))
        (β * semiEndogK β η θ ρ φ n L0 / (η * (1 - β)) *
          semiEndogK β η θ ρ φ n L0 ^ (1 / (1 - φ)) / L0)
        (fun t => β * semiEndogK β η θ ρ φ n L0 / (η * (1 - β)) *
          semiEndogK β η θ ρ φ n L0 ^ (1 / (1 - φ)) / L0 * Real.exp (semiEndogG φ n * t))
        (fun t => β * (2 - β) / (1 - β) *
          ((semiEndogR θ ρ φ n - n) * semiEndogK β η θ ρ φ n L0 / (η * (1 - β))) *
          semiEndogK β η θ ρ φ n L0 ^ (1 / (1 - φ)) / L0 * Real.exp (semiEndogG φ n * t)) := by
  have h1β : 0 < 1 - β := by linarith
  have h1φ : 0 < 1 - φ := by linarith
  have h2β : 0 < 2 - β := by linarith
  set g := semiEndogG φ n with hgdef
  set r := semiEndogR θ ρ φ n with hrdef
  set K := semiEndogK β η θ ρ φ n L0 with hKdef
  have hg : 0 < g := by rw [hgdef]; unfold semiEndogG; positivity
  have hgφ : g * (1 - φ) = n := by rw [hgdef]; unfold semiEndogG; field_simp
  have hr : r = θ * g + ρ := rfl
  have hrn : g < r - n := by rw [hr]; nlinarith
  have hrn' : 0 < r - n := by linarith
  have hD : 0 < g + (r - n) / (1 - β) := by positivity
  have hK : 0 < K := by change 0 < η * L0 / (g + (r - n) / (1 - β)); positivity
  have hKD : K * (g + (r - n) / (1 - β)) = η * L0 := by
    change η * L0 / (g + (r - n) / (1 - β)) * (g + (r - n) / (1 - β)) = η * L0
    field_simp
  set N0 := K ^ (1 / (1 - φ)) with hN0def
  have hN0 : 0 < N0 := by positivity
  have hN0φ : N0 ^ φ * K = N0 := by
    rw [hN0def, ← Real.rpow_mul hK.le, ← Real.rpow_add_one hK.ne']
    congr 1; field_simp; ring
  have hNφ : ∀ t, (N0 * Real.exp (g * t)) ^ φ = N0 ^ φ * Real.exp (g * φ * t) := fun t => by
    rw [Real.mul_rpow hN0.le (Real.exp_pos _).le, ← Real.exp_mul]; ring_nf
  have hgt : ∀ t, Real.exp (g * t) = Real.exp (g * φ * t) * Real.exp (n * t) := fun t => by
    rw [← Real.exp_add]; congr 1; rw [← hgφ]; ring
  refine ⟨hrn, hg, hK, fun t => ⟨?_, by positivity, by positivity⟩, fun t => ?_, fun t => ?_,
    fun t => eq_13_54 (show n < r by linarith).ne', ?_⟩
  · have e : (r - n) * K * Real.exp (n * t) / (η * (1 - β)) + g * K * Real.exp (n * t) / η =
        K * (g + (r - n) / (1 - β)) * Real.exp (n * t) / η := by field_simp; ring
    rw [e, hKD]; field_simp
  · have h := ((hasDerivAt_id' t).const_mul g).exp.const_mul N0
    convert h using 1
    rw [hNφ, hgt t]
    have : η * (N0 ^ φ * Real.exp (g * φ * t)) * (g * K * Real.exp (n * t) / η) =
        g * (N0 ^ φ * K) * (Real.exp (g * φ * t) * Real.exp (n * t)) := by field_simp
    rw [this, hN0φ]; ring
  · rw [hNφ, hgt t]
    have : η * (N0 ^ φ * Real.exp (g * φ * t)) *
        (β * ((r - n) * K * Real.exp (n * t) / (η * (1 - β))) / (r - n)) =
        β * (N0 ^ φ * K) * (Real.exp (g * φ * t) * Real.exp (n * t)) / (1 - β) := by
      field_simp
    rw [this, hN0φ]; ring
  · refine (spillover_household_bgp hconc hu (by positivity) ?_ (by rw [hr]; ring) (by linarith)).2
    have hL0eq : L0 = K * (g + (r - n) / (1 - β)) / η := by rw [hKD]; field_simp
    rw [hL0eq]
    field_simp
    ring

/-- Acemoglu, Proposition 13.5, MS p. 490: **the missing hypothesis is needed**. At `θ = 1/2`,
`φ = 1/2`, `n = 1/10`, `ρ = 1/20` (so `(1−θ)n/(1−φ) + n = 1/5 > ρ`) the BGP candidate violates
the household's TVC: `e^{−(r*−n)T}e^{g_N*T}` does not tend to `0`. -/
theorem proposition_13_5_hypothesis_needed :
    ¬ Tendsto (fun T => Real.exp (-(semiEndogR (1 / 2) (1 / 20) (1 / 2) (1 / 10) - 1 / 10) * T) *
        (1 * Real.exp (semiEndogG (1 / 2) (1 / 10) * T))) atTop (𝓝 0) := by
  rw [proposition_13_5_tvc_iff one_pos]
  unfold semiEndogG; norm_num

/-- Acemoglu, Proposition 13.5, MS p. 490: **the BGP level of technology is unique**. If at some
date `N > 0`, free entry `L_E/(r − n) = N^{1−φ}/(η(1−β))` holds, technology grows at
`ηN^{φ−1}L_R = n/(1−φ)`, and labour clears, `L_E + L_R = L`, then
`N^{1−φ} = ηL/(n/(1−φ) + (r − n)/(1−β))`; with `r = r*` this is `semiEndogK`. AKMM `eq_13_59`,
`jones_N_unique`. -/
theorem proposition_13_5_level_unique {β η φ r n L N LE LR : ℝ} (hβ1 : β < 1) (hη : 0 < η)
    (hφ : φ < 1) (hn : 0 < n) (hrn : n < r) (hN : 0 < N)
    (hfe : LE / (r - n) = N ^ (1 - φ) / (η * (1 - β)))
    (hgrowth : η * N ^ (φ - 1) * LR = n / (1 - φ)) (hclear : LE + LR = L) :
    N ^ (1 - φ) = η * L / (semiEndogG φ n + (r - n) / (1 - β)) := by
  have h := jones_N_unique (t := 0) (L := L) hβ1 hη hφ hn hrn hfe (eq_13_59 hη hφ hn hN hgrowth).1
    (by rw [mul_zero, Real.exp_zero, mul_one]; exact hclear)
  rw [mul_zero, Real.exp_zero, mul_one] at h
  unfold semiEndogG; exact h

/-- Acemoglu, Proposition 13.5, MS p. 490: **"starting from any `N(0) > 0`" is false** for a BGP
from date 0. If `N(0)^{1−φ}` differs from `semiEndogK` (the level of `proposition_13_5`), no
allocation `L_E, L_R` at date 0 satisfies free entry at `r*`, the BGP growth rate
`n/(1−φ)` and labour clearing: the economy can only approach the BGP (Exercise 13.19(1)). -/
theorem proposition_13_5_initial_N_printed_false {β η θ ρ φ n L0 N0 : ℝ} (hβ1 : β < 1)
    (hη : 0 < η) (hφ : φ < 1) (hn : 0 < n) (hrn : n < semiEndogR θ ρ φ n) (hN0 : 0 < N0)
    (hne : N0 ^ (1 - φ) ≠ semiEndogK β η θ ρ φ n L0) :
    ¬ ∃ LE LR : ℝ, LE / (semiEndogR θ ρ φ n - n) = N0 ^ (1 - φ) / (η * (1 - β)) ∧
      η * N0 ^ (φ - 1) * LR = n / (1 - φ) ∧ LE + LR = L0 := by
  rintro ⟨LE, LR, h1, h2, h3⟩
  exact hne (proposition_13_5_level_unique hβ1 hη hφ hn hrn hN0 h1 h2 h3)

/-- Non-vacuity of Proposition 13.5: `β = 1/2`, `η = L(0) = 1`, `φ = 1/2`, `n = 1/100`,
`ρ = 1/20` and log utility (`θ = 1`) satisfy its hypotheses (`(1−θ)g + n = 1/100 < ρ`), so the
household plan on the BGP is optimal. -/
theorem proposition_13_5_instance :
    HouseholdOptimal (1 / 20) (1 / 100) Real.log (fun _ => semiEndogR 1 (1 / 20) (1 / 2) (1 / 100))
      (fun t => 1 / 2 *
        semiEndogK (1 / 2) 1 1 (1 / 20) (1 / 2) (1 / 100) 1 ^ ((1 : ℝ) / (1 - 1 / 2)) /
        (1 - 1 / 2) * Real.exp (semiEndogG (1 / 2) (1 / 100) * t))
      (1 / 2 * semiEndogK (1 / 2) 1 1 (1 / 20) (1 / 2) (1 / 100) 1 / (1 * (1 - 1 / 2)) *
        semiEndogK (1 / 2) 1 1 (1 / 20) (1 / 2) (1 / 100) 1 ^ ((1 : ℝ) / (1 - 1 / 2)) / 1)
      (fun t => 1 / 2 * semiEndogK (1 / 2) 1 1 (1 / 20) (1 / 2) (1 / 100) 1 / (1 * (1 - 1 / 2)) *
        semiEndogK (1 / 2) 1 1 (1 / 20) (1 / 2) (1 / 100) 1 ^ ((1 : ℝ) / (1 - 1 / 2)) / 1 *
        Real.exp (semiEndogG (1 / 2) (1 / 100) * t))
      (fun t => 1 / 2 * (2 - 1 / 2) / (1 - 1 / 2) *
        ((semiEndogR 1 (1 / 20) (1 / 2) (1 / 100) - 1 / 100) *
          semiEndogK (1 / 2) 1 1 (1 / 20) (1 / 2) (1 / 100) 1 / (1 * (1 - 1 / 2))) *
        semiEndogK (1 / 2) 1 1 (1 / 20) (1 / 2) (1 / 100) 1 ^ ((1 : ℝ) / (1 - 1 / 2)) / 1 *
        Real.exp (semiEndogG (1 / 2) (1 / 100) * t)) := by
  refine (proposition_13_5 (β := 1 / 2) (η := 1) (θ := 1) (ρ := 1 / 20) (φ := 1 / 2)
    (n := 1 / 100) (L0 := 1) (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
    one_pos strictConcaveOn_log_Ioi.concaveOn (fun y hy => ?_) ?_).2.2.2.2.2.2.2
  · rw [Real.rpow_neg_one]; exact Real.hasDerivAt_log hy.ne'
  · unfold semiEndogG; norm_num

end SemiEndogBGP

section SemiEndogExercises

/-- Acemoglu, Exercise 13.19(2), MS p. 501: **the planner's balanced growth**. For the planner
(net consumption `MNL_E`, `Ṅ = ηN^φ(Le^{nt} − L_E)`), along `N = N(0)e^{gt}`, if the growth rate
of `N` and the bracket of the costate equation are both constant in `t` (AKMM (13.A.24)–
(13.A.25)), then `g = n/(1−φ)`: the optimum grows at the equilibrium rate (13.36). AKMM
`jones_planner_bgp`. -/
theorem exercise_13_19_2 {η φ n L M N0 g k1 k2 : ℝ} {c : ℝ → ℝ} (hη : 0 < η) (hφ : φ < 1)
    (hL : 0 < L) (hN0 : 0 < N0)
    (h25 : ∀ t, η * (N0 * Real.exp (g * t)) ^ (φ - 1) * L * Real.exp (n * t) -
      η * c t * (N0 * Real.exp (g * t)) ^ (φ - 2) / M = k1)
    (h24 : ∀ t, φ * (N0 * Real.exp (g * t)) ^ (φ - 1) * L * Real.exp (n * t) +
      (1 - φ) * c t * (N0 * Real.exp (g * t)) ^ (φ - 2) / M = k2) :
    g = semiEndogG φ n :=
  jones_planner_bgp hη hφ hL hN0 h25 h24

/-- Acemoglu, Exercise 13.19(3), MS p. 501: **policy does not affect long-run growth**. (i) With
a research subsidy at rate `s < 1` free entry is `ηN^φV = (1−s)w`, i.e.
`L_E/(r − n) = (1−s)N^{1−φ}/(η(1−β))`; (ii) with patents expiring at Poisson rate `ι ≥ 0` the
value is `V = βL_E/(r + ι − n)`, so free entry is `L_E/(r + ι − n) = N^{1−φ}/(η(1−β))`. In both
cases, if free entry holds at all dates, `Ṅ/N = n/(1−φ)`. AKMM `eq_13_56`. -/
theorem exercise_13_19_3 {β η φ r n LE0 t Ndot sub ι : ℝ} {N : ℝ → ℝ} (hβ1 : β < 1)
    (hη : 0 < η) (hφ : φ < 1) (hrn : n < r) (hLE0 : 0 < LE0) (hN : ∀ s, 0 < N s)
    (hNd : HasDerivAt N Ndot t) (hsub : sub < 1) (hι : 0 ≤ ι) :
    ((∀ s, LE0 * Real.exp (n * s) / (r - n) = (1 - sub) * N s ^ (1 - φ) / (η * (1 - β))) →
        Ndot / N t = semiEndogG φ n) ∧
      ((∀ s, LE0 * Real.exp (n * s) / (r + ι - n) = N s ^ (1 - φ) / (η * (1 - β))) →
        Ndot / N t = semiEndogG φ n) := by
  have h1s : 0 < 1 - sub := by linarith
  refine ⟨fun hfe => eq_13_56 (η := η / (1 - sub)) hβ1 (by positivity) hφ hrn hLE0 hN hNd
    (fun s => by rw [hfe s]; field_simp), fun hfe => ?_⟩
  have h := eq_13_56 (r := r + ι) (n := n) (Ly0 := LE0) hβ1 hη hφ (by linarith) hLE0 hN hNd
    (fun s => by rw [hfe s])
  exact h

/-- Acemoglu, Exercise 13.19(3), MS p. 501: **policy moves the research share**. On the BGP,
`ηN^{φ−1}L_R = g` and free entry `ηN^{φ−1}(1−β)L_E = (1−s)(r + ι − n)` give
`L_R/L_E = g(1−β)/((1−s)(r + ι − n))` (with `r = r*` unaffected by policy, as the Euler
equation pins it); this ratio rises strictly with the subsidy `s < 1` and falls strictly with
the expiry rate `ι ≥ 0` (for `g > 0`, `r > n`). -/
theorem exercise_13_19_3_shares {β g r n ι sub X LE LR : ℝ} (hβ1 : β < 1) (hg : 0 < g)
    (hrn : n < r) (hι : 0 ≤ ι) (hsub : sub < 1) (hLE : 0 < LE)
    (hgrowth : X * LR = g) (hfe : X * (1 - β) * LE = (1 - sub) * (r + ι - n)) :
    LR / LE = g * (1 - β) / ((1 - sub) * (r + ι - n)) ∧
      StrictMonoOn (fun s' => g * (1 - β) / ((1 - s') * (r - n))) (Iio 1) ∧
      StrictAntiOn (fun ι' => g * (1 - β) / (r + ι' - n)) (Ici 0) := by
  have h1β : 0 < 1 - β := by linarith
  have h1s : 0 < 1 - sub := by linarith
  have hD : 0 < (1 - sub) * (r + ι - n) := by
    have : 0 < r + ι - n := by linarith
    positivity
  refine ⟨?_, fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩
  · have hX : X ≠ 0 := by
      intro h0; rw [h0] at hgrowth; linarith
    rw [div_eq_div_iff hLE.ne' hD.ne', ← hfe]
    rw [← hgrowth]; ring
  · simp only [mem_Iio] at ha hb
    have h1 : 0 < (1 - b) * (r - n) := mul_pos (by linarith) (by linarith)
    have h2 : (1 - b) * (r - n) < (1 - a) * (r - n) :=
      mul_lt_mul_of_pos_right (by linarith) (by linarith)
    exact div_lt_div_of_pos_left (by positivity) h1 h2
  · simp only [mem_Ici] at ha hb
    exact div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)

/-- Acemoglu, Exercise 13.20, MS p. 501: **larger population, higher income per capita**. On the
BGP income per capita is `y = (1−s_R)N/(1−β)` with `N^{1−φ} = ηs_RL/g`, i.e.
`y = 𝒜(s^{1/(1−φ)}L^{1/(1−φ)})` with `𝒜 = (1−s_R)/(1−β) > 0` and `s = ηs_R/g > 0` common to
both countries. If `0 < L₁(0) < L₂(0)` then at every date `y₂(t) > y₁(t)`. AKMM
`jones_level_effect`. (The comparison is along the two BGPs.) -/
theorem exercise_13_20 {𝒜 φ s n L1 L2 : ℝ} (h𝒜 : 0 < 𝒜) (hφ : φ < 1) (hs : 0 < s)
    (hL1 : 0 < L1) (h12 : L1 < L2) (t : ℝ) :
    𝒜 * (s ^ (1 / (1 - φ)) * (L1 * Real.exp (n * t)) ^ (1 / (1 - φ))) <
      𝒜 * (s ^ (1 / (1 - φ)) * (L2 * Real.exp (n * t)) ^ (1 / (1 - φ))) := by
  have hE := Real.exp_pos (n * t)
  exact (jones_level_effect h𝒜 hφ hs).1 (mem_Ioi.mpr (by positivity))
    (mem_Ioi.mpr (by nlinarith)) (mul_lt_mul_of_pos_right h12 hE)

end SemiEndogExercises

end Acemoglu.ExpandingVariety
