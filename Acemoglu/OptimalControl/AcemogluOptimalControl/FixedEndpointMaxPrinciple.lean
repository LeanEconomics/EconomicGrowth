/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.MultiNeedle

/-! # The fixed-endpoint maximum principle with `λ₀` (scalar state, control set `ℝ`)

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.2 (MS p. 265) with the maximum
condition of Theorem 7.3 (MS p. 268), in the corrected Pontryagin form with an abnormal
multiplier: the input of Halkin's infinite-horizon theorem (corrected Theorem 7.9).

Proof by the cone of needle variations. With the costates `ψ` (`ψ(t₁) = 0`, `ψ̇ = −(f_x + ψ g_x)`)
and `μ` (`μ(t₁) = 1`, `μ̇ = −μ g_x`), a needle at `τ` with value `v` moves
`(W, x(t₁))` to first order by `E(τ, v) = (Δf + ψ Δg, μ Δg)`, `Δ = (·)(τ, x̂, v) − (·)(τ, x̂, ŷ)`.
* `coneCrossing_of_no_separation`: if no `(λ₀, ν) ≠ 0` with `λ₀ ≥ 0` has
  `λ₀ E₁ + ν E₂ ≤ 0` for all needles, then finitely many needles span two points
  `p⁺ = ∑ αᵢ Eᵢ`, `p⁻ = ∑ βᵢ Eᵢ` (`αᵢ, βᵢ > 0`) with `p⁺₂ > 0 > p⁻₂` whose segment crosses the
  positive payoff axis (`coneCrossing`). A planar separation argument by a supremum of slopes.
* `coneCrossing_perturb`: the needle times can be taken distinct.
* `fixedEndpoint_needle_contradiction`: such a configuration contradicts optimality. Along the
  segment `εᵢ(s) = ρ((1 − s) αᵢ + s βᵢ)` the endpoint `x_s(t₁)` is continuous in `s`
  (`needleMulti_gronwall`, uniform continuity of the controls) and changes sign
  (`needleMulti_expansion` applied to `W` and to `x(t₁) = x₀ + ∫ g`), so the intermediate value
  theorem gives a competitor with the same endpoint and a higher payoff.
* `fixedEndpoint_maxPrinciple`: for an optimal continuous control of the fixed-endpoint problem
  there are `λ₀ ≥ 0` and a `C¹` costate `λ`, `(λ₀, λ(t₁)) ≠ 0`, with
  `λ̇ = −(λ₀ f_x + λ g_x)` and the maximum condition
  `λ₀ f(t, x̂, v) + λ g(t, x̂, v) ≤ λ₀ f(t, x̂, ŷ) + λ g(t, x̂, ŷ)` for all `t ∈ [0, t₁]`, `v ∈ ℝ`;
  `fixedEndpoint_stationary` derives `λ₀ f_y + λ g_y = 0` from it
  (`fixedEndpoint_maxPrinciple_full`).
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory Acemoglu.DifferentialEquations

section ConeGeometry

/-- Two nonnegative combinations `p⁺ = ∑ αᵢ eᵢ`, `p⁻ = ∑ βᵢ eᵢ` with `p⁺₂ > 0 > p⁻₂` and
`p⁻₁ p⁺₂ − p⁻₂ p⁺₁ > 0`: the segment from `p⁺` to `p⁻` crosses the positive first axis. -/
def coneCrossing {n : ℕ} (α β : Fin n → ℝ) (e : Fin n → ℝ × ℝ) : Prop :=
  0 < ∑ i, α i * (e i).2 ∧ ∑ i, β i * (e i).2 < 0 ∧
    0 < (∑ i, β i * (e i).1) * (∑ i, α i * (e i).2) -
      (∑ i, β i * (e i).2) * (∑ i, α i * (e i).1)

/-- Two generators `u` (above the axis) and `w` (below) with `w₁ u₂ − w₂ u₁ > 0`: the pair
`p⁺ = u + δ w`, `p⁻ = δ u + w` works for small `δ > 0`. -/
theorem coneCrossing_pair (e : Fin 2 → ℝ × ℝ) (hu : 0 < (e 0).2) (hw : (e 1).2 < 0)
    (hx : 0 < (e 1).1 * (e 0).2 - (e 1).2 * (e 0).1) :
    ∃ δ > 0, coneCrossing ![1, δ] ![δ, 1] e := by
  have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < (e 0).2 + δ * (e 1).2 := by
    have : Tendsto (fun δ : ℝ => (e 0).2 + δ * (e 1).2) (𝓝 0) (𝓝 ((e 0).2 + 0 * (e 1).2)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    rw [zero_mul, add_zero] at this
    exact this.eventually_const_lt hu
  have h2 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ * (e 0).2 + (e 1).2 < 0 := by
    have : Tendsto (fun δ : ℝ => δ * (e 0).2 + (e 1).2) (𝓝 0) (𝓝 (0 * (e 0).2 + (e 1).2)) :=
      ((continuous_id.mul continuous_const).add continuous_const).tendsto 0
    rw [zero_mul, zero_add] at this
    exact this.eventually_lt_const hw
  have h3 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < 1 := eventually_lt_nhds one_pos
  obtain ⟨δ, ⟨hδ1, hδ2, hδ3⟩, hδ⟩ :=
    (((h1.and (h2.and h3)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hδ0 : 0 < δ := hδ
  refine ⟨δ, hδ0, ?_⟩
  simp only [coneCrossing, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul]
  refine ⟨hδ1, hδ2, ?_⟩
  have hd : 0 < (1 - δ ^ 2) * ((e 1).1 * (e 0).2 - (e 1).2 * (e 0).1) :=
    mul_pos (by nlinarith) hx
  ring_nf
  ring_nf at hd
  linarith

/-- A generator `r = (r₁, 0)` on the positive axis, plus `u` above and `w` below: the pair
`p⁺ = M r + u + c w`, `p⁻ = M r + c u + w` works for small `c > 0` and large `M`. -/
theorem coneCrossing_triple {r1 : ℝ} {u w : ℝ × ℝ} (hr : 0 < r1) (hu : 0 < u.2) (hw : w.2 < 0) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ coneCrossing ![M, 1, c] ![M, c, 1] ![(r1, 0), u, w] := by
  have h1 : ∀ᶠ c in 𝓝 (0 : ℝ), 0 < u.2 + c * w.2 := by
    have : Tendsto (fun c : ℝ => u.2 + c * w.2) (𝓝 0) (𝓝 (u.2 + 0 * w.2)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    rw [zero_mul, add_zero] at this
    exact this.eventually_const_lt hu
  have h2 : ∀ᶠ c in 𝓝 (0 : ℝ), c * u.2 + w.2 < 0 := by
    have : Tendsto (fun c : ℝ => c * u.2 + w.2) (𝓝 0) (𝓝 (0 * u.2 + w.2)) :=
      ((continuous_id.mul continuous_const).add continuous_const).tendsto 0
    rw [zero_mul, zero_add] at this
    exact this.eventually_lt_const hw
  have h3 : ∀ᶠ c in 𝓝 (0 : ℝ), c < 1 := eventually_lt_nhds one_pos
  obtain ⟨c, ⟨hc1, hc2, hc3⟩, hc⟩ :=
    (((h1.and (h2.and h3)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hc0 : 0 < c := hc
  set X := (1 - c ^ 2) * (w.1 * u.2 - w.2 * u.1) with hXdef
  have hs : 0 < (1 - c) * r1 * (u.2 - w.2) := by
    have : 0 < 1 - c := by linarith
    have : 0 < u.2 - w.2 := by linarith
    positivity
  set M := (|X| + 1) / ((1 - c) * r1 * (u.2 - w.2)) with hMdef
  have hM : 0 < M := by positivity
  have hMs : M * ((1 - c) * r1 * (u.2 - w.2)) = |X| + 1 := div_mul_cancel₀ _ hs.ne'
  refine ⟨c, M, hc0, hM, ?_⟩
  simp only [coneCrossing, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero, zero_add, one_mul]
  refine ⟨hc1, hc2, ?_⟩
  have hd : 0 < M * ((1 - c) * r1 * (u.2 - w.2)) + X := by
    rw [hMs]
    linarith [neg_abs_le X]
  rw [hXdef] at hd
  ring_nf
  ring_nf at hd
  linarith

/-- `−b₁/b₂ ≤ −a₁/a₂` for `a₂ > 0 > b₂` when `b₁ a₂ − b₂ a₁ ≤ 0`. -/
theorem cone_slope_le {a1 a2 b1 b2 : ℝ} (ha : 0 < a2) (hb : b2 < 0)
    (h : b1 * a2 - b2 * a1 ≤ 0) : -b1 / b2 ≤ -a1 / a2 := by
  rw [le_div_iff₀ ha]
  have e : -b1 / b2 * b2 = -b1 := div_mul_cancel₀ _ hb.ne
  nlinarith

/-- **The planar separation step.** Let `E(τ, v) ∈ ℝ²` for `τ ∈ (0, T)`, `v ∈ ℝ`. If no
`(λ₀, ν) ≠ 0` with `λ₀ ≥ 0` satisfies `λ₀ E₁ + ν E₂ ≤ 0` everywhere, then finitely many
`E(τᵢ, vᵢ)` (two or three) carry a `coneCrossing` with positive coefficients. -/
theorem coneCrossing_of_no_separation {E : ℝ → ℝ → ℝ × ℝ} {T : ℝ}
    (H : ∀ l0 ν : ℝ, (l0, ν) ≠ 0 → 0 ≤ l0 →
      ∃ τ ∈ Ioo 0 T, ∃ v, 0 < l0 * (E τ v).1 + ν * (E τ v).2) :
    ∃ (n : ℕ) (τ v α β : Fin n → ℝ), (∀ i, τ i ∈ Ioo 0 T ∧ 0 < α i ∧ 0 < β i) ∧
      coneCrossing α β (fun i => E (τ i) (v i)) := by
  obtain ⟨τu, hτu, vu, hu⟩ := H 0 1 (by simp) le_rfl
  obtain ⟨τw, hτw, vw, hw⟩ := H 0 (-1) (by simp) le_rfl
  simp only [zero_mul, zero_add, one_mul, neg_mul, neg_pos] at hu hw
  by_cases hr : ∃ τ ∈ Ioo 0 T, ∃ v, (E τ v).2 = 0 ∧ 0 < (E τ v).1
  · obtain ⟨τr, hτr, vr, hr2, hr1⟩ := hr
    obtain ⟨c, M, hc, hM, hcc⟩ := coneCrossing_triple hr1 hu hw
    refine ⟨3, ![τr, τu, τw], ![vr, vu, vw], ![M, 1, c], ![M, c, 1], fun i => ?_, ?_⟩
    · fin_cases i <;> simp [hτr, hτu, hτw, hc, hM]
    · convert hcc using 2 with i
      fin_cases i <;> simp [Prod.ext_iff, hr2]
  by_cases hp : ∃ τ ∈ Ioo 0 T, ∃ v, ∃ τ' ∈ Ioo 0 T, ∃ v', 0 < (E τ v).2 ∧ (E τ' v').2 < 0 ∧
      0 < (E τ' v').1 * (E τ v).2 - (E τ' v').2 * (E τ v).1
  · obtain ⟨τ1, hτ1, v1, τ2, hτ2, v2, h1, h2, h3⟩ := hp
    obtain ⟨δ, hδ, hδc⟩ := coneCrossing_pair (fun i => E (![τ1, τ2] i) (![v1, v2] i)) h1 h2 h3
    refine ⟨2, ![τ1, τ2], ![v1, v2], ![1, δ], ![δ, 1], fun i => ?_, hδc⟩
    fin_cases i <;> simp [hτ1, hτ2, hδ]
  exfalso
  push Not at hr hp
  -- the slopes of the generators below the axis
  set Lo : Set ℝ := {s | ∃ τ ∈ Ioo 0 T, ∃ v, (E τ v).2 < 0 ∧ s = -(E τ v).1 / (E τ v).2}
    with hLodef
  have hne : Lo.Nonempty := ⟨_, τw, hτw, vw, hw, rfl⟩
  have hbd : ∀ τ ∈ Ioo 0 T, ∀ v, 0 < (E τ v).2 → ∀ s ∈ Lo, s ≤ -(E τ v).1 / (E τ v).2 := by
    rintro τ hτ v hv s ⟨τ', hτ', v', hv', rfl⟩
    exact cone_slope_le hv hv' (hp τ hτ v τ' hτ' v' hv hv')
  have hbdd : BddAbove Lo := ⟨_, hbd τu hτu vu hu⟩
  obtain ⟨τ, hτ, v, hpos⟩ := H 1 (sSup Lo) (by simp) zero_le_one
  rw [one_mul] at hpos
  rcases lt_trichotomy (E τ v).2 0 with hneg | hzero | hposit
  · have hle : -(E τ v).1 / (E τ v).2 ≤ sSup Lo := le_csSup hbdd ⟨τ, hτ, v, hneg, rfl⟩
    have e : -(E τ v).1 / (E τ v).2 * (E τ v).2 = -(E τ v).1 := div_mul_cancel₀ _ hneg.ne
    nlinarith
  · have := hr τ hτ v hzero
    rw [hzero, mul_zero, add_zero] at hpos
    linarith
  · have hle : sSup Lo ≤ -(E τ v).1 / (E τ v).2 := csSup_le hne (hbd τ hτ v hposit)
    have e : -(E τ v).1 / (E τ v).2 * (E τ v).2 = -(E τ v).1 := div_mul_cancel₀ _ hposit.ne'
    nlinarith

/-- **Distinct needle times.** A `coneCrossing` survives moving the times `τᵢ` to
`τᵢ + h i` for small `h > 0`, which makes them distinct. -/
theorem coneCrossing_perturb {E : ℝ → ℝ → ℝ × ℝ} {T : ℝ} {n : ℕ} {τ v α β : Fin n → ℝ}
    (hτ : ∀ i, τ i ∈ Ioo 0 T) (hE : ∀ i, ContinuousAt (fun s => E s (v i)) (τ i))
    (hc : coneCrossing α β (fun i => E (τ i) (v i))) :
    ∃ σ : Fin n → ℝ, Function.Injective σ ∧ (∀ i, σ i ∈ Ioo 0 T) ∧
      coneCrossing α β (fun i => E (σ i) (v i)) := by
  set σ : ℝ → Fin n → ℝ := fun h i => τ i + h * ((i : ℕ) : ℝ) with hσdef
  have hσt : ∀ i, Tendsto (fun h => σ h i) (𝓝 0) (𝓝 (τ i)) := fun i => by
    have : Tendsto (fun h : ℝ => τ i + h * ((i : ℕ) : ℝ)) (𝓝 0)
        (𝓝 (τ i + 0 * ((i : ℕ) : ℝ))) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    rwa [zero_mul, add_zero] at this
  have hEt : ∀ i, Tendsto (fun h => E (σ h i) (v i)) (𝓝 0) (𝓝 (E (τ i) (v i))) :=
    fun i => (hE i).tendsto.comp (hσt i)
  have h1 : ∀ i, Tendsto (fun h => (E (σ h i) (v i)).1) (𝓝 0) (𝓝 (E (τ i) (v i)).1) :=
    fun i => (continuous_fst.tendsto _).comp (hEt i)
  have h2 : ∀ i, Tendsto (fun h => (E (σ h i) (v i)).2) (𝓝 0) (𝓝 (E (τ i) (v i)).2) :=
    fun i => (continuous_snd.tendsto _).comp (hEt i)
  have hA1 := tendsto_finsetSum Finset.univ fun i _ => (h1 i).const_mul (α i)
  have hA2 := tendsto_finsetSum Finset.univ fun i _ => (h2 i).const_mul (α i)
  have hB1 := tendsto_finsetSum Finset.univ fun i _ => (h1 i).const_mul (β i)
  have hB2 := tendsto_finsetSum Finset.univ fun i _ => (h2 i).const_mul (β i)
  have hC : ∀ᶠ h in 𝓝 (0 : ℝ), coneCrossing α β (fun i => E (σ h i) (v i)) :=
    (hA2.eventually_const_lt hc.1).and ((hB2.eventually_lt_const hc.2.1).and
      (((hB1.mul hA2).sub (hB2.mul hA1)).eventually_const_lt hc.2.2))
  have hM : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ i, σ h i ∈ Ioo 0 T :=
    eventually_all.2 fun i => (hσt i).eventually (isOpen_Ioo.mem_nhds (hτ i))
  have hI : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → σ h i ≠ σ h j := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    by_cases hτij : τ i = τ j
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h) _ heq
      apply hij
      have h3 : h * ((i : ℕ) : ℝ) = h * ((j : ℕ) : ℝ) := by
        simp only [hσdef, hτij] at heq
        linarith
      exact Fin.ext (by exact_mod_cast mul_left_cancel₀ hh.ne' h3)
    · have : Tendsto (fun h => σ h i - σ h j) (𝓝[>] 0) (𝓝 (τ i - τ j)) :=
        ((hσt i).sub (hσt j)).mono_left nhdsWithin_le_nhds
      filter_upwards [this.eventually_ne (sub_ne_zero.2 hτij)] with h hh _ heq
      exact hh (sub_eq_zero.2 heq)
  obtain ⟨h, ⟨hhC, hhM⟩, hhI⟩ :=
    (((hC.and hM).filter_mono nhdsWithin_le_nhds).and hI).exists
  exact ⟨σ h, fun i j hij => by_contra fun hne => hhI i j hne hij, hhM, hhC⟩

/-- Distinct times in `(0, T)` have pairwise disjoint needle windows `(σᵢ, σᵢ + ε̄) ⊆ (0, T)`. -/
theorem needle_disjoint_windows {n : ℕ} {σ : Fin n → ℝ} {T : ℝ} (hinj : Function.Injective σ)
    (hσ : ∀ i, σ i ∈ Ioo 0 T) :
    ∃ εb > 0, (∀ i, 0 ≤ σ i ∧ σ i + εb ≤ T) ∧
      ∀ i j, i ≠ j → ∀ t ∈ Ioo (σ i) (σ i + εb), t ∉ Ioo (σ j) (σ j + εb) := by
  have h1 : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i, e < T - σ i :=
    eventually_all.2 fun i => eventually_lt_nhds (by linarith [(hσ i).2])
  have h2 : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i j, i ≠ j → e < |σ i - σ j| := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    · exact (eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 (hinj.ne hij)))).mono
        fun _ h _ => h
  obtain ⟨e, ⟨he1, he2⟩, he⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  refine ⟨e, he, fun i => ⟨(hσ i).1.le, by linarith [he1 i]⟩, fun i j hij t hti htj => ?_⟩
  have h3 := he2 i j hij
  have h4 : |σ i - σ j| < e := by
    rw [abs_lt]
    constructor <;> linarith [hti.1, hti.2, htj.1, htj.2]
  linarith

end ConeGeometry

section FixedEndpointMaxPrinciple

/-- A needle whose length is a continuous nonvanishing function of a parameter is jointly
continuous in (parameter, time). -/
theorem needleRamp_continuous_param {σ : ℝ} {e : ℝ → ℝ} (he : Continuous e)
    (h0 : ∀ s, e s ≠ 0) : Continuous (fun p : ℝ × ℝ => needleRamp σ (e p.1) p.2) := by
  unfold needleRamp
  have hd : Continuous (fun p : ℝ × ℝ => e p.1 ^ 2) := (he.comp continuous_fst).pow 2
  have hd0 : ∀ p : ℝ × ℝ, e p.1 ^ 2 ≠ 0 := fun p => pow_ne_zero 2 (h0 p.1)
  exact continuous_const.max (continuous_const.min
    (((continuous_snd.sub continuous_const).div hd hd0).min
      (((continuous_const.add (he.comp continuous_fst)).sub continuous_snd).div hd hd0)))

/-- The algebra of the crossing: with `D = a⁻ b⁺ − b⁻ a⁺` and `|b(s)| ≤ η S` small, the payoff
coordinate `a(s) = (1 − s) a⁺ + s a⁻` of the segment exceeds `η S`. -/
theorem coneCrossing_algebra {ap bp am bm η S s : ℝ} (hb : bm < bp)
    (hη : η * S * (bp - bm + |ap - am|) < am * bp - bm * ap)
    (hbs : |(1 - s) * bp + s * bm| ≤ η * S) : η * S < (1 - s) * ap + s * am := by
  have key : (bp - bm) * ((1 - s) * ap + s * am) - (am * bp - bm * ap) =
      (ap - am) * ((1 - s) * bp + s * bm) := by ring
  have h1 : -(|ap - am| * (η * S)) ≤ (ap - am) * ((1 - s) * bp + s * bm) := by
    have h2 := neg_abs_le ((ap - am) * ((1 - s) * bp + s * bm))
    rw [abs_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left hbs (abs_nonneg (ap - am))
    linarith
  by_contra hcon
  push Not at hcon
  have h4 : (bp - bm) * ((1 - s) * ap + s * am) ≤ (bp - bm) * (η * S) :=
    mul_le_mul_of_nonneg_left hcon (by linarith)
  have h5 : η * S * (bp - bm + |ap - am|) = (bp - bm) * (η * S) + |ap - am| * (η * S) := by
    ring
  linarith

/-- **A crossing needle configuration contradicts optimality** (fixed endpoint). Let `ψ` and
`μ` be the costates of the payoff (`ψ(t₁) = 0`) and of the endpoint (`μ(t₁) = 1`; `μ − 1` is
the costate of `∫ g`). If needles at distinct times `σᵢ ∈ (0, t₁)` with values `vᵢ` have
first-order effects `Eᵢ = (H_f(ψ) gain, H_g(μ − 1) gain)` carrying a `coneCrossing`, then
`(x̂, ŷ)` is not optimal among continuous controls with the same endpoint. -/
theorem fixedEndpoint_needle_contradiction {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ}
    (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy) {x0 x1 T : ℝ} (hT : 0 < T)
    {xh yh : ℝ → ℝ} (had : finiteHorizon_AdmissibleFixed g (fun _ => univ) x0 x1 T xh yh)
    (hyc : ContinuousOn yh (Icc 0 T))
    (hopt : ∀ x y, finiteHorizon_AdmissibleFixed g (fun _ => univ) x0 x1 T x y →
      ContinuousOn y (Icc 0 T) → finiteHorizon_W f T x y ≤ finiteHorizon_W f T xh yh)
    {ψ ψ' μ μ' : ℝ → ℝ} (hψ : ∀ t, HasDerivAt ψ (ψ' t) t) (hψ' : Continuous ψ')
    (hψT : ψ T = 0)
    (hψeq : ∀ t ∈ Icc 0 T, ψ' t = -(fx t (xh t) (yh t) + ψ t * gx t (xh t) (yh t)))
    (hμ : ∀ t, HasDerivAt μ (μ' t) t) (hμ' : Continuous μ') (hμT : μ T = 1)
    (hμeq : ∀ t ∈ Icc 0 T, μ' t = -(gx t (xh t) (yh t) + (μ t - 1) * gx t (xh t) (yh t)))
    {n : ℕ} {σ v α β : Fin n → ℝ} (hinj : Function.Injective σ) (hσ : ∀ i, σ i ∈ Ioo 0 T)
    (hαβ : ∀ i, 0 < α i ∧ 0 < β i)
    (hc : coneCrossing α β (fun i =>
      (finiteHorizon_H f g (σ i) (xh (σ i)) (v i) (ψ (σ i)) -
        finiteHorizon_H f g (σ i) (xh (σ i)) (yh (σ i)) (ψ (σ i)),
      finiteHorizon_H g g (σ i) (xh (σ i)) (v i) (μ (σ i) - 1) -
        finiteHorizon_H g g (σ i) (xh (σ i)) (yh (σ i)) (μ (σ i) - 1)))) : False := by
  obtain ⟨hh, hx1⟩ := had
  have hh' := hh
  obtain ⟨hx0, hxd, -⟩ := hh'
  set S := Icc (0 : ℝ) T with hSdef
  have hxc : ContinuousOn xh S := fun t ht => (hxd t ht).continuousWithinAt
  obtain ⟨εb, hεb, hσw, hdisj⟩ := needle_disjoint_windows hinj hσ
  obtain ⟨K, ε₂, hK, hε₂, hε₂b, hstate⟩ :=
    needleMulti_state hg hT.le hx0 hxd hyc σ v hεb hσw hdisj
  obtain ⟨B, -, -, hyB⟩ := needleMulti_bound hyc σ v hdisj
  obtain ⟨Cg, hCg, hgron⟩ := needleMulti_gronwall hg hT.le hxc hyc B
  -- the crossing data
  set e1 : Fin n → ℝ := fun i => finiteHorizon_H f g (σ i) (xh (σ i)) (v i) (ψ (σ i)) -
    finiteHorizon_H f g (σ i) (xh (σ i)) (yh (σ i)) (ψ (σ i)) with he1
  set e2 : Fin n → ℝ := fun i => finiteHorizon_H g g (σ i) (xh (σ i)) (v i) (μ (σ i) - 1) -
    finiteHorizon_H g g (σ i) (xh (σ i)) (yh (σ i)) (μ (σ i) - 1) with he2
  dsimp only [coneCrossing] at hc
  obtain ⟨hbp, hbm, hD⟩ := hc
  set ap := ∑ i, α i * e1 i with hap
  set bp := ∑ i, α i * e2 i with hbpdef
  set am := ∑ i, β i * e1 i with ham
  set bm := ∑ i, β i * e2 i with hbmdef
  set Sa := ∑ i, α i with hSa
  set Sb := ∑ i, β i with hSb
  have hSa0 : 0 ≤ Sa := Finset.sum_nonneg fun i _ => (hαβ i).1.le
  have hSb0 : 0 ≤ Sb := Finset.sum_nonneg fun i _ => (hαβ i).2.le
  set Sab := Sa + Sb with hSabdef
  have hSab : 0 ≤ Sab := by positivity
  -- the tolerance `η`
  set Q := bp - bm + |ap - am| with hQdef
  have hQ : 0 < Q := by have := abs_nonneg (ap - am); linarith
  set D := am * bp - bm * ap with hDdef
  set m := min (min bp (-bm)) (D / Q) with hmdef
  have hm : 0 < m := lt_min (lt_min hbp (by linarith)) (div_pos hD hQ)
  set η := m / (2 * (Sab + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hηS : η * (Sab + 1) = m / 2 := by
    rw [hηdef]; field_simp
  have hηSab : η * Sab ≤ m / 2 := by nlinarith only [hηS, hη]
  have hη1 : η * Sab < bp := by
    have := (min_le_left _ _).trans (min_le_left bp (-bm)) |>.trans_eq' hmdef.symm
    linarith
  have hη2 : η * Sab < -bm := by
    have := (min_le_left _ _).trans (min_le_right bp (-bm)) |>.trans_eq' hmdef.symm
    linarith
  have hη3 : η * Sab * Q < D := by
    have h1 : m ≤ D / Q := min_le_right _ _
    rw [le_div_iff₀ hQ] at h1
    have h2 : η * Sab * Q ≤ m / 2 * Q := mul_le_mul_of_nonneg_right hηSab hQ.le
    nlinarith only [h1, h2, hm, hQ]
  -- the expansions of the payoff and of the endpoint
  obtain ⟨εW, hεW, hexpW⟩ := needleMulti_expansion hf hg hT.le hh hyc hψ hψ' hψT hψeq σ v hεb
    hσw hdisj hK hη
  obtain ⟨εX, hεX, hexpX⟩ := needleMulti_expansion hg hg hT.le hh hyc
    (lam := fun t => μ t - 1) (fun t => (hμ t).sub_const 1) hμ' (by simp [hμT]) hμeq σ v hεb
    hσw hdisj hK hη
  set m' := min (min ε₂ (min εW εX)) (1 / (K + 1)) with hm'def
  have hm' : 0 < m' := lt_min (lt_min hε₂ (lt_min hεW hεX)) (by positivity)
  set ρ := m' / (Sab + 1) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρS : ρ * Sab ≤ m' := by
    have : ρ * (Sab + 1) = m' := by rw [hρdef]; field_simp
    nlinarith only [this, hρ]
  -- the segment of needle lengths
  set c : ℝ → ℝ := fun s => max 0 (min s 1) with hcdef
  have hcc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hc01 : ∀ s, 0 ≤ c s ∧ c s ≤ 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hcs : ∀ s ∈ Icc (0 : ℝ) 1, c s = s := fun s hs => by
    simp only [hcdef, min_eq_left hs.2, max_eq_right hs.1]
  set ε : ℝ → Fin n → ℝ := fun s i => ρ * ((1 - c s) * α i + c s * β i) with hεdef
  have hεpos : ∀ s i, 0 < ε s i := fun s i => by
    have h1 := hc01 s
    have h2 := hαβ i
    have : 0 < (1 - c s) * α i + c s * β i := by
      rcases h1.2.lt_or_eq with hlt | heq
      · have : 0 < (1 - c s) * α i := mul_pos (by linarith) h2.1
        have : 0 ≤ c s * β i := mul_nonneg h1.1 h2.2.le
        linarith
      · rw [heq]; linarith [h2.2]
    exact mul_pos hρ this
  have hεle : ∀ s i, ε s i ≤ m' := fun s i => by
    have h1 := hc01 s
    have h2 := hαβ i
    have hα : α i ≤ Sa := Finset.single_le_sum (fun j _ => (hαβ j).1.le) (Finset.mem_univ i)
    have hβ : β i ≤ Sb := Finset.single_le_sum (fun j _ => (hαβ j).2.le) (Finset.mem_univ i)
    have h3 : (1 - c s) * α i + c s * β i ≤ Sab := by
      have : (1 - c s) * α i ≤ α i := by nlinarith only [h1.1, h2.1]
      have : c s * β i ≤ β i := by nlinarith only [h1.2, h2.2]
      linarith
    calc ε s i ≤ ρ * Sab := mul_le_mul_of_nonneg_left h3 hρ.le
      _ ≤ m' := hρS
  have hlin : ∀ s (w : Fin n → ℝ), ∑ i, ε s i * w i =
      ρ * ((1 - c s) * ∑ i, α i * w i + c s * ∑ i, β i * w i) := by
    intro s w
    have : ∀ i, ε s i * w i = ρ * (1 - c s) * (α i * w i) + ρ * c s * (β i * w i) :=
      fun i => by simp only [hεdef]; ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    ring
  have hsum : ∀ s, ∑ i, ε s i = ρ * ((1 - c s) * Sa + c s * Sb) := by
    intro s
    have := hlin s (fun _ => 1)
    simp only [mul_one] at this
    exact this
  have hsumle : ∀ s, ∑ i, ε s i ≤ ρ * Sab := by
    intro s
    rw [hsum s]
    have h1 := hc01 s
    have : (1 - c s) * Sa + c s * Sb ≤ Sab := by
      have : (1 - c s) * Sa ≤ Sa := by nlinarith only [h1.1, hSa0]
      have : c s * Sb ≤ Sb := by nlinarith only [h1.2, hSb0]
      linarith
    exact mul_le_mul_of_nonneg_left this hρ.le
  have hε₂' : ∀ s i, 0 ≤ ε s i ∧ ε s i ≤ ε₂ := fun s i =>
    ⟨(hεpos s i).le, (hεle s i).trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hεW' : ∀ s i, 0 ≤ ε s i ∧ ε s i ≤ εW := fun s i => ⟨(hεpos s i).le,
    (hεle s i).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hεX' : ∀ s i, 0 ≤ ε s i ∧ ε s i ≤ εX := fun s i => ⟨(hεpos s i).le,
    (hεle s i).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hεb' : ∀ s i, ε s i ≤ εb := fun s i => (hε₂' s i).2.trans hε₂b
  -- the states along the segment
  have hX : ∀ s, ∃ x : ℝ → ℝ, finiteHorizon_Admissible g (fun _ => univ) x0 T x
      (needleMultiControl yh σ v (ε s)) ∧ ∀ t ∈ S, |x t - xh t| ≤ K * ∑ i, ε s i :=
    fun s => hstate (ε s) (hε₂' s)
  choose X hXadm hXK using hX
  have hXtube : ∀ s, ∀ t ∈ S, |X s t - xh t| ≤ 1 := by
    intro s t ht
    have h1 := hXK s t ht
    have h2 : K * ∑ i, ε s i ≤ K * (ρ * Sab) := mul_le_mul_of_nonneg_left (hsumle s) hK
    have h3 : ρ * Sab ≤ 1 / (K + 1) := hρS.trans (min_le_right _ _)
    have h4 : K * (1 / (K + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    have h5 := mul_le_mul_of_nonneg_left h3 hK
    linarith
  -- continuity of the endpoint along the segment
  set Y : ℝ × ℝ → ℝ := fun p =>
    yh p.2 + ∑ i, needleRamp (σ i) (ε p.1 i) p.2 * (v i - yh p.2) with hYdef
  have hεc : ∀ i, Continuous fun s => ε s i := fun i =>
    continuous_const.mul (((continuous_const.sub hcc).mul continuous_const).add
      (hcc.mul continuous_const))
  have hYc : ContinuousOn Y (univ ×ˢ S) := by
    have hy2 : ContinuousOn (fun p : ℝ × ℝ => yh p.2) (univ ×ˢ S) :=
      hyc.comp continuous_snd.continuousOn fun p hp => hp.2
    exact hy2.add (continuousOn_finsetSum _ fun i _ =>
      (needleRamp_continuous_param (hεc i) fun s => (hεpos s i).ne').continuousOn.mul
        (continuousOn_const.sub hy2))
  have hU : UniformContinuousOn Y (Icc 0 1 ×ˢ S) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hYc.mono (prod_mono (subset_univ _) subset_rfl))
  have hGc : ContinuousOn (fun s => X s T - x1) (Icc 0 1) := by
    refine Metric.continuousOn_iff.2 fun s₀ hs₀ ε' hε' => ?_
    obtain ⟨δ, hδ, hδY⟩ := Metric.uniformContinuousOn_iff.1 hU (ε' / (Cg + 1)) (by positivity)
    refine ⟨δ, hδ, fun s hs hss => ?_⟩
    have hb := hgron (X s) (needleMultiControl yh σ v (ε s)) (X s₀)
      (needleMultiControl yh σ v (ε s₀)) (ε' / (Cg + 1)) (by rw [(hXadm s).1, (hXadm s₀).1])
      (hXadm s).2.1 (hXadm s₀).2.1 (fun t ht => ⟨hXtube s t ht, hXtube s₀ t ht,
        hyB _ (hεb' s) t ht, hyB _ (hεb' s₀) t ht, by
          have hd : dist (s, t) (s₀, t) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
            exact hss
          have := hδY (s, t) ⟨hs, ht⟩ (s₀, t) ⟨hs₀, ht⟩ hd
          rw [Real.dist_eq] at this
          exact this.le⟩) T ⟨hT.le, le_rfl⟩
    rw [Real.dist_eq, sub_sub_sub_cancel_right]
    have : Cg * (ε' / (Cg + 1)) < ε' := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith
    linarith
  -- the first-order expansions along the segment
  have hEX : ∀ s ∈ Icc (0 : ℝ) 1,
      |(X s T - x1) - ρ * ((1 - s) * bp + s * bm)| ≤ η * (ρ * Sab) := by
    intro s hs
    have h := hexpX (ε s) (X s) (hεX' s) (hXadm s) (hXK s)
    rw [needleMulti_W_g hg.2.2.1 hT.le (hXadm s)
        (needleMultiControl_continuousOn hyc σ v (ε s)),
      needleMulti_W_g hg.2.2.1 hT.le hh hyc, hx1] at h
    have e : ∑ i, ε s i * (finiteHorizon_H g g (σ i) (xh (σ i)) (v i) (μ (σ i) - 1) -
        finiteHorizon_H g g (σ i) (xh (σ i)) (yh (σ i)) (μ (σ i) - 1)) =
        ρ * ((1 - s) * bp + s * bm) := by
      have := hlin s e2
      rw [hcs s hs] at this
      exact this
    rw [e] at h
    have e2' : X s T - x0 - (x1 - x0) - ρ * ((1 - s) * bp + s * bm) =
        (X s T - x1) - ρ * ((1 - s) * bp + s * bm) := by ring
    rw [e2'] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hsumle s) hη.le)
  have hEW : ∀ s ∈ Icc (0 : ℝ) 1,
      |finiteHorizon_W f T (X s) (needleMultiControl yh σ v (ε s)) - finiteHorizon_W f T xh yh -
        ρ * ((1 - s) * ap + s * am)| ≤ η * (ρ * Sab) := by
    intro s hs
    have h := hexpW (ε s) (X s) (hεW' s) (hXadm s) (hXK s)
    have e : ∑ i, ε s i * (finiteHorizon_H f g (σ i) (xh (σ i)) (v i) (ψ (σ i)) -
        finiteHorizon_H f g (σ i) (xh (σ i)) (yh (σ i)) (ψ (σ i))) =
        ρ * ((1 - s) * ap + s * am) := by
      have := hlin s e1
      rw [hcs s hs] at this
      exact this
    rw [e] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hsumle s) hη.le)
  -- the sign change and the intermediate value theorem
  have hG0 : 0 < X 0 T - x1 := by
    have h := hEX 0 ⟨le_rfl, zero_le_one⟩
    rw [abs_le] at h
    have : 0 < ρ * bp - η * (ρ * Sab) := by
      have : η * (ρ * Sab) = ρ * (η * Sab) := by ring
      rw [this, ← mul_sub]
      exact mul_pos hρ (by linarith)
    have e : ρ * ((1 - 0) * bp + 0 * bm) = ρ * bp := by ring
    linarith [h.1]
  have hG1 : X 1 T - x1 < 0 := by
    have h := hEX 1 ⟨zero_le_one, le_rfl⟩
    rw [abs_le] at h
    have : ρ * bm + η * (ρ * Sab) < 0 := by
      have : ρ * bm + η * (ρ * Sab) = ρ * (bm + η * Sab) := by ring
      rw [this]
      exact mul_neg_of_pos_of_neg hρ (by linarith)
    have e : ρ * ((1 - 1) * bp + 1 * bm) = ρ * bm := by ring
    linarith [h.2]
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hGc ⟨hG1.le, hG0.le⟩
  simp only at hs0
  -- at the crossing time the payoff is higher
  have hb : |(1 - s) * bp + s * bm| ≤ η * Sab := by
    have h := hEX s hs
    rw [hs0, zero_sub, abs_neg, abs_mul, abs_of_pos hρ] at h
    have e : η * (ρ * Sab) = ρ * (η * Sab) := by ring
    rw [e] at h
    exact le_of_mul_le_mul_left h hρ
  have ha := coneCrossing_algebra (by linarith) (by rw [← hQdef, ← hDdef]; exact hη3) hb
  have hW := hEW s hs
  rw [abs_le] at hW
  have hcomp := hopt (X s) (needleMultiControl yh σ v (ε s)) ⟨hXadm s, by linarith⟩
    (needleMultiControl_continuousOn hyc σ v (ε s))
  have : 0 < ρ * ((1 - s) * ap + s * am) - η * (ρ * Sab) := by
    have : ρ * ((1 - s) * ap + s * am) - η * (ρ * Sab) =
        ρ * (((1 - s) * ap + s * am) - η * Sab) := by ring
    rw [this]
    exact mul_pos hρ (by linarith)
  linarith [hW.1]

/-- The maximum condition gives stationarity: if `v ↦ λ₀ f(t, z, v) + λ g(t, z, v)` is maximal
at `w`, then `λ₀ f_y + λ g_y = 0` there (Theorem 7.2's (7.9) from Theorem 7.3's (7.15)). -/
theorem fixedEndpoint_stationary {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ}
    (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy) {lam0 l t z w : ℝ}
    (hmax : ∀ v, lam0 * f t z v + l * g t z v ≤ lam0 * f t z w + l * g t z w) :
    lam0 * fy t z w + l * gy t z w = 0 := by
  have hd : HasDerivAt (fun v => lam0 * f t z v + l * g t z v)
      (lam0 * fy t z w + l * gy t z w) w :=
    ((hf.2.1 t z w).const_mul lam0).add ((hg.2.1 t z w).const_mul l)
  exact IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hmax) hd

/-- **Fixed-endpoint maximum principle with `λ₀`** (Acemoglu, Theorems 7.2 and 7.3 corrected,
scalar state, control set `ℝ`, MS pp. 265–268). Let `f, g` be `C¹` (`variational_C1`) and
`(x̂, ŷ)` an admissible pair of the fixed-endpoint problem on `[0, t₁]` with continuous control,
optimal among continuous-control pairs with the same endpoint. Then there are `λ₀ ≥ 0` and a
`C¹` costate `λ` with `(λ₀, λ(t₁)) ≠ 0`, `λ̇ = −(λ₀ f_x + λ g_x)` on `[0, t₁]` and the maximum
condition `λ₀ f(t, x̂, v) + λ g(t, x̂, v) ≤ λ₀ f(t, x̂, ŷ) + λ g(t, x̂, ŷ)` for all
`t ∈ [0, t₁]`, `v ∈ ℝ`. -/
theorem fixedEndpoint_maxPrinciple {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ}
    (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy) {x0 x1 T : ℝ} (hT : 0 < T)
    {xh yh : ℝ → ℝ} (had : finiteHorizon_AdmissibleFixed g (fun _ => univ) x0 x1 T xh yh)
    (hyc : ContinuousOn yh (Icc 0 T))
    (hopt : ∀ x y, finiteHorizon_AdmissibleFixed g (fun _ => univ) x0 x1 T x y →
      ContinuousOn y (Icc 0 T) → finiteHorizon_W f T x y ≤ finiteHorizon_W f T xh yh) :
    ∃ (lam0 : ℝ) (lam : ℝ → ℝ), 0 ≤ lam0 ∧ (lam0 ≠ 0 ∨ lam T ≠ 0) ∧
      (∀ t ∈ Icc 0 T,
        HasDerivAt lam (-(lam0 * fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) t) ∧
      ∀ t ∈ Icc 0 T, ∀ v, lam0 * f t (xh t) v + lam t * g t (xh t) v ≤
        lam0 * f t (xh t) (yh t) + lam t * g t (xh t) (yh t) := by
  have hh := had.1
  obtain ⟨-, hxd, -⟩ := hh
  set S := Icc (0 : ℝ) T with hSdef
  have hxc : ContinuousOn xh S := fun t ht => (hxd t ht).continuousWithinAt
  have hf' := hf
  have hg' := hg
  obtain ⟨-, -, hfc, hfxc, -⟩ := hf'
  obtain ⟨-, -, hgc, hgxc, -⟩ := hg'
  -- the costates of the payoff and of the endpoint
  set cl : ℝ → ℝ := fun t => (projIcc 0 T hT.le t : ℝ) with hcldef
  have hclc : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  have hclm : ∀ t, cl t ∈ S := fun t => (projIcc 0 T hT.le t).2
  have hclt : ∀ t ∈ S, cl t = t := fun t ht => by simp [hcldef, projIcc_of_mem hT.le ht]
  set A : ℝ → ℝ := fun t => gx (cl t) (xh (cl t)) (yh (cl t)) with hAdef
  set Bf : ℝ → ℝ := fun t => fx (cl t) (xh (cl t)) (yh (cl t)) with hBdef
  have hAc : Continuous A :=
    (variational_continuousOn_comp hgxc hxc hyc).comp_continuous hclc hclm
  have hBc : Continuous Bf :=
    (variational_continuousOn_comp hfxc hxc hyc).comp_continuous hclc hclm
  have hAt : ∀ t ∈ S, A t = gx t (xh t) (yh t) := fun t ht => by simp only [hAdef, hclt t ht]
  have hBt : ∀ t ∈ S, Bf t = fx t (xh t) (yh t) := fun t ht => by simp only [hBdef, hclt t ht]
  obtain ⟨ψ, hψd, hψT⟩ := variational_linear_solution (a := fun t => -A t)
    (b := fun t => -Bf t) hAc.neg hBc.neg T 0
  obtain ⟨μ, hμd, hμT⟩ := variational_linear_solution (a := fun t => -A t) (b := fun _ => 0)
    hAc.neg continuous_const T 1
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun t => (hψd t).continuousAt
  have hμc : Continuous μ := continuous_iff_continuousAt.2 fun t => (hμd t).continuousAt
  have hψ'c : Continuous fun t => -A t * ψ t + -Bf t := (hAc.neg.mul hψc).add hBc.neg
  have hμ'c : Continuous fun t => -A t * μ t + 0 := (hAc.neg.mul hμc).add continuous_const
  have hψeq : ∀ t ∈ S, -A t * ψ t + -Bf t =
      -(fx t (xh t) (yh t) + ψ t * gx t (xh t) (yh t)) := fun t ht => by
    rw [hAt t ht, hBt t ht]; ring
  have hμeq : ∀ t ∈ S, -A t * μ t + 0 =
      -(gx t (xh t) (yh t) + (μ t - 1) * gx t (xh t) (yh t)) := fun t ht => by
    rw [hAt t ht]; ring
  -- the first-order effects of a needle
  set E : ℝ → ℝ → ℝ × ℝ := fun τ v =>
    (finiteHorizon_H f g τ (xh τ) v (ψ τ) - finiteHorizon_H f g τ (xh τ) (yh τ) (ψ τ),
      finiteHorizon_H g g τ (xh τ) v (μ τ - 1) -
        finiteHorizon_H g g τ (xh τ) (yh τ) (μ τ - 1)) with hEdef
  have hEc : ∀ v, ContinuousOn (fun τ => E τ v) S := fun v =>
    (((variational_continuousOn_comp hfc hxc continuousOn_const).add
      (hψc.continuousOn.mul (variational_continuousOn_comp hgc hxc continuousOn_const))).sub
      ((variational_continuousOn_comp hfc hxc hyc).add
      (hψc.continuousOn.mul (variational_continuousOn_comp hgc hxc hyc)))).prodMk
    (((variational_continuousOn_comp hgc hxc continuousOn_const).add
      ((hμc.continuousOn.sub continuousOn_const).mul
        (variational_continuousOn_comp hgc hxc continuousOn_const))).sub
      ((variational_continuousOn_comp hgc hxc hyc).add
      ((hμc.continuousOn.sub continuousOn_const).mul
        (variational_continuousOn_comp hgc hxc hyc))))
  by_cases hsep : ∃ l0 ν : ℝ, (l0, ν) ≠ 0 ∧ 0 ≤ l0 ∧
      ∀ τ ∈ Ioo 0 T, ∀ v, l0 * (E τ v).1 + ν * (E τ v).2 ≤ 0
  · obtain ⟨l0, ν, hne, hl0, hle⟩ := hsep
    have hlc : Continuous fun t => l0 * ψ t + ν * μ t :=
      (continuous_const.mul hψc).add (continuous_const.mul hμc)
    refine ⟨l0, fun t => l0 * ψ t + ν * μ t, hl0, ?_, fun t ht => ?_, fun t ht v => ?_⟩
    · by_contra hcon
      push Not at hcon
      obtain ⟨h1, h2⟩ := hcon
      rw [hψT, hμT, mul_zero, zero_add, mul_one] at h2
      exact hne (Prod.ext h1 h2)
    · refine (((hψd t).const_mul l0).add ((hμd t).const_mul ν)).congr_deriv ?_
      rw [hAt t ht, hBt t ht]
      ring
    · have hcl : closure (Ioo 0 T) = S := closure_Ioo hT.ne
      have hlhs : ContinuousOn (fun t => l0 * f t (xh t) v +
          (l0 * ψ t + ν * μ t) * g t (xh t) v) S :=
        (continuousOn_const.mul (variational_continuousOn_comp hfc hxc continuousOn_const)).add
          (hlc.continuousOn.mul (variational_continuousOn_comp hgc hxc continuousOn_const))
      have hrhs : ContinuousOn (fun t => l0 * f t (xh t) (yh t) +
          (l0 * ψ t + ν * μ t) * g t (xh t) (yh t)) S :=
        (continuousOn_const.mul (variational_continuousOn_comp hfc hxc hyc)).add
          (hlc.continuousOn.mul (variational_continuousOn_comp hgc hxc hyc))
      refine le_on_closure (s := Ioo 0 T) (fun τ hτ => ?_) (hcl ▸ hlhs) (hcl ▸ hrhs)
        (hcl ▸ ht)
      have h := hle τ hτ v
      have e : l0 * (E τ v).1 + ν * (E τ v).2 =
          (l0 * f τ (xh τ) v + (l0 * ψ τ + ν * μ τ) * g τ (xh τ) v) -
            (l0 * f τ (xh τ) (yh τ) + (l0 * ψ τ + ν * μ τ) * g τ (xh τ) (yh τ)) := by
        simp only [hEdef, finiteHorizon_H]
        ring
      linarith
  · exfalso
    push Not at hsep
    obtain ⟨n, τ, v, α, β, hτ, hc⟩ := coneCrossing_of_no_separation hsep
    obtain ⟨σ, hinj, hσ, hc'⟩ := coneCrossing_perturb (fun i => (hτ i).1)
      (fun i => (hEc (v i)).continuousAt (Icc_mem_nhds (hτ i).1.1 (hτ i).1.2)) hc
    exact fixedEndpoint_needle_contradiction hf hg hT had hyc hopt hψd hψ'c hψT hψeq
      (fun t => hμd t) hμ'c hμT hμeq hinj hσ (fun i => (hτ i).2) hc'

/-- **Fixed-endpoint maximum principle, full form** (Acemoglu, Theorems 7.2 and 7.3 corrected,
scalar state, control set `ℝ`): `fixedEndpoint_maxPrinciple` together with the stationarity
condition `λ₀ f_y + λ g_y = 0` on `[0, t₁]`. -/
theorem fixedEndpoint_maxPrinciple_full {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ}
    (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy) {x0 x1 T : ℝ} (hT : 0 < T)
    {xh yh : ℝ → ℝ} (had : finiteHorizon_AdmissibleFixed g (fun _ => univ) x0 x1 T xh yh)
    (hyc : ContinuousOn yh (Icc 0 T))
    (hopt : ∀ x y, finiteHorizon_AdmissibleFixed g (fun _ => univ) x0 x1 T x y →
      ContinuousOn y (Icc 0 T) → finiteHorizon_W f T x y ≤ finiteHorizon_W f T xh yh) :
    ∃ (lam0 : ℝ) (lam : ℝ → ℝ), 0 ≤ lam0 ∧ (lam0 ≠ 0 ∨ lam T ≠ 0) ∧
      (∀ t ∈ Icc 0 T,
        HasDerivAt lam (-(lam0 * fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) t) ∧
      (∀ t ∈ Icc 0 T, lam0 * fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) ∧
      ∀ t ∈ Icc 0 T, ∀ v, lam0 * f t (xh t) v + lam t * g t (xh t) v ≤
        lam0 * f t (xh t) (yh t) + lam t * g t (xh t) (yh t) := by
  obtain ⟨lam0, lam, h0, hnt, hadj, hmax⟩ := fixedEndpoint_maxPrinciple hf hg hT had hyc hopt
  exact ⟨lam0, lam, h0, hnt, hadj, fun t ht => fixedEndpoint_stationary hf hg (hmax t ht), hmax⟩

end FixedEndpointMaxPrinciple

end Acemoglu.OptimalControl
