/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluSchumpeterian.IncumbentsEntrants

/-! # Aggregate quality with incumbents and entrants (Acemoglu, (14.52)–(14.55))

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 14, §14.3.2 (MS p. 528). Each
line's quality jumps by `λ` at the rate `φz` (incumbents) and by `κ` at the rate `ẑη(ẑ)`
(entrants). The text treats `Q(t) = ∫q(ν, t)dν` as nonstochastic, an exact law of large
numbers over a continuum of independent lines; Mathlib has no such LLN (a Fubini extension),
so `Q` is formalised as the expected quality of one line (programme decision 6).

* Two independent Poisson counts `N₁ ~ Po(a)`, `N₂ ~ Po(b)`:
  `E[q₀λ^{N₁}κ^{N₂}] = q₀e^{(λ−1)a + (κ−1)b}` (`incumbentEntrant_expected_quality`); the
  same from one Poisson count `N ~ Po(a + b)` thinned into the two jump types, a compound
  Poisson variable with mean jump `(aλ + bκ)/(a + b)` (`incumbentEntrant_compound`).
* A cross-section of lines whose counts have the joint law `Po(a) ⊗ Po(b)` has mean quality
  `q₀e^{(λ−1)a + (κ−1)b}` (`incumbentEntrant_crossSection_mean`); instance
  (`incumbentEntrant_crossSection_instance`).
* The exact continuum LLN as a hypothesis, `incumbentEntrant_continuumLLN`: the aggregate
  `Q(t)` equals the expected quality of a line with cumulative hazards `A(t)`, `B(t)`; proved
  instance `incumbentEntrant_continuumLLN_instance`; the general LLN is deferred.
* (14.52): the `Δt` expansion gives `Q̇ = ((λ−1)φz + (κ−1)ẑη(ẑ))Q` (`equation_14_52`).
* (14.54), corrected: under the LLN with `Ȧ = φz(t)`, `Ḃ = ẑ(t)η(ẑ(t))`,
  `Q̇/Q = (λ−1)φz(t) + (κ−1)ẑ(t)η(ẑ(t))` (`equation_14_54`); the printed (14.54) lacks `φ`
  (`equation_14_54_printed_false`). On the BGP the growth rate of `Q` is (14.55)
  (`equation_14_55_lln`).
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set MeasureTheory ProbabilityTheory

section IncumbentEntrantAggregate

/-- Acemoglu, (14.52)–(14.54), MS p. 528: **expected quality of one line**. With independent
counts of incremental innovations `N₁ ~ Po(a)` and radical innovations `N₂ ~ Po(b)`, the
expected quality `E[q₀λ^{N₁}κ^{N₂}]` is `q₀e^{(λ−1)a + (κ−1)b}`. -/
theorem incumbentEntrant_expected_quality (a b : NNReal) (q0 lam κ : ℝ) :
    ∫ p : ℕ × ℕ, q0 * lam ^ p.1 * κ ^ p.2 ∂((poissonMeasure a).prod (poissonMeasure b)) =
      q0 * Real.exp ((lam - 1) * a + (κ - 1) * b) := by
  have e : (fun p : ℕ × ℕ => q0 * lam ^ p.1 * κ ^ p.2) =
      fun p : ℕ × ℕ => q0 * (lam ^ p.1 * κ ^ p.2) := by
    funext p; ring
  rw [e, integral_const_mul, integral_prod_mul (fun n : ℕ => lam ^ n) (fun n : ℕ => κ ^ n),
    aghionHowitt_poisson_pow, aghionHowitt_poisson_pow, ← Real.exp_add]

/-- Acemoglu, (14.52), MS p. 528: **thinning**. Innovations of either type arrive at the total
rate `a + b > 0`; each is incremental (`λ`) with probability `a/(a + b)` and radical (`κ`)
otherwise. The compound Poisson quality `E[mᴺ]`, `N ~ Po(a + b)`, `m = (aλ + bκ)/(a + b)`, is
the same `e^{(λ−1)a + (κ−1)b}`. -/
theorem incumbentEntrant_compound (a b : NNReal) (lam κ : ℝ) (hab : 0 < (a : ℝ) + b) :
    ∫ n, ((a * lam + b * κ) / (a + b)) ^ n ∂(poissonMeasure (a + b)) =
      Real.exp ((lam - 1) * a + (κ - 1) * b) := by
  rw [aghionHowitt_poisson_pow]
  congr 1
  push_cast
  field_simp
  ring

/-- Acemoglu, §14.3.2, MS p. 528: a cross-section of lines `ν ∈ I` (measure `μ`) whose
innovation counts `N(ν) = (N₁, N₂)` have the joint law `Po(a) ⊗ Po(b)`. -/
def incumbentEntrant_crossSection {I : Type*} [MeasurableSpace I] (μ : Measure I)
    (N : I → ℕ × ℕ) (a b : NNReal) : Prop :=
  Measurable N ∧ μ.map N = (poissonMeasure a).prod (poissonMeasure b)

/-- Acemoglu, §14.3.2, MS p. 528: if the cross-sectional law of innovation counts is
`Po(a) ⊗ Po(b)`, the cross-sectional mean quality `∫q₀λ^{N₁(ν)}κ^{N₂(ν)}dμ(ν)` is
`q₀e^{(λ−1)a + (κ−1)b}`. -/
theorem incumbentEntrant_crossSection_mean {I : Type*} [MeasurableSpace I] {μ : Measure I}
    {N : I → ℕ × ℕ} {a b : NNReal} (h : incumbentEntrant_crossSection μ N a b) (q0 lam κ : ℝ) :
    ∫ ν, q0 * lam ^ (N ν).1 * κ ^ (N ν).2 ∂μ = q0 * Real.exp ((lam - 1) * a + (κ - 1) * b) := by
  have hm : AEStronglyMeasurable (fun p : ℕ × ℕ => q0 * lam ^ p.1 * κ ^ p.2) (μ.map N) :=
    (Measurable.of_discrete).aestronglyMeasurable
  rw [← integral_map h.1.aemeasurable hm, h.2, incumbentEntrant_expected_quality]

/-- Acemoglu, §14.3.2: **instance**. The lines indexed by `ℕ × ℕ` with the law
`Po(a) ⊗ Po(b)` and `N = id` form such a cross-section. -/
theorem incumbentEntrant_crossSection_instance (a b : NNReal) :
    incumbentEntrant_crossSection ((poissonMeasure a).prod (poissonMeasure b)) id a b :=
  ⟨measurable_id, Measure.map_id⟩

/-- Acemoglu, (14.52)–(14.54), MS p. 528: **the exact continuum law of large numbers** (stated as
a hypothesis, programme decision 6). The aggregate quality `Q(t) = ∫q(ν, t)dν` of a continuum
of independently innovating lines starting at `Q₀` equals the expected quality of one line whose
counts of incremental and radical innovations by `t` are `Po(A(t))` and `Po(B(t))`, where
`A(t) = ∫₀ᵗφz` and `B(t) = ∫₀ᵗẑη(ẑ)` are the cumulative hazards. -/
def incumbentEntrant_continuumLLN (Q : ℝ → ℝ) (Q0 lam κ : ℝ) (A B : ℝ → NNReal) : Prop :=
  ∀ t, 0 ≤ t →
    Q t = ∫ p : ℕ × ℕ, Q0 * lam ^ p.1 * κ ^ p.2
      ∂((poissonMeasure (A t)).prod (poissonMeasure (B t)))

/-- Acemoglu, (14.52)–(14.54): **instance of the LLN hypothesis**: the mean-field path
`Q(t) = Q₀e^{(λ−1)A(t) + (κ−1)B(t)}` satisfies it. -/
theorem incumbentEntrant_continuumLLN_instance (Q0 lam κ : ℝ) (A B : ℝ → NNReal) :
    incumbentEntrant_continuumLLN (fun t => Q0 * Real.exp ((lam - 1) * A t + (κ - 1) * B t))
      Q0 lam κ A B := fun _ _ => (incumbentEntrant_expected_quality _ _ _ _ _).symm

/-- Acemoglu, (14.52), MS p. 528: **the `Δt` expansion**. If
`Q(t + Δ) = λφzΔ·Q(t) + κsΔ·Q(t) + (1 − φzΔ − sΔ)Q(t) + o(Δ)` (incremental innovations at the
rate `φz`, radical ones at the rate `s = ẑη(ẑ)`), then `Q̇(t) = ((λ−1)φz + (κ−1)s)Q(t)`. -/
theorem equation_14_52 {Q : ℝ → ℝ} {lam κ φ z s t : ℝ}
    (h : (fun Δ => Q (t + Δ) - (lam * φ * z * Δ * Q t + κ * s * Δ * Q t +
      (1 - φ * z * Δ - s * Δ) * Q t)) =o[𝓝 0] fun Δ => Δ) :
    HasDerivAt Q (((lam - 1) * φ * z + (κ - 1) * s) * Q t) t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine h.congr_left fun Δ => ?_
  simp only [smul_eq_mul]
  ring

/-- Acemoglu, (14.54), MS p. 528 (**corrected**): under the LLN with differentiable cumulative
hazards `Ȧ(t) = φz(t)`, `Ḃ(t) = s(t) = ẑ(t)η(ẑ(t))`, at every `t > 0`
`Q̇(t) = ((λ−1)φz(t) + (κ−1)s(t))Q(t)`, so `Q̇/Q = (λ−1)φz(t) + (κ−1)ẑ(t)η(ẑ(t))` when
`Q₀ ≠ 0`. -/
theorem equation_14_54 {Q : ℝ → ℝ} {Q0 lam κ φ t : ℝ} {A B : ℝ → NNReal} {z s : ℝ → ℝ}
    (hlln : incumbentEntrant_continuumLLN Q Q0 lam κ A B) (ht : 0 < t)
    (hA : HasDerivAt (fun u => (A u : ℝ)) (φ * z t) t)
    (hB : HasDerivAt (fun u => (B u : ℝ)) (s t) t) (hQ0 : Q0 ≠ 0) :
    HasDerivAt Q (((lam - 1) * (φ * z t) + (κ - 1) * s t) * Q t) t ∧
      ((lam - 1) * (φ * z t) + (κ - 1) * s t) * Q t / Q t =
        (lam - 1) * φ * z t + (κ - 1) * s t := by
  have hQ : ∀ u, 0 ≤ u → Q u = Q0 * Real.exp ((lam - 1) * A u + (κ - 1) * B u) := fun u hu => by
    rw [hlln u hu, incumbentEntrant_expected_quality]
  have hd : HasDerivAt (fun u => Q0 * Real.exp ((lam - 1) * A u + (κ - 1) * B u))
      (((lam - 1) * (φ * z t) + (κ - 1) * s t) *
        (Q0 * Real.exp ((lam - 1) * A t + (κ - 1) * B t))) t := by
    have := (((hA.const_mul (lam - 1)).add (hB.const_mul (κ - 1))).exp).const_mul Q0
    convert this using 1
    simp only [Pi.add_apply]
    ring
  have hev : (fun u => Q0 * Real.exp ((lam - 1) * A u + (κ - 1) * B u)) =ᶠ[𝓝 t] Q := by
    filter_upwards [lt_mem_nhds ht] with u hu
    exact (hQ u hu.le).symm
  have hQt := hQ t ht.le
  refine ⟨?_, ?_⟩
  · rw [hQt]; exact hd.congr_of_eventuallyEq hev.symm
  · have : Q t ≠ 0 := by rw [hQt]; exact mul_ne_zero hQ0 (Real.exp_pos _).ne'
    field_simp

/-- Acemoglu, (14.54), MS p. 528: **the printed (14.54) lacks `φ`**. The printed growth rate
`(λ−1)z + (κ−1)s` differs from the correct `(λ−1)φz + (κ−1)s` (`equation_14_54`, and (14.55))
whenever `λ ≠ 1`, `z ≠ 0` and `φ ≠ 1`; e.g. `λ = 2`, `z = 1`, `φ = 1/2`. -/
theorem equation_14_54_printed_false {lam φ z s κ : ℝ} (hlam : lam ≠ 1) (hz : z ≠ 0)
    (hφ : φ ≠ 1) : (lam - 1) * z + (κ - 1) * s ≠ (lam - 1) * φ * z + (κ - 1) * s := by
  intro h
  have : (lam - 1) * z * (1 - φ) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact hlam (by linarith)
    · exact hz h2
  · exact hφ (by linarith)

/-- Acemoglu, (14.55), MS p. 528: **the BGP growth rate of `Q`**. Under the LLN with constant
rates (`A(t) = φz*t`, `B(t) = st`, `s = ẑ*η(ẑ*)`), `Q(t) = Q₀e^{g*t}` with
`g* = (λ−1)φz* + (κ−1)ẑ*η(ẑ*)`. -/
theorem equation_14_55_lln {Q : ℝ → ℝ} {Q0 lam κ φ zs s : ℝ} {A B : ℝ → NNReal}
    (hlln : incumbentEntrant_continuumLLN Q Q0 lam κ A B) (hA : ∀ t, (A t : ℝ) = φ * zs * t)
    (hB : ∀ t, (B t : ℝ) = s * t) :
    ∀ t, 0 ≤ t → Q t = Q0 * Real.exp (((lam - 1) * φ * zs + (κ - 1) * s) * t) := by
  intro t ht
  rw [hlln t ht, incumbentEntrant_expected_quality, hA, hB]
  ring_nf

end IncumbentEntrantAggregate

end Acemoglu.Schumpeterian
