/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluSolow.Production
import DiscreteTime

/-! # The Solow model in discrete time: steady state and comparative statics (Acemoglu, §2.2)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 2, §2.2, MS pp. 40–50.

* (2.7)–(2.11) and (2.16): the aggregate law of motion and its per-worker form
  `k(t + 1) = s f(k(t)) + (1 − δ) k(t)` (`discreteSolowMap`): `equation_2_11`,
  `equation_2_11_nonneg`, `equation_2_16`.
* Definition 2.2 (equilibrium path): `definition_2_2`, with existence `definition_2_2_exists`.
  Definition 2.3 (steady-state equilibrium): `definition_2_3`; it holds exactly at stationary
  points of (2.16), `definition_2_3_iff`.
* Proposition 2.2 with `f(0) ≥ 0` (the book's generality, Figure 2.3; EconomicGrowth assumes
  `f(0) = 0`): `proposition_2_2` (unique positive steady state, (2.17), (2.18)–(2.19)),
  `proposition_2_2_zero` (`k = 0` is stationary iff `f(0) = 0`), `proposition_2_2_f0_pos`
  (with `f(0) > 0` the steady state is unique among all `k ≥ 0`), `proposition_2_2_limits`
  (`f(k)/k → ∞` at `0`, `→ 0` at `∞`). The EconomicGrowth form:
  `proposition_2_2_technology`. All of this is proved for the weakly concave
  `WeakIntensiveTechnology` (Exercise 2.6): `discreteSolow_existsUnique_steady`.
* (2.20): `equation_2_20`.
* Proposition 2.3 (`f = a f̃`): `proposition_2_3` (the six signs, from EconomicGrowth), the saving
  derivative `∂k*/∂s = δ k*² / (s² w*)`, `w* = f(k*) − k* f'(k*)`: `proposition_2_3_saving`.
  The printed formula has an extra factor `1/a`: `proposition_2_3_printed_ne`,
  `proposition_2_3_printed_false`.
* (2.21): `equation_2_21`. Proposition 2.4 (golden rule, `f'(k_gold) = δ`): `proposition_2_4`.
-/

namespace Acemoglu.Solow

open Set Filter Topology Solow1956.Neoclassical

section DiscreteSolow

/-- Acemoglu, (2.16), MS p. 44: the map `g(k) = s f(k) + (1 − δ) k` of the discrete-time Solow
model. (EconomicGrowth's `DiscreteTime.next f s δ 1` is the same map,
`discreteSolowMap_eq_next`.) -/
noncomputable def discreteSolowMap (f : ℝ → ℝ) (s δ k : ℝ) : ℝ := s * f k + (1 - δ) * k

theorem discreteSolowMap_eq_next (f : ℝ → ℝ) (s δ k : ℝ) :
    discreteSolowMap f s δ k = Solow1956.DiscreteTime.next f s δ 1 k :=
  (Solow1956.DiscreteTime.next_acemoglu s δ k).symm

/-- A positive `k` is stationary for (2.16) iff `s f(k) = δ k`. -/
theorem discreteSolowMap_eq_self_iff {f : ℝ → ℝ} {s δ k : ℝ} :
    discreteSolowMap f s δ k = k ↔ s * f k = δ * k := by
  unfold discreteSolowMap
  constructor <;> intro h <;> linarith

/-! ### A weakly concave technology with `f(0) ≥ 0` -/

/-- The intensive technology of Exercise 2.6: continuous on `[0, ∞)` with `f(0) ≥ 0`,
differentiable on `(0, ∞)`, (weakly) concave, with the Inada conditions. -/
structure WeakIntensiveTechnology (f : ℝ → ℝ) : Prop where
  continuous : ContinuousOn f (Ici 0)
  zero_nonneg : 0 ≤ f 0
  differentiable : ∀ k, 0 < k → DifferentiableAt ℝ f k
  concave : ConcaveOn ℝ (Ici 0) f
  inada_zero : Tendsto (deriv f) (𝓝[>] 0) atTop
  inada_top : Tendsto (deriv f) atTop (𝓝 0)

theorem IntensiveTechnology.toWeak {f : ℝ → ℝ} (h : IntensiveTechnology f) :
    WeakIntensiveTechnology f :=
  ⟨h.continuous, h.zero_nonneg, h.differentiable, h.concave.concaveOn, h.inada_zero,
    h.inada_top⟩

variable {f : ℝ → ℝ}

theorem WeakIntensiveTechnology.deriv_antitone (h : WeakIntensiveTechnology f) :
    AntitoneOn (deriv f) (Ioi 0) :=
  (h.concave.subset Ioi_subset_Ici_self (convex_Ioi 0)).antitoneOn_deriv
    fun k hk => h.differentiable k hk

/-- Concavity and `f' → 0` force `f' ≥ 0`. -/
theorem WeakIntensiveTechnology.deriv_nonneg (h : WeakIntensiveTechnology f) {k : ℝ}
    (hk : 0 < k) : 0 ≤ deriv f k := by
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨k', hk', hkk'⟩ :=
    ((h.inada_top.eventually (lt_mem_nhds hneg)).and (eventually_ge_atTop k)).exists
  have := h.deriv_antitone hk (hk.trans_le hkk') hkk'
  linarith

/-- `f(0) ≤ f(k) − k f'(k)`: the wage is at least `f(0)`. -/
theorem WeakIntensiveTechnology.zero_le_wage (h : WeakIntensiveTechnology f) {k : ℝ}
    (hk : 0 < k) : f 0 ≤ f k - k * deriv f k := by
  have hs := h.concave.deriv_le_slope (mem_Ici.mpr le_rfl : (0 : ℝ) ∈ Ici 0)
    (show k ∈ Ici 0 from hk.le) hk (h.differentiable k hk)
  rw [slope_def_field, sub_zero, le_div_iff₀ hk] at hs
  linarith

/-- The wage `f(k) − k f'(k)` is strictly positive: if `f(k) ≤ k f'(k)` then `f'` would be
bounded by `f'(k)` on `(0, k)`, against the Inada condition at zero. -/
theorem WeakIntensiveTechnology.wage_pos (h : WeakIntensiveTechnology f) {k : ℝ}
    (hk : 0 < k) : 0 < f k - k * deriv f k := by
  by_contra hle
  rw [not_lt] at hle
  have hbound : ∀ k', 0 < k' → k' < k → deriv f k' ≤ deriv f k := by
    intro k' hk' hlt
    have h1 := h.concave.deriv_le_slope (show k' ∈ Ici 0 from hk'.le)
      (show k ∈ Ici 0 from hk.le) hlt (h.differentiable k hk)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at h1
    have h2 := h.concave.deriv_le_slope (mem_Ici.mpr le_rfl : (0 : ℝ) ∈ Ici 0)
      (show k' ∈ Ici 0 from hk'.le) hk' (h.differentiable k' hk')
    rw [slope_def_field, sub_zero, le_div_iff₀ hk'] at h2
    have h0 := h.zero_nonneg
    have h3 : f k' ≤ k' * deriv f k := by nlinarith
    nlinarith
  obtain ⟨k', ⟨hbig, hk'pos⟩, hk'lt⟩ := (((h.inada_zero.eventually
    (eventually_gt_atTop (deriv f k))).and self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hk))).exists
  exact absurd (hbound k' hk'pos hk'lt) (not_le.mpr hbig)

/-- The average product `f(k)/k` is strictly decreasing on `(0, ∞)` (the step behind (2.20)). -/
theorem WeakIntensiveTechnology.average_strictAnti (h : WeakIntensiveTechnology f) :
    StrictAntiOn (fun k => f k / k) (Ioi 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) < a := ha
  have hb' : (0 : ℝ) < b := hb
  have hs := h.concave.slope_le_deriv (show a ∈ Ici 0 from ha'.le) (show b ∈ Ici 0 from hb'.le)
    hab (h.differentiable a ha')
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hab)] at hs
  have hw := h.wage_pos ha'
  simp only
  rw [div_lt_div_iff₀ hb' ha']
  nlinarith [mul_pos (sub_pos.mpr hab) hw]

/-- Existence and uniqueness of the positive steady state `s f(k) = δ k`, for a weakly concave
technology with `f(0) ≥ 0` (Propositions 2.2 and Exercise 2.6). The construction follows AKMM's
`solow_steady_existsUnique_weak`, without its `f(0) = 0`. -/
theorem discreteSolow_existsUnique_steady (h : WeakIntensiveTechnology f) {s δ : ℝ}
    (hs : 0 < s) (hδ : 0 < δ) : ∃! k : ℝ, 0 < k ∧ s * f k = δ * k := by
  -- a point near zero where saving exceeds depreciation
  obtain ⟨a, ha, hfa⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi 0).and
    (h.inada_zero.eventually (eventually_gt_atTop (δ / s)))).exists
  have ha' : (0 : ℝ) < a := ha
  have hga : δ * a < s * f a := by
    have hw := h.zero_le_wage ha'
    have h0 := h.zero_nonneg
    have := (div_lt_iff₀ hs).mp hfa
    nlinarith
  -- a large point where depreciation exceeds saving
  obtain ⟨b, hfb, hab⟩ := ((h.inada_top.eventually (gt_mem_nhds (div_pos hδ hs))).and
    (eventually_ge_atTop (a + 1))).exists
  have hb : 0 < b := by linarith
  set c := δ - s * deriv f b with hcdef
  have hcpos : 0 < c := by have := (lt_div_iff₀ hs).mp hfb; linarith
  set K := max (b + 1) ((s * f b - s * deriv f b * b) / c + 1) with hK
  have hbK : b < K := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hgK : s * f K - δ * K ≤ 0 := by
    have hsl := h.concave.slope_le_deriv (show b ∈ Ici 0 from hb.le)
      (show K ∈ Ici 0 from (hb.trans hbK).le) hbK (h.differentiable b hb)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hbK)] at hsl
    have h2 : (s * f b - s * deriv f b * b) / c + 1 ≤ K := le_max_right _ _
    have h3 : s * f b - s * deriv f b * b ≤ c * K := by
      have := (div_le_iff₀ hcpos).mp (by linarith : (s * f b - s * deriv f b * b) / c ≤ K)
      linarith
    have h4 := mul_le_mul_of_nonneg_left hsl hs.le
    nlinarith
  have haK : a ≤ K := by linarith
  have hcont : ContinuousOn (fun k => s * f k - δ * k) (Icc a K) :=
    ((h.continuous.mono (fun x hx => mem_Ici.mpr (ha'.le.trans hx.1))).const_mul s).sub
      (continuousOn_id.const_mul δ)
  obtain ⟨k, hk, hk0⟩ := intermediate_value_Icc' haK hcont
    ⟨hgK, by change 0 ≤ s * f a - δ * a; linarith⟩
  have hk0' : s * f k - δ * k = 0 := hk0
  have hkpos : 0 < k := ha'.trans_le hk.1
  refine ⟨k, ⟨hkpos, by linarith⟩, ?_⟩
  rintro y ⟨hy, hye⟩
  apply h.average_strictAnti.injOn (mem_Ioi.mpr hy) (mem_Ioi.mpr hkpos)
  change f y / y = f k / k
  rw [div_eq_div_iff hy.ne' hkpos.ne']
  have e1 : s * (f y * k) = δ * y * k := by rw [← mul_assoc, hye]
  have e2 : s * (f k * y) = δ * k * y := by rw [← mul_assoc, show s * f k = δ * k by linarith]
  have : s * (f y * k) = s * (f k * y) := by rw [e1, e2]; ring
  exact mul_left_cancel₀ hs.ne' this

/-! ### (2.11), (2.16) and Definitions 2.2–2.3 -/

/-- Acemoglu, (2.7)–(2.11), MS p. 41: from capital accumulation (2.7)
`K(t + 1) = (1 − δ) K(t) + I(t)`, the resource constraint (2.8) `Y = C + I`, saving equal to
investment `S = I`, and the saving rule (2.9) `S = sY` with `Y = F(K, L, A)`, follow
consumption (2.10) `C = (1 − s) Y` and the fundamental law of motion (2.11)
`K(t + 1) = s F(K(t), L(t), A(t)) + (1 − δ) K(t)`. -/
theorem equation_2_11 {F : ℝ → ℝ → ℝ → ℝ} {s δ : ℝ} {K Y C I S L A : ℕ → ℝ}
    (h7 : ∀ t, K (t + 1) = (1 - δ) * K t + I t) (h8 : ∀ t, Y t = C t + I t)
    (hSI : ∀ t, S t = I t) (h9 : ∀ t, S t = s * Y t) (hY : ∀ t, Y t = F (K t) (L t) (A t))
    (t : ℕ) :
    C t = (1 - s) * Y t ∧ K (t + 1) = s * F (K t) (L t) (A t) + (1 - δ) * K t := by
  have hI : I t = s * Y t := by rw [← hSI, h9]
  refine ⟨by linarith [h8 t], ?_⟩
  rw [h7, hI, hY]
  ring

/-- Acemoglu, (2.11), MS p. 41: with `0 ≤ s`, `δ ≤ 1` and `K(0) ≥ 0`, the aggregate law of motion
`K(t + 1) = s F(K(t), L(t), A(t)) + (1 − δ) K(t)` keeps the capital stock nonnegative. -/
theorem equation_2_11_nonneg {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) {s δ : ℝ}
    (hs : 0 ≤ s) (hδ : δ ≤ 1) {L A K : ℕ → ℝ} (hL : ∀ t, 0 ≤ L t) (hA : ∀ t, 0 < A t)
    (hK : ∀ t, K (t + 1) = s * F (K t) (L t) (A t) + (1 - δ) * K t) (hK0 : 0 ≤ K 0) (t : ℕ) :
    0 ≤ K t := by
  induction t with
  | zero => exact hK0
  | succ t ih =>
    rw [hK t]
    have := mul_nonneg hs (h1.nonneg _ _ _ ih (hL t) (hA t))
    have := mul_nonneg (sub_nonneg.mpr hδ) ih
    linarith

/-- Acemoglu, (2.16), MS p. 44: with constant labour `L > 0` and technology `A`, dividing (2.11)
by `L` gives `k(t + 1) = s f(k(t)) + (1 − δ) k(t)` for `k = K/L`, `f(k) = F(k, 1, A)`. -/
theorem equation_2_16 {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) {s δ L A : ℝ} (hL : 0 < L)
    (hA : 0 < A) {K : ℕ → ℝ} (hK : ∀ t, K (t + 1) = s * F (K t) L A + (1 - δ) * K t)
    (hnn : ∀ t, 0 ≤ K t) (t : ℕ) :
    K (t + 1) / L = discreteSolowMap (fun k => F k 1 A) s δ (K t / L) := by
  rw [hK t, production_intensive_form h1 (hnn t) hL hA, discreteSolowMap]
  field_simp

/-- Acemoglu, Definition 2.2, MS p. 42: given `L(t)`, `A(t)` and `K(0)`, an equilibrium path is a
sequence `(K, Y, C, w, R)` with `K` following (2.11), `Y = F(K, L, A)` (2.1),
`C = (1 − s) Y` (2.10), `w = F_L` (2.5) and `R = F_K` (2.6). -/
structure definition_2_2 (F : ℝ → ℝ → ℝ → ℝ) (s δ K₀ : ℝ) (L A K Y C w R : ℕ → ℝ) : Prop where
  initial : K 0 = K₀
  capital : ∀ t, K (t + 1) = s * F (K t) (L t) (A t) + (1 - δ) * K t
  output : ∀ t, Y t = F (K t) (L t) (A t)
  consumption : ∀ t, C t = (1 - s) * Y t
  wage : ∀ t, w t = deriv (fun L' => F (K t) L' (A t)) (L t)
  rental : ∀ t, R t = deriv (fun K' => F K' (L t) (A t)) (K t)

/-- The capital path of (2.11) from `K(0)`. -/
noncomputable def discreteSolowCapital (F : ℝ → ℝ → ℝ → ℝ) (s δ K₀ : ℝ) (L A : ℕ → ℝ) :
    ℕ → ℝ
  | 0 => K₀
  | t + 1 => s * F (discreteSolowCapital F s δ K₀ L A t) (L t) (A t) +
      (1 - δ) * discreteSolowCapital F s δ K₀ L A t

/-- Definition 2.2 is never empty: every `F`, `L`, `A`, `K(0)` has an equilibrium path, and its
capital path is unique. -/
theorem definition_2_2_exists (F : ℝ → ℝ → ℝ → ℝ) (s δ K₀ : ℝ) (L A : ℕ → ℝ) :
    (∃ K Y C w R : ℕ → ℝ, definition_2_2 F s δ K₀ L A K Y C w R) ∧
      ∀ K Y C w R K' Y' C' w' R', definition_2_2 F s δ K₀ L A K Y C w R →
        definition_2_2 F s δ K₀ L A K' Y' C' w' R' → K = K' := by
  refine ⟨⟨discreteSolowCapital F s δ K₀ L A,
    fun t => F (discreteSolowCapital F s δ K₀ L A t) (L t) (A t),
    fun t => (1 - s) * F (discreteSolowCapital F s δ K₀ L A t) (L t) (A t),
    fun t => deriv (fun L' => F (discreteSolowCapital F s δ K₀ L A t) L' (A t)) (L t),
    fun t => deriv (fun K' => F K' (L t) (A t)) (discreteSolowCapital F s δ K₀ L A t),
    ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩, ?_⟩
  intro K Y C w R K' Y' C' w' R' h h'
  funext t
  induction t with
  | zero => rw [h.initial, h'.initial]
  | succ t ih => rw [h.capital, h'.capital, ih]

/-- Acemoglu, Definition 2.3, MS p. 44: with constant `L` and `A`, a steady-state equilibrium is
an equilibrium path (from `K(0) = L k*`) along which `k(t) = K(t)/L = k*` for all `t`. -/
def definition_2_3 (F : ℝ → ℝ → ℝ → ℝ) (s δ L A kstar : ℝ) : Prop :=
  ∃ K Y C w R : ℕ → ℝ, definition_2_2 F s δ (L * kstar) (fun _ => L) (fun _ => A) K Y C w R ∧
    ∀ t, K t / L = kstar

/-- A steady-state equilibrium is exactly a stationary point of (2.16) (MS p. 44: "a stationary
point of the equilibrium difference equation"). -/
theorem definition_2_3_iff {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) {s δ L A kstar : ℝ}
    (hL : 0 < L) (hA : 0 < A) (hk : 0 ≤ kstar) :
    definition_2_3 F s δ L A kstar ↔
      discreteSolowMap (fun k => F k 1 A) s δ kstar = kstar := by
  constructor
  · rintro ⟨K, Y, C, w, R, hE, hconst⟩
    have hK0 : K 0 = L * kstar := hE.initial
    have hK1 : K 1 / L = kstar := hconst 1
    rw [hE.capital 0, hK0, production_intensive_form h1 (mul_nonneg hL.le hk) hL hA,
      show L * kstar / L = kstar by field_simp] at hK1
    rw [discreteSolowMap]
    calc s * F kstar 1 A + (1 - δ) * kstar
        = (s * (L * F kstar 1 A) + (1 - δ) * (L * kstar)) / L := by field_simp
      _ = kstar := hK1
  · intro hfix
    have hkF : F (L * kstar) L A = L * F kstar 1 A := by
      rw [production_intensive_form h1 (mul_nonneg hL.le hk) hL hA]
      field_simp
    refine ⟨fun _ => L * kstar, fun _ => F (L * kstar) L A, fun _ => (1 - s) * F (L * kstar) L A,
      fun _ => deriv (fun L' => F (L * kstar) L' A) L,
      fun _ => deriv (fun K' => F K' L A) (L * kstar),
      ⟨rfl, fun _ => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
      fun _ => by field_simp⟩
    rw [hkF]
    rw [discreteSolowMap] at hfix
    calc L * kstar = L * (s * F kstar 1 A + (1 - δ) * kstar) := by rw [hfix]
      _ = s * (L * F kstar 1 A) + (1 - δ) * (L * kstar) := by ring

/-! ### Proposition 2.2 -/

/-- Acemoglu, Proposition 2.2, MS p. 46, for a technology with `f(0) ≥ 0`: there is a unique
positive steady state `k*` of (2.16); it satisfies (2.17) `f(k*)/k* = δ/s`, and steady-state
consumption (2.19) is `c* = (1 − s) f(k*) = f(k*) − δ k*` (output per worker is (2.18)
`y* = f(k*)`). -/
theorem proposition_2_2 (h : IntensiveTechnology f) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    ∃! kstar : ℝ, 0 < kstar ∧ discreteSolowMap f s δ kstar = kstar ∧
      f kstar / kstar = δ / s ∧ (1 - s) * f kstar = f kstar - δ * kstar := by
  obtain ⟨k, ⟨hk, hkfix⟩, huniq⟩ := discreteSolow_existsUnique_steady h.toWeak hs hδ
  refine ⟨k, ⟨hk, discreteSolowMap_eq_self_iff.mpr hkfix, ?_, by linarith⟩, ?_⟩
  · rw [div_eq_div_iff hk.ne' hs.ne']; linarith
  · rintro y ⟨hy, hyfix, -, -⟩
    exact huniq y ⟨hy, discreteSolowMap_eq_self_iff.mp hyfix⟩

/-- Acemoglu, MS pp. 44–45 (the steady state at `k = 0` ignored by Proposition 2.2): `0` is a
stationary point of (2.16) iff `f(0) = 0` (given `s > 0`). -/
theorem proposition_2_2_zero {s δ : ℝ} (hs : 0 < s) :
    discreteSolowMap f s δ 0 = 0 ↔ f 0 = 0 := by
  simp [discreteSolowMap, hs.ne']

/-- Acemoglu, proof of Proposition 2.2, MS p. 46: `f(k)/k → ∞` as `k → 0` and `f(k)/k → 0` as
`k → ∞` (the book appeals to L'Hospital's rule; here concavity gives `f'(k) ≤ f(k)/k` and
`f(k)/k ≤ (f(b) − b f'(b))/k + f'(b)`). -/
theorem proposition_2_2_limits (h : WeakIntensiveTechnology f) :
    Tendsto (fun k => f k / k) (𝓝[>] 0) atTop ∧ Tendsto (fun k => f k / k) atTop (𝓝 0) := by
  have hfnn : ∀ k, 0 < k → 0 ≤ f k := fun k hk => by
    have := h.zero_le_wage hk
    have := mul_nonneg hk.le (h.deriv_nonneg hk)
    linarith [h.zero_nonneg]
  refine ⟨tendsto_atTop_mono' _ ?_ h.inada_zero, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with k hk
    have hk' : (0 : ℝ) < k := hk
    rw [le_div_iff₀ hk']
    have := h.zero_le_wage hk'
    linarith [h.zero_nonneg]
  · refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
      exact ha.trans_le (div_nonneg (hfnn k hk) hk.le)
    · obtain ⟨b, hb, hbpos⟩ := ((h.inada_top.eventually (gt_mem_nhds (half_pos ha))).and
        (eventually_gt_atTop (0 : ℝ))).exists
      set c := f b - b * deriv f b with hc
      have hcpos : 0 < c := h.wage_pos hbpos
      filter_upwards [eventually_gt_atTop (max b (2 * c / a))] with k hk
      have hbk : b < k := (le_max_left _ _).trans_lt hk
      have hck : 2 * c / a < k := (le_max_right _ _).trans_lt hk
      have hkpos : 0 < k := hbpos.trans hbk
      have hsl := h.concave.slope_le_deriv (mem_Ici.mpr hbpos.le) (mem_Ici.mpr hkpos.le) hbk
        (h.differentiable b hbpos)
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hbk)] at hsl
      have h2c : 2 * c < a * k := by rwa [div_lt_iff₀ ha, mul_comm k a] at hck
      rw [div_lt_iff₀ hkpos]
      nlinarith

/-- Acemoglu, Figure 2.3, MS pp. 45–46: if `f(0) > 0` (capital not essential), the steady state of
Proposition 2.2 is the unique stationary point of (2.16) among all `k ≥ 0`. -/
theorem proposition_2_2_f0_pos (h : IntensiveTechnology f) (hf0 : 0 < f 0) {s δ : ℝ}
    (hs : 0 < s) (hδ : 0 < δ) : ∃! kstar : ℝ, 0 ≤ kstar ∧ discreteSolowMap f s δ kstar = kstar := by
  obtain ⟨k, ⟨hk, hkfix⟩, huniq⟩ := discreteSolow_existsUnique_steady h.toWeak hs hδ
  refine ⟨k, ⟨hk.le, discreteSolowMap_eq_self_iff.mpr hkfix⟩, fun y ⟨hy, hyfix⟩ => ?_⟩
  rcases hy.eq_or_lt with h0 | hpos
  · rw [← h0] at hyfix
    exact absurd ((proposition_2_2_zero hs).mp hyfix) hf0.ne'
  · exact huniq y ⟨hpos, discreteSolowMap_eq_self_iff.mp hyfix⟩

/-- Acemoglu, Proposition 2.2, MS p. 46, in EconomicGrowth's form (`Technology`, so `f(0) = 0`,
and `δ ≤ 1`): the positive steady state is `DiscreteTime.steady h s δ 1`, with (2.17)–(2.19). -/
theorem proposition_2_2_technology (h : Technology f) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    0 < Solow1956.DiscreteTime.steady h s δ 1 ∧
      discreteSolowMap f s δ (Solow1956.DiscreteTime.steady h s δ 1) =
        Solow1956.DiscreteTime.steady h s δ 1 ∧
      s * f (Solow1956.DiscreteTime.steady h s δ 1) = δ * Solow1956.DiscreteTime.steady h s δ 1 ∧
      (∀ k, 0 < k → discreteSolowMap f s δ k = k → k = Solow1956.DiscreteTime.steady h s δ 1) := by
  have P : Solow1956.DiscreteTime.Params s δ 1 := ⟨hs, hδ1, one_pos, by linarith⟩
  obtain ⟨hk, hfix, hss, -⟩ := Solow1956.DiscreteTime.steady_state_equilibrium h P
  refine ⟨hk, by rw [discreteSolowMap_eq_next]; exact hfix, by
    rw [show (1 : ℝ) - 1 + δ = δ by ring] at hss; exact hss, fun k hk hkfix => ?_⟩
  rw [discreteSolowMap_eq_next] at hkfix
  exact (Solow1956.DiscreteTime.steady_eq h P hk hkfix).symm

/-- Acemoglu, (2.20), MS p. 47: `d/dk [f(k)/k] = (f'(k) k − f(k))/k² = −w/k²` with
`w = f(k) − k f'(k)`, and it is negative. -/
theorem equation_2_20 (h : IntensiveTechnology f) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun x => f x / x) (-(f k - k * deriv f k) / k ^ 2) k ∧
      -(f k - k * deriv f k) / k ^ 2 < 0 := by
  refine ⟨?_, div_neg_of_neg_of_pos (neg_neg_of_pos (h.toWeak.wage_pos hk)) (by positivity)⟩
  have := (h.differentiable k hk).hasDerivAt.div (hasDerivAt_id' k) hk.ne'
  convert this using 1
  ring

/-! ### Proposition 2.3 -/

/-- In Proposition 2.3, `f = a f̃`; the positive steady state for `(a f̃, s, δ)` is
EconomicGrowth's `steadyCapital h (s a) δ` for `f̃`. -/
theorem proposition_2_3_steady (h : Technology f) {a s δ : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hδ : 0 < δ) :
    0 < steadyCapital h (s * a) δ ∧
      discreteSolowMap (fun k => a * f k) s δ (steadyCapital h (s * a) δ) =
        steadyCapital h (s * a) δ := by
  obtain ⟨hk, hr⟩ := steadyCapital_spec h (mul_pos hs ha) hδ
  refine ⟨hk, discreteSolowMap_eq_self_iff.mpr ?_⟩
  unfold rate at hr
  linarith

/-- Acemoglu, Proposition 2.3, MS p. 48: with `f = a f̃`, the steady-state capital–labour ratio
`k*(a, s, δ)` rises with `a` and `s` and falls with `δ`, and so does steady-state output
`y*(a, s, δ) = a f̃(k*)`. Actual derivatives (EconomicGrowth's `acemoglu_capital_partials` and
`acemoglu_output_partials` with no population growth). -/
theorem proposition_2_3 (h : Technology f) {a s δ : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hδ : 0 < δ) :
    0 < deriv (fun a' => steadyCapital h (s * a') δ) a ∧
      0 < deriv (fun s' => steadyCapital h (s' * a) δ) s ∧
      deriv (fun δ' => steadyCapital h (s * a) δ') δ < 0 ∧
      0 < deriv (fun a' => a' * f (steadyCapital h (s * a') δ)) a ∧
      0 < deriv (fun s' => a * f (steadyCapital h (s' * a) δ)) s ∧
      deriv (fun δ' => a * f (steadyCapital h (s * a) δ')) δ < 0 := by
  have hm : (0 : ℝ) < δ + 0 := by linarith
  have hc := Solow1956.Neoclassical.acemoglu_capital_partials h ha hs hm
  have ho := Solow1956.Neoclassical.acemoglu_output_partials h ha hs hm
  simp only [add_zero] at hc ho
  exact ⟨hc.1, hc.2.1, hc.2.2.1, ho.1, ho.2.1, ho.2.2.1⟩

/-- Acemoglu, Proposition 2.3 (proof), MS p. 48, corrected: with `f = a f̃`,
`∂k*/∂s = δ k*² / (s² w*)` where `w* = f(k*) − k* f'(k*) = a (f̃(k*) − k* f̃'(k*))`. -/
theorem proposition_2_3_saving (h : Technology f) {a s δ : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hδ : 0 < δ) :
    HasDerivAt (fun s' => steadyCapital h (s' * a) δ)
      (δ * steadyCapital h (s * a) δ ^ 2 / (s ^ 2 * (a * (f (steadyCapital h (s * a) δ) -
        steadyCapital h (s * a) δ * deriv f (steadyCapital h (s * a) δ))))) s := by
  have hsave := steadyCapital_hasDerivAt_saving h (mul_pos hs ha) hδ
  have hcomp : HasDerivAt (fun s' => steadyCapital h (s' * a) δ)
      (savingResponse h (s * a) δ * a) s := by
    have h2 : HasDerivAt (fun s' : ℝ => s' * a) a s := by
      simpa using (hasDerivAt_id' s).mul_const a
    have := hsave.comp s h2
    exact this
  convert hcomp using 1
  set k := steadyCapital h (s * a) δ with hkdef
  have hk : 0 < k := (steadyCapital_spec h (mul_pos hs ha) hδ).1
  have hgap := h.output_gap hk
  have hw : 0 < f k - k * deriv f k := by nlinarith
  unfold savingResponse averageSlope
  rw [← hkdef]
  have hne : deriv f k * k - f k ≠ 0 := by intro h0; nlinarith
  have hne3 : k * deriv f k - f k ≠ 0 := by intro h0; nlinarith
  field_simp
  ring

/-- The printed formula of the proof of Proposition 2.3, `δ k*² / (a s² w*)`, is the true
derivative divided by `a`; it is wrong whenever `a ≠ 1`. -/
theorem proposition_2_3_printed_ne (h : Technology f) {a s δ : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (hs : 0 < s) (hδ : 0 < δ) :
    deriv (fun s' => steadyCapital h (s' * a) δ) s ≠
      δ * steadyCapital h (s * a) δ ^ 2 / (a * s ^ 2 * (a * (f (steadyCapital h (s * a) δ) -
        steadyCapital h (s * a) δ * deriv f (steadyCapital h (s * a) δ)))) := by
  rw [(proposition_2_3_saving h ha hs hδ).deriv]
  set k := steadyCapital h (s * a) δ
  have hk : 0 < k := (steadyCapital_spec h (mul_pos hs ha) hδ).1
  have hw : 0 < f k - k * deriv f k := by have := h.output_gap hk; nlinarith
  intro heq
  have hT : 0 < δ * k ^ 2 / (s ^ 2 * (a * (f k - k * deriv f k))) := by positivity
  have : δ * k ^ 2 / (a * s ^ 2 * (a * (f k - k * deriv f k))) =
      δ * k ^ 2 / (s ^ 2 * (a * (f k - k * deriv f k))) / a := by
    field_simp
  rw [this] at heq
  have h2 := (eq_div_iff ha.ne').mp heq
  have : δ * k ^ 2 / (s ^ 2 * (a * (f k - k * deriv f k))) * (a - 1) = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · exact hT.ne' h0
  · exact ha1 (by linarith)

/-- Acemoglu, Proposition 2.3 (proof), MS p. 48: the printed `∂k*/∂s = δ k*² / (a s² w*)` is
false (here for `f̃ = √k`, `a = 2`, `s = δ = 1/2`). -/
theorem proposition_2_3_printed_false :
    ¬ ∀ (g : ℝ → ℝ) (h : Technology g) (a s δ : ℝ), 0 < a → 0 < s → 0 < δ →
      deriv (fun s' => steadyCapital h (s' * a) δ) s =
        δ * steadyCapital h (s * a) δ ^ 2 / (a * s ^ 2 * (a * (g (steadyCapital h (s * a) δ) -
          steadyCapital h (s * a) δ * deriv g (steadyCapital h (s * a) δ)))) := by
  intro hall
  have hT := technology_rpow (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  exact proposition_2_3_printed_ne hT (a := 2) (s := 1 / 2) (δ := 1 / 2) two_pos (by norm_num)
    (by norm_num) (by norm_num) (hall _ hT 2 (1 / 2) (1 / 2) two_pos (by norm_num) (by norm_num))

/-! ### (2.21) and Proposition 2.4 -/

/-- Acemoglu, (2.21), MS p. 49: steady-state consumption `c*(s) = (1 − s) f(k*(s))` equals
`f(k*(s)) − δ k*(s)`, and `∂c*/∂s = (f'(k*(s)) − δ) ∂k*/∂s`. -/
theorem equation_2_21 (h : Technology f) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    (1 - s) * f (steadyCapital h s δ) = f (steadyCapital h s δ) - δ * steadyCapital h s δ ∧
      HasDerivAt (fun s' => (1 - s') * f (steadyCapital h s' δ))
        ((deriv f (steadyCapital h s δ) - δ) * savingResponse h s δ) s := by
  have hspec : ∀ s', 0 < s' →
      (1 - s') * f (steadyCapital h s' δ) =
        f (steadyCapital h s' δ) - δ * steadyCapital h s' δ := by
    intro s' hs'
    have hr := (steadyCapital_spec h hs' hδ).2
    unfold rate at hr
    linarith
  refine ⟨hspec s hs, ?_⟩
  have hk := (steadyCapital_spec h hs hδ).1
  have hsave := steadyCapital_hasDerivAt_saving h hs hδ
  have hf := (h.differentiable _ hk).hasDerivAt
  have hd : HasDerivAt (fun s' => f (steadyCapital h s' δ) - δ * steadyCapital h s' δ)
      (deriv f (steadyCapital h s δ) * savingResponse h s δ - δ * savingResponse h s δ) s :=
    (hf.comp s hsave).sub (hsave.const_mul δ)
  have heq : (fun s' => (1 - s') * f (steadyCapital h s' δ)) =ᶠ[𝓝 s]
      fun s' => f (steadyCapital h s' δ) - δ * steadyCapital h s' δ := by
    filter_upwards [lt_mem_nhds hs] with s' hs'
    exact hspec s' hs'
  rw [sub_mul]
  exact hd.congr_of_eventuallyEq heq

/-- Acemoglu, Proposition 2.4, MS p. 49: a unique saving rate `s_gold ∈ (0, 1)` maximises
steady-state consumption `(1 − s) f(k*(s))`, and its steady state `k*_gold` satisfies (2.22)
`f'(k*_gold) = δ` (EconomicGrowth's `acemoglu_golden_rule`). -/
theorem proposition_2_4 (h : Technology f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ kg sg : ℝ, 0 < kg ∧ deriv f kg = δ ∧ 0 < sg ∧ sg < 1 ∧ steadyCapital h sg δ = kg ∧
      ∀ s, 0 < s → s < 1 → s ≠ sg →
        (1 - s) * f (steadyCapital h s δ) < (1 - sg) * f kg := by
  have hst : ∀ s, Solow1956.DiscreteTime.steady h s δ 1 = steadyCapital h s δ := by
    intro s
    unfold Solow1956.DiscreteTime.steady
    rw [show (1 : ℝ) - 1 + δ = δ by ring]
  obtain ⟨kg, sg, hkg, hg, hsg, hsg1, hstock, hmax⟩ :=
    Solow1956.DiscreteTime.acemoglu_golden_rule h hδ
  refine ⟨kg, sg, hkg, hg, hsg, hsg1, by rw [← hst]; exact hstock, fun s hs hs1 hne => ?_⟩
  rw [← hst]
  exact hmax s hs hs1 hne

end DiscreteSolow

end Acemoglu.Solow
