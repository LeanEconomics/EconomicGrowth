/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

/-!
# Contracting institutions and technology adoption (Acemoglu, §§18.5.1–18.5.3)

The Acemoglu–Antràs–Helpman model of MS pp. 728–739: a firm chooses a technology `N` (a range of
inputs, each from its own supplier), suppliers invest in a unit measure of activities, and only a
fraction `μ` of the activities is contractible.

* Generic tools: the strict maximum of `c x^p − d x` at its first-order point
  (`aah_power_strict_max`, `aah_power_foc_point`); existence, uniqueness and monotonicity of the
  root of `D N^e = Γ'(N) + w₀` for `e < 0` (`aah_root_existsUnique`, `aah_root_lt_of_const_lt`); the
  strict global maximum of `K N^q − Γ(N) − w₀N` (`aah_reduced_strict_max`).
* The restrictions (i)–(ii) on `Γ` (`aah_GammaRestrictions`), a concrete instance
  (`aah_GammaRestrictions_quadratic`), the fact that (ii) is automatic when `β(κ+1) ≤ 1`
  (`aah_restriction_ii_of_le`), and **the impossibility of (i)–(ii) when `β(κ+1) > 1` with
  `w₀ > 0`** (`aah_GammaRestrictions_impossible`).
* Revenue (18.27) (`equation_18_27`); (18.32) with equal investments is `A^{1−β}N^{β(κ+1)}x^β` for
  every `α` (`equation_18_35`); output `N^{κ+1}x` and productivity (18.38) (`equation_18_38`);
  binding participation turns (18.33) into (18.35) (`equation_18_34`).
* Complete contracts: (18.35)–(18.37), Proposition 18.9 under `β(κ+1) < 1` (`proposition_18_9`,
  `proposition_18_9_A`, `proposition_18_9_alpha`), and a counterexample to its existence claim at
  `β(κ+1) = 1` (`proposition_18_9_printed_false`); Exercise 18.27.
* Incomplete contracts: (18.43)–(18.47) (`equation_18_45`, `equation_18_46`, `equation_18_47`,
  `equation_18_44_mono_alpha`, `equation_18_44_anti_beta`, comparative statics of `x̄ₙ`), the firm's
  problem (18.41)/(18.48) (`equation_18_41`), Proposition 18.11 with (18.49)–(18.52)
  (`proposition_18_11`, comparative statics in `A`, `μ`, `α`; `∂Ñ/∂α > 0` fails at `μ = 1`:
  `proposition_18_11_printed_false`), and Proposition 18.12
  (`proposition_18_12`); Exercises 18.28–18.29, and 18.30 (2) (`exercise_18_30_2`).
-/

namespace Acemoglu.TechnologyDiffusion

open Real Set Filter Topology

section AAHTools

/-- The strict maximum of `x ↦ c x^p − d x` (`0 < p < 1`) at any point `xs > 0` with
`c p xs^{p−1} = d` (first-order condition): weighted AM–GM in the form of Bernoulli's inequality.
Used for every inner maximisation of Acemoglu, §18.5. -/
theorem aah_power_strict_max {c d p xs x : ℝ} (hc : 0 < c) (hp0 : 0 < p) (hp1 : p < 1)
    (hxs : 0 < xs) (hfoc : c * p * xs ^ (p - 1) = d) (hx : 0 ≤ x) (hne : x ≠ xs) :
    c * x ^ p - d * x < c * xs ^ p - d * xs := by
  have hq : 0 ≤ x / xs := div_nonneg hx hxs.le
  have hs : -1 ≤ x / xs - 1 := by linarith
  have hs' : x / xs - 1 ≠ 0 := by
    intro h
    apply hne
    have : x / xs = 1 := by linarith
    rwa [div_eq_one_iff_eq hxs.ne'] at this
  have hb := rpow_one_add_lt_one_add_mul_self hs hs' hp0 hp1
  rw [add_sub_cancel, div_rpow hx hxs.le] at hb
  have hxsp : 0 < xs ^ p := rpow_pos_of_pos hxs p
  have hrel : xs ^ (p - 1) * xs = xs ^ p := by
    rw [← rpow_add_one hxs.ne', sub_add_cancel]
  rw [div_lt_iff₀ hxsp] at hb
  have h1 : c * x ^ p < c * ((1 + p * (x / xs - 1)) * xs ^ p) := mul_lt_mul_of_pos_left hb hc
  have e : c * ((1 + p * (x / xs - 1)) * xs ^ p) = c * xs ^ p + d * (x - xs) := by
    rw [← hfoc, ← hrel]; field_simp
  linarith

/-- The weak form of `aah_power_strict_max`. -/
theorem aah_power_max {c d p xs x : ℝ} (hc : 0 < c) (hp0 : 0 < p) (hp1 : p < 1)
    (hxs : 0 < xs) (hfoc : c * p * xs ^ (p - 1) = d) (hx : 0 ≤ x) :
    c * x ^ p - d * x ≤ c * xs ^ p - d * xs := by
  rcases eq_or_ne x xs with h | h
  · rw [h]
  · exact (aah_power_strict_max hc hp0 hp1 hxs hfoc hx h).le

/-- The first-order point of `c x^p − d x` exists: `xs = (cp/d)^{1/(1−p)}`. -/
theorem aah_power_foc_point {c d p : ℝ} (hc : 0 < c) (hd : 0 < d) (hp1 : p < 1)
    (hp0 : 0 < p) : c * p * ((c * p / d) ^ (1 / (1 - p))) ^ (p - 1) = d := by
  have hq : 0 < c * p / d := by positivity
  have h1p : 1 - p ≠ 0 := by linarith
  rw [← rpow_mul hq.le]
  have : 1 / (1 - p) * (p - 1) = -1 := by field_simp; ring
  rw [this, rpow_neg_one]
  field_simp

/-- A function with positive derivative on `(0, ∞)` is strictly increasing there (used for
`Γ'` with `Γ'' > 0`). -/
theorem aah_strictMonoOn_of_deriv {G G' : ℝ → ℝ}
    (h : ∀ N, 0 < N → HasDerivAt G (G' N) N ∧ 0 < G' N) : StrictMonoOn G (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun N hN => (h N hN).1.continuousAt.continuousWithinAt
  · intro N hN
    rw [interior_Ioi] at hN
    rw [(h N hN).1.deriv]
    exact (h N hN).2

/-- The equation `D N^e = G(N)` (the form of (18.36) and (18.49)) has exactly one positive root
when `D > 0`, `e < 0` and `G` is continuous, strictly increasing and bounded below by `w₀ > 0`. -/
theorem aah_root_existsUnique {D e w0 : ℝ} {G : ℝ → ℝ} (hD : 0 < D) (he : e < 0) (hw0 : 0 < w0)
    (hG : ContinuousOn G (Ioi 0)) (hmono : StrictMonoOn G (Ioi 0))
    (hlow : ∀ N, 0 < N → w0 < G N) : ∃! N, 0 < N ∧ D * N ^ e = G N := by
  have hG1 : 0 < G 1 := hw0.trans (hlow 1 one_pos)
  set t1 := (G 1 / D) ^ (1 / e) with ht1
  set t2 := (w0 / D) ^ (1 / e) with ht2
  have ht1p : 0 < t1 := by positivity
  have ht2p : 0 < t2 := by positivity
  have hne : e ≠ 0 := he.ne
  have ht1e : D * t1 ^ e = G 1 := by
    rw [ht1, ← rpow_mul (by positivity), one_div_mul_cancel hne, rpow_one]; field_simp
  have ht2e : D * t2 ^ e = w0 := by
    rw [ht2, ← rpow_mul (by positivity), one_div_mul_cancel hne, rpow_one]; field_simp
  set lo := min 1 (t1 / 2)
  set hi := max 1 (2 * t2)
  have hlo : 0 < lo := lt_min one_pos (by positivity)
  have hlo1 : lo ≤ 1 := min_le_left _ _
  have hlot : lo < t1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hhi1 : 1 ≤ hi := le_max_left _ _
  have hhit : t2 < hi := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hhi : 0 < hi := by linarith
  have hφlo : 0 ≤ D * lo ^ e - G lo := by
    have h1 : t1 ^ e < lo ^ e := rpow_lt_rpow_of_neg hlo hlot he
    have h2 : G lo ≤ G 1 := hmono.monotoneOn hlo (mem_Ioi.2 one_pos) hlo1
    nlinarith
  have hφhi : D * hi ^ e - G hi ≤ 0 := by
    have h1 : hi ^ e < t2 ^ e := rpow_lt_rpow_of_neg ht2p hhit he
    have h2 := hlow hi hhi
    nlinarith
  have hcont : ContinuousOn (fun N => D * N ^ e - G N) (Icc lo hi) := by
    have hsub : Icc lo hi ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hlo hx.1
    apply ContinuousOn.sub
    · exact continuousOn_const.mul
        (continuousOn_id.rpow_const fun x hx => Or.inl (hsub hx).ne')
    · exact hG.mono hsub
  have hlohi : lo ≤ hi := hlo1.trans hhi1
  obtain ⟨N, hN, hN0⟩ := intermediate_value_Icc' hlohi hcont ⟨hφhi, hφlo⟩
  have hNpos : 0 < N := lt_of_lt_of_le hlo hN.1
  refine ⟨N, ⟨hNpos, by simp only at hN0; linarith⟩, ?_⟩
  rintro M ⟨hM, hMe⟩
  by_contra hMN
  rcases lt_or_gt_of_ne hMN with h | h
  · have h1 : N ^ e < M ^ e := rpow_lt_rpow_of_neg hM h he
    have h2 : G M < G N := hmono hM hNpos h
    simp only at hN0
    nlinarith
  · have h1 : M ^ e < N ^ e := rpow_lt_rpow_of_neg hNpos h he
    have h2 : G N < G M := hmono hNpos hM h
    simp only at hN0
    nlinarith

/-- Uniqueness alone, for roots of `D N^e = G(N)` with `e < 0` and `G` increasing. -/
theorem aah_root_unique {D e : ℝ} {G : ℝ → ℝ} (hD : 0 < D) (he : e < 0)
    (hmono : StrictMonoOn G (Ioi 0)) {N M : ℝ} (hN : 0 < N) (hM : 0 < M)
    (hNe : D * N ^ e = G N) (hMe : D * M ^ e = G M) : N = M := by
  by_contra hMN
  rcases lt_or_gt_of_ne hMN with h | h
  · have h1 : M ^ e < N ^ e := rpow_lt_rpow_of_neg hN h he
    have h2 : G N < G M := hmono hN hM h
    nlinarith
  · have h1 : N ^ e < M ^ e := rpow_lt_rpow_of_neg hM h he
    have h2 : G M < G N := hmono hM hN h
    nlinarith

/-- Monotone comparative statics of the root: a larger constant `D` gives a larger root (the
argument behind `∂N*/∂A > 0`, `∂Ñ/∂μ > 0`, `∂Ñ/∂α > 0` and `Ñ < N*`). -/
theorem aah_root_lt_of_const_lt {D1 D2 e : ℝ} {G : ℝ → ℝ} (hD1 : 0 < D1) (he : e < 0)
    (hmono : StrictMonoOn G (Ioi 0)) (hD : D1 < D2) {N1 N2 : ℝ} (hN1 : 0 < N1) (hN2 : 0 < N2)
    (h1 : D1 * N1 ^ e = G N1) (h2 : D2 * N2 ^ e = G N2) : N1 < N2 := by
  by_contra hle
  replace hle := not_lt.mp hle
  have hp : 0 < N2 ^ e := rpow_pos_of_pos hN2 e
  have hx : N1 ^ e ≤ N2 ^ e := rpow_le_rpow_of_nonpos hN2 hle he.le
  have hG : G N2 ≤ G N1 := hmono.monotoneOn hN2 hN1 hle
  nlinarith

/-- The strict global maximum on `(0, ∞)` of the reduced profit `K N^q − Γ(N) − w₀N`
(`0 < q < 1`, `Γ'` increasing) at the root of `K q N^{q−1} = Γ'(N) + w₀`; mean value theorem. -/
theorem aah_reduced_strict_max {K q w0 Ns : ℝ} {Γ Γ' : ℝ → ℝ} (hK : 0 < K) (hq0 : 0 < q)
    (hq1 : q < 1) (hΓ : ∀ N, 0 < N → HasDerivAt Γ (Γ' N) N) (hmono : StrictMonoOn Γ' (Ioi 0))
    (hNs : 0 < Ns) (hroot : K * q * Ns ^ (q - 1) = Γ' Ns + w0) {N : ℝ} (hN : 0 < N)
    (hne : N ≠ Ns) : K * N ^ q - Γ N - w0 * N < K * Ns ^ q - Γ Ns - w0 * Ns := by
  set V : ℝ → ℝ := fun N => K * N ^ q - Γ N - w0 * N with hV
  set V' : ℝ → ℝ := fun N => K * (q * N ^ (q - 1)) - Γ' N - w0 * 1 with hV'
  have hder : ∀ x, 0 < x → HasDerivAt V (V' x) x := fun x hx =>
    (((hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul K).sub (hΓ x hx)).sub
      ((hasDerivAt_id x).const_mul w0)
  have hcont : ∀ a b, 0 < a → ContinuousOn V (Icc a b) := fun a b ha x hx =>
    (hder x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
  have hq : q - 1 < 0 := by linarith
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope V V' h (hcont N Ns hN)
      (fun x hx => hder x (hN.trans hx.1))
    have hcpos : 0 < c := hN.trans hc.1
    have h1 : Ns ^ (q - 1) < c ^ (q - 1) := rpow_lt_rpow_of_neg hcpos hc.2 hq
    have h2 : Γ' c < Γ' Ns := hmono hcpos hNs hc.2
    have hpos : 0 < V' c := by
      simp only [hV']; nlinarith [mul_lt_mul_of_pos_left h1 (mul_pos hK hq0)]
    rw [eq_div_iff (by linarith)] at hcs
    have : 0 < V Ns - V N := by nlinarith
    simp only [hV] at this
    linarith
  · obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope V V' h (hcont Ns N hNs)
      (fun x hx => hder x (hNs.trans hx.1))
    have hcpos : 0 < c := hNs.trans hc.1
    have h1 : c ^ (q - 1) < Ns ^ (q - 1) := rpow_lt_rpow_of_neg hNs hc.1 hq
    have h2 : Γ' Ns < Γ' c := hmono hNs hcpos hc.1
    have hneg : V' c < 0 := by
      simp only [hV']; nlinarith [mul_lt_mul_of_pos_left h1 (mul_pos hK hq0)]
    rw [eq_div_iff (by linarith)] at hcs
    have : V N - V Ns < 0 := by nlinarith
    simp only [hV] at this
    linarith

end AAHTools

section AAHGamma

/-- Acemoglu, restrictions (i)–(ii) on the technology-adoption cost `Γ`, MS pp. 729–730. `Γ'` and
`Γ''` are the first and second derivatives, given as functions. (i): for `N > 0`, `Γ` is twice
continuously differentiable with `Γ' > 0`, `Γ'' > 0`; (ii): for `N > 0`,
`N Γ''(N)/(Γ'(N) + w₀) > (β(κ+1) − 1)/(1 − β)`. -/
def aah_GammaRestrictions (β κ w0 : ℝ) (Γ Γ' Γ'' : ℝ → ℝ) : Prop :=
  (∀ N, 0 < N → HasDerivAt Γ (Γ' N) N ∧ HasDerivAt Γ' (Γ'' N) N ∧ ContinuousAt Γ'' N ∧
    0 < Γ' N ∧ 0 < Γ'' N) ∧
  ∀ N, 0 < N → (β * (κ + 1) - 1) / (1 - β) < N * Γ'' N / (Γ' N + w0)

/-- Restriction (ii) is automatic when `β(κ+1) ≤ 1` (its right-hand side is then `≤ 0`). -/
theorem aah_restriction_ii_of_le {β κ w0 : ℝ} {Γ Γ' Γ'' : ℝ → ℝ} (hβ1 : β < 1) (hw0 : 0 ≤ w0)
    (hβκ : β * (κ + 1) ≤ 1)
    (hi : ∀ N, 0 < N → HasDerivAt Γ (Γ' N) N ∧ HasDerivAt Γ' (Γ'' N) N ∧ ContinuousAt Γ'' N ∧
      0 < Γ' N ∧ 0 < Γ'' N) :
    aah_GammaRestrictions β κ w0 Γ Γ' Γ'' := by
  refine ⟨hi, fun N hN => ?_⟩
  obtain ⟨-, -, -, h4, h5⟩ := hi N hN
  have h1 : (β * (κ + 1) - 1) / (1 - β) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith)
  have h2 : 0 < N * Γ'' N / (Γ' N + w0) := by positivity
  linarith

/-- Non-vacuity: `Γ(N) = cN²/2` satisfies (i)–(ii) whenever `β(κ+1) ≤ 1` and `w₀ ≥ 0`. -/
theorem aah_GammaRestrictions_quadratic {β κ w0 c : ℝ} (hβ1 : β < 1) (hw0 : 0 ≤ w0)
    (hβκ : β * (κ + 1) ≤ 1) (hc : 0 < c) :
    aah_GammaRestrictions β κ w0 (fun N => c * N ^ 2 / 2) (fun N => c * N) (fun _ => c) := by
  refine aah_restriction_ii_of_le hβ1 hw0 hβκ fun N hN =>
    ⟨?_, ?_, continuousAt_const, by positivity, hc⟩
  · have := ((hasDerivAt_pow 2 N).const_mul c).div_const 2
    convert this using 1; push_cast; ring
  · simpa using (hasDerivAt_id N).const_mul c

/-- **Correction (MS p. 730).** If `β(κ+1) > 1` and `w₀ > 0`, no `Γ` satisfies restrictions
(i)–(ii):
(ii) makes `log(Γ'(N) + w₀) − e log N` strictly increasing (`e = (β(κ+1)−1)/(1−β) > 0`), which
forces `Γ'(N) + w₀ < w₀` for small `N`, contradicting `Γ' > 0`. So Propositions 18.9 and 18.11
(stated under these restrictions) concern only `β(κ+1) ≤ 1`, and the `β(κ+1) > 1` case discussed on
MS p. 736 is an empty parameter set. -/
theorem aah_GammaRestrictions_impossible {β κ w0 : ℝ} {Γ Γ' Γ'' : ℝ → ℝ} (hβ1 : β < 1)
    (hw0 : 0 < w0) (hβκ : 1 < β * (κ + 1)) : ¬ aah_GammaRestrictions β κ w0 Γ Γ' Γ'' := by
  rintro ⟨hi, hii⟩
  set e := (β * (κ + 1) - 1) / (1 - β) with he
  have hepos : 0 < e := div_pos (by linarith) (by linarith)
  set φ : ℝ → ℝ := fun N => Real.log (Γ' N + w0) - e * Real.log N with hφdef
  have hφ : StrictMonoOn φ (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · intro N hN
      have hN' : (0 : ℝ) < N := hN
      obtain ⟨-, h2, -, h4, -⟩ := hi N hN'
      exact (((h2.continuousAt.add continuousAt_const).log
        (ne_of_gt (show 0 < Γ' N + w0 by linarith))).sub
        (continuousAt_const.mul (continuousAt_log hN'.ne'))).continuousWithinAt
    · intro N hN
      rw [interior_Ioi] at hN
      have hN' : (0 : ℝ) < N := hN
      obtain ⟨-, h2, -, h4, -⟩ := hi N hN'
      have hd : HasDerivAt φ (Γ'' N / (Γ' N + w0) - e * N⁻¹) N :=
        ((h2.add_const w0).log (by linarith)).sub ((hasDerivAt_log hN'.ne').const_mul e)
      rw [hd.deriv]
      have h := hii N hN'
      rw [lt_div_iff₀ (by linarith)] at h
      rw [sub_pos, ← div_eq_mul_inv, div_lt_div_iff₀ hN' (by linarith)]
      linarith
  obtain ⟨-, -, -, h14, -⟩ := hi 1 one_pos
  have hlog1 : Real.log w0 < Real.log (Γ' 1 + w0) := Real.log_lt_log hw0 (by linarith)
  set N0 := Real.exp ((Real.log w0 - Real.log (Γ' 1 + w0)) / e)
  have hN0 : 0 < N0 := Real.exp_pos _
  have hN01 : N0 < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (div_neg_of_neg_of_pos (by linarith) hepos)
  have hlt := hφ hN0 (mem_Ioi.2 one_pos) hN01
  simp only [hφdef, Real.log_one, mul_zero, sub_zero, N0, Real.log_exp] at hlt
  rw [mul_div_cancel₀ _ hepos.ne'] at hlt
  obtain ⟨-, -, -, h04, -⟩ := hi N0 hN0
  have : Real.log w0 < Real.log (Γ' N0 + w0) := Real.log_lt_log hw0 (by linarith)
  linarith

end AAHGamma

section AAHComplete

/-- Acemoglu, (18.32) with symmetric investments `x(i, j) = x` (MS p. 730): the revenue
`A^{1−β}N^{β(κ+1−1/α)}[∫₀^N (exp ∫₀¹ ln x di)^α dj]^{β/α}` equals `A^{1−β}N^{β(κ+1)}x^β` for every
`α`; this is the revenue in (18.35). -/
theorem equation_18_35 {A β κ α N x : ℝ} (hα : 0 < α) (hN : 0 < N) (hx : 0 < x) :
    A ^ (1 - β) * N ^ (β * (κ + 1 - 1 / α)) *
        (∫ _ in (0 : ℝ)..N, (Real.exp (∫ _ in (0 : ℝ)..1, Real.log x)) ^ α) ^ (β / α) =
      A ^ (1 - β) * N ^ (β * (κ + 1)) * x ^ β := by
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, Real.exp_log hx]
  rw [mul_rpow hN.le (by positivity), ← rpow_mul hx.le]
  have h1 : N ^ (β * (κ + 1 - 1 / α)) * N ^ (β / α) = N ^ (β * (κ + 1)) := by
    rw [← rpow_add hN]; congr 1; field_simp; ring
  have h2 : α * (β / α) = β := by field_simp
  rw [h2, ← h1]; ring

/-- Acemoglu, (18.38) (MS p. 731): with symmetric investments output (18.28) is `N^{κ+1}x`, so
productivity, output per unit of input `N x`, is `N^κ`. -/
theorem equation_18_38 {κ α N x : ℝ} (hα : 0 < α) (hN : 0 < N) (hx : 0 < x) :
    N ^ (κ + 1 - 1 / α) * (∫ _ in (0 : ℝ)..N, x ^ α) ^ (1 / α) = N ^ (κ + 1) * x ∧
      N ^ (κ + 1) * x / (N * x) = N ^ κ := by
  constructor
  · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [mul_rpow hN.le (by positivity), ← rpow_mul hx.le, mul_one_div_cancel hα.ne', rpow_one,
      ← mul_assoc, ← rpow_add hN]
    congr 2; ring
  · rw [rpow_add hN, rpow_one]; field_simp

/-- Acemoglu, (18.35), MS p. 731: the firm's profit under complete contracts. -/
noncomputable def aah_completeProfit (A β κ ψ w0 : ℝ) (Γ : ℝ → ℝ) (N x : ℝ) : ℝ :=
  A ^ (1 - β) * N ^ (β * (κ + 1)) * x ^ β - ψ * N * x - Γ N - w0 * N

/-- The constant `Aκβ^{1/(1−β)}ψ^{−β/(1−β)}` of (18.36). -/
noncomputable def aah_completeConst (A β κ ψ : ℝ) : ℝ :=
  A * κ * β ^ (1 / (1 - β)) * ψ ^ (-β / (1 - β))

/-- Acemoglu, the left-hand side of (18.36), MS p. 731:
`N^{(β(κ+1)−1)/(1−β)} A κ β^{1/(1−β)} ψ^{−β/(1−β)}`. -/
noncomputable def aah_completeLHS (A β κ ψ N : ℝ) : ℝ :=
  N ^ ((β * (κ + 1) - 1) / (1 - β)) * A * κ * β ^ (1 / (1 - β)) * ψ ^ (-β / (1 - β))

theorem aah_completeLHS_eq (A β κ ψ N : ℝ) :
    aah_completeLHS A β κ ψ N = aah_completeConst A β κ ψ * N ^ ((β * (κ + 1) - 1) / (1 - β)) := by
  unfold aah_completeLHS aah_completeConst; ring

theorem aah_completeConst_pos {A β κ ψ : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hκ : 0 < κ)
    (hψ : 0 < ψ) : 0 < aah_completeConst A β κ ψ := by
  unfold aah_completeConst; positivity

/-- The optimal investment for a given `N` under complete contracts,
`x̂(N) = (βA^{1−β}N^{β(κ+1)−1}/ψ)^{1/(1−β)}`. -/
noncomputable def aah_xhat (A β κ ψ N : ℝ) : ℝ :=
  (β * A ^ (1 - β) * N ^ (β * (κ + 1) - 1) / ψ) ^ (1 / (1 - β))

theorem aah_xhat_pos {A β κ ψ N : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hψ : 0 < ψ) (hN : 0 < N) :
    0 < aah_xhat A β κ ψ N := by
  unfold aah_xhat; positivity

/-- The first-order condition in `x` of (18.35): `βA^{1−β}N^{β(κ+1)}x̂^{β−1} = ψN`. -/
theorem aah_xhat_foc {A β κ ψ N : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1) (hψ : 0 < ψ)
    (hN : 0 < N) :
    A ^ (1 - β) * N ^ (β * (κ + 1)) * β * aah_xhat A β κ ψ N ^ (β - 1) = ψ * N := by
  have h := aah_power_foc_point (c := A ^ (1 - β) * N ^ (β * (κ + 1))) (d := ψ * N)
    (by positivity) (by positivity) hβ1 hβ0
  have e : A ^ (1 - β) * N ^ (β * (κ + 1)) * β / (ψ * N) =
      β * A ^ (1 - β) * N ^ (β * (κ + 1) - 1) / ψ := by
    rw [rpow_sub_one hN.ne']; field_simp
  rw [e] at h
  exact h

/-- Acemoglu, (18.36)–(18.37) at a given `N`: `κψx̂(N)` equals the left-hand side of (18.36). -/
theorem aah_xhat_eq {A β κ ψ N : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1) (hκ : 0 < κ)
    (hψ : 0 < ψ) (hN : 0 < N) : κ * ψ * aah_xhat A β κ ψ N = aah_completeLHS A β κ ψ N := by
  have h1β : 1 - β ≠ 0 := by linarith
  have hx := aah_xhat_pos (κ := κ) hA hβ0 hψ hN
  have hL : 0 < aah_completeLHS A β κ ψ N := by unfold aah_completeLHS; positivity
  apply Real.log_injOn_pos (mem_Ioi.2 (by positivity)) (mem_Ioi.2 hL)
  unfold aah_completeLHS aah_xhat
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hA, Real.log_rpow hN, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hN, Real.log_rpow hβ0,
    Real.log_rpow hψ]
  field_simp
  ring

/-- The value of the inner maximisation: `Π(N, x̂(N)) = K N^q − Γ(N) − w₀N` with
`q = βκ/(1−β)` and `K = (1−β)D/(βκ)`, `D` the constant of (18.36). -/
theorem aah_complete_value {A β κ ψ w0 N : ℝ} {Γ : ℝ → ℝ} (hA : 0 < A) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hκ : 0 < κ) (hψ : 0 < ψ) (hN : 0 < N) :
    aah_completeProfit A β κ ψ w0 Γ N (aah_xhat A β κ ψ N) =
      (1 - β) * aah_completeConst A β κ ψ / (β * κ) * N ^ (β * κ / (1 - β)) - Γ N - w0 * N := by
  have hx := aah_xhat_pos (κ := κ) hA hβ0 hψ hN
  have hfoc := aah_xhat_foc (κ := κ) hA hβ0 hβ1 hψ hN
  have heq := aah_xhat_eq hA hβ0 hβ1 hκ hψ hN
  rw [aah_completeLHS_eq] at heq
  have h1β : 1 - β ≠ 0 := by linarith
  have hxb : aah_xhat A β κ ψ N ^ β =
      aah_xhat A β κ ψ N ^ (β - 1) * aah_xhat A β κ ψ N := by
    rw [← rpow_add_one hx.ne', sub_add_cancel]
  have hNq : N ^ (β * κ / (1 - β)) = N * N ^ ((β * (κ + 1) - 1) / (1 - β)) := by
    rw [← rpow_one_add' hN.le]
    · congr 1; field_simp; ring
    · rw [show (1 : ℝ) + (β * (κ + 1) - 1) / (1 - β) = β * κ / (1 - β) by field_simp; ring]
      positivity
  unfold aah_completeProfit
  rw [hxb, hNq]
  have key : A ^ (1 - β) * N ^ (β * (κ + 1)) * aah_xhat A β κ ψ N ^ (β - 1) = ψ * N / β := by
    rw [eq_div_iff hβ0.ne', ← hfoc]; ring
  have key2 : aah_completeConst A β κ ψ * N ^ ((β * (κ + 1) - 1) / (1 - β)) =
      κ * ψ * aah_xhat A β κ ψ N := heq.symm
  calc A ^ (1 - β) * N ^ (β * (κ + 1)) *
          (aah_xhat A β κ ψ N ^ (β - 1) * aah_xhat A β κ ψ N) -
        ψ * N * aah_xhat A β κ ψ N - Γ N - w0 * N
      = (ψ * N / β) * aah_xhat A β κ ψ N - ψ * N * aah_xhat A β κ ψ N - Γ N - w0 * N := by
        rw [← key]; ring
    _ = (1 - β) / (β * κ) * N * (κ * ψ * aah_xhat A β κ ψ N) - Γ N - w0 * N := by
        field_simp
    _ = _ := by rw [← key2]; ring

/-- **Proposition 18.9 (corrected; Exercise 18.27)**, MS p. 731. Under `β(κ+1) < 1` (which the
restrictions on `Γ` need, see `aah_GammaRestrictions_impossible`), there is a unique `N* > 0`
solving (18.36); with `x* = (Γ'(N*) + w₀)/(κψ)` (18.37), `(N*, x*)` is the unique maximiser of the
complete-contracts profit (18.35) over `N > 0`, `x ≥ 0`. -/
theorem proposition_18_9 {A β κ ψ w0 : ℝ} {Γ Γ' Γ'' : ℝ → ℝ} (hA : 0 < A) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hκ : 0 < κ) (hψ : 0 < ψ) (hw0 : 0 < w0) (hβκ : β * (κ + 1) < 1)
    (hΓ : aah_GammaRestrictions β κ w0 Γ Γ' Γ'') :
    ∃ Ns xs : ℝ, 0 < Ns ∧ 0 < xs ∧ aah_completeLHS A β κ ψ Ns = Γ' Ns + w0 ∧
      xs = (Γ' Ns + w0) / (κ * ψ) ∧
      (∀ N, 0 < N → aah_completeLHS A β κ ψ N = Γ' N + w0 → N = Ns) ∧
      ∀ N x, 0 < N → 0 ≤ x → (N, x) ≠ (Ns, xs) →
        aah_completeProfit A β κ ψ w0 Γ N x < aah_completeProfit A β κ ψ w0 Γ Ns xs := by
  obtain ⟨hi, -⟩ := hΓ
  have h1β : 0 < 1 - β := by linarith
  set e := (β * (κ + 1) - 1) / (1 - β) with he
  have hen : e < 0 := div_neg_of_neg_of_pos (by linarith) h1β
  have hmono : StrictMonoOn Γ' (Ioi 0) :=
    aah_strictMonoOn_of_deriv fun N hN => ⟨(hi N hN).2.1, (hi N hN).2.2.2.2⟩
  have hGmono : StrictMonoOn (fun N => Γ' N + w0) (Ioi 0) :=
    fun a ha b hb hab => by simpa using hmono ha hb hab
  have hGcont : ContinuousOn (fun N => Γ' N + w0) (Ioi 0) := fun N hN =>
    ((hi N hN).2.1.continuousAt.add continuousAt_const).continuousWithinAt
  have hD := aah_completeConst_pos hA hβ0 hκ hψ
  obtain ⟨Ns, ⟨hNs, hroot⟩, huniq⟩ := aah_root_existsUnique hD hen hw0 hGcont hGmono
    (fun N hN => by have := (hi N hN).2.2.2.1; linarith)
  have hrootL : aah_completeLHS A β κ ψ Ns = Γ' Ns + w0 := by rw [aah_completeLHS_eq]; exact hroot
  have hxs : aah_xhat A β κ ψ Ns = (Γ' Ns + w0) / (κ * ψ) := by
    rw [eq_div_iff (by positivity), ← hrootL, ← aah_xhat_eq hA hβ0 hβ1 hκ hψ hNs]; ring
  have hΓ'pos := (hi Ns hNs).2.2.2.1
  refine ⟨Ns, (Γ' Ns + w0) / (κ * ψ), hNs, by positivity, hrootL, rfl, ?_, ?_⟩
  · intro N hN hNe
    rw [aah_completeLHS_eq] at hNe
    exact huniq N ⟨hN, hNe⟩
  · intro N x hN hx hne
    -- inner step
    have hinner : ∀ x', 0 ≤ x' → x' ≠ aah_xhat A β κ ψ N →
        aah_completeProfit A β κ ψ w0 Γ N x' <
          aah_completeProfit A β κ ψ w0 Γ N (aah_xhat A β κ ψ N) := by
      intro x' hx' hne'
      have := aah_power_strict_max (c := A ^ (1 - β) * N ^ (β * (κ + 1))) (d := ψ * N)
        (by positivity) hβ0 hβ1 (aah_xhat_pos hA hβ0 hψ hN) (aah_xhat_foc hA hβ0 hβ1 hψ hN) hx'
        hne'
      unfold aah_completeProfit
      linarith
    have hinner_le : aah_completeProfit A β κ ψ w0 Γ N x ≤
        aah_completeProfit A β κ ψ w0 Γ N (aah_xhat A β κ ψ N) := by
      rcases eq_or_ne x (aah_xhat A β κ ψ N) with h | h
      · rw [h]
      · exact (hinner x hx h).le
    have hq0 : 0 < β * κ / (1 - β) := by positivity
    have hq1 : β * κ / (1 - β) < 1 := by rw [div_lt_one h1β]; linarith
    have hK : 0 < (1 - β) * aah_completeConst A β κ ψ / (β * κ) := by positivity
    have hKq : (1 - β) * aah_completeConst A β κ ψ / (β * κ) * (β * κ / (1 - β)) *
        Ns ^ (β * κ / (1 - β) - 1) = Γ' Ns + w0 := by
      rw [← hroot]
      have : β * κ / (1 - β) - 1 = e := by rw [he]; field_simp; ring
      rw [this]; field_simp
    have hval : aah_completeProfit A β κ ψ w0 Γ Ns ((Γ' Ns + w0) / (κ * ψ)) =
        (1 - β) * aah_completeConst A β κ ψ / (β * κ) * Ns ^ (β * κ / (1 - β)) - Γ Ns -
          w0 * Ns := by
      rw [← hxs, aah_complete_value hA hβ0 hβ1 hκ hψ hNs]
    rcases eq_or_ne N Ns with hNN | hNN
    · subst hNN
      have hxne : x ≠ aah_xhat A β κ ψ N := by
        intro h; apply hne; rw [h, hxs]
      rw [← hxs]
      exact hinner x hx hxne
    · have hred := aah_reduced_strict_max hK hq0 hq1 (fun N hN => (hi N hN).1) hmono hNs hKq hN
        hNN
      rw [hval]
      rw [aah_complete_value hA hβ0 hβ1 hκ hψ hN] at hinner_le
      linarith

/-- **Proposition 18.9, `∂N*/∂A > 0` and `∂x*/∂A > 0`** (MS p. 731), as strict monotone
comparative statics of the roots of (18.36) (and of (18.37)). -/
theorem proposition_18_9_A {A1 A2 β κ ψ w0 : ℝ} {Γ Γ' Γ'' : ℝ → ℝ} (hA1 : 0 < A1)
    (hA : A1 < A2) (hβ0 : 0 < β) (hβ1 : β < 1) (hκ : 0 < κ) (hψ : 0 < ψ)
    (hβκ : β * (κ + 1) < 1) (hΓ : aah_GammaRestrictions β κ w0 Γ Γ' Γ'') {N1 N2 : ℝ}
    (hN1 : 0 < N1) (hN2 : 0 < N2) (h1 : aah_completeLHS A1 β κ ψ N1 = Γ' N1 + w0)
    (h2 : aah_completeLHS A2 β κ ψ N2 = Γ' N2 + w0) :
    N1 < N2 ∧ (Γ' N1 + w0) / (κ * ψ) < (Γ' N2 + w0) / (κ * ψ) := by
  obtain ⟨hi, -⟩ := hΓ
  have hmono : StrictMonoOn Γ' (Ioi 0) :=
    aah_strictMonoOn_of_deriv fun N hN => ⟨(hi N hN).2.1, (hi N hN).2.2.2.2⟩
  have hGmono : StrictMonoOn (fun N => Γ' N + w0) (Ioi 0) :=
    fun a ha b hb hab => by simpa using hmono ha hb hab
  have hen : (β * (κ + 1) - 1) / (1 - β) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hD : aah_completeConst A1 β κ ψ < aah_completeConst A2 β κ ψ := by
    unfold aah_completeConst
    have : 0 < κ * β ^ (1 / (1 - β)) * ψ ^ (-β / (1 - β)) := by positivity
    nlinarith
  rw [aah_completeLHS_eq] at h1 h2
  have hN := aah_root_lt_of_const_lt (aah_completeConst_pos hA1 hβ0 hκ hψ) hen hGmono hD hN1 hN2
    h1 h2
  refine ⟨hN, ?_⟩
  have := hmono hN1 hN2 hN
  apply div_lt_div_of_pos_right _ (by positivity)
  linarith

/-- **Proposition 18.9, `∂N*/∂α = ∂x*/∂α = 0`** (MS p. 731): the revenue (18.32) under symmetric
investments, hence the whole problem (18.35), is the same for every `α`. -/
theorem proposition_18_9_alpha {A β κ α1 α2 N x : ℝ} (hα1 : 0 < α1) (hα2 : 0 < α2)
    (hN : 0 < N) (hx : 0 < x) :
    A ^ (1 - β) * N ^ (β * (κ + 1 - 1 / α1)) *
        (∫ _ in (0 : ℝ)..N, (Real.exp (∫ _ in (0 : ℝ)..1, Real.log x)) ^ α1) ^ (β / α1) =
      A ^ (1 - β) * N ^ (β * (κ + 1 - 1 / α2)) *
        (∫ _ in (0 : ℝ)..N, (Real.exp (∫ _ in (0 : ℝ)..1, Real.log x)) ^ α2) ^ (β / α2) := by
  rw [equation_18_35 hα1 hN hx, equation_18_35 hα2 hN hx]

/-- **Correction: Proposition 18.9 is false as printed when `β(κ+1) = 1`** (MS p. 731). With
`β = 1/2`, `κ = 1`, `ψ = A = w₀ = 1` and `Γ(N) = N²/2`, the restrictions (i)–(ii) hold, but (18.36)
has no positive root (its left-hand side is the constant `1/4 < w₀`), and the profit (18.35) has no
maximiser: every `(N, x)` is beaten by `(N/2, 1/4)`. -/
theorem proposition_18_9_printed_false :
    aah_GammaRestrictions (1 / 2) 1 1 (fun N => 1 * N ^ 2 / 2) (fun N => 1 * N) (fun _ => 1) ∧
    (∀ N, 0 < N → aah_completeLHS 1 (1 / 2) 1 1 N ≠ 1 * N + 1) ∧
    ∀ N x, 0 < N → 0 ≤ x → ∃ N' x', 0 < N' ∧ 0 ≤ x' ∧
      aah_completeProfit 1 (1 / 2) 1 1 1 (fun N => 1 * N ^ 2 / 2) N x <
        aah_completeProfit 1 (1 / 2) 1 1 1 (fun N => 1 * N ^ 2 / 2) N' x' := by
  refine ⟨aah_GammaRestrictions_quadratic (by norm_num) (by norm_num) (by norm_num) one_pos,
    ?_, ?_⟩
  · intro N hN
    unfold aah_completeLHS
    rw [show ((1 : ℝ) / 2 * (1 + 1) - 1) / (1 - 1 / 2) = 0 by norm_num,
      show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num, rpow_zero, rpow_two, one_rpow]
    intro h; nlinarith
  · intro N x hN hx
    refine ⟨N / 2, 1 / 4, by positivity, by norm_num, ?_⟩
    unfold aah_completeProfit
    have hs : x ^ ((1 : ℝ) / 2) = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
    have hs4 : ((1 : ℝ) / 4) ^ ((1 : ℝ) / 2) = 1 / 2 := by
      rw [← Real.sqrt_eq_rpow, show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hs, hs4, show (1 : ℝ) / 2 * (1 + 1) = 1 by norm_num, rpow_one, rpow_one, one_rpow]
    have hsx := Real.sq_sqrt hx
    have hsq : Real.sqrt x - x ≤ 1 / 4 := by nlinarith [sq_nonneg (Real.sqrt x - 1 / 2)]
    nlinarith

end AAHComplete

section AAHIncomplete

/-- Acemoglu, (18.44), MS p. 734: the firm's bargaining power `γ = α/(α+β)`. -/
noncomputable def aah_gamma (α β : ℝ) : ℝ := α / (α + β)

/-- The composite `α(1 − γ) = αβ/(α+β)` of (18.47)–(18.52). -/
noncomputable def aah_a (α β : ℝ) : ℝ := α * (1 - aah_gamma α β)

theorem aah_a_eq {α β : ℝ} (h : 0 < α + β) : aah_a α β = α * β / (α + β) := by
  unfold aah_a aah_gamma; field_simp; ring

theorem aah_a_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : 0 < aah_a α β := by
  rw [aah_a_eq (by linarith)]; positivity

/-- `α(1 − γ) < β` (MS p. 738, used for (18.52)). -/
theorem aah_a_lt_beta {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : aah_a α β < β := by
  rw [aah_a_eq (by linarith), div_lt_iff₀ (by linarith)]; nlinarith

/-- `α(1 − γ) = αβ/(α+β)` is strictly increasing in `α` (MS p. 736). -/
theorem aah_a_strictMono {β : ℝ} (hβ : 0 < β) : StrictMonoOn (fun α => aah_a α β) (Ioi 0) := by
  intro α1 h1 α2 h2 h
  have h1' : (0 : ℝ) < α1 := h1
  have h2' : (0 : ℝ) < α2 := h2
  simp only
  rw [aah_a_eq (by linarith), aah_a_eq (by linarith), div_lt_div_iff₀ (by linarith)
    (by linarith)]
  nlinarith [mul_lt_mul_of_pos_right h (mul_pos hβ hβ)]

/-- Acemoglu, MS p. 735: the firm's bargaining power `γ` is increasing in `α`. -/
theorem equation_18_44_mono_alpha {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (fun α => aah_gamma α β) (Ioi 0) := by
  intro α1 h1 α2 h2 h
  have h1' : (0 : ℝ) < α1 := h1
  simp only [aah_gamma]
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Acemoglu, MS p. 735: the firm's bargaining power `γ` is decreasing in `β`. -/
theorem equation_18_44_anti_beta {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (fun β => aah_gamma α β) (Ioi 0) := by
  intro β1 h1 β2 h2 h
  have h1' : (0 : ℝ) < β1 := h1
  simp only [aah_gamma]
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Acemoglu, (18.43), MS p. 734: the asymptotic Shapley value of supplier `j` who invests `xj` in
each noncontractible activity while the others invest `xm` (`μ` contractible, `xc` in each). -/
noncomputable def aah_supplierShapley (A β κ α μ N xc xm xj : ℝ) : ℝ :=
  (1 - aah_gamma α β) * A ^ (1 - β) * (xj / xm) ^ ((1 - μ) * α) * xc ^ (β * μ) *
    xm ^ (β * (1 - μ)) * N ^ (β * (κ + 1) - 1)

/-- Acemoglu, MS p. 733: revenue `A^{1−β}(N^{κ+1}x_c^μ x_n^{1−μ})^β` in a symmetric outcome. -/
noncomputable def aah_revenue (A β κ μ N xc xn : ℝ) : ℝ :=
  A ^ (1 - β) * (N ^ (κ + 1) * (xc ^ μ * xn ^ (1 - μ))) ^ β

theorem aah_revenue_eq {A β κ μ N xc xn : ℝ} (hN : 0 < N) (hxc : 0 < xc) (hxn : 0 < xn) :
    aah_revenue A β κ μ N xc xn =
      A ^ (1 - β) * N ^ (β * (κ + 1)) * xc ^ (β * μ) * xn ^ (β * (1 - μ)) := by
  unfold aah_revenue
  rw [mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
    ← rpow_mul hN.le, ← rpow_mul hxc.le, ← rpow_mul hxn.le]
  ring_nf

theorem aah_revenue_pos {A β κ μ N xc xn : ℝ} (hA : 0 < A) (hN : 0 < N) (hxc : 0 < xc)
    (hxn : 0 < xn) : 0 < aah_revenue A β κ μ N xc xn := by
  unfold aah_revenue; positivity

/-- Acemoglu, (18.45), MS p. 735: with symmetric investments the supplier's Shapley value is
`(1−γ)A^{1−β}x_c^{βμ}x_n^{β(1−μ)}N^{β(κ+1)−1} = (1−γ)R/N`. -/
theorem equation_18_45 {A β κ α μ N xc xn : ℝ} (hN : 0 < N) (hxc : 0 < xc) (hxn : 0 < xn) :
    aah_supplierShapley A β κ α μ N xc xn xn =
        (1 - aah_gamma α β) * A ^ (1 - β) * xc ^ (β * μ) * xn ^ (β * (1 - μ)) *
          N ^ (β * (κ + 1) - 1) ∧
      aah_supplierShapley A β κ α μ N xc xn xn =
        (1 - aah_gamma α β) * aah_revenue A β κ μ N xc xn / N := by
  have h1 : aah_supplierShapley A β κ α μ N xc xn xn =
      (1 - aah_gamma α β) * A ^ (1 - β) * xc ^ (β * μ) * xn ^ (β * (1 - μ)) *
        N ^ (β * (κ + 1) - 1) := by
    unfold aah_supplierShapley; rw [div_self hxn.ne', one_rpow]; ring
  refine ⟨h1, ?_⟩
  rw [h1, aah_revenue_eq hN hxc hxn, rpow_sub_one hN.ne']
  field_simp

/-- Acemoglu, (18.46), MS p. 735: the firm's Shapley value, the residual `R − N s_x`, is `γR`. -/
theorem equation_18_46 {A β κ α μ N xc xn : ℝ} (hN : 0 < N) (hxc : 0 < xc) (hxn : 0 < xn) :
    aah_revenue A β κ μ N xc xn - N * aah_supplierShapley A β κ α μ N xc xn xn =
      aah_gamma α β * aah_revenue A β κ μ N xc xn := by
  rw [(equation_18_45 hN hxc hxn).2]; field_simp; ring

/-- Acemoglu, (18.47), MS p. 736: the symmetric noncontractible investment
`x̄ₙ(N, x_c) = [α(1−γ)ψ^{−1}x_c^{βμ}A^{1−β}N^{β(κ+1)−1}]^{1/(1−β(1−μ))}`. -/
noncomputable def aah_xbar (A β κ ψ α μ N xc : ℝ) : ℝ :=
  (aah_a α β * ψ⁻¹ * xc ^ (β * μ) * A ^ (1 - β) * N ^ (β * (κ + 1) - 1)) ^
    (1 / (1 - β * (1 - μ)))

theorem aah_xbar_pos {A β κ ψ α μ N xc : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hψ : 0 < ψ)
    (hα : 0 < α) (hN : 0 < N) (hxc : 0 < xc) : 0 < aah_xbar A β κ ψ α μ N xc := by
  unfold aah_xbar; have := aah_a_pos hα hβ0; positivity

/-- The fixed-point form of (18.47): the supplier's first-order condition at `x_n(j) = x_n`,
`α(1−γ)A^{1−β}x_c^{βμ}x_n^{β(1−μ)}N^{β(κ+1)−1} = ψ x_n`, holds iff `x_n = x̄ₙ(N, x_c)`. -/
theorem aah_foc_iff_xbar {A β κ ψ α μ N xc xn : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hψ : 0 < ψ) (hα : 0 < α) (hμ0 : 0 ≤ μ) (hN : 0 < N) (hxc : 0 < xc) (hxn : 0 < xn) :
    aah_a α β * (A ^ (1 - β) * xc ^ (β * μ) * xn ^ (β * (1 - μ)) * N ^ (β * (κ + 1) - 1)) =
        ψ * xn ↔ xn = aah_xbar A β κ ψ α μ N xc := by
  have ha := aah_a_pos hα hβ0
  have hk : 0 < 1 - β * (1 - μ) := by nlinarith
  set Y := aah_a α β * ψ⁻¹ * xc ^ (β * μ) * A ^ (1 - β) * N ^ (β * (κ + 1) - 1) with hYdef
  have hY : 0 < Y := by positivity
  have hlogY : Real.log Y = Real.log (aah_a α β) - Real.log ψ + β * μ * Real.log xc +
      (1 - β) * Real.log A + (β * (κ + 1) - 1) * Real.log N := by
    rw [hYdef, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_rpow hxc,
      Real.log_rpow hA, Real.log_rpow hN]
    ring
  have hlogL : Real.log (aah_a α β * (A ^ (1 - β) * xc ^ (β * μ) * xn ^ (β * (1 - μ)) *
      N ^ (β * (κ + 1) - 1))) = Real.log (aah_a α β) + (1 - β) * Real.log A +
        β * μ * Real.log xc + β * (1 - μ) * Real.log xn + (β * (κ + 1) - 1) * Real.log N := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow hxc, Real.log_rpow hA,
      Real.log_rpow hN, Real.log_rpow hxn]
    ring
  have hxb : 0 < aah_xbar A β κ ψ α μ N xc := aah_xbar_pos hA hβ0 hψ hα hN hxc
  have hlogxb : Real.log (aah_xbar A β κ ψ α μ N xc) = Real.log Y / (1 - β * (1 - μ)) := by
    unfold aah_xbar; rw [← hYdef, Real.log_rpow hY]; ring
  constructor
  · intro h
    apply Real.log_injOn_pos (mem_Ioi.2 hxn) (mem_Ioi.2 hxb)
    have h2 := congrArg Real.log h
    rw [hlogL, Real.log_mul hψ.ne' hxn.ne'] at h2
    rw [hlogxb, hlogY, eq_div_iff hk.ne']
    linear_combination (-1 : ℝ) * h2
  · intro h
    apply Real.log_injOn_pos (mem_Ioi.2 (by positivity)) (mem_Ioi.2 (by positivity))
    have h2 := congrArg Real.log h
    rw [hlogxb, hlogY, eq_div_iff hk.ne'] at h2
    rw [hlogL, Real.log_mul hψ.ne' hxn.ne']
    linear_combination (-1 : ℝ) * h2

/-- **Acemoglu, (18.47)** (MS p. 736), the incentive-compatibility fixed point (18.39): for
`0 ≤ μ < 1`, `x_n > 0` maximises supplier `j`'s payoff `s̄ₓ[N, x_c, x_n, x_n(j)] − (1−μ)ψx_n(j)`
over `x_n(j) ≥ 0` (all others investing `x_n`) iff `x_n = x̄ₙ(N, x_c)`. -/
theorem equation_18_47 {A β κ ψ α μ N xc xn : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hψ : 0 < ψ) (hα0 : 0 < α) (hα1 : α < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hN : 0 < N)
    (hxc : 0 < xc) (hxn : 0 < xn) :
    (∀ xj, 0 ≤ xj → aah_supplierShapley A β κ α μ N xc xn xj - (1 - μ) * ψ * xj ≤
        aah_supplierShapley A β κ α μ N xc xn xn - (1 - μ) * ψ * xn) ↔
      xn = aah_xbar A β κ ψ α μ N xc := by
  have h1μ : 0 < 1 - μ := by linarith
  set p := (1 - μ) * α with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by nlinarith
  have hg : 0 < 1 - aah_gamma α β := by
    unfold aah_gamma; rw [sub_pos, div_lt_one (by linarith)]; linarith
  set K := A ^ (1 - β) * xc ^ (β * μ) * xn ^ (β * (1 - μ)) * N ^ (β * (κ + 1) - 1) with hK
  have hKpos : 0 < K := by positivity
  set c := (1 - aah_gamma α β) * K / xn ^ p with hc
  have hcpos : 0 < c := by positivity
  set d := (1 - μ) * ψ with hd
  have hdpos : 0 < d := by positivity
  have hobj : ∀ xj, 0 ≤ xj → aah_supplierShapley A β κ α μ N xc xn xj - (1 - μ) * ψ * xj =
      c * xj ^ p - d * xj := by
    intro xj hxj
    unfold aah_supplierShapley
    rw [div_rpow hxj hxn.le, hc, hK, hd]
    ring
  have hfoc : c * p * xn ^ (p - 1) = d ↔
      aah_a α β * K = ψ * xn := by
    have e : c * p * xn ^ (p - 1) = (1 - μ) * (aah_a α β * K) / xn := by
      rw [rpow_sub_one hxn.ne', hc, hp]; unfold aah_a; field_simp
    rw [e, div_eq_iff hxn.ne', hd, mul_assoc]
    exact mul_right_inj' h1μ.ne'
  rw [← aah_foc_iff_xbar hA hβ0 hβ1 hψ hα0 hμ0 hN hxc hxn, ← hK, ← hfoc]
  constructor
  · intro hmax
    set xs := (c * p / d) ^ (1 / (1 - p)) with hxs
    have hxspos : 0 < xs := by positivity
    have hfs := aah_power_foc_point hcpos hdpos hp1 hp0
    rw [← hxs] at hfs
    by_contra hne
    have hne' : xn ≠ xs := fun h => hne (by rw [h]; exact hfs)
    have hlt := aah_power_strict_max hcpos hp0 hp1 hxspos hfs hxn.le hne'
    have hle := hmax xs hxspos.le
    rw [hobj xs hxspos.le, hobj xn hxn.le] at hle
    linarith
  · intro hf xj hxj
    rw [hobj xj hxj, hobj xn hxn.le]
    exact aah_power_max hcpos hp0 hp1 hxn hf hxj

/-- Acemoglu, MS p. 736: `x̄ₙ` is increasing in `x_c` (for `μ > 0`): contractible and
noncontractible investments are complements. -/
theorem aah_xbar_strictMono_xc {A β κ ψ α μ N : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hψ : 0 < ψ) (hα : 0 < α) (hμ0 : 0 < μ) (hN : 0 < N) :
    StrictMonoOn (fun xc => aah_xbar A β κ ψ α μ N xc) (Ioi 0) := by
  intro x1 h1 x2 h2 h
  have h1' : (0 : ℝ) < x1 := h1
  have ha := aah_a_pos hα hβ0
  have hk : 0 < 1 / (1 - β * (1 - μ)) := by
    have : 0 < 1 - β * (1 - μ) := by nlinarith
    positivity
  unfold aah_xbar
  apply rpow_lt_rpow (by positivity) _ hk
  have := rpow_lt_rpow h1'.le h (by positivity : 0 < β * μ)
  have hpos : 0 < aah_a α β * ψ⁻¹ := by positivity
  have hpos2 : 0 < A ^ (1 - β) * N ^ (β * (κ + 1) - 1) := by positivity
  have := mul_lt_mul_of_pos_left this hpos
  nlinarith

/-- Acemoglu, MS p. 736: `x̄ₙ` is increasing in `α` (because `α(1−γ)` is). -/
theorem aah_xbar_strictMono_alpha {A β κ ψ μ N xc : ℝ} (hA : 0 < A) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hψ : 0 < ψ) (hμ0 : 0 ≤ μ) (hN : 0 < N) (hxc : 0 < xc) :
    StrictMonoOn (fun α => aah_xbar A β κ ψ α μ N xc) (Ioi 0) := by
  intro α1 h1 α2 h2 h
  have h1' : (0 : ℝ) < α1 := h1
  have hk : 0 < 1 / (1 - β * (1 - μ)) := by
    have : 0 < 1 - β * (1 - μ) := by nlinarith
    positivity
  have ha1 := aah_a_pos h1' hβ0
  have hlt := aah_a_strictMono hβ0 h1 h2 h
  unfold aah_xbar
  apply rpow_lt_rpow (by positivity) _ hk
  have hpos : 0 < ψ⁻¹ * xc ^ (β * μ) * A ^ (1 - β) * N ^ (β * (κ + 1) - 1) := by positivity
  simp only at hlt
  nlinarith

/-- Acemoglu, MS p. 736: `x̄ₙ` is decreasing in `N` when `β(κ+1) < 1`. -/
theorem aah_xbar_strictAnti_N {A β κ ψ α μ xc : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hψ : 0 < ψ) (hα : 0 < α) (hμ0 : 0 ≤ μ) (hxc : 0 < xc) (hβκ : β * (κ + 1) < 1) :
    StrictAntiOn (fun N => aah_xbar A β κ ψ α μ N xc) (Ioi 0) := by
  intro N1 h1 N2 h2 h
  have h1' : (0 : ℝ) < N1 := h1
  have h2' : (0 : ℝ) < N2 := h2
  have ha := aah_a_pos hα hβ0
  have hk : 0 < 1 / (1 - β * (1 - μ)) := by
    have : 0 < 1 - β * (1 - μ) := by nlinarith
    positivity
  unfold aah_xbar
  apply rpow_lt_rpow (by positivity) _ hk
  have := rpow_lt_rpow_of_neg h1' h (by linarith : β * (κ + 1) - 1 < 0)
  have hpos : 0 < aah_a α β * ψ⁻¹ * xc ^ (β * μ) * A ^ (1 - β) := by positivity
  nlinarith

/-- Acemoglu, MS p. 736: `x̄ₙ` is increasing in `N` when `β(κ+1) > 1` (as a function; in
equilibrium this case is excluded, see `aah_GammaRestrictions_impossible`). -/
theorem aah_xbar_strictMono_N {A β κ ψ α μ xc : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hψ : 0 < ψ) (hα : 0 < α) (hμ0 : 0 ≤ μ) (hxc : 0 < xc) (hβκ : 1 < β * (κ + 1)) :
    StrictMonoOn (fun N => aah_xbar A β κ ψ α μ N xc) (Ioi 0) := by
  intro N1 h1 N2 h2 h
  have h1' : (0 : ℝ) < N1 := h1
  have ha := aah_a_pos hα hβ0
  have hk : 0 < 1 / (1 - β * (1 - μ)) := by
    have : 0 < 1 - β * (1 - μ) := by nlinarith
    positivity
  unfold aah_xbar
  apply rpow_lt_rpow (by positivity) _ hk
  have := rpow_lt_rpow h1'.le h (by linarith : 0 < β * (κ + 1) - 1)
  have hpos : 0 < aah_a α β * ψ⁻¹ * xc ^ (β * μ) * A ^ (1 - β) := by positivity
  nlinarith

/-- The incentive constraint in revenue form: `x_n = x̄ₙ(N, x_c)` iff `ψ N x_n = α(1−γ) R`. -/
theorem aah_ic_iff_revenue {A β κ ψ α μ N xc xn : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hψ : 0 < ψ) (hα : 0 < α) (hμ0 : 0 ≤ μ) (hN : 0 < N) (hxc : 0 < xc) (hxn : 0 < xn) :
    xn = aah_xbar A β κ ψ α μ N xc ↔
      ψ * N * xn = aah_a α β * aah_revenue A β κ μ N xc xn := by
  rw [← aah_foc_iff_xbar hA hβ0 hβ1 hψ hα hμ0 hN hxc hxn, aah_revenue_eq hN hxc hxn,
    rpow_sub_one hN.ne']
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h; field_simp at h ⊢; linarith

/-- Acemoglu, (18.41) with (18.45)–(18.46), MS p. 734: the firm's objective
`s_q + N[s̄ₓ − μψx_c − (1−μ)ψx_n] − Γ(N) − w₀N` in a symmetric outcome equals
`R − ψNμx_c − ψN(1−μ)x_n − Γ(N) − w₀N`, the objective (18.48). -/
noncomputable def aah_incompleteProfit (A β κ ψ μ w0 : ℝ) (Γ : ℝ → ℝ) (N xc xn : ℝ) : ℝ :=
  aah_revenue A β κ μ N xc xn - ψ * N * μ * xc - ψ * N * (1 - μ) * xn - Γ N - w0 * N

/-- Acemoglu, (18.41) and (18.48), MS pp. 734–736: with the firm's Shapley value the residual
`s_q = R − N s_x`, the firm's objective is `aah_incompleteProfit`. -/
theorem equation_18_41 {A β κ ψ α μ w0 N xc xn : ℝ} {Γ : ℝ → ℝ} :
    (aah_revenue A β κ μ N xc xn - N * aah_supplierShapley A β κ α μ N xc xn xn) +
        N * (aah_supplierShapley A β κ α μ N xc xn xn - μ * ψ * xc - (1 - μ) * ψ * xn) -
          Γ N - w0 * N = aah_incompleteProfit A β κ ψ μ w0 Γ N xc xn := by
  unfold aah_incompleteProfit; ring

/-- Acemoglu, (18.40) and (18.42), MS pp. 733–734: with the up-front payment
`τ̃ = μψx_c + (1−μ)ψx_n + w₀ − s̄ₓ` the participation constraint binds. -/
theorem equation_18_42 {ψ μ w0 xc xn sx : ℝ} :
    sx + (μ * ψ * xc + (1 - μ) * ψ * xn + w0 - sx) = μ * ψ * xc + (1 - μ) * ψ * xn + w0 := by
  ring

end AAHIncomplete

section AAHBracket

/-- The two bracketed distortion terms of (18.49), with `a = α(1−γ)` and `m = 1 − μ`:
`[(1 − a m)/(1 − β m)]^{(1−βm)/(1−β)} (a/β)^{βm/(1−β)}`. -/
noncomputable def aah_bracket (β a m : ℝ) : ℝ :=
  ((1 - a * m) / (1 - β * m)) ^ ((1 - β * m) / (1 - β)) * (a / β) ^ (β * m / (1 - β))

/-- Acemoglu, the left-hand side of (18.49), MS p. 736. -/
noncomputable def aah_incompleteLHS (A β κ ψ α μ N : ℝ) : ℝ :=
  aah_completeLHS A β κ ψ N * aah_bracket β (aah_a α β) (1 - μ)

theorem aah_incompleteLHS_eq (A β κ ψ α μ N : ℝ) :
    aah_incompleteLHS A β κ ψ α μ N =
      aah_completeConst A β κ ψ * aah_bracket β (aah_a α β) (1 - μ) *
        N ^ ((β * (κ + 1) - 1) / (1 - β)) := by
  unfold aah_incompleteLHS; rw [aah_completeLHS_eq]; ring

/-- Acemoglu, (18.52), MS p. 738: the ratio `x̃ₙ/x̃_c = α(1−γ)[1−β(1−μ)]/(β[1−α(1−γ)(1−μ)])`,
written with `a = α(1−γ)`, `m = 1 − μ`. -/
noncomputable def aah_ratio (β a m : ℝ) : ℝ := a * (1 - β * m) / (β * (1 - a * m))

theorem aah_bracket_pos {β a m : ℝ} (hβ0 : 0 < β) (ha : 0 < a) (hm1 : m ≤ 1) (haβ : a < β)
    (hβ1 : β < 1) : 0 < aah_bracket β a m := by
  have h1 : 0 < 1 - a * m := by nlinarith
  have h2 : 0 < 1 - β * m := by nlinarith
  unfold aah_bracket; positivity

theorem aah_bracket_zero (β a : ℝ) : aah_bracket β a 0 = 1 := by
  simp [aah_bracket]

/-- The exponent of the bracket:
`(1−β) log B = (1−βm)[log(1−am) − log(1−βm)] + βm[log a − log β]`. -/
noncomputable def aah_bracketLog (β a m : ℝ) : ℝ :=
  (1 - β * m) * (Real.log (1 - a * m) - Real.log (1 - β * m)) +
    β * m * (Real.log a - Real.log β)

theorem aah_bracket_eq_exp {β a m : ℝ} (hβ0 : 0 < β) (ha : 0 < a) (hm1 : m ≤ 1) (haβ : a < β)
    (hβ1 : β < 1) : aah_bracket β a m = Real.exp (aah_bracketLog β a m / (1 - β)) := by
  have h1 : 0 < 1 - a * m := by nlinarith
  have h2 : 0 < 1 - β * m := by nlinarith
  unfold aah_bracket aah_bracketLog
  rw [rpow_def_of_pos (by positivity), rpow_def_of_pos (by positivity), ← Real.exp_add,
    Real.log_div h1.ne' h2.ne', Real.log_div ha.ne' hβ0.ne']
  congr 1; ring

/-- The bracket's exponent is strictly decreasing in `m = 1 − μ` on `[0, 1]`: its derivative is
`β(log s + 1 − s) < 0` with `s = x̃ₙ/x̃_c < 1`. -/
theorem aah_bracketLog_strictAnti {β a : ℝ} (hβ0 : 0 < β) (ha : 0 < a) (haβ : a < β)
    (hβ1 : β < 1) : StrictAntiOn (fun m => aah_bracketLog β a m) (Icc 0 1) := by
  have hpos1 : ∀ m ∈ Icc (0 : ℝ) 1, 0 < 1 - a * m := fun m hm => by nlinarith [hm.1, hm.2]
  have hpos2 : ∀ m ∈ Icc (0 : ℝ) 1, 0 < 1 - β * m := fun m hm => by nlinarith [hm.1, hm.2]
  have hder : ∀ m ∈ Icc (0 : ℝ) 1, HasDerivAt (fun m => aah_bracketLog β a m)
      ((-β) * (Real.log (1 - a * m) - Real.log (1 - β * m)) +
        (1 - β * m) * ((-a) / (1 - a * m) - (-β) / (1 - β * m)) +
        β * (Real.log a - Real.log β)) m := by
    intro m hm
    have d1 : HasDerivAt (fun m : ℝ => 1 - a * m) (-a) m := by
      simpa using ((hasDerivAt_id m).const_mul a).const_sub 1
    have d2 : HasDerivAt (fun m : ℝ => 1 - β * m) (-β) m := by
      simpa using ((hasDerivAt_id m).const_mul β).const_sub 1
    have d3 := (d2.mul ((d1.log (hpos1 m hm).ne').sub (d2.log (hpos2 m hm).ne'))).add
      (((hasDerivAt_id m).const_mul β).mul_const (Real.log a - Real.log β))
    convert d3 using 1
    · funext y; simp only [aah_bracketLog, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id]
    · simp only [Pi.sub_apply]; ring
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
  · exact fun m hm => (hder m hm).continuousAt.continuousWithinAt
  · intro m hm
    rw [interior_Icc] at hm
    have hm' : m ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hm
    rw [(hder m hm').deriv]
    have h1 := hpos1 m hm'
    have h2 := hpos2 m hm'
    set s := a * (1 - β * m) / (β * (1 - a * m)) with hs
    have hs0 : 0 < s := by positivity
    have hs1 : s < 1 := by
      rw [hs, div_lt_one (by positivity)]; nlinarith [hm.1, hm.2]
    have hlogs : Real.log s = Real.log a + Real.log (1 - β * m) - Real.log β -
        Real.log (1 - a * m) := by
      rw [hs, Real.log_div (by positivity) (by positivity),
        Real.log_mul ha.ne' h2.ne', Real.log_mul hβ0.ne' h1.ne']; ring
    have hlt := Real.log_lt_sub_one_of_pos hs0 hs1.ne
    have e : (-β) * (Real.log (1 - a * m) - Real.log (1 - β * m)) +
        (1 - β * m) * ((-a) / (1 - a * m) - (-β) / (1 - β * m)) +
        β * (Real.log a - Real.log β) = β * (Real.log s + 1 - s) := by
      rw [hlogs, hs]; field_simp; ring
    rw [e]
    have : Real.log s + 1 - s < 0 := by linarith
    nlinarith

/-- **The bracket of (18.49) is strictly increasing in `μ`** (strictly decreasing in `m = 1 − μ`
on `[0, 1]`). -/
theorem aah_bracket_strictAnti {β a : ℝ} (hβ0 : 0 < β) (ha : 0 < a) (haβ : a < β)
    (hβ1 : β < 1) : StrictAntiOn (fun m => aah_bracket β a m) (Icc 0 1) := by
  intro m1 h1 m2 h2 h
  simp only
  rw [aah_bracket_eq_exp hβ0 ha h1.2 haβ hβ1, aah_bracket_eq_exp hβ0 ha h2.2 haβ hβ1]
  apply Real.exp_lt_exp.2
  exact div_lt_div_of_pos_right (aah_bracketLog_strictAnti hβ0 ha haβ hβ1 h1 h2 h)
    (by linarith)

/-- The bracket of (18.49) is `< 1` whenever `μ < 1` (both terms → 1 as `μ → 1`, MS p. 737). -/
theorem aah_bracket_lt_one {β a m : ℝ} (hβ0 : 0 < β) (ha : 0 < a) (haβ : a < β) (hβ1 : β < 1)
    (hm0 : 0 < m) (hm1 : m ≤ 1) : aah_bracket β a m < 1 := by
  have := aah_bracket_strictAnti hβ0 ha haβ hβ1 (left_mem_Icc.2 zero_le_one) ⟨hm0.le, hm1⟩ hm0
  simpa [aah_bracket_zero] using this

/-- The bracket's exponent is strictly increasing in `a = α(1−γ)` on `(0, β)` for `m > 0`: its
derivative is `m(β − a)/(a(1 − am))`. -/
theorem aah_bracketLog_strictMono_a {β m : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hm0 : 0 < m)
    (hm1 : m ≤ 1) : StrictMonoOn (fun a => aah_bracketLog β a m) (Ioo 0 β) := by
  have h2 : 0 < 1 - β * m := by nlinarith
  have hpos1 : ∀ a ∈ Ioo (0 : ℝ) β, 0 < 1 - a * m := fun a ha => by nlinarith [ha.1, ha.2]
  have hder : ∀ a ∈ Ioo (0 : ℝ) β, HasDerivAt (fun a => aah_bracketLog β a m)
      ((1 - β * m) * ((-m) / (1 - a * m)) + β * m * a⁻¹) a := by
    intro a ha
    have d1 : HasDerivAt (fun a : ℝ => 1 - a * m) (-m) a := by
      simpa using ((hasDerivAt_id a).mul_const m).const_sub 1
    have d3 := (((d1.log (hpos1 a ha).ne').sub_const (Real.log (1 - β * m))).const_mul
      (1 - β * m)).add (((Real.hasDerivAt_log ha.1.ne').sub_const (Real.log β)).const_mul
      (β * m))
    convert d3 using 1
    funext y; simp only [aah_bracketLog, Pi.add_apply]
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 β)
  · exact fun a ha => (hder a ha).continuousAt.continuousWithinAt
  · intro a ha
    rw [interior_Ioo] at ha
    rw [(hder a ha).deriv]
    have h1 := hpos1 a ha
    have ha0 := ha.1
    have e : (1 - β * m) * ((-m) / (1 - a * m)) + β * m * a⁻¹ =
        m * (β - a) / (a * (1 - a * m)) := by
      have h1' : 1 - m * a ≠ 0 := by nlinarith
      field_simp; ring
    rw [e]
    have : 0 < β - a := by linarith [ha.2]
    positivity

/-- **The bracket of (18.49) is strictly increasing in `a = α(1−γ)`** on `(0, β)` when `μ < 1`. -/
theorem aah_bracket_strictMono_a {β m : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hm0 : 0 < m)
    (hm1 : m ≤ 1) : StrictMonoOn (fun a => aah_bracket β a m) (Ioo 0 β) := by
  intro a1 h1 a2 h2 h
  simp only
  rw [aah_bracket_eq_exp hβ0 h1.1 hm1 h1.2 hβ1, aah_bracket_eq_exp hβ0 h2.1 hm1 h2.2 hβ1]
  apply Real.exp_lt_exp.2
  exact div_lt_div_of_pos_right (aah_bracketLog_strictMono_a hβ0 hβ1 hm0 hm1 h1 h2 h)
    (by linarith)

/-- (18.52): `x̃ₙ/x̃_c < 1`, because `α(1−γ) < β`. -/
theorem aah_ratio_lt_one {β a m : ℝ} (hβ0 : 0 < β) (ha : 0 < a) (haβ : a < β) (hβ1 : β < 1)
    (hm1 : m ≤ 1) : aah_ratio β a m < 1 := by
  have h1 : 0 < 1 - a * m := by nlinarith
  unfold aah_ratio
  rw [div_lt_one (by positivity)]; nlinarith

theorem aah_ratio_pos {β a m : ℝ} (hβ0 : 0 < β) (ha : 0 < a) (haβ : a < β) (hβ1 : β < 1)
    (hm1 : m ≤ 1) : 0 < aah_ratio β a m := by
  have h1 : 0 < 1 - a * m := by nlinarith
  have h2 : 0 < 1 - β * m := by nlinarith
  unfold aah_ratio; positivity

/-- `x̃ₙ/x̃_c` is strictly decreasing in `m = 1 − μ` (increasing in `μ`). -/
theorem aah_ratio_strictAnti_m {β a : ℝ} (hβ0 : 0 < β) (ha : 0 < a) (haβ : a < β)
    (hβ1 : β < 1) :
    StrictAntiOn (fun m => aah_ratio β a m) (Icc 0 1) := by
  intro m1 h1 m2 h2 h
  have hp1 : 0 < 1 - a * m1 := by nlinarith [h1.2, h1.1]
  have hp2 : 0 < 1 - a * m2 := by nlinarith [h2.2, h2.1]
  simp only [aah_ratio]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : 0 < (β - a) * (m2 - m1) := mul_pos (by linarith) (by linarith)
  nlinarith [mul_pos ha hβ0]

/-- `x̃ₙ/x̃_c` is strictly increasing in `a = α(1−γ)`. -/
theorem aah_ratio_strictMono_a {β m : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hm0 : 0 ≤ m)
    (hm1 : m ≤ 1) : StrictMonoOn (fun a => aah_ratio β a m) (Ioo 0 β) := by
  intro a1 h1 a2 h2 h
  have h2' : 0 < 1 - β * m := by nlinarith
  have hp1 : 0 < 1 - a1 * m := by nlinarith [h1.2]
  have hp2 : 0 < 1 - a2 * m := by nlinarith [h2.2]
  simp only [aah_ratio]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos h2' hβ0]

end AAHBracket

section AAHProp1811

/-- The coefficient `b = (1 − am)β/(1 − βm)` with `ψ N x̃_c = b R` at the optimum. -/
noncomputable def aah_bcoef (β a m : ℝ) : ℝ := (1 - a * m) * β / (1 - β * m)

/-- The constant `R̂₁ = A (b/ψ)^{βμ/(1−β)} (a/ψ)^{β(1−μ)/(1−β)}` of the optimal revenue
`R̂(N) = R̂₁ N^{βκ/(1−β)}` under incomplete contracts. -/
noncomputable def aah_Rhat1 (A β ψ a μ : ℝ) : ℝ :=
  A * (aah_bcoef β a (1 - μ) / ψ) ^ (β * μ / (1 - β)) * (a / ψ) ^ (β * (1 - μ) / (1 - β))

/-- At `x_c = bR̂/(ψN)`, `x_n = aR̂/(ψN)` with `R̂ = R̂₁ N^{βκ/(1−β)}` the revenue is `R̂`. -/
theorem aah_revenue_hat {A β κ ψ a b μ N R : ℝ} (hA : 0 < A) (hβ1 : β < 1) (hψ : 0 < ψ)
    (ha : 0 < a) (hb : 0 < b) (hN : 0 < N)
    (hRdef : R = A * (b / ψ) ^ (β * μ / (1 - β)) * (a / ψ) ^ (β * (1 - μ) / (1 - β)) *
      N ^ (β * κ / (1 - β))) :
    aah_revenue A β κ μ N (b * R / (ψ * N)) (a * R / (ψ * N)) = R := by
  have hR : 0 < R := by rw [hRdef]; positivity
  have h1β : (1 - β) ≠ 0 := by linarith
  have hlR : Real.log R = Real.log A + β * μ / (1 - β) * (Real.log b - Real.log ψ) +
      β * (1 - μ) / (1 - β) * (Real.log a - Real.log ψ) + β * κ / (1 - β) * Real.log N := by
    rw [hRdef, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by positivity), Real.log_rpow (by positivity), Real.log_rpow (by positivity),
      Real.log_div hb.ne' hψ.ne', Real.log_div ha.ne' hψ.ne']
  unfold aah_revenue
  apply Real.log_injOn_pos (mem_Ioi.2 (by positivity)) (mem_Ioi.2 hR)
  have e1 : Real.log (b * R / (ψ * N)) = Real.log b + Real.log R - Real.log ψ - Real.log N := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]; ring
  have e2 : Real.log (a * R / (ψ * N)) = Real.log a + Real.log R - Real.log ψ - Real.log N := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]; ring
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow (by positivity), e1, e2, hlR]
  field_simp
  ring

/-- Along the incentive constraint `ψNx_n = aR`, revenue is proportional to `x_c^p`,
`p = βμ/(1 − β(1−μ))`: for two constrained points with the same `N`, `R = R'(x_c/x_c')^p`. -/
theorem aah_revenue_scaling {A β κ ψ a μ N xc xn xc' xn' : ℝ} (hA : 0 < A) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hψ : 0 < ψ) (ha : 0 < a) (hμ0 : 0 ≤ μ) (hN : 0 < N) (hxc : 0 < xc)
    (hxn : 0 < xn) (hxc' : 0 < xc') (hxn' : 0 < xn')
    (h1 : ψ * N * xn = a * aah_revenue A β κ μ N xc xn)
    (h2 : ψ * N * xn' = a * aah_revenue A β κ μ N xc' xn') :
    aah_revenue A β κ μ N xc xn =
      aah_revenue A β κ μ N xc' xn' * (xc / xc') ^ (β * μ / (1 - β * (1 - μ))) := by
  have hk : 0 < 1 - β * (1 - μ) := by nlinarith
  have hR := aah_revenue_pos (κ := κ) (μ := μ) (β := β) hA hN hxc hxn
  have hR' := aah_revenue_pos (κ := κ) (μ := μ) (β := β) hA hN hxc' hxn'
  have hlog : ∀ x y, 0 < x → 0 < y → Real.log (aah_revenue A β κ μ N x y) =
      (1 - β) * Real.log A + β * (κ + 1) * Real.log N + β * μ * Real.log x +
        β * (1 - μ) * Real.log y := by
    intro x y hx hy
    rw [aah_revenue_eq hN hx hy, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hA, Real.log_rpow hN, Real.log_rpow hx, Real.log_rpow hy]
  have hic : ∀ x y, 0 < x → 0 < y → ψ * N * y = a * aah_revenue A β κ μ N x y →
      Real.log ψ + Real.log N + Real.log y =
        Real.log a + Real.log (aah_revenue A β κ μ N x y) := by
    intro x y hx hy h
    have := congrArg Real.log h
    rwa [Real.log_mul (by positivity) hy.ne', Real.log_mul hψ.ne' hN.ne',
      Real.log_mul ha.ne' (aah_revenue_pos hA hN hx hy).ne'] at this
  have eR := hlog xc xn hxc hxn
  have eR' := hlog xc' xn' hxc' hxn'
  have ei := hic xc xn hxc hxn h1
  have ei' := hic xc' xn' hxc' hxn' h2
  apply Real.log_injOn_pos (mem_Ioi.2 hR) (mem_Ioi.2 (by positivity))
  rw [Real.log_mul hR'.ne' (by positivity), Real.log_rpow (by positivity),
    Real.log_div hxc.ne' hxc'.ne']
  have key : (1 - β * (1 - μ)) * (Real.log (aah_revenue A β κ μ N xc xn) -
      Real.log (aah_revenue A β κ μ N xc' xn')) =
        β * μ * (Real.log xc - Real.log xc') := by
    linear_combination eR - eR' + β * (1 - μ) * (ei - ei')
  field_simp
  linear_combination key

/-- The inner maximisation over `x_c` along the incentive constraint (MS p. 736): with
`R = R̂ (x_c/x̂_c)^p` and `ψ N x̂_c = bR̂`, `(1 − am)R − ψNμx_c` is uniquely maximised at `x̂_c`. -/
theorem aah_inner_incomplete {β ψ a μ N Rh xch xc : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hψ : 0 < ψ) (ha : 0 < a) (haβ : a < β) (hμ0 : 0 < μ) (hN : 0 < N)
    (hRh : 0 < Rh) (hxch : xch = aah_bcoef β a (1 - μ) * Rh / (ψ * N)) (hxc : 0 ≤ xc) :
    (1 - a * (1 - μ)) * (Rh * (xc / xch) ^ (β * μ / (1 - β * (1 - μ)))) - ψ * N * μ * xc ≤
        (1 - a * (1 - μ)) * Rh - ψ * N * μ * xch ∧
      (xc ≠ xch → (1 - a * (1 - μ)) * (Rh * (xc / xch) ^ (β * μ / (1 - β * (1 - μ)))) -
        ψ * N * μ * xc < (1 - a * (1 - μ)) * Rh - ψ * N * μ * xch) := by
  have hk : 0 < 1 - β * (1 - μ) := by nlinarith
  have h1a : 0 < 1 - a * (1 - μ) := by nlinarith
  have hb : 0 < aah_bcoef β a (1 - μ) := by unfold aah_bcoef; positivity
  have hxchp : 0 < xch := by rw [hxch]; positivity
  set p := β * μ / (1 - β * (1 - μ)) with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by rw [hp, div_lt_one hk]; nlinarith
  set c := (1 - a * (1 - μ)) * Rh / xch ^ p with hc
  have hcpos : 0 < c := by positivity
  have hcx : ∀ x, 0 ≤ x → (1 - a * (1 - μ)) * (Rh * (x / xch) ^ p) = c * x ^ p := by
    intro x hx; rw [div_rpow hx hxchp.le, hc]; ring
  have hfoc : c * p * xch ^ (p - 1) = ψ * N * μ := by
    rw [rpow_sub_one hxchp.ne', hc]
    have e : (1 - a * (1 - μ)) * Rh / xch ^ p * p * (xch ^ p / xch) =
        (1 - a * (1 - μ)) * Rh * p / xch := by field_simp
    have hk' : 1 - (1 - μ) * β ≠ 0 := by nlinarith
    rw [e, hxch, hp]; unfold aah_bcoef; field_simp
  have hpp : (1 - a * (1 - μ)) * Rh = c * xch ^ p := by
    rw [← hcx xch hxchp.le, div_self hxchp.ne', one_rpow, mul_one]
  rw [hcx xc hxc, hpp]
  exact ⟨aah_power_max hcpos hp0 hp1 hxchp hfoc hxc,
    fun hne => aah_power_strict_max hcpos hp0 hp1 hxchp hfoc hxc hne⟩

/-- The constant of (18.49) in closed form: `κ b R̂₁ = Aκβ^{1/(1−β)}ψ^{−β/(1−β)} × bracket`. -/
theorem aah_const_identity {A β κ ψ a μ : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hκ : 0 < κ) (hψ : 0 < ψ) (ha : 0 < a) (haβ : a < β) (hμ0 : 0 ≤ μ) :
    κ * aah_bcoef β a (1 - μ) * aah_Rhat1 A β ψ a μ =
      aah_completeConst A β κ ψ * aah_bracket β a (1 - μ) := by
  have hk : 0 < 1 - β * (1 - μ) := by nlinarith
  have h1a : 0 < 1 - a * (1 - μ) := by nlinarith
  have h1β : 1 - β ≠ 0 := by linarith
  have hb : 0 < aah_bcoef β a (1 - μ) := by unfold aah_bcoef; positivity
  have hlb : Real.log (aah_bcoef β a (1 - μ)) =
      Real.log (1 - a * (1 - μ)) + Real.log β - Real.log (1 - β * (1 - μ)) := by
    unfold aah_bcoef
    rw [Real.log_div (by positivity) hk.ne', Real.log_mul h1a.ne' hβ0.ne']
  have hB := aah_bracket_pos hβ0 ha (by linarith : 1 - μ ≤ 1) haβ hβ1
  have hD := aah_completeConst_pos hA hβ0 hκ hψ
  apply Real.log_injOn_pos (mem_Ioi.2 (by unfold aah_Rhat1; positivity))
    (mem_Ioi.2 (by positivity))
  unfold aah_Rhat1 aah_completeConst aah_bracket
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow (by positivity), Real.log_div hb.ne' hψ.ne', Real.log_div ha.ne' hψ.ne', hlb,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hβ0, Real.log_rpow hψ, Real.log_rpow (by positivity),
    Real.log_rpow (by positivity), Real.log_div h1a.ne' hk.ne', Real.log_div ha.ne' hβ0.ne']
  field_simp
  ring

/-- **Proposition 18.11 (Exercise 18.28)**, MS p. 737, for `0 < μ < 1` and `β(κ+1) < 1` (see
`aah_GammaRestrictions_impossible`): there is a unique `Ñ > 0` solving (18.49); with `x̃_c` from
(18.50) and `x̃ₙ` from (18.51), `x̃ₙ = x̄ₙ(Ñ, x̃_c)` (18.47), `x̃ₙ < x̃_c` (18.52), and
`(Ñ, x̃_c, x̃ₙ)` is the unique maximiser of the firm's objective (18.48) over all `(N, x_c, x_n)`
satisfying the incentive constraint (18.39). -/
theorem proposition_18_11 {A β κ ψ α μ w0 : ℝ} {Γ Γ' Γ'' : ℝ → ℝ} (hA : 0 < A) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hκ : 0 < κ) (hψ : 0 < ψ) (hα0 : 0 < α) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hw0 : 0 < w0) (hβκ : β * (κ + 1) < 1) (hΓ : aah_GammaRestrictions β κ w0 Γ Γ' Γ'') :
    ∃ Nt xct xnt : ℝ, 0 < Nt ∧ 0 < xct ∧ 0 < xnt ∧
      aah_incompleteLHS A β κ ψ α μ Nt = Γ' Nt + w0 ∧
      xct = (Γ' Nt + w0) / (κ * ψ) ∧
      xnt = aah_ratio β (aah_a α β) (1 - μ) * ((Γ' Nt + w0) / (κ * ψ)) ∧
      xnt = aah_xbar A β κ ψ α μ Nt xct ∧ xnt < xct ∧
      (∀ N, 0 < N → aah_incompleteLHS A β κ ψ α μ N = Γ' N + w0 → N = Nt) ∧
      ∀ N xc xn, 0 < N → 0 < xc → 0 < xn → xn = aah_xbar A β κ ψ α μ N xc →
        (N, xc, xn) ≠ (Nt, xct, xnt) →
        aah_incompleteProfit A β κ ψ μ w0 Γ N xc xn <
          aah_incompleteProfit A β κ ψ μ w0 Γ Nt xct xnt := by
  obtain ⟨hi, -⟩ := hΓ
  set a := aah_a α β with hadef
  have ha := aah_a_pos hα0 hβ0
  have haβ := aah_a_lt_beta hα0 hβ0
  set m := 1 - μ with hm
  have hm0 : 0 < m := by linarith
  have hm1 : m < 1 := by linarith
  have h1a : 0 < 1 - a * m := by nlinarith
  have hk : 0 < 1 - β * m := by nlinarith
  have hkne : 1 - β * m ≠ 0 := hk.ne'
  have hkne' : 1 - m * β ≠ 0 := by nlinarith
  have hμm : μ = 1 - m := by rw [hm]; ring
  have h1β : 0 < 1 - β := by linarith
  set b := aah_bcoef β a m with hbdef
  have hb : 0 < b := by rw [hbdef]; unfold aah_bcoef; positivity
  set R1 := aah_Rhat1 A β ψ a μ with hR1def
  have hR1 : 0 < R1 := by rw [hR1def]; unfold aah_Rhat1; positivity
  set q := β * κ / (1 - β) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one h1β]; linarith
  set e := (β * (κ + 1) - 1) / (1 - β) with he
  have hen : e < 0 := div_neg_of_neg_of_pos (by linarith) h1β
  have hqe : q - 1 = e := by rw [hq, he]; field_simp; ring
  -- hat objects
  have hRh : ∀ N, 0 < N → 0 < R1 * N ^ q := fun N hN => by positivity
  have hF1 : ∀ N, 0 < N → aah_revenue A β κ μ N (b * (R1 * N ^ q) / (ψ * N))
      (a * (R1 * N ^ q) / (ψ * N)) = R1 * N ^ q := by
    intro N hN
    exact aah_revenue_hat hA hβ1 hψ ha hb hN (by rw [hR1def]; unfold aah_Rhat1; ring)
  have hIC_hat : ∀ N, 0 < N → ψ * N * (a * (R1 * N ^ q) / (ψ * N)) =
      a * aah_revenue A β κ μ N (b * (R1 * N ^ q) / (ψ * N)) (a * (R1 * N ^ q) / (ψ * N)) := by
    intro N hN; rw [hF1 N hN]; field_simp
  -- the profit along the constraint
  have hF4 : ∀ N xc xn, ψ * N * xn = a * aah_revenue A β κ μ N xc xn →
      aah_incompleteProfit A β κ ψ μ w0 Γ N xc xn =
        (1 - a * m) * aah_revenue A β κ μ N xc xn - ψ * N * μ * xc - Γ N - w0 * N := by
    intro N xc xn h
    unfold aah_incompleteProfit
    rw [hm]
    linear_combination (-(1 - μ)) * h
  -- the reduced value
  set Kt := ((1 - a * m) - μ * b) * R1 with hKt
  have hKtpos : 0 < Kt := by
    have : (1 - a * m) - μ * b = (1 - a * m) * (1 - β) / (1 - β * m) := by
      rw [hbdef]; unfold aah_bcoef; rw [hμm]; field_simp; ring
    rw [hKt, this]; positivity
  have hV : ∀ N, 0 < N → (1 - a * m) * (R1 * N ^ q) - ψ * N * μ * (b * (R1 * N ^ q) / (ψ * N)) -
      Γ N - w0 * N = Kt * N ^ q - Γ N - w0 * N := by
    intro N hN; rw [hKt]; field_simp
  have hD := aah_const_identity hA hβ0 hβ1 hκ hψ ha haβ hμ0.le
  rw [← hm, ← hbdef, ← hR1def] at hD
  have hKtq : Kt * q = κ * b * R1 := by
    rw [hKt, hq, hbdef]; unfold aah_bcoef; rw [hμm]; field_simp; ring
  -- the root
  have hmono : StrictMonoOn Γ' (Ioi 0) :=
    aah_strictMonoOn_of_deriv fun N hN => ⟨(hi N hN).2.1, (hi N hN).2.2.2.2⟩
  have hGmono : StrictMonoOn (fun N => Γ' N + w0) (Ioi 0) :=
    fun a ha b hb hab => by simpa using hmono ha hb hab
  have hGcont : ContinuousOn (fun N => Γ' N + w0) (Ioi 0) := fun N hN =>
    ((hi N hN).2.1.continuousAt.add continuousAt_const).continuousWithinAt
  have hDpos : 0 < κ * b * R1 := by positivity
  obtain ⟨Nt, ⟨hNt, hroot⟩, huniq⟩ := aah_root_existsUnique hDpos hen hw0 hGcont hGmono
    (fun N hN => by have := (hi N hN).2.2.2.1; linarith)
  have hrootL : aah_incompleteLHS A β κ ψ α μ Nt = Γ' Nt + w0 := by
    rw [aah_incompleteLHS_eq, ← hadef, ← hm, ← hD]; exact hroot
  have hKroot : Kt * q * Nt ^ (q - 1) = Γ' Nt + w0 := by rw [hKtq, hqe]; exact hroot
  have hxct : b * (R1 * Nt ^ q) / (ψ * Nt) = (Γ' Nt + w0) / (κ * ψ) := by
    rw [← hroot, ← hqe, rpow_sub_one hNt.ne']; field_simp
  have hΓ'pos := (hi Nt hNt).2.2.2.1
  have hxnt : a * (R1 * Nt ^ q) / (ψ * Nt) =
      aah_ratio β a m * ((Γ' Nt + w0) / (κ * ψ)) := by
    rw [← hxct, hbdef]; unfold aah_bcoef aah_ratio; field_simp
  have hratio1 := aah_ratio_lt_one hβ0 ha haβ hβ1 hm1.le
  have hratio0 := aah_ratio_pos hβ0 ha haβ hβ1 hm1.le
  have hxcpos : 0 < (Γ' Nt + w0) / (κ * ψ) := by positivity
  refine ⟨Nt, b * (R1 * Nt ^ q) / (ψ * Nt), a * (R1 * Nt ^ q) / (ψ * Nt), hNt, by positivity,
    by positivity, hrootL, hxct, hxnt, ?_, ?_, ?_, ?_⟩
  · exact (aah_ic_iff_revenue hA hβ0 hβ1 hψ hα0 hμ0.le hNt (by positivity) (by positivity)).2
      (hIC_hat Nt hNt)
  · rw [hxnt, hxct]; nlinarith
  · intro N hN hNe
    rw [aah_incompleteLHS_eq, ← hadef, ← hm, ← hD] at hNe
    exact huniq N ⟨hN, hNe⟩
  · intro N xc xn hN hxc hxn hIC hne
    rw [aah_ic_iff_revenue hA hβ0 hβ1 hψ hα0 hμ0.le hN hxc hxn] at hIC
    have hxchN : 0 < b * (R1 * N ^ q) / (ψ * N) := by positivity
    have hxnhN : 0 < a * (R1 * N ^ q) / (ψ * N) := by positivity
    have hscale := aah_revenue_scaling hA hβ0 hβ1 hψ ha hμ0.le hN hxc hxn hxchN hxnhN hIC
      (hIC_hat N hN)
    rw [hF1 N hN] at hscale
    have hinner := aah_inner_incomplete (xc := xc) (xch := b * (R1 * N ^ q) / (ψ * N)) hβ0 hβ1
      hψ ha haβ hμ0 hN (hRh N hN) rfl hxc.le
    rw [← hm] at hinner
    have hP : aah_incompleteProfit A β κ ψ μ w0 Γ N xc xn =
        (1 - a * m) * ((R1 * N ^ q) * (xc / (b * (R1 * N ^ q) / (ψ * N))) ^
          (β * μ / (1 - β * m))) - ψ * N * μ * xc - Γ N - w0 * N := by
      rw [hF4 N xc xn hIC, hscale]
    have hPt : aah_incompleteProfit A β κ ψ μ w0 Γ Nt (b * (R1 * Nt ^ q) / (ψ * Nt))
        (a * (R1 * Nt ^ q) / (ψ * Nt)) = Kt * Nt ^ q - Γ Nt - w0 * Nt := by
      rw [hF4 _ _ _ (hIC_hat Nt hNt), hF1 Nt hNt, hV Nt hNt]
    rw [hP, hPt]
    rcases eq_or_ne N Nt with hNN | hNN
    · subst hNN
      have hxcne : xc ≠ b * (R1 * N ^ q) / (ψ * N) := by
        intro hxeq
        apply hne
        have hR : aah_revenue A β κ μ N xc xn = R1 * N ^ q := by
          rw [hscale, hxeq, div_self hxchN.ne', one_rpow, mul_one]
        have hxneq : xn = a * (R1 * N ^ q) / (ψ * N) := by
          rw [eq_div_iff (by positivity), ← hR]; linarith
        rw [hxeq, hxneq]
      have := hinner.2 hxcne
      rw [← hV N hN]
      linarith
    · have hred := aah_reduced_strict_max hKtpos hq0 hq1 (fun N hN => (hi N hN).1) hmono hNt
        hKroot hN hNN
      have := hinner.1
      have hVN := hV N hN
      linarith

end AAHProp1811

section AAHStatics

/-- Comparing the roots of `D_i N^e = Γ'(N) + w₀` for `D₁ < D₂` (and the implied investments
`(Γ'(N) + w₀)/(κψ)`). -/
theorem aah_roots_compare {D1 D2 e w0 c : ℝ} {Γ' Γ'' : ℝ → ℝ} (hD1 : 0 < D1) (he : e < 0)
    (hc : 0 < c) (hi : ∀ N, 0 < N → HasDerivAt Γ' (Γ'' N) N ∧ 0 < Γ'' N) (hD : D1 < D2)
    {N1 N2 : ℝ} (hN1 : 0 < N1) (hN2 : 0 < N2) (h1 : D1 * N1 ^ e = Γ' N1 + w0)
    (h2 : D2 * N2 ^ e = Γ' N2 + w0) :
    N1 < N2 ∧ (Γ' N1 + w0) / c < (Γ' N2 + w0) / c := by
  have hmono : StrictMonoOn Γ' (Ioi 0) := aah_strictMonoOn_of_deriv hi
  have hGmono : StrictMonoOn (fun N => Γ' N + w0) (Ioi 0) :=
    fun a ha b hb hab => by simpa using hmono ha hb hab
  have hN := aah_root_lt_of_const_lt hD1 he hGmono hD hN1 hN2 h1 h2
  refine ⟨hN, div_lt_div_of_pos_right ?_ hc⟩
  have := hmono hN1 hN2 hN
  linarith

/-- **Proposition 18.11, comparative statics in `A`** (MS p. 737): `∂Ñ/∂A > 0`, `∂x̃_c/∂A > 0`,
`∂x̃ₙ/∂A > 0`, as strict comparisons of the solutions of (18.49)–(18.51). -/
theorem proposition_18_11_A {A1 A2 β κ ψ α μ w0 : ℝ} {Γ Γ' Γ'' : ℝ → ℝ} (hA1 : 0 < A1)
    (hA : A1 < A2) (hβ0 : 0 < β) (hβ1 : β < 1) (hκ : 0 < κ) (hψ : 0 < ψ) (hα0 : 0 < α)
    (hμ0 : 0 ≤ μ) (hβκ : β * (κ + 1) < 1) (hΓ : aah_GammaRestrictions β κ w0 Γ Γ' Γ'')
    {N1 N2 : ℝ} (hN1 : 0 < N1) (hN2 : 0 < N2)
    (h1 : aah_incompleteLHS A1 β κ ψ α μ N1 = Γ' N1 + w0)
    (h2 : aah_incompleteLHS A2 β κ ψ α μ N2 = Γ' N2 + w0) :
    N1 < N2 ∧ (Γ' N1 + w0) / (κ * ψ) < (Γ' N2 + w0) / (κ * ψ) ∧
      aah_ratio β (aah_a α β) (1 - μ) * ((Γ' N1 + w0) / (κ * ψ)) <
        aah_ratio β (aah_a α β) (1 - μ) * ((Γ' N2 + w0) / (κ * ψ)) := by
  obtain ⟨hi, -⟩ := hΓ
  have ha := aah_a_pos hα0 hβ0
  have haβ := aah_a_lt_beta hα0 hβ0
  have hB := aah_bracket_pos hβ0 ha (by linarith : 1 - μ ≤ 1) haβ hβ1
  have hen : (β * (κ + 1) - 1) / (1 - β) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  rw [aah_incompleteLHS_eq] at h1 h2
  have hD : aah_completeConst A1 β κ ψ * aah_bracket β (aah_a α β) (1 - μ) <
      aah_completeConst A2 β κ ψ * aah_bracket β (aah_a α β) (1 - μ) := by
    apply mul_lt_mul_of_pos_right _ hB
    unfold aah_completeConst
    have : 0 < κ * β ^ (1 / (1 - β)) * ψ ^ (-β / (1 - β)) := by positivity
    nlinarith
  obtain ⟨hN, hx⟩ := aah_roots_compare (c := κ * ψ)
    (mul_pos (aah_completeConst_pos hA1 hβ0 hκ hψ) hB) hen
    (by positivity) (fun N hN => ⟨(hi N hN).2.1, (hi N hN).2.2.2.2⟩) hD hN1 hN2 h1 h2
  exact ⟨hN, hx, mul_lt_mul_of_pos_left hx (aah_ratio_pos hβ0 ha haβ hβ1 (by linarith))⟩

/-- **Proposition 18.11, comparative statics in `μ`** (MS p. 737): better contracting
institutions raise `Ñ` and `x̃_c` and the ratio `x̃ₙ/x̃_c`. -/
theorem proposition_18_11_mu {A β κ ψ α μ1 μ2 w0 : ℝ} {Γ Γ' Γ'' : ℝ → ℝ} (hA : 0 < A)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hκ : 0 < κ) (hψ : 0 < ψ) (hα0 : 0 < α) (hμ10 : 0 ≤ μ1)
    (hμ : μ1 < μ2) (hμ21 : μ2 ≤ 1) (hβκ : β * (κ + 1) < 1)
    (hΓ : aah_GammaRestrictions β κ w0 Γ Γ' Γ'') {N1 N2 : ℝ} (hN1 : 0 < N1) (hN2 : 0 < N2)
    (h1 : aah_incompleteLHS A β κ ψ α μ1 N1 = Γ' N1 + w0)
    (h2 : aah_incompleteLHS A β κ ψ α μ2 N2 = Γ' N2 + w0) :
    N1 < N2 ∧ (Γ' N1 + w0) / (κ * ψ) < (Γ' N2 + w0) / (κ * ψ) ∧
      aah_ratio β (aah_a α β) (1 - μ1) < aah_ratio β (aah_a α β) (1 - μ2) := by
  obtain ⟨hi, -⟩ := hΓ
  have ha := aah_a_pos hα0 hβ0
  have haβ := aah_a_lt_beta hα0 hβ0
  have hm1 : (1 - μ1) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hm2 : (1 - μ2) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hmm : 1 - μ2 < 1 - μ1 := by linarith
  have hB1 := aah_bracket_pos hβ0 ha hm1.2 haβ hβ1
  have hBlt := aah_bracket_strictAnti hβ0 ha haβ hβ1 hm2 hm1 hmm
  have hen : (β * (κ + 1) - 1) / (1 - β) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  rw [aah_incompleteLHS_eq] at h1 h2
  have hC := aah_completeConst_pos hA hβ0 hκ hψ
  obtain ⟨hN, hx⟩ := aah_roots_compare (c := κ * ψ) (mul_pos hC hB1) hen (by positivity)
    (fun N hN => ⟨(hi N hN).2.1, (hi N hN).2.2.2.2⟩) (mul_lt_mul_of_pos_left hBlt hC) hN1 hN2
    h1 h2
  exact ⟨hN, hx, aah_ratio_strictAnti_m hβ0 ha haβ hβ1 hm2 hm1 hmm⟩

/-- **Proposition 18.11, comparative statics in `α`** (MS p. 737), for `μ < 1`: a higher
elasticity of substitution raises `Ñ`, `x̃_c` and `x̃ₙ/x̃_c`. -/
theorem proposition_18_11_alpha {A β κ ψ α1 α2 μ w0 : ℝ} {Γ Γ' Γ'' : ℝ → ℝ} (hA : 0 < A)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hκ : 0 < κ) (hψ : 0 < ψ) (hα10 : 0 < α1) (hα : α1 < α2)
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hβκ : β * (κ + 1) < 1)
    (hΓ : aah_GammaRestrictions β κ w0 Γ Γ' Γ'') {N1 N2 : ℝ} (hN1 : 0 < N1) (hN2 : 0 < N2)
    (h1 : aah_incompleteLHS A β κ ψ α1 μ N1 = Γ' N1 + w0)
    (h2 : aah_incompleteLHS A β κ ψ α2 μ N2 = Γ' N2 + w0) :
    N1 < N2 ∧ (Γ' N1 + w0) / (κ * ψ) < (Γ' N2 + w0) / (κ * ψ) ∧
      aah_ratio β (aah_a α1 β) (1 - μ) < aah_ratio β (aah_a α2 β) (1 - μ) := by
  obtain ⟨hi, -⟩ := hΓ
  have hα20 : 0 < α2 := by linarith
  have ha1 := aah_a_pos hα10 hβ0
  have ha2 := aah_a_pos hα20 hβ0
  have haβ1 := aah_a_lt_beta hα10 hβ0
  have haβ2 := aah_a_lt_beta hα20 hβ0
  have hlt : aah_a α1 β < aah_a α2 β := aah_a_strictMono hβ0 hα10 hα20 hα
  have hB1 := aah_bracket_pos hβ0 ha1 (by linarith : 1 - μ ≤ 1) haβ1 hβ1
  have hBlt := aah_bracket_strictMono_a hβ0 hβ1 (by linarith : 0 < 1 - μ) (by linarith)
    ⟨ha1, haβ1⟩ ⟨ha2, haβ2⟩ hlt
  have hen : (β * (κ + 1) - 1) / (1 - β) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  rw [aah_incompleteLHS_eq] at h1 h2
  have hC := aah_completeConst_pos hA hβ0 hκ hψ
  obtain ⟨hN, hx⟩ := aah_roots_compare (c := κ * ψ) (mul_pos hC hB1) hen (by positivity)
    (fun N hN => ⟨(hi N hN).2.1, (hi N hN).2.2.2.2⟩) (mul_lt_mul_of_pos_left hBlt hC) hN1 hN2
    h1 h2
  exact ⟨hN, hx, aah_ratio_strictMono_a hβ0 hβ1 (by linarith) (by linarith) ⟨ha1, haβ1⟩
    ⟨ha2, haβ2⟩ hlt⟩

/-- **Correction: in Proposition 18.11 `∂Ñ/∂α > 0` fails at `μ = 1`** (MS p. 737 allows
`μ ∈ [0, 1]`): then both brackets of (18.49) equal 1, (18.49) is (18.36), and `Ñ = N*` does not
depend on `α`. Concretely (`β = 1/2`, `κ = 1/2`, `A = ψ = w₀ = 1`, `Γ = N²/2`) the strict
comparison `α₁ < α₂ ⇒ Ñ(α₁) < Ñ(α₂)` is false. -/
theorem proposition_18_11_printed_false :
    ¬ ∀ α1 α2 N1 N2 : ℝ, 0 < α1 → α1 < α2 → 0 < N1 → 0 < N2 →
      aah_incompleteLHS 1 (1 / 2) (1 / 2) 1 α1 1 N1 = 1 * N1 + 1 →
      aah_incompleteLHS 1 (1 / 2) (1 / 2) 1 α2 1 N2 = 1 * N2 + 1 → N1 < N2 := by
  intro h
  have hindep : ∀ α N, aah_incompleteLHS 1 (1 / 2) (1 / 2) 1 α 1 N =
      aah_completeConst 1 (1 / 2) (1 / 2) 1 *
        N ^ (((1 : ℝ) / 2 * (1 / 2 + 1) - 1) / (1 - 1 / 2)) := by
    intro α N
    rw [aah_incompleteLHS_eq, sub_self, aah_bracket_zero, mul_one]
  have hC := aah_completeConst_pos (κ := 1 / 2) (ψ := 1) one_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) one_pos
  have hen : ((1 : ℝ) / 2 * (1 / 2 + 1) - 1) / (1 - 1 / 2) < 0 := by norm_num
  have hi := (aah_GammaRestrictions_quadratic (β := 1 / 2) (κ := 1 / 2) (w0 := 1) (c := 1)
    (by norm_num) (by norm_num) (by norm_num) one_pos).1
  have hmono : StrictMonoOn (fun N : ℝ => 1 * N + 1) (Ioi 0) := fun x _ y _ hxy => by
    simp only; linarith
  have hcont : ContinuousOn (fun N : ℝ => 1 * N + 1) (Ioi 0) := by fun_prop
  obtain ⟨N, ⟨hN, hNe⟩, -⟩ := aah_root_existsUnique hC hen one_pos hcont hmono
    (fun N hN => by linarith)
  have := h (1 / 4) (1 / 2) N N (by norm_num) (by norm_num) hN hN (by rw [hindep]; exact hNe)
    (by rw [hindep]; exact hNe)
  exact lt_irrefl N this

/-- **Proposition 18.12 (Exercise 18.29)**, MS p. 738, for `0 ≤ μ < 1`: `Ñ < N*` and
`x̃ₙ < x̃_c < x*`, comparing the roots of (18.49) and (18.36) and the investments
(18.37), (18.50), (18.51). -/
theorem proposition_18_12 {A β κ ψ α μ w0 : ℝ} {Γ Γ' Γ'' : ℝ → ℝ} (hA : 0 < A) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hκ : 0 < κ) (hψ : 0 < ψ) (hα0 : 0 < α) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hw0 : 0 < w0) (hβκ : β * (κ + 1) < 1) (hΓ : aah_GammaRestrictions β κ w0 Γ Γ' Γ'')
    {Ns Nt : ℝ} (hNs : 0 < Ns) (hNt : 0 < Nt) (hs : aah_completeLHS A β κ ψ Ns = Γ' Ns + w0)
    (ht : aah_incompleteLHS A β κ ψ α μ Nt = Γ' Nt + w0) :
    Nt < Ns ∧ aah_ratio β (aah_a α β) (1 - μ) * ((Γ' Nt + w0) / (κ * ψ)) <
        (Γ' Nt + w0) / (κ * ψ) ∧ (Γ' Nt + w0) / (κ * ψ) < (Γ' Ns + w0) / (κ * ψ) := by
  obtain ⟨hi, -⟩ := hΓ
  have ha := aah_a_pos hα0 hβ0
  have haβ := aah_a_lt_beta hα0 hβ0
  have hB := aah_bracket_pos hβ0 ha (by linarith : 1 - μ ≤ 1) haβ hβ1
  have hB1 := aah_bracket_lt_one hβ0 ha haβ hβ1 (by linarith : 0 < 1 - μ) (by linarith)
  have hen : (β * (κ + 1) - 1) / (1 - β) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  rw [aah_incompleteLHS_eq] at ht
  rw [aah_completeLHS_eq] at hs
  have hC := aah_completeConst_pos hA hβ0 hκ hψ
  obtain ⟨hN, hx⟩ := aah_roots_compare (c := κ * ψ) (mul_pos hC hB) hen (by positivity)
    (fun N hN => ⟨(hi N hN).2.1, (hi N hN).2.2.2.2⟩) (by nlinarith : aah_completeConst A β κ ψ *
      aah_bracket β (aah_a α β) (1 - μ) < aah_completeConst A β κ ψ) hNt hNs ht hs
  have hΓ'pos := (hi Nt hNt).2.2.2.1
  have hxpos : 0 < (Γ' Nt + w0) / (κ * ψ) := by positivity
  have hr := aah_ratio_lt_one hβ0 ha haβ hβ1 (by linarith : 1 - μ ≤ 1)
  exact ⟨hN, by nlinarith, hx⟩

/-- Acemoglu, MS p. 737: as `μ → 1` both brackets of (18.49) go to 1; at `μ = 1` (18.49) is
(18.36) and the incomplete-contract equilibrium coincides with the complete-contract one. -/
theorem aah_incompleteLHS_mu_one (A β κ ψ α N : ℝ) :
    aah_incompleteLHS A β κ ψ α 1 N = aah_completeLHS A β κ ψ N := by
  unfold aah_incompleteLHS; rw [sub_self, aah_bracket_zero, mul_one]

end AAHStatics

section AAHMisc

/-- Acemoglu, (18.27), MS p. 729: with the demand `q = A p^{−1/(1−β)}` (ideal price index 1), the
firm's revenue is `p q = A^{1−β} q^β`. -/
theorem equation_18_27 {A β p : ℝ} (hA : 0 < A) (hβ1 : β < 1) (hp : 0 < p) :
    p * (A * p ^ (-1 / (1 - β))) = A ^ (1 - β) * (A * p ^ (-1 / (1 - β))) ^ β := by
  have h1β : 1 - β ≠ 0 := by linarith
  apply Real.log_injOn_pos (mem_Ioi.2 (by positivity)) (mem_Ioi.2 (by positivity))
  rw [Real.log_mul hp.ne' (by positivity), Real.log_mul hA.ne' (by positivity),
    Real.log_rpow hp, Real.log_mul (by positivity) (by positivity), Real.log_rpow hA,
    Real.log_rpow (by positivity), Real.log_mul hA.ne' (by positivity), Real.log_rpow hp]
  field_simp
  ring

/-- Acemoglu, (18.33)–(18.35), MS pp. 730–731: when the participation constraints (18.34) bind,
`s(j) + τ(j) = w₀ + ψx`, the firm's objective (18.33) with symmetric investments is (18.35). -/
theorem equation_18_34 {A β κ ψ w0 N x : ℝ} {Γ : ℝ → ℝ} :
    A ^ (1 - β) * N ^ (β * (κ + 1)) * x ^ β - N * (w0 + ψ * x) - Γ N =
      aah_completeProfit A β κ ψ w0 Γ N x := by
  unfold aah_completeProfit; ring

/-- **Exercise 18.30 (2)** (MS p. 749): if labour-market clearing pins the technology through
`M Γ₀(N*) = L` with `Γ₀` strictly increasing, then `N*` is determined by `L/M` alone, so contracting
institutions `μ` (and `A`) cannot affect it; their effect is absorbed by the wage. -/
theorem exercise_18_30_2 {M L : ℝ} {Γ0 : ℝ → ℝ} (hM : 0 < M) (hmono : StrictMonoOn Γ0 (Ioi 0))
    {N1 N2 : ℝ} (hN1 : 0 < N1) (hN2 : 0 < N2) (h1 : M * Γ0 N1 = L) (h2 : M * Γ0 N2 = L) :
    N1 = N2 := by
  have : Γ0 N1 = Γ0 N2 := by
    have := h1.trans h2.symm
    exact mul_left_cancel₀ hM.ne' this
  exact hmono.injOn hN1 hN2 this

end AAHMisc

end Acemoglu.TechnologyDiffusion
