/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Solow1956

/-!
# The Solow model with Harrod-neutral technical progress (Acemoglu §2.6.4)

Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript), Chapter 2, MS pp. 73–76.
The intensive technology `f` satisfies EconomicGrowth's `Solow1956.Neoclassical.Technology`
(the intensive form of Assumptions 1–2, with `f(0) = 0`); aggregate output is
`Y = F(K, A L) = A L f(K / (A L))`.

* (2.43)–(2.44): `equation_2_44` (`k̇/k = K̇/K - g - n`).
* (2.45): `equation_2_45` (`y = Y/L = A f(k)` for a constant-returns `F`).
* (2.46): `equation_2_46` (`k̇ = s f(k) - (δ + g + n) k`).
* Proposition 2.11 and (2.47): `proposition_2_11` (unique `k* > 0` with
  `f(k*)/k* = (δ+g+n)/s`), `proposition_2_11_balanced_growth` (the path `K = k* A L` is an
  equilibrium; per capita output and consumption grow at `g`; the growth-rate clause, not in
  EconomicGrowth), `proposition_2_11_unique_bgp` (every equilibrium with constant `k` has `k = k*`).
* Proposition 2.12 = Exercise 2.18: `proposition_2_12_capital` (`∂k*/∂A(0) = 0`, `∂k*/∂s > 0`,
  `∂k*/∂δ < 0`, `∂k*/∂n < 0`), `proposition_2_12_output` (the four signs for `y*(A(0),s,δ,n,t)`),
  `exercise_2_18`.
* Proposition 2.13 = Exercise 2.19: `proposition_2_13`, `exercise_2_19` (from EconomicGrowth's
  `effective_labour_convergence`).
-/

open Set Filter Topology
open Solow1956.Neoclassical

namespace Acemoglu.Solow

section HarrodSolow

variable {f : ℝ → ℝ}

/-- Effective labour `A L` grows at `g + n` when `Ȧ/A = g` (2.41) and `L̇/L = n`. -/
theorem harrodSolow_effectiveLabour_hasDerivAt {A L : ℝ → ℝ} {g n t : ℝ}
    (hA : HasDerivAt A (g * A t) t) (hL : HasDerivAt L (n * L t) t) :
    HasDerivAt (fun u => A u * L u) ((n + g) * (A t * L t)) t :=
  (hA.mul hL).congr_deriv (by ring)

/-- Acemoglu (2.43)–(2.44), MS pp. 73–74: with `k = K/(A L)`, `k̇/k = K̇/K - g - n`. -/
theorem equation_2_44 {K A L : ℝ → ℝ} {Kdot g n t : ℝ} (hK0 : 0 < K t) (hA0 : 0 < A t)
    (hL0 : 0 < L t) (hK : HasDerivAt K Kdot t) (hA : HasDerivAt A (g * A t) t)
    (hL : HasDerivAt L (n * L t) t) :
    ∃ kdot, HasDerivAt (fun u => K u / (A u * L u)) kdot t ∧
      kdot / (K t / (A t * L t)) = Kdot / K t - g - n := by
  have hE := harrodSolow_effectiveLabour_hasDerivAt (A := A) (L := L) hA hL
  have hEpos := mul_pos hA0 hL0
  refine ⟨_, hK.div hE (ne_of_gt hEpos), ?_⟩
  field_simp
  ring

/-- Acemoglu (2.45), MS p. 74: for a constant-returns `F`, income per capita is
`y = Y/L = A f(k)` with `f(k) = F(k, 1)` and `k = K/(A L)`. -/
theorem equation_2_45 {F : ℝ → ℝ → ℝ}
    (hF : ∀ a k e, 0 < a → 0 < k → 0 < e → F (a * k) (a * e) = a * F k e)
    {K A L : ℝ} (hK : 0 < K) (hA : 0 < A) (hL : 0 < L) :
    F K (A * L) / L = A * F (K / (A * L)) 1 := by
  have hE := mul_pos hA hL
  have := hF (A * L) (K / (A * L)) 1 hE (div_pos hK hE) one_pos
  rw [mul_div_cancel₀ K (ne_of_gt hE), mul_one] at this
  rw [this]
  field_simp

/-- Acemoglu (2.46), MS p. 74: with `K̇ = s Y - δ K` (2.42) and `Y = A L f(K/(A L))`, the
effective capital-labour ratio obeys `k̇ = s f(k) - (δ + g + n) k`. -/
theorem equation_2_46 {K A L Y : ℝ → ℝ} {s δ g n t : ℝ} (hA0 : 0 < A t) (hL0 : 0 < L t)
    (hK : HasDerivAt K (s * Y t - δ * K t) t) (hA : HasDerivAt A (g * A t) t)
    (hL : HasDerivAt L (n * L t) t) (hY : Y t = A t * L t * f (K t / (A t * L t))) :
    HasDerivAt (fun u => K u / (A u * L u))
      (rate f s (δ + g + n) (K t / (A t * L t))) t := by
  have h := Solow1956.SolowSwan.hasDerivAt_capitalPerEffectiveWorker
    (E := fun u => A u * L u) (mul_pos hA0 hL0) hK
    (harrodSolow_effectiveLabour_hasDerivAt hA hL) hY
  refine h.congr_deriv ?_
  unfold rate
  ring

/-- Acemoglu, Proposition 2.11 and (2.47), MS p. 75: there is a unique `k* ∈ (0, ∞)` with
`f(k*)/k* = (δ + g + n)/s`. -/
theorem proposition_2_11 (h : Technology f) {s δ g n : ℝ} (hs : 0 < s)
    (hm : 0 < δ + g + n) :
    ∃! k : ℝ, 0 < k ∧ f k / k = (δ + g + n) / s := by
  obtain ⟨k, ⟨hk, he⟩, hu⟩ := existsUnique_steadyState h hs hm
  have hiff : ∀ x, 0 < x → (rate f s (δ + g + n) x = 0 ↔ f x / x = (δ + g + n) / s) := by
    intro x hx
    rw [div_eq_div_iff (ne_of_gt hx) (ne_of_gt hs)]
    unfold rate
    constructor <;> intro e <;> linarith
  refine ⟨k, ⟨hk, (hiff k hk).mp he⟩, fun y hy => hu y ⟨hy.1, (hiff y hy.1).mpr hy.2⟩⟩

/-- Acemoglu, Proposition 2.11, MS p. 75 (balanced growth): with `Ȧ = g A`, `L̇ = n L`, the
path `K = k* A L` satisfies `K̇ = s Y - δ K` with `Y = A L f(K/(A L))`; per capita output
`y = Y/L` and per capita consumption `(1 - s) y` grow at exactly the rate `g`. -/
theorem proposition_2_11_balanced_growth (h : Technology f) {s δ g n : ℝ} (hs : 0 < s)
    (hm : 0 < δ + g + n) {A L : ℝ → ℝ} (hA : ∀ t, HasDerivAt A (g * A t) t)
    (hL : ∀ t, HasDerivAt L (n * L t) t) (hApos : ∀ t, 0 < A t) (hLpos : ∀ t, 0 < L t) :
    let ks := steadyCapital h s (δ + g + n)
    let K := fun t => ks * (A t * L t)
    let Y := fun t => A t * L t * f (K t / (A t * L t))
    (∀ t, K t / (A t * L t) = ks) ∧
    (∀ t, HasDerivAt K (s * Y t - δ * K t) t) ∧
    (∀ t, HasDerivAt (fun u => Y u / L u) (g * (Y t / L t)) t) ∧
    (∀ t, HasDerivAt (fun u => (1 - s) * (Y u / L u)) (g * ((1 - s) * (Y t / L t))) t) := by
  intro ks K Y
  have hspec := steadyCapital_spec h hs hm
  have hKE : ∀ t, K t / (A t * L t) = ks := fun t =>
    mul_div_cancel_right₀ ks (ne_of_gt (mul_pos (hApos t) (hLpos t)))
  have hy : ∀ t, Y t / L t = f ks * A t := by
    intro t
    change A t * L t * f (K t / (A t * L t)) / L t = f ks * A t
    rw [hKE t]
    field_simp [ne_of_gt (hLpos t)]
  have hyd : ∀ t, HasDerivAt (fun u => Y u / L u) (g * (Y t / L t)) t := by
    intro t
    have := (hA t).const_mul (f ks)
    rw [funext hy, hy t]
    exact this.congr_deriv (by ring)
  refine ⟨hKE, fun t => ?_, hyd, fun t => ((hyd t).const_mul (1 - s)).congr_deriv (by ring)⟩
  have hE := harrodSolow_effectiveLabour_hasDerivAt (hA t) (hL t)
  refine (hE.const_mul ks).congr_deriv ?_
  change ks * ((n + g) * (A t * L t)) =
    s * (A t * L t * f (K t / (A t * L t))) - δ * (ks * (A t * L t))
  rw [hKE t]
  have he := hspec.2
  unfold rate at he
  linear_combination (-(A t * L t)) * he

/-- Acemoglu, Proposition 2.11, MS p. 75 (uniqueness of the balanced growth path): along any
equilibrium (`K̇ = s Y - δ K`, `Y = A L f(K/(A L))`) on which the effective capital-labour ratio
is a positive constant, that constant is `k*`. -/
theorem proposition_2_11_unique_bgp (h : Technology f) {s δ g n κ : ℝ} (hs : 0 < s)
    (hm : 0 < δ + g + n) {K A L Y : ℝ → ℝ} (hA : HasDerivAt A (g * A 0) 0)
    (hL : HasDerivAt L (n * L 0) 0) (hA0 : 0 < A 0) (hL0 : 0 < L 0)
    (hK : HasDerivAt K (s * Y 0 - δ * K 0) 0) (hY : Y 0 = A 0 * L 0 * f (K 0 / (A 0 * L 0)))
    (hκ : 0 < κ) (hconst : ∀ t, K t / (A t * L t) = κ) :
    κ = steadyCapital h s (δ + g + n) := by
  have hd := equation_2_46 (f := f) hA0 hL0 hK hA hL hY
  have hc : HasDerivAt (fun u => K u / (A u * L u)) 0 0 := by
    rw [funext hconst]; exact hasDerivAt_const 0 κ
  have h0 := hd.unique hc
  rw [hconst 0] at h0
  exact (steadyCapital_eq h hs hm hκ h0).symm

/-- The balanced-growth effective capital-labour ratio `k*(A(0), s, δ, n)` of Proposition 2.12
(for a fixed progress rate `g`); it does not depend on `A(0)`. -/
noncomputable def bgpCapital (h : Technology f) (g _A0 s δ n : ℝ) : ℝ :=
  steadyCapital h s (δ + g + n)

/-- Balanced-growth output per capita `y*(A(0), s, δ, n, t) = A(0) e^{g t} f(k*)`. -/
noncomputable def bgpOutput (h : Technology f) (g A0 s δ n t : ℝ) : ℝ :=
  A0 * Real.exp (g * t) * f (bgpCapital h g A0 s δ n)

theorem harrodSolow_capital_hasDerivAt_delta (h : Technology f) {g A0 s δ n : ℝ}
    (hs : 0 < s) (hm : 0 < δ + g + n) :
    HasDerivAt (fun z => bgpCapital h g A0 s z n)
      (dilutionResponse h s (δ + g + n)) δ := by
  change HasDerivAt (fun z => steadyCapital h s (z + g + n)) _ δ
  have := (steadyCapital_hasDerivAt_dilution h hs hm).comp δ
    (((hasDerivAt_id δ).add_const g).add_const n)
  simpa only [Function.comp_def, id_eq, mul_one] using this

theorem harrodSolow_capital_hasDerivAt_n (h : Technology f) {g A0 s δ n : ℝ}
    (hs : 0 < s) (hm : 0 < δ + g + n) :
    HasDerivAt (fun z => bgpCapital h g A0 s δ z)
      (dilutionResponse h s (δ + g + n)) n := by
  change HasDerivAt (fun z => steadyCapital h s (δ + g + z)) _ n
  have := (steadyCapital_hasDerivAt_dilution h hs hm).comp n
    ((hasDerivAt_id n).const_add (δ + g))
  simpa only [Function.comp_def, id_eq, mul_one] using this

/-- Acemoglu, Proposition 2.12, MS p. 75 (capital): `∂k*/∂A(0) = 0`, `∂k*/∂s > 0`,
`∂k*/∂n < 0`, `∂k*/∂δ < 0`. -/
theorem proposition_2_12_capital (h : Technology f) {g A0 s δ n : ℝ} (hs : 0 < s)
    (hm : 0 < δ + g + n) :
    deriv (fun a => bgpCapital h g a s δ n) A0 = 0 ∧
    0 < deriv (fun z => bgpCapital h g A0 z δ n) s ∧
    deriv (fun z => bgpCapital h g A0 s δ z) n < 0 ∧
    deriv (fun z => bgpCapital h g A0 s z n) δ < 0 := by
  refine ⟨deriv_const A0 _, ?_, ?_, ?_⟩
  · rw [show (fun z => bgpCapital h g A0 z δ n) = fun z => steadyCapital h z (δ + g + n) from
      rfl, (steadyCapital_hasDerivAt_saving h hs hm).deriv]
    exact savingResponse_pos h hs hm
  · rw [(harrodSolow_capital_hasDerivAt_n (A0 := A0) h hs hm).deriv]
    exact dilutionResponse_neg h hs hm
  · rw [(harrodSolow_capital_hasDerivAt_delta (A0 := A0) h hs hm).deriv]
    exact dilutionResponse_neg h hs hm

/-- Acemoglu, Proposition 2.12, MS p. 75 (output per capita), for each `t` and `A(0) > 0`:
`∂y*/∂A(0) > 0`, `∂y*/∂s > 0`, `∂y*/∂n < 0`, `∂y*/∂δ < 0`. -/
theorem proposition_2_12_output (h : Technology f) {g A0 s δ n : ℝ} (t : ℝ) (hA0 : 0 < A0)
    (hs : 0 < s) (hm : 0 < δ + g + n) :
    0 < deriv (fun a => bgpOutput h g a s δ n t) A0 ∧
    0 < deriv (fun z => bgpOutput h g A0 z δ n t) s ∧
    deriv (fun z => bgpOutput h g A0 s δ z t) n < 0 ∧
    deriv (fun z => bgpOutput h g A0 s z n t) δ < 0 := by
  have hk := (steadyCapital_spec h hs hm).1
  have hf := (h.differentiable _ hk).hasDerivAt
  have hfp := h.marginal_positive _ hk
  have hc : 0 < A0 * Real.exp (g * t) := mul_pos hA0 (Real.exp_pos _)
  have hA : HasDerivAt (fun a => bgpOutput h g a s δ n t)
      (Real.exp (g * t) * f (steadyCapital h s (δ + g + n))) A0 := by
    change HasDerivAt (fun a => a * Real.exp (g * t) * f (steadyCapital h s (δ + g + n))) _ A0
    have := (((hasDerivAt_id A0).mul_const (Real.exp (g * t))).mul_const
      (f (steadyCapital h s (δ + g + n))))
    simpa only [id_eq, one_mul] using this
  have hS : HasDerivAt (fun z => bgpOutput h g A0 z δ n t)
      (A0 * Real.exp (g * t) * (deriv f (steadyCapital h s (δ + g + n)) *
        savingResponse h s (δ + g + n))) s :=
    (hf.comp s (steadyCapital_hasDerivAt_saving h hs hm)).const_mul _
  have hN : HasDerivAt (fun z => bgpOutput h g A0 s δ z t)
      (A0 * Real.exp (g * t) * (deriv f (steadyCapital h s (δ + g + n)) *
        dilutionResponse h s (δ + g + n))) n :=
    (hf.comp n (harrodSolow_capital_hasDerivAt_n (A0 := A0) h hs hm)).const_mul _
  have hD : HasDerivAt (fun z => bgpOutput h g A0 s z n t)
      (A0 * Real.exp (g * t) * (deriv f (steadyCapital h s (δ + g + n)) *
        dilutionResponse h s (δ + g + n))) δ :=
    (hf.comp δ (harrodSolow_capital_hasDerivAt_delta (A0 := A0) h hs hm)).const_mul _
  rw [hA.deriv, hS.deriv, hN.deriv, hD.deriv]
  have hpos := savingResponse_pos h hs hm
  have hneg := dilutionResponse_neg h hs hm
  exact ⟨mul_pos (Real.exp_pos _) (h.output_pos hk), mul_pos hc (mul_pos hfp hpos),
    mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg hfp hneg),
    mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg hfp hneg)⟩

/-- Acemoglu, Exercise 2.18, MS p. 84: prove Proposition 2.12. -/
theorem exercise_2_18 (h : Technology f) {g A0 s δ n : ℝ} (t : ℝ) (hA0 : 0 < A0)
    (hs : 0 < s) (hm : 0 < δ + g + n) :
    (deriv (fun a => bgpCapital h g a s δ n) A0 = 0 ∧
      0 < deriv (fun z => bgpCapital h g A0 z δ n) s ∧
      deriv (fun z => bgpCapital h g A0 s δ z) n < 0 ∧
      deriv (fun z => bgpCapital h g A0 s z n) δ < 0) ∧
    (0 < deriv (fun a => bgpOutput h g a s δ n t) A0 ∧
      0 < deriv (fun z => bgpOutput h g A0 z δ n t) s ∧
      deriv (fun z => bgpOutput h g A0 s δ z t) n < 0 ∧
      deriv (fun z => bgpOutput h g A0 s z n t) δ < 0) :=
  ⟨proposition_2_12_capital h hs hm, proposition_2_12_output h t hA0 hs hm⟩

/-- Acemoglu, Proposition 2.13, MS p. 76: with Harrod-neutral progress (`Ȧ = g A`), population
growth (`L̇ = n L`), `K̇ = s Y - δ K` and `Y = A L f(K/(A L))`, every path from `K(0) > 0`
has `k(t) = K(t)/(A(t) L(t)) → k*`. -/
theorem proposition_2_13 (h : Technology f) {K A L Y : ℝ → ℝ} {s δ g n : ℝ} (hs : 0 < s)
    (hm : 0 < δ + g + n) (hK0 : 0 < K 0) (hK : ∀ t, 0 ≤ t → 0 ≤ K t)
    (hApos : ∀ t, 0 ≤ t → 0 < A t) (hLpos : ∀ t, 0 ≤ t → 0 < L t)
    (hKd : ∀ t, 0 ≤ t → HasDerivAt K (s * Y t - δ * K t) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (g * A t) t) (hL : ∀ t, 0 ≤ t → HasDerivAt L (n * L t) t)
    (hY : ∀ t, 0 ≤ t → Y t = A t * L t * f (K t / (A t * L t))) :
    Tendsto (fun t => K t / (A t * L t)) atTop (𝓝 (steadyCapital h s (δ + g + n))) := by
  have hm' : 0 < n + g + δ := by linarith
  have := effective_labour_convergence h (E := fun t => A t * L t) hs hm' hK0 hK
    (fun t ht => mul_pos (hApos t ht) (hLpos t ht)) hKd
    (fun t ht => harrodSolow_effectiveLabour_hasDerivAt (hA t ht) (hL t ht)) hY
  rwa [show n + g + δ = δ + g + n by ring] at this

/-- Acemoglu, Exercise 2.19, MS p. 84: prove Proposition 2.13. -/
theorem exercise_2_19 (h : Technology f) {K A L Y : ℝ → ℝ} {s δ g n : ℝ} (hs : 0 < s)
    (hm : 0 < δ + g + n) (hK0 : 0 < K 0) (hK : ∀ t, 0 ≤ t → 0 ≤ K t)
    (hApos : ∀ t, 0 ≤ t → 0 < A t) (hLpos : ∀ t, 0 ≤ t → 0 < L t)
    (hKd : ∀ t, 0 ≤ t → HasDerivAt K (s * Y t - δ * K t) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (g * A t) t) (hL : ∀ t, 0 ≤ t → HasDerivAt L (n * L t) t)
    (hY : ∀ t, 0 ≤ t → Y t = A t * L t * f (K t / (A t * L t))) :
    Tendsto (fun t => K t / (A t * L t)) atTop (𝓝 (steadyCapital h s (δ + g + n))) :=
  proposition_2_13 h hs hm hK0 hK hApos hLpos hKd hA hL hY

end HarrodSolow

end Acemoglu.Solow
