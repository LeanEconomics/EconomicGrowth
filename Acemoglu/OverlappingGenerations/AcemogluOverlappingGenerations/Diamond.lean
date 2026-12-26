/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import OverlappingGenerations.OPExercises
import LeanEconomics.OLG.Diamond

/-!
# The baseline overlapping generations model (Acemoglu §9.2, (9.1)–(9.12))

Acemoglu, *Introduction to Modern Economic Growth*, §9.2.1–9.2.4, MS pp. 348–352. Two-period
lives, population `L(t) = (1 + n)^t L(0)`, full depreciation `δ = 1`, `R = f′(k)`,
`w = f(k) − kf′(k)`. The household side and the capital-market algebra are Miao's
(`Miao.OverlappingGenerations`, Chapter 16); this module states Acemoglu's versions and proves
them from Miao's and LeanEconomics' results.

* (9.2) `equation_9_2`; (9.3) `equation_9_3` (the rental rate is `f′(k)` and, with `δ = 1`, so is
  the gross return); (9.4) `equation_9_4`.
* §9.2.2: both constraints bind and `s ≥ 0` is automatic (`equation_9_5_binding`); the Euler
  equation (9.5) is necessary (`equation_9_5`) and sufficient (`equation_9_5_sufficient`);
  saving increases with the wage (`equation_9_6`).
* Definition 9.1 (`definition_9_1_equilibrium`); the fundamental law of motion (9.8)
  (`equation_9_8`, `IsDiamondPath`, the same as Miao's `OPIsDiamondEqmDep` at `δ = 1`:
  `diamond_path_iff_miao`); steady states (9.9) (`equation_9_9`).
* CRRA (9.10)–(9.12): `ψ = 1 + β^{−1/θ}R^{−(1−θ)/θ} > 1` (`diamondPsi`,
  `diamondPsi_gt_one`); the Euler
  ratio `c₂/c₁ = (βR)^{1/θ}` (`equation_9_10_euler`); (9.11) and its unique solution
  `s = w/ψ` (`equation_9_11`, `equation_9_11_unique`); (9.12) optimality of `s = w/ψ`
  (`equation_9_12`); `s_w = 1/ψ ∈ (0, 1)` (`equation_9_12_sw`); `s_r` and its sign
  (`equation_9_12_sr`, `equation_9_12_sr_sign`), with the monotonicity in `R`
  (`equation_9_12_mono`).
-/

namespace Acemoglu.OverlappingGenerations

open Set Filter Topology Miao.OverlappingGenerations

/-! ### Demographics and factor prices -/

/-- Acemoglu, (9.2), MS p. 348: population `L(t) = (1 + n)^t L(0)`. -/
noncomputable def diamondPop (n L0 : ℝ) (t : ℕ) : ℝ := (1 + n) ^ t * L0

/-- Acemoglu, (9.2), MS p. 348: the population grows at rate `n`, `L(t + 1) = (1 + n)L(t)`,
and is positive when `L(0) > 0` and `n > −1`. -/
theorem equation_9_2 (n L0 : ℝ) (t : ℕ) :
    diamondPop n L0 (t + 1) = (1 + n) * diamondPop n L0 t ∧
      (0 < 1 + n → 0 < L0 → 0 < diamondPop n L0 t) := by
  refine ⟨by unfold diamondPop; ring, fun hn hL => ?_⟩
  unfold diamondPop; positivity

/-- Acemoglu, (9.3), MS p. 348: if capital `K` maximises the firm's profit
`Lf(K′/L) − ρK′` at the rental rate `ρ`, then `ρ = f′(k)`; with full depreciation `δ = 1` the
gross return to saving `R = 1 − δ + ρ` is `f′(k)`. -/
theorem equation_9_3 {f fp : ℝ → ℝ} {K L ρ : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hf : HasDerivAt f (fp (K / L)) (K / L))
    (hmax : ∀ K' > 0, L * f (K' / L) - ρ * K' ≤ L * f (K / L) - ρ * K) :
    ρ = fp (K / L) ∧ 1 - 1 + ρ = fp (K / L) := by
  have h := ex_16_6_rate (δ := 1) hK hL hf hmax
  exact ⟨h.1, by linarith [h.1]⟩

/-- Acemoglu, (9.4), MS p. 349: if labour `L` maximises `L′f(K/L′) − wL′`, then
`w = f(k) − kf′(k)`. -/
theorem equation_9_4 {f fp : ℝ → ℝ} {K L w : ℝ} (hL : 0 < L)
    (hf : HasDerivAt f (fp (K / L)) (K / L))
    (hmax : ∀ L' > 0, L' * f (K / L') - w * L' ≤ L * f (K / L) - w * L) :
    w = f (K / L) - K / L * fp (K / L) :=
  eq_16_14 hL hf hmax

/-! ### The household (§9.2.2) -/

/-- Acemoglu, §9.2.2, MS p. 349: with `u` strictly increasing, both budget constraints
`c₁ + s ≤ w` and `c₂ ≤ Rs` bind at an optimum, and `s ≥ 0` need not be imposed: it follows from
`c₂ ≥ 0`. -/
theorem equation_9_5_binding {u : ℝ → ℝ} {β w R c1 c2 s : ℝ} (hu : StrictMonoOn u (Ici 0))
    (hβ : 0 < β) (hR : 0 < R) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hb1 : c1 + s ≤ w)
    (hb2 : c2 ≤ R * s)
    (hopt : ∀ c1' c2' s', 0 ≤ c1' → 0 ≤ c2' → c1' + s' ≤ w → c2' ≤ R * s' →
      u c1' + β * u c2' ≤ u c1 + β * u c2) :
    0 ≤ s ∧ c1 = w - s ∧ c2 = R * s := by
  have hs : 0 ≤ s := by
    by_contra h
    push Not at h
    nlinarith
  refine ⟨hs, ?_, ?_⟩
  · by_contra h
    have hlt : c1 < w - s := lt_of_le_of_ne (by linarith) h
    have := hopt (w - s) c2 s (by linarith) hc2 (by linarith) hb2
    have := hu (mem_Ici.2 hc1) (mem_Ici.2 (by linarith)) hlt
    linarith
  · by_contra h
    have hlt : c2 < R * s := lt_of_le_of_ne hb2 h
    have := hopt c1 (R * s) s hc1 (by nlinarith) hb1 le_rfl
    have := hu (mem_Ici.2 hc2) (mem_Ici.2 (by nlinarith)) hlt
    nlinarith

/-- Acemoglu, (9.5), MS p. 349: at an interior optimum `s ∈ (0, w)` of
`u(w − s) + βu(Rs)` the Euler equation `u′(c₁) = βRu′(c₂)` holds, `c₁ = w − s`, `c₂ = Rs`
(Miao's `op_euler_necessary`). -/
theorem equation_9_5 {u up : ℝ → ℝ} {β w R s : ℝ} (hs0 : 0 < s) (hsw : s < w)
    (hmax : ∀ s' ∈ Ioo 0 w, u (w - s') + β * u (R * s') ≤ u (w - s) + β * u (R * s))
    (hy : HasDerivAt u (up (w - s)) (w - s)) (ho : HasDerivAt u (up (R * s)) (R * s)) :
    up (w - s) = β * R * up (R * s) := by
  have := op_euler_necessary hs0 hsw hmax hy ho
  rw [this]; ring

/-- Acemoglu, §9.2.2, MS p. 349: the problem is concave, so the Euler equation (9.5) is
sufficient for an optimum (Miao's `op_euler_sufficient`). -/
theorem equation_9_5_sufficient {u up : ℝ → ℝ} {β w R s : ℝ} (hu : ConcaveOn ℝ (Ioi 0) u)
    (hβ : 0 ≤ β) (hR : 0 < R) (hs0 : 0 < s) (hsw : s < w)
    (hy : HasDerivAt u (up (w - s)) (w - s)) (ho : HasDerivAt u (up (R * s)) (R * s))
    (heul : up (w - s) = β * R * up (R * s)) :
    ∀ s' ∈ Ioo 0 w, u (w - s') + β * u (R * s') ≤ u (w - s) + β * u (R * s) :=
  op_euler_sufficient hu hβ hR hs0 hsw hy ho (by rw [heul]; ring)

/-- Acemoglu, (9.6), MS p. 349: the saving function is strictly increasing in the wage: if `s`
solves (9.5) at wage `w` and `s′` at `w′ > w` (same `R`), then `s < s′`, and first-period
consumption also rises (Miao's `op_saving_wage_mono`). -/
theorem equation_9_6 {up : ℝ → ℝ} {β w w' R s s' : ℝ} (hβ : 0 < β) (hR : 0 < R)
    (hanti : StrictAntiOn up (Ioi 0)) (hww : w < w') (hs0 : 0 < s) (hsw : s < w)
    (hs0' : 0 < s') (hsw' : s' < w') (he : up (w - s) = β * R * up (R * s))
    (he' : up (w' - s') = β * R * up (R * s')) : s < s' ∧ w - s < w' - s' :=
  op_saving_wage_mono hβ hR hanti hww hs0 hsw hs0' hsw' (by rw [he]; ring) (by rw [he']; ring)

/-! ### Equilibrium (§9.2.3) -/

/-- Acemoglu, Definition 9.1, MS p. 350: a competitive equilibrium of the baseline OLG economy
with saving function `s(w, R)`: positive capital, factor prices (9.3)–(9.4) at
`k(t) = K(t)/L(t)`, consumptions `c₁(t) = w(t) − s(t)`, `c₂(t + 1) = R(t + 1)s(t)` with
`s(t) = s(w(t), R(t + 1))` ((9.5)–(9.6)), and capital accumulation (9.7)
`K(t + 1) = L(t)s(t)`. -/
def definition_9_1_equilibrium (s : ℝ → ℝ → ℝ) (f fp : ℝ → ℝ) (n L0 : ℝ)
    (K c1 c2 R w : ℕ → ℝ) : Prop :=
  ∀ t, 0 < K t ∧ R t = fp (K t / diamondPop n L0 t) ∧
    w t = f (K t / diamondPop n L0 t) - K t / diamondPop n L0 t * fp (K t / diamondPop n L0 t) ∧
    c1 t = w t - s (w t) (R (t + 1)) ∧ c2 (t + 1) = R (t + 1) * s (w t) (R (t + 1)) ∧
    K (t + 1) = diamondPop n L0 t * s (w t) (R (t + 1))

/-- Acemoglu, (9.8), MS p. 350: the law of motion `k(t + 1) = s(f(k(t)) − k(t)f′(k(t)),
f′(k(t + 1)))/(1 + n)` with positive capital. -/
def IsDiamondPath (s : ℝ → ℝ → ℝ) (f fp : ℝ → ℝ) (n : ℝ) (k : ℕ → ℝ) : Prop :=
  ∀ t, 0 < k t ∧ k (t + 1) = s (f (k t) - k t * fp (k t)) (fp (k (t + 1))) / (1 + n)

/-- The law of motion (9.8) is Miao's Diamond equilibrium with depreciation `δ = 1` and gross
population growth `g_n = 1 + n` (Miao, Exercise 16.6). -/
theorem diamond_path_iff_miao {s : ℝ → ℝ → ℝ} {f fp : ℝ → ℝ} {n : ℝ} {k : ℕ → ℝ} :
    IsDiamondPath s f fp n k ↔ OPIsDiamondEqmDep s f fp (1 + n) 1 k := by
  rw [(ex_16_6_full (s := s) (f := f) (fp := fp) (gn := 1 + n) (k := k)).1]
  rfl

/-- Acemoglu, (9.7)–(9.8), MS p. 350: dividing `K(t + 1) = L(t)s(t)` by
`L(t + 1) = (1 + n)L(t)` and substituting the factor prices, every equilibrium of Definition 9.1
has capital per worker `k = K/L` following the fundamental law of motion (9.8). -/
theorem equation_9_8 {s : ℝ → ℝ → ℝ} {f fp : ℝ → ℝ} {n L0 : ℝ} {K c1 c2 R w : ℕ → ℝ}
    (hn : 0 < 1 + n) (hL0 : 0 < L0) (h : definition_9_1_equilibrium s f fp n L0 K c1 c2 R w) :
    IsDiamondPath s f fp n (fun t => K t / diamondPop n L0 t) := by
  intro t
  obtain ⟨hK, _, hw, _, _, hKs⟩ := h t
  have hR1 := (h (t + 1)).2.1
  have hLpos : ∀ t, 0 < diamondPop n L0 t := fun t => (equation_9_2 n L0 t).2 hn hL0
  refine ⟨div_pos hK (hLpos t), ?_⟩
  have hcm := op_capital_market (K := K) (k := fun t => K t / diamondPop n L0 t)
    (N := diamondPop n L0) (s := fun t => s (w t) (R (t + 1))) (gn := 1 + n) t hKs
    (fun t => by field_simp [(hLpos t).ne']) (equation_9_2 n L0 t).1 (hLpos t).ne'
  simp only at hcm ⊢
  rw [← hw, ← hR1, ← hcm]
  field_simp

/-- Acemoglu, (9.9), MS p. 350: a steady state `k*` of (9.8) is a positive solution of
`k* = s(f(k*) − k*f′(k*), f′(k*))/(1 + n)`; equivalently the constant path is a path. -/
theorem equation_9_9 {s : ℝ → ℝ → ℝ} {f fp : ℝ → ℝ} {n kstar : ℝ} :
    IsDiamondPath s f fp n (fun _ => kstar) ↔
      0 < kstar ∧ kstar = s (f kstar - kstar * fp kstar) (fp kstar) / (1 + n) :=
  ⟨fun h => h 0, fun h _ => h⟩

/-! ### CRRA preferences (§9.2.4) -/

/-- Acemoglu, (9.12), MS p. 351: `ψ = 1 + β^{−1/θ}R^{−(1−θ)/θ}`. -/
noncomputable def diamondPsi (β θ R : ℝ) : ℝ := 1 + β ^ (-1 / θ) * R ^ (-(1 - θ) / θ)

/-- Acemoglu, (9.12), MS p. 351: CRRA saving `s = w/ψ`. -/
noncomputable def diamondSaving (β θ w R : ℝ) : ℝ := w / diamondPsi β θ R

/-- Acemoglu, (9.12), MS p. 351: `ψ > 1`. -/
theorem diamondPsi_gt_one {β θ R : ℝ} (hβ : 0 < β) (hR : 0 < R) : 1 < diamondPsi β θ R := by
  have h1 := Real.rpow_pos_of_pos hβ (-1 / θ)
  have h2 := Real.rpow_pos_of_pos hR (-(1 - θ) / θ)
  unfold diamondPsi; nlinarith

theorem diamondPsi_pos {β θ R : ℝ} (hβ : 0 < β) (hR : 0 < R) : 0 < diamondPsi β θ R :=
  lt_trans one_pos (diamondPsi_gt_one hβ hR)

/-- The CRRA saving is Miao's `opCRRASaving` (exponent `1 − 1/θ = −(1 − θ)/θ`). -/
theorem diamondSaving_eq_miao {β θ w R : ℝ} (hθ : θ ≠ 0) :
    diamondSaving β θ w R = opCRRASaving β θ w R := by
  unfold diamondSaving diamondPsi opCRRASaving
  rw [show -(1 - θ) / θ = 1 - 1 / θ by field_simp; ring]

/-- The CRRA saving is LeanEconomics' saving share times the wage. -/
theorem diamondSaving_eq_saveShare (β θ w R : ℝ) :
    diamondSaving β θ w R = LeanEconomics.saveShare θ β R * w := by
  unfold diamondSaving diamondPsi LeanEconomics.saveShare
  rw [show -(1 - θ) / θ = (θ - 1) / θ by ring, div_eq_inv_mul]

/-- Acemoglu, (9.11)–(9.12), MS p. 351: `s = w/ψ` lies in `(0, w)` and solves
`s^{−θ}βR^{1−θ} = (w − s)^{−θ}`. -/
theorem equation_9_11 {β θ w R : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hw : 0 < w) (hR : 0 < R) :
    0 < diamondSaving β θ w R ∧ diamondSaving β θ w R < w ∧
      diamondSaving β θ w R ^ (-θ) * β * R ^ (1 - θ) = (w - diamondSaving β θ w R) ^ (-θ) := by
  rw [diamondSaving_eq_miao hθ.ne']
  obtain ⟨h0, h1, h2⟩ := ex_16_3_euler hβ hθ hw hR
  refine ⟨h0, h1, ?_⟩
  rw [h2, Real.mul_rpow hR.le h0.le, Real.rpow_sub hR, Real.rpow_one, Real.rpow_neg hR.le]
  field_simp

/-- Acemoglu, (9.11), MS p. 351: `s = w/ψ` is the only solution of (9.11) in `(0, w)` (Miao's
`op_saving_unique`, `u′(c) = c^{−θ}` strictly decreasing). -/
theorem equation_9_11_unique {β θ w R s : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hw : 0 < w)
    (hR : 0 < R) (hs0 : 0 < s) (hsw : s < w)
    (he : s ^ (-θ) * β * R ^ (1 - θ) = (w - s) ^ (-θ)) : s = diamondSaving β θ w R := by
  obtain ⟨h0, h1, h2⟩ := equation_9_11 hβ hθ hw hR
  have hanti : StrictAntiOn (fun c : ℝ => c ^ (-θ)) (Ioi 0) := fun a ha b _ hab =>
    Real.rpow_lt_rpow_of_neg ha hab (by linarith)
  have hconv : ∀ x, 0 < x → x ^ (-θ) * β * R ^ (1 - θ) = β * (R * x) ^ (-θ) * R := by
    intro x hx
    rw [Real.mul_rpow hR.le hx.le, Real.rpow_sub hR, Real.rpow_one, Real.rpow_neg hR.le]
    field_simp
  exact op_saving_unique (up := fun c => c ^ (-θ)) hβ hR hanti hs0 hsw h0 h1
    (by rw [← hconv s hs0, he]) (by rw [← hconv _ h0, h2])

/-- Acemoglu, (9.10)–(9.12), MS pp. 350–351: for `θ ≠ 1`, `s = w/ψ` maximises the CRRA
lifetime utility `(c₁^{1−θ} − 1)/(1 − θ) + β(c₂^{1−θ} − 1)/(1 − θ)` with `c₁ = w − s`,
`c₂ = Rs` over `s ∈ (0, w)` (Miao's `ex_16_3_optimal`; the constants `−1` do not matter). -/
theorem equation_9_12 {β θ w R : ℝ} (hβ : 0 < β) (hθ0 : 0 < θ) (hθ : θ ≠ 1) (hw : 0 < w)
    (hR : 0 < R) : ∀ s ∈ Ioo 0 w,
      ((w - s) ^ (1 - θ) - 1) / (1 - θ) + β * (((R * s) ^ (1 - θ) - 1) / (1 - θ)) ≤
        ((w - diamondSaving β θ w R) ^ (1 - θ) - 1) / (1 - θ) +
          β * (((R * diamondSaving β θ w R) ^ (1 - θ) - 1) / (1 - θ)) := by
  intro s hs
  have h := ex_16_3_optimal hβ hθ0 hθ hw hR s hs
  rw [← diamondSaving_eq_miao hθ0.ne'] at h
  simp only [sub_div]
  linarith

/-- Acemoglu, §9.2.4, MS p. 351: at the CRRA optimum the Euler equation reads
`c₂/c₁ = (βR)^{1/θ}` with `c₁ = w − s`, `c₂ = Rs`. -/
theorem equation_9_10_euler {β θ w R : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hw : 0 < w)
    (hR : 0 < R) :
    R * diamondSaving β θ w R / (w - diamondSaving β θ w R) = (β * R) ^ (1 / θ) := by
  have hψ := diamondPsi_gt_one (θ := θ) hβ hR
  have hB := Real.rpow_pos_of_pos hβ (-1 / θ)
  have hRe := Real.rpow_pos_of_pos hR (-(1 - θ) / θ)
  have hw1 : w - diamondSaving β θ w R = w * (diamondPsi β θ R - 1) / diamondPsi β θ R := by
    unfold diamondSaving; field_simp
  have hψ1 : diamondPsi β θ R - 1 = β ^ (-1 / θ) * R ^ (-(1 - θ) / θ) := by unfold diamondPsi; ring
  have key : R * diamondSaving β θ w R / (w * (diamondPsi β θ R - 1) / diamondPsi β θ R) =
      R / (diamondPsi β θ R - 1) := by
    unfold diamondSaving
    have : diamondPsi β θ R - 1 ≠ 0 := by linarith
    field_simp
  rw [hw1, key, hψ1, eq_comm, eq_div_iff (by positivity), Real.mul_rpow hβ.le hR.le]
  have e1 : β ^ (1 / θ) * β ^ (-1 / θ) = 1 := by
    rw [← Real.rpow_add hβ]; rw [show 1 / θ + -1 / θ = 0 by ring, Real.rpow_zero]
  have e2 : R ^ (1 / θ) * R ^ (-(1 - θ) / θ) = R := by
    rw [← Real.rpow_add hR, show 1 / θ + -(1 - θ) / θ = 1 by field_simp; ring, Real.rpow_one]
  calc β ^ (1 / θ) * R ^ (1 / θ) * (β ^ (-1 / θ) * R ^ (-(1 - θ) / θ))
      = (β ^ (1 / θ) * β ^ (-1 / θ)) * (R ^ (1 / θ) * R ^ (-(1 - θ) / θ)) := by ring
    _ = R := by rw [e1, e2, one_mul]

/-- Acemoglu, MS p. 352: `s_w = ∂s/∂w = 1/ψ ∈ (0, 1)`; `1/ψ` is LeanEconomics' saving share. -/
theorem equation_9_12_sw {β θ w R : ℝ} (hβ : 0 < β) (hR : 0 < R) :
    HasDerivAt (fun w => diamondSaving β θ w R) (1 / diamondPsi β θ R) w ∧
      1 / diamondPsi β θ R = LeanEconomics.saveShare θ β R ∧
      0 < 1 / diamondPsi β θ R ∧ 1 / diamondPsi β θ R < 1 := by
  have hs : 1 / diamondPsi β θ R = LeanEconomics.saveShare θ β R := by
    have := diamondSaving_eq_saveShare β θ 1 R
    unfold diamondSaving at this
    rw [this, mul_one]
  refine ⟨?_, hs, ?_, ?_⟩
  · unfold diamondSaving
    have := (hasDerivAt_id w).div_const (diamondPsi β θ R)
    simpa using this
  · rw [hs]; exact LeanEconomics.saveShare_pos hβ hR
  · rw [hs]; exact LeanEconomics.saveShare_lt_one hβ hR

/-- Acemoglu, MS p. 352: `s_r = ∂s/∂R = ((1 − θ)/θ)(βR)^{−1/θ}s/ψ`. -/
theorem equation_9_12_sr {β θ w R : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hR : 0 < R) :
    HasDerivAt (fun R => diamondSaving β θ w R)
      ((1 - θ) / θ * (β * R) ^ (-1 / θ) * (diamondSaving β θ w R / diamondPsi β θ R)) R := by
  have hψ := diamondPsi_pos (θ := θ) hβ hR
  have hd : HasDerivAt (fun R => diamondPsi β θ R)
      (β ^ (-1 / θ) * (-(1 - θ) / θ * R ^ (-(1 - θ) / θ - 1))) R := by
    unfold diamondPsi
    exact ((Real.hasDerivAt_rpow_const (Or.inl hR.ne')).const_mul _).const_add 1
  have h := (hasDerivAt_const R w).div hd hψ.ne'
  unfold diamondSaving
  convert h using 1
  rw [show -(1 - θ) / θ - 1 = -1 / θ by field_simp; ring, Real.mul_rpow hβ.le hR.le]
  field_simp
  ring

/-- Acemoglu, MS p. 352: `s_r > 0` if `θ < 1`, `s_r < 0` if `θ > 1`, `s_r = 0` if `θ = 1`
(income and substitution effects). -/
theorem equation_9_12_sr_sign {β θ w R : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hw : 0 < w)
    (hR : 0 < R) :
    (θ < 1 → 0 < (1 - θ) / θ * (β * R) ^ (-1 / θ) * (diamondSaving β θ w R / diamondPsi β θ R)) ∧
      (1 < θ → (1 - θ) / θ * (β * R) ^ (-1 / θ) * (diamondSaving β θ w R / diamondPsi β θ R) < 0) ∧
      (θ = 1 →
        (1 - θ) / θ * (β * R) ^ (-1 / θ) * (diamondSaving β θ w R / diamondPsi β θ R) = 0) := by
  have hψ := diamondPsi_pos (θ := θ) hβ hR
  have hb := Real.rpow_pos_of_pos (mul_pos hβ hR) (-1 / θ)
  have hs : 0 < diamondSaving β θ w R / diamondPsi β θ R := by unfold diamondSaving; positivity
  refine ⟨fun h => ?_, fun h => ?_, fun h => by subst h; ring⟩
  · have : 0 < (1 - θ) / θ := div_pos (by linarith) hθ
    positivity
  · have : (1 - θ) / θ < 0 := div_neg_of_neg_of_pos (by linarith) hθ
    have := mul_pos hb hs
    nlinarith

/-- Acemoglu, MS p. 352: saving rises with `R` for `θ < 1`, falls for `θ > 1` and does not
depend on `R` for `θ = 1` (Miao's `ex_16_3_mono_lt`, `ex_16_3_anti_gt`, `ex_16_3_gamma_one`). -/
theorem equation_9_12_mono {β θ w : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hw : 0 < w) :
    (θ < 1 → StrictMonoOn (fun R => diamondSaving β θ w R) (Ioi 0)) ∧
      (1 < θ → StrictAntiOn (fun R => diamondSaving β θ w R) (Ioi 0)) ∧
      (θ = 1 → ∀ R, diamondSaving β θ w R = β * w / (1 + β)) := by
  have he : (fun R => diamondSaving β θ w R) = opCRRASaving β θ w := by
    funext R; exact diamondSaving_eq_miao hθ.ne'
  refine ⟨fun h => he ▸ ex_16_3_mono_lt hβ hθ h hw, fun h => he ▸ ex_16_3_anti_gt hβ h hw,
    fun h R => ?_⟩
  subst h
  rw [diamondSaving_eq_miao one_ne_zero]
  exact (ex_16_3_gamma_one hβ).1

end Acemoglu.OverlappingGenerations
