/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOverlappingGenerations.Diamond
import DiscreteTime.SolowSwanDynamics

/-!
# The canonical overlapping generations model (Acemoglu §9.3)

Acemoglu, *Introduction to Modern Economic Growth*, §9.3, MS pp. 353–355, and Exercise 9.6
(MS pp. 377–378). Log utility `log c₁ + β log c₂`, `f(k) = k^α`, `δ = 1`.

* (9.18)–(9.19): saving `s = βw/(1 + β)`, optimal at every `R` (`equation_9_19`, from Miao's
  `op_log_saving`); it is the CRRA saving at `θ = 1` (`equation_9_19_crra`).
* The law `k(t + 1) = β(1 − α)k(t)^α/((1 + n)(1 + β))` (`diamond_canonical_law`), the steady state
  (9.20) (`equation_9_20`) and **Proposition 9.5** (`proposition_9_5`): unique steady state,
  `k(t) ↑ k*` from below and `k(t) ↓ k*` from above, by the discrete Solow–Swan dynamics of
  `DiscreteTime.SolowSwanDynamics` (the canonical model is the discrete Solow model with
  saving `β(1 − α)/(1 + β)`, `δ = 1`, `γ = 1 + n`: `diamond_canonical_isSolowPath`).
* Non-vacuity: canonical paths exist from every `k(0) > 0` (`diamond_canonical_path_exists`) and
  the canonical steady state is an equilibrium of Definition 9.1 (`definition_9_1_nonvacuous`).
* **Exercise 9.6** (Hicks-neutral `A(t)`, `A(t + 1) = (1 + g)A(t)`): with
  `k̂ = K/(A^{1/(1−α)}L)` the law is `k̂(t + 1) = ck̂(t)^α`,
  `c = β(1 − α)/((1 + β)(1 + n)(1 + g)^{1/(1−α)})` (`exercise_9_6_law`); the steady state is
  globally stable (`exercise_9_6_stable`); along it `K/L` grows by the factor
  `(1 + g)^{1/(1−α)}` (`exercise_9_6_bgp`); `k̂*` falls with `g` (`exercise_9_6_g`) and rises
  with `β` (`exercise_9_6_beta`); equilibria exist (`exercise_9_6_nonvacuous`).

Departure: in Exercise 9.6 the technology is Hicks-neutral, so `K/(AL)` is not stationary
(its law depends on `A(t)`); the stationary variable is `K/(A^{1/(1−α)}L)`.
-/

namespace Acemoglu.OverlappingGenerations

open Set Filter Topology Miao.OverlappingGenerations

/-- Acemoglu, (9.18)–(9.19), MS p. 353: with `U = log c₁ + β log c₂`, `c₁ = w − s`, `c₂ = Rs`,
the saving `s = βw/(1 + β)` (Miao's `opLogSaving` with no old-age income) gives
`c₁ = w/(1 + β)`, `c₂ = βRw/(1 + β)` (so `c₂/c₁ = βR`) and maximises lifetime utility over
every `s` with positive consumptions, for every `R > 0`. -/
theorem equation_9_19 {β w R : ℝ} (hβ : 0 < β) (hw : 0 < w) (hR : 0 < R) :
    opLogSaving β w 0 R = β * w / (1 + β) ∧ w - β * w / (1 + β) = w / (1 + β) ∧
      R * (β * w / (1 + β)) = β * R * (w / (1 + β)) ∧
      ∀ s, 0 < w - s → 0 < R * s →
        Real.log (w - s) + β * Real.log (R * s) ≤
          Real.log (w - β * w / (1 + β)) + β * Real.log (R * (β * w / (1 + β))) := by
  have he : opLogSaving β w 0 R = β * w / (1 + β) := by unfold opLogSaving; ring
  have h := op_log_saving (y1 := w) (y2 := 0) hβ hR (by simpa using hw)
  rw [he] at h
  refine ⟨he, by field_simp; ring, by ring, fun s h1 h2 => ?_⟩
  have := h.2.2 s h1 (by simpa using h2)
  simpa using this

/-- The canonical saving is the CRRA saving (9.12) at `θ = 1`. -/
theorem equation_9_19_crra (β w R : ℝ) (hβ : 0 < β) :
    diamondSaving β 1 w R = β * w / (1 + β) := by
  rw [diamondSaving_eq_miao one_ne_zero]; exact (ex_16_3_gamma_one hβ).1

/-- Acemoglu, MS p. 354: the canonical law of motion
`k(t + 1) = β(1 − α)k(t)^α/((1 + n)(1 + β))` (Miao's `ex_16_6_log`). -/
theorem diamond_canonical_law {β α n : ℝ} {k : ℕ → ℝ} :
    IsDiamondPath (fun w _ => β * w / (1 + β)) (opCD 1 α) (opCDfp 1 α) n k ↔
      ∀ t, 0 < k t ∧ k (t + 1) = β * (1 - α) / ((1 + n) * (1 + β)) * k t ^ α := by
  have he : (fun w (_ : ℝ) => β * w / (1 + β)) = fun w R => opLogSaving β w 0 R := by
    funext w R; unfold opLogSaving; ring
  rw [he, diamond_path_iff_miao, ex_16_6_log]
  refine forall_congr' fun t => and_congr_right fun _ => ?_
  rw [mul_comm (1 + n)]

/-- Acemoglu, (9.20), MS p. 354: the unique positive steady state of the canonical model is
`k* = [β(1 − α)/((1 + n)(1 + β))]^{1/(1−α)}` (Miao's `op_cd_steady_iff`). -/
theorem equation_9_20 {β α n k : ℝ} (hβ : 0 < β) (hα1 : α < 1) (hn : 0 < 1 + n) (hk : 0 < k) :
    k = β * (1 - α) / ((1 + n) * (1 + β)) * k ^ α ↔
      k = (β * (1 - α) / ((1 + n) * (1 + β))) ^ (1 - α)⁻¹ :=
  op_cd_steady_iff (by have : 0 < 1 - α := by linarith
                       positivity) hα1 hk

/-- The canonical model is the discrete Solow–Swan model with saving `b = β(1 − α)/(1 + β)`,
depreciation 1 and gross growth `1 + n`. -/
theorem diamond_canonical_isSolowPath {β α n : ℝ} {k : ℕ → ℝ} (hβ : 0 < β) (hn : 0 < 1 + n)
    (h : ∀ t, 0 < k t ∧ k (t + 1) = β * (1 - α) / ((1 + n) * (1 + β)) * k t ^ α) :
    Solow1956.DiscreteTime.IsPath (fun k => k ^ α) (β * (1 - α) / (1 + β)) 1 (1 + n) k := by
  refine ⟨(h 0).1, fun t => ?_⟩
  rw [(h t).2]
  unfold Solow1956.DiscreteTime.next
  have := hn.ne'
  have : 1 + β ≠ 0 := by linarith
  field_simp
  ring

/-- Acemoglu, Proposition 9.5, MS p. 355: in the canonical model there is a unique steady
state `k*` given by (9.20); from `k(0) ∈ (0, k*)` the equilibrium path increases strictly to
`k*` (`k(t) ↑ k*`), from `k(0) > k*` it decreases strictly to `k*` (`k(t) ↓ k*`). -/
theorem proposition_9_5 {β α n : ℝ} (hβ : 0 < β) (hα0 : 0 < α) (hα1 : α < 1)
    (hn : 0 < 1 + n) :
    (∃! k, 0 < k ∧ k = β * (1 - α) / ((1 + n) * (1 + β)) * k ^ α) ∧
      ∀ k : ℕ → ℝ, IsDiamondPath (fun w _ => β * w / (1 + β)) (opCD 1 α) (opCDfp 1 α) n k →
        Tendsto k atTop (𝓝 ((β * (1 - α) / ((1 + n) * (1 + β))) ^ (1 - α)⁻¹)) ∧
        (k 0 < (β * (1 - α) / ((1 + n) * (1 + β))) ^ (1 - α)⁻¹ → StrictMono k ∧
          ∀ t, k t < (β * (1 - α) / ((1 + n) * (1 + β))) ^ (1 - α)⁻¹) ∧
        ((β * (1 - α) / ((1 + n) * (1 + β))) ^ (1 - α)⁻¹ < k 0 → StrictAnti k ∧
          ∀ t, (β * (1 - α) / ((1 + n) * (1 + β))) ^ (1 - α)⁻¹ < k t) := by
  have h1α : 0 < 1 - α := by linarith
  set c := β * (1 - α) / ((1 + n) * (1 + β)) with hc
  have hc0 : 0 < c := by positivity
  have hb : 0 < β * (1 - α) / (1 + β) := by positivity
  have P : Solow1956.DiscreteTime.Params (β * (1 - α) / (1 + β)) 1 (1 + n) :=
    ⟨hb, le_rfl, hn, by linarith⟩
  have hss : Solow1956.SolowSwan.CobbDouglas.steadyState (β * (1 - α) / (1 + β))
      (1 + n - 1 + 1) α = c ^ (1 - α)⁻¹ := by
    unfold Solow1956.SolowSwan.CobbDouglas.steadyState
    congr 1
    rw [show (1 + n - 1 + 1 : ℝ) = 1 + n by ring, hc, div_div, mul_comm (1 + β)]
  refine ⟨⟨c ^ (1 - α)⁻¹, ⟨Real.rpow_pos_of_pos hc0 _, (equation_9_20 hβ hα1 hn
    (Real.rpow_pos_of_pos hc0 _)).2 rfl⟩, fun k ⟨hk, hkv⟩ =>
      (equation_9_20 hβ hα1 hn hk).1 hkv⟩, fun k hk => ?_⟩
  have hS := diamond_canonical_isSolowPath hβ hn (diamond_canonical_law.1 hk)
  have hlim := Solow1956.DiscreteTime.CobbDouglas.tendsto_of_isPath hα0 hα1 P hS
  rw [hss] at hlim
  refine ⟨hlim, fun h0 => ?_, fun h0 => ?_⟩
  · have hm := Solow1956.DiscreteTime.CobbDouglas.path_strictMono_of_lt hα0 hα1 P hS
      (by rw [hss]; exact h0)
    exact ⟨hm, fun t => lt_of_lt_of_le (hm (Nat.lt_succ_self t))
      (hm.monotone.ge_of_tendsto hlim (t + 1))⟩
  · have hm := Solow1956.DiscreteTime.CobbDouglas.path_strictAnti_of_gt hα0 hα1 P hS
      (by rw [hss]; exact h0)
    exact ⟨hm, fun t => lt_of_le_of_lt (hm.antitone.le_of_tendsto hlim (t + 1))
      (hm (Nat.lt_succ_self t))⟩

/-- Non-vacuity of the canonical law: every `k(0) > 0` starts an equilibrium path of (9.8)
with log saving and `f = k^α`. -/
theorem diamond_canonical_path_exists {β α n k0 : ℝ} (hβ : 0 < β) (hα1 : α < 1) (hn : 0 < 1 + n)
    (hk0 : 0 < k0) :
    ∃ k : ℕ → ℝ, k 0 = k0 ∧
      IsDiamondPath (fun w _ => β * w / (1 + β)) (opCD 1 α) (opCDfp 1 α) n k := by
  set c := β * (1 - α) / ((1 + n) * (1 + β)) with hc
  have hc0 : 0 < c := by have : 0 < 1 - α := by linarith
                         positivity
  set G : ℝ → ℝ := fun x => c * x ^ α
  set k : ℕ → ℝ := fun t => G^[t] k0 with hk
  have hks : ∀ t, k (t + 1) = c * k t ^ α := fun t => by
    simp only [hk]; rw [Function.iterate_succ_apply']
  have hpos : ∀ t, 0 < k t := by
    intro t
    induction t with
    | zero => exact hk0
    | succ t ih => rw [hks]; exact mul_pos hc0 (Real.rpow_pos_of_pos ih _)
  exact ⟨k, rfl, diamond_canonical_law.2 fun t => ⟨hpos t, hks t⟩⟩

/-- Non-vacuity of Definition 9.1: the canonical economy at its steady state `k*`, with
`K(t) = k*L(t)`, `R = f′(k*)`, `w = f(k*) − k*f′(k*)`, `c₁ = w − s`, `c₂ = Rs`, is a
competitive equilibrium in the sense of `definition_9_1_equilibrium`. -/
theorem definition_9_1_nonvacuous {β α n L0 : ℝ} (hβ : 0 < β) (hα1 : α < 1) (hn : 0 < 1 + n)
    (hL0 : 0 < L0) :
    ∃ K c1 c2 R w : ℕ → ℝ, definition_9_1_equilibrium (fun w _ => β * w / (1 + β))
      (opCD 1 α) (opCDfp 1 α) n L0 K c1 c2 R w := by
  set ks := (β * (1 - α) / ((1 + n) * (1 + β))) ^ (1 - α)⁻¹ with hks
  have hc0 : 0 < β * (1 - α) / ((1 + n) * (1 + β)) := by
    have : 0 < 1 - α := by linarith
    positivity
  have hks0 : 0 < ks := Real.rpow_pos_of_pos hc0 _
  have hss := (equation_9_20 hβ hα1 hn hks0).2 rfl
  set wv := opCD 1 α ks - ks * opCDfp 1 α ks
  set sv := β * wv / (1 + β)
  have hL : ∀ t, 0 < diamondPop n L0 t := fun t => (equation_9_2 n L0 t).2 hn hL0
  have hk : ∀ t, ks * diamondPop n L0 t / diamondPop n L0 t = ks := fun t => by
    field_simp [(hL t).ne']
  refine ⟨fun t => ks * diamondPop n L0 t, fun _ => wv - sv, fun _ => opCDfp 1 α ks * sv,
    fun _ => opCDfp 1 α ks, fun _ => wv, fun t => ⟨mul_pos hks0 (hL t), by simp only [hk],
    by simp only [hk]; rfl, rfl, rfl, ?_⟩⟩
  have hw : wv = (1 - α) * 1 * ks ^ α := op_cd_wage hks0
  have h1 := (equation_9_2 n L0 t).1
  simp only
  rw [h1]
  have : ks * (1 + n) = sv := by
    simp only [sv, hw]
    nth_rewrite 1 [hss]
    field_simp
  have e : β * wv / (1 + β) = sv := rfl
  rw [e, ← this]; ring

/-! ### Exercise 9.6: technological progress -/

/-- Acemoglu, Exercise 9.6 (1), MS p. 377: a competitive equilibrium with log utility,
`Y = AK^αL^{1−α}`, `A(t + 1) = (1 + g)A(t)`, `L(t + 1) = (1 + n)L(t)`: wages
`w = (1 − α)A(K/L)^α`, saving `βw/(1 + β)` and `K(t + 1) = L(t)s(t)`. -/
def exercise_9_6_equilibrium (β α n g : ℝ) (A L K w : ℕ → ℝ) : Prop :=
  ∀ t, 0 < K t ∧ 0 < A t ∧ 0 < L t ∧ A (t + 1) = (1 + g) * A t ∧ L (t + 1) = (1 + n) * L t ∧
    w t = (1 - α) * A t * (K t / L t) ^ α ∧ K (t + 1) = L t * (β * w t / (1 + β))

/-- The constant of the normalised law, `β(1 − α)/((1 + β)(1 + n)(1 + g)^{1/(1−α)})`. -/
noncomputable def diamondEx96Const (β α n g : ℝ) : ℝ :=
  β * (1 - α) / ((1 + β) * (1 + n) * (1 + g) ^ (1 - α)⁻¹)

/-- Acemoglu, Exercise 9.6 (1)–(2): capital per efficiency unit `k̂ = K/(A^{1/(1−α)}L)` follows
`k̂(t + 1) = ck̂(t)^α` with `c = diamondEx96Const`. -/
theorem exercise_9_6_law {β α n g : ℝ} {A L K w : ℕ → ℝ} (hα1 : α < 1) (hβ : 0 < β)
    (hn : 0 < 1 + n) (hg : 0 < 1 + g) (h : exercise_9_6_equilibrium β α n g A L K w) (t : ℕ) :
    K (t + 1) / (A (t + 1) ^ (1 - α)⁻¹ * L (t + 1)) =
      diamondEx96Const β α n g * (K t / (A t ^ (1 - α)⁻¹ * L t)) ^ α := by
  obtain ⟨hK, hA, hL, hA1, hL1, hw, hK1⟩ := h t
  have h1α : (1 - α) ≠ 0 := by linarith
  set a := A t ^ (1 - α)⁻¹ with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hA _
  have hAa : A t = a ^ (1 - α) := by rw [ha, Real.rpow_inv_rpow hA.le h1α]
  have hG := Real.rpow_pos_of_pos hg (1 - α)⁻¹
  have hA1' : A (t + 1) ^ (1 - α)⁻¹ = (1 + g) ^ (1 - α)⁻¹ * a := by
    rw [hA1, Real.mul_rpow hg.le hA.le]
  have hsub : a ^ (1 - α) = a / a ^ α := by rw [Real.rpow_sub ha0, Real.rpow_one]
  have haα := Real.rpow_pos_of_pos ha0 α
  have hKα := Real.rpow_pos_of_pos hK α
  have hLα := Real.rpow_pos_of_pos hL α
  rw [hA1', hL1, hK1, hw, hAa, hsub, Real.div_rpow hK.le hL.le,
    Real.div_rpow hK.le (mul_pos ha0 hL).le, Real.mul_rpow ha0.le hL.le]
  unfold diamondEx96Const
  field_simp

/-- The capital path of Exercise 9.6 from `K(0)`, with `A(t) = (1 + g)^t`, `L(t) = (1 + n)^t`. -/
noncomputable def diamondEx96K (β α n g K0 : ℝ) : ℕ → ℝ
  | 0 => K0
  | t + 1 => (1 + n) ^ t * (β * ((1 - α) * (1 + g) ^ t *
      (diamondEx96K β α n g K0 t / (1 + n) ^ t) ^ α) / (1 + β))

/-- Non-vacuity of `exercise_9_6_equilibrium`: from any `K(0) > 0` the recursion gives an
equilibrium. -/
theorem exercise_9_6_nonvacuous {β α n g K0 : ℝ} (hβ : 0 < β) (hα1 : α < 1) (hn : 0 < 1 + n)
    (hg : 0 < 1 + g) (hK0 : 0 < K0) :
    exercise_9_6_equilibrium β α n g (fun t => (1 + g) ^ t) (fun t => (1 + n) ^ t)
      (diamondEx96K β α n g K0)
      (fun t => (1 - α) * (1 + g) ^ t * (diamondEx96K β α n g K0 t / (1 + n) ^ t) ^ α) := by
  have h1α : 0 < 1 - α := by linarith
  have hpos : ∀ t, 0 < diamondEx96K β α n g K0 t := by
    intro t
    induction t with
    | zero => exact hK0
    | succ t ih =>
      simp only [diamondEx96K]
      have := Real.rpow_pos_of_pos (div_pos ih (pow_pos hn t)) α
      have := pow_pos hg t
      have := pow_pos hn t
      positivity
  intro t
  exact ⟨hpos t, pow_pos hg t, pow_pos hn t, pow_succ' _ _, pow_succ' _ _, rfl, rfl⟩

/-- Acemoglu, Exercise 9.6 (2): the steady state `k̂* = c^{1/(1−α)}` is globally stable. -/
theorem exercise_9_6_stable {β α n g : ℝ} {A L K w : ℕ → ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hn : 0 < 1 + n) (hg : 0 < 1 + g)
    (h : exercise_9_6_equilibrium β α n g A L K w) :
    Tendsto (fun t => K t / (A t ^ (1 - α)⁻¹ * L t)) atTop
      (𝓝 (opKstarCD (diamondEx96Const β α n g) α)) := by
  have hc : 0 < diamondEx96Const β α n g := by
    unfold diamondEx96Const
    have := Real.rpow_pos_of_pos hg (1 - α)⁻¹
    have : 0 < 1 - α := by linarith
    positivity
  obtain ⟨hK, hA, hL, -⟩ := h 0
  exact (op_cd_converge hc hα0 hα1 (by have := Real.rpow_pos_of_pos hA (1 - α)⁻¹; positivity)
    (exercise_9_6_law hα1 hβ hn hg h)).2

/-- Acemoglu, Exercise 9.6 (1)–(2): on the steady state (`k̂` constant) capital per worker
grows by the factor `(1 + g)^{1/(1−α)}` each period. -/
theorem exercise_9_6_bgp {β α n g kh : ℝ} {A L K w : ℕ → ℝ} (hg : 0 < 1 + g)
    (h : exercise_9_6_equilibrium β α n g A L K w)
    (hss : ∀ t, K t / (A t ^ (1 - α)⁻¹ * L t) = kh) (t : ℕ) :
    K (t + 1) / L (t + 1) = (1 + g) ^ (1 - α)⁻¹ * (K t / L t) := by
  obtain ⟨_, hA, hL, hA1, _⟩ := h t
  obtain ⟨_, _, hL', _⟩ := h (t + 1)
  have e1 := hss t
  have e2 := hss (t + 1)
  have ha := Real.rpow_pos_of_pos hA (1 - α)⁻¹
  rw [hA1, Real.mul_rpow hg.le hA.le] at e2
  have hG := Real.rpow_pos_of_pos hg (1 - α)⁻¹
  rw [div_eq_iff (by positivity)] at e1 e2
  rw [e2, e1]
  field_simp

/-- Acemoglu, Exercise 9.6 (3): a higher `g` lowers the steady-state capital per efficiency
unit `k̂*` (while raising the growth rate of `K/L`, `exercise_9_6_bgp`). -/
theorem exercise_9_6_g {β α n g g' : ℝ} (hβ : 0 < β) (hα1 : α < 1) (hn : 0 < 1 + n)
    (hg : 0 < 1 + g) (hgg : g < g') :
    opKstarCD (diamondEx96Const β α n g') α < opKstarCD (diamondEx96Const β α n g) α := by
  have h1α : 0 < 1 - α := by linarith
  have hp : 0 < (1 - α)⁻¹ := inv_pos.2 h1α
  have hG := Real.rpow_pos_of_pos hg (1 - α)⁻¹
  have hG' : (1 + g) ^ (1 - α)⁻¹ < (1 + g') ^ (1 - α)⁻¹ :=
    Real.rpow_lt_rpow hg.le (by linarith) hp
  have hc : diamondEx96Const β α n g' < diamondEx96Const β α n g := by
    unfold diamondEx96Const
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    exact mul_lt_mul_of_pos_left hG' (by positivity)
  have hc0 : 0 < diamondEx96Const β α n g' := by
    unfold diamondEx96Const
    have := Real.rpow_pos_of_pos (show (0 : ℝ) < 1 + g' by linarith) (1 - α)⁻¹
    positivity
  exact Real.rpow_lt_rpow hc0.le hc hp

/-- Acemoglu, Exercise 9.6 (4): a higher `β` (more patience, a higher saving rate
`β/(1 + β)`) raises `k̂*`. -/
theorem exercise_9_6_beta {β β' α n g : ℝ} (hβ : 0 < β) (hα1 : α < 1) (hn : 0 < 1 + n)
    (hg : 0 < 1 + g) (hββ : β < β') :
    opKstarCD (diamondEx96Const β α n g) α < opKstarCD (diamondEx96Const β' α n g) α := by
  have h1α : 0 < 1 - α := by linarith
  have hp : 0 < (1 - α)⁻¹ := inv_pos.2 h1α
  have hG := Real.rpow_pos_of_pos hg (1 - α)⁻¹
  have hc : diamondEx96Const β α n g < diamondEx96Const β' α n g := by
    unfold diamondEx96Const
    rw [div_lt_div_iff₀ (mul_pos (mul_pos (by linarith) hn) hG)
      (mul_pos (mul_pos (by linarith) hn) hG)]
    have : 0 < (1 - α) * (1 + n) * (1 + g) ^ (1 - α)⁻¹ := mul_pos (mul_pos h1α hn) hG
    nlinarith [mul_pos this (by linarith : 0 < β' - β)]
  have hc0 : 0 < diamondEx96Const β α n g := by
    unfold diamondEx96Const
    exact div_pos (by positivity) (mul_pos (mul_pos (by linarith) hn) hG)
  exact Real.rpow_lt_rpow hc0.le hc hp

end Acemoglu.OverlappingGenerations
