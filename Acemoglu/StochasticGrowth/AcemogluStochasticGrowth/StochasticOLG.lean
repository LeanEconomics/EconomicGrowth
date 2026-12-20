/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The overlapping generations model with uncertainty (Acemoglu §17.5)

Acemoglu, *Introduction to Modern Economic Growth*, §17.5, MS pp. 667–669. Two-period lives,
`U = log c₁(t) + β log c₂(t+1)` (17.28), population growth `n` (17.29), per-capita output
`y = zk^α` with a stochastic `z`, full depreciation.

* (17.30) (`equation_17_30`): `R(k, z) = αzk^{α−1}` is the marginal product of capital and
  `w(k, z) = (1 − α)zk^α = zk^α − kR(k, z)`.
* (17.31) (`equation_17_31`, `stochOLG_saving_unique`): with log utility the young save
  `s = βw/(1 + β)` whatever the distribution of next period's return `R(t+1)` (any finite
  distribution of positive returns): saving is "myopic".
* The Euler equation holds ex post, `c₂(t+1)/c₁(t) = βR(t+1)` (`stochOLG_euler`); the printed
  `βR(k, z)` with the current state is false (`stochOLG_euler_printed_false`).
* (17.32) (`equation_17_32`, `stochOLG_capital_per_worker`): `k(t+1) = s/(1 + n) =
  β(1 − α)zk^α/((1 + n)(1 + β))`.
* (17.33) (`equation_17_33`): for constant `z = z̄` the unique positive steady state is
  `k* = [β(1 − α)z̄/((1 + n)(1 + β))]^{1/(1−α)}`.
* The stochastic correspondence (Figure 17.1): `π(k, z)` is increasing in `k` and `z`, lies
  between the `z_min` and `z_max` curves (`stochOLG_corr_between`), above the 45° line below the
  steady state of each curve and below it above (`stochOLG_above_diagonal`,
  `stochOLG_below_diagonal`), and maps `[k*(z_min), k*(z_max)]` into itself
  (`stochOLG_invariant_interval`).
-/

namespace Acemoglu.StochasticGrowth

open Real

section StochOLG

/-- **Acemoglu, (17.30), MS p. 668**: the gross return `R(k, z) = αzk^{α−1}`. -/
noncomputable def stochOLG_R (α z k : ℝ) : ℝ := α * z * k ^ (α - 1)

/-- **Acemoglu, (17.30), MS p. 668**: the wage `w(k, z) = (1 − α)zk^α`. -/
noncomputable def stochOLG_w (α z k : ℝ) : ℝ := (1 - α) * z * k ^ α

/-- **Acemoglu, (17.30), MS p. 668**: `R(k, z)` is the marginal product `∂(zk^α)/∂k` and
`w(k, z) = zk^α − kR(k, z)` (competitive factor prices with `δ = 1`). -/
theorem equation_17_30 {α z k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun x => z * x ^ α) (stochOLG_R α z k) k ∧
      stochOLG_w α z k = z * k ^ α - k * stochOLG_R α z k := by
  refine ⟨?_, ?_⟩
  · have := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hk.ne')).const_mul z
    convert this using 1
    simp only [stochOLG_R]; ring
  · simp only [stochOLG_w, stochOLG_R]
    rw [Real.rpow_sub_one hk.ne']
    field_simp

/-- The young household's expected utility from saving `s` out of the wage `w`, when next
period's return is `Rn j` with probability `q j`:
`log(w − s) + β Σⱼ qⱼ log(Rⱼs)` (17.28) with `c₂ = R(t+1)s`. -/
noncomputable def stochOLG_U {ι : Type*} [Fintype ι] (β w : ℝ) (q Rn : ι → ℝ) (s : ℝ) : ℝ :=
  Real.log (w - s) + β * ∑ j, q j * Real.log (Rn j * s)

/-- Splitting off the return: `E log(Rs) = E log R + log s` for a probability `q` and `R > 0`. -/
theorem stochOLG_U_eq {ι : Type*} [Fintype ι] {β w s : ℝ} {q Rn : ι → ℝ} (hq : ∑ j, q j = 1)
    (hR : ∀ j, 0 < Rn j) (hs : 0 < s) :
    stochOLG_U β w q Rn s =
      Real.log (w - s) + β * Real.log s + β * ∑ j, q j * Real.log (Rn j) := by
  have e : ∑ j, q j * Real.log (Rn j * s) = ∑ j, q j * Real.log (Rn j) + Real.log s := by
    have : ∀ j, q j * Real.log (Rn j * s) = q j * Real.log (Rn j) + q j * Real.log s := fun j => by
      rw [Real.log_mul (hR j).ne' hs.ne']; ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, ← Finset.sum_mul, hq,
      one_mul]
  rw [stochOLG_U, e]
  ring

/-- **Acemoglu, (17.31), MS p. 668**: with log utility the optimal saving is `s = βw/(1 + β)`,
independent of the distribution of the return `R(t+1)`: for every `s ∈ (0, w)`,
`U(s) ≤ U(βw/(1 + β))`. -/
theorem equation_17_31 {ι : Type*} [Fintype ι] {β w : ℝ} (hβ : 0 < β) (hw : 0 < w)
    {q Rn : ι → ℝ} (hq : ∑ j, q j = 1) (hR : ∀ j, 0 < Rn j) {s : ℝ} (hs : 0 < s) (hsw : s < w) :
    stochOLG_U β w q Rn s ≤ stochOLG_U β w q Rn (β * w / (1 + β)) := by
  have hss : 0 < β * w / (1 + β) := by positivity
  have hw' : w - β * w / (1 + β) = w / (1 + β) := by field_simp; ring
  have hws : 0 < w / (1 + β) := by positivity
  rw [stochOLG_U_eq hq hR hs, stochOLG_U_eq hq hR hss, hw']
  have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < w - s) hws)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hs hss)
  rw [Real.log_div (by linarith) hws.ne'] at h1
  rw [Real.log_div hs.ne' hss.ne'] at h2
  have key : (w - s) / (w / (1 + β)) - 1 + β * (s / (β * w / (1 + β)) - 1) = 0 := by
    field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left h2 hβ.le]

/-- The optimum (17.31) is unique: any other `s ∈ (0, w)` gives strictly lower utility. -/
theorem stochOLG_saving_unique {ι : Type*} [Fintype ι] {β w : ℝ} (hβ : 0 < β) (hw : 0 < w)
    {q Rn : ι → ℝ} (hq : ∑ j, q j = 1) (hR : ∀ j, 0 < Rn j) {s : ℝ} (hs : 0 < s) (hsw : s < w)
    (hne : s ≠ β * w / (1 + β)) :
    stochOLG_U β w q Rn s < stochOLG_U β w q Rn (β * w / (1 + β)) := by
  have hss : 0 < β * w / (1 + β) := by positivity
  have hw' : w - β * w / (1 + β) = w / (1 + β) := by field_simp; ring
  have hws : 0 < w / (1 + β) := by positivity
  rw [stochOLG_U_eq hq hR hs, stochOLG_U_eq hq hR hss, hw']
  have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < w - s) hws)
  have hne2 : s / (β * w / (1 + β)) ≠ 1 := fun h => hne (by
    rw [div_eq_one_iff_eq hss.ne'] at h; exact h)
  have h2 := Real.log_lt_sub_one_of_pos (div_pos hs hss) hne2
  rw [Real.log_div (by linarith) hws.ne'] at h1
  rw [Real.log_div hs.ne' hss.ne'] at h2
  have key : (w - s) / (w / (1 + β)) - 1 + β * (s / (β * w / (1 + β)) - 1) = 0 := by
    field_simp; ring
  nlinarith [mul_lt_mul_of_pos_left h2 hβ]

/-- **Acemoglu, MS p. 668, the Euler equation, corrected**: at the optimum (17.31),
`c₁ = w − s`, `c₂ = R(t+1)s`, and `c₂(t+1)/c₁(t) = βR(t+1)` for every realisation of the
return next period (ex post), not `βR(k(t), z(t))`. -/
theorem stochOLG_euler {β w Rn : ℝ} (hβ : 0 < β) (hw : 0 < w) :
    Rn * (β * w / (1 + β)) / (w - β * w / (1 + β)) = β * Rn := by
  have : w - β * w / (1 + β) = w / (1 + β) := by field_simp; ring
  rw [this]
  field_simp

/-- **Acemoglu, MS p. 668, printed Euler equation false.** The text writes
`c₂(t+1)/c₁(t) = βR(k, z)` with the current state. With `α = 1/2`, `β = 1`, `n = 0`, `k = 1` and
`z(t) = z(t+1) = 1`: `R(k, z) = 1/2`, next period's capital is `k′ = s = 1/4` and
`R(k′, 1) = 1`, so `c₂/c₁ = βR(k′, z′) = 1 ≠ 1/2 = βR(k, z)`. -/
theorem stochOLG_euler_printed_false :
    let w := stochOLG_w (1 / 2) 1 1
    let s := 1 * w / (1 + 1)
    let kn := s / (1 + 0)
    stochOLG_R (1 / 2) 1 kn * s / (w - s) = 1 * stochOLG_R (1 / 2) 1 kn ∧
      stochOLG_R (1 / 2) 1 kn * s / (w - s) ≠ 1 * stochOLG_R (1 / 2) 1 1 := by
  intro w s kn
  have hw : w = 1 / 2 := by simp [w, stochOLG_w]; norm_num
  have hs : s = 1 / 4 := by simp only [s, hw]; norm_num
  have hkn : kn = 1 / 4 := by simp only [kn, hs]; norm_num
  have hR : stochOLG_R (1 / 2) 1 kn = 1 := by
    rw [hkn, stochOLG_R, show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num,
      Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hR1 : stochOLG_R (1 / 2) 1 1 = 1 / 2 := by simp [stochOLG_R]
  rw [hR, hR1, hs, hw]
  norm_num

/-- **Acemoglu, (17.32), MS p. 668**: the law of motion
`π(k, z) = β(1 − α)zk^α/((1 + n)(1 + β))`. -/
noncomputable def stochOLG_pi (α β n z k : ℝ) : ℝ :=
  β * (1 - α) * z * k ^ α / ((1 + n) * (1 + β))

/-- **Acemoglu, MS p. 668**: capital per worker next period. The old of `t + 1` own the savings
of the young of `t`, `K(t+1) = L(t)s(t)` (`δ = 1`), and `L(t+1) = (1 + n)L(t)`, so
`k(t+1) = s(t)/(1 + n)`. -/
theorem stochOLG_capital_per_worker {L s n : ℝ} (hL : 0 < L) (hn : 0 < 1 + n) :
    L * s / ((1 + n) * L) = s / (1 + n) := by
  field_simp

/-- **Acemoglu, (17.32), MS p. 668**: `k(t+1) = s(k, z)/(1 + n)` with (17.31) is `π(k, z)`. -/
theorem equation_17_32 (α β n z k : ℝ) :
    β * stochOLG_w α z k / (1 + β) / (1 + n) = stochOLG_pi α β n z k := by
  simp only [stochOLG_w, stochOLG_pi]
  rw [div_div]
  ring

/-- The coefficient `A(z) = β(1 − α)z/((1 + n)(1 + β))` of `π(k, z) = A(z)k^α`. -/
noncomputable def stochOLG_A (α β n z : ℝ) : ℝ := β * (1 - α) * z / ((1 + n) * (1 + β))

theorem stochOLG_pi_eq (α β n z k : ℝ) :
    stochOLG_pi α β n z k = stochOLG_A α β n z * k ^ α := by
  simp only [stochOLG_pi, stochOLG_A]; ring

theorem stochOLG_rpow_split {k α : ℝ} (hk : 0 < k) : k ^ α * k ^ (1 - α) = k := by
  rw [← Real.rpow_add hk]; simp

/-- `Ak^α > k` iff `k < A^{1/(1−α)}` (for `A, k > 0`, `α < 1`). -/
theorem stochOLG_gt_iff {A α k : ℝ} (hA : 0 < A) (hα1 : α < 1) (hk : 0 < k) :
    k < A * k ^ α ↔ k < A ^ (1 / (1 - α)) := by
  have hka := Real.rpow_pos_of_pos hk α
  have hsplit := stochOLG_rpow_split (α := α) hk
  have h1 : k < A * k ^ α ↔ k ^ (1 - α) < A := by
    constructor
    · intro h
      have h' : k ^ α * k ^ (1 - α) < k ^ α * A := by rw [hsplit, mul_comm]; exact h
      exact lt_of_mul_lt_mul_left h' hka.le
    · intro h
      have := mul_lt_mul_of_pos_left h hka
      rw [hsplit] at this
      linarith [mul_comm A (k ^ α)]
  rw [h1, one_div, Real.lt_rpow_inv_iff_of_pos hk.le hA.le (by linarith)]

/-- `Ak^α < k` iff `k > A^{1/(1−α)}`. -/
theorem stochOLG_lt_iff {A α k : ℝ} (hA : 0 < A) (hα1 : α < 1) (hk : 0 < k) :
    A * k ^ α < k ↔ A ^ (1 / (1 - α)) < k := by
  have hka := Real.rpow_pos_of_pos hk α
  have hsplit := stochOLG_rpow_split (α := α) hk
  have h1 : A * k ^ α < k ↔ A < k ^ (1 - α) := by
    constructor
    · intro h
      have h' : k ^ α * A < k ^ α * k ^ (1 - α) := by rw [hsplit, mul_comm]; exact h
      exact lt_of_mul_lt_mul_left h' hka.le
    · intro h
      have := mul_lt_mul_of_pos_left h hka
      rw [hsplit] at this
      linarith [mul_comm A (k ^ α)]
  rw [h1, one_div, Real.rpow_inv_lt_iff_of_pos hA.le hk.le (by linarith)]

/-- **Acemoglu, (17.33), MS p. 668**: with `z = z̄` constant, `k > 0` is a steady state of
(17.32) iff `k = k* = [β(1 − α)z̄/((1 + n)(1 + β))]^{1/(1−α)}`; so `k*` is the unique positive
steady state. -/
theorem equation_17_33 {α β n zbar k : ℝ} (hα1 : α < 1) (hA : 0 < stochOLG_A α β n zbar)
    (hk : 0 < k) :
    stochOLG_pi α β n zbar k = k ↔ k = stochOLG_A α β n zbar ^ (1 / (1 - α)) := by
  rw [stochOLG_pi_eq]
  constructor
  · intro h
    rcases lt_trichotomy k (stochOLG_A α β n zbar ^ (1 / (1 - α))) with hlt | heq | hgt
    · have := (stochOLG_gt_iff hA hα1 hk).2 hlt; linarith
    · exact heq
    · have := (stochOLG_lt_iff hA hα1 hk).2 hgt; linarith
  · intro h
    have hle : ¬ k < stochOLG_A α β n zbar * k ^ α := fun h' => by
      have := (stochOLG_gt_iff hA hα1 hk).1 h'; linarith
    have hge : ¬ stochOLG_A α β n zbar * k ^ α < k := fun h' => by
      have := (stochOLG_lt_iff hA hα1 hk).1 h'; linarith
    linarith [not_lt.1 hle, not_lt.1 hge]

/-- **Figure 17.1 (MS p. 669)**: `π(k, ·)` is strictly increasing in `z` and `π(·, z)` strictly
increasing in `k` (for `β > 0`, `α ∈ (0, 1)`, `n > −1`). -/
theorem stochOLG_pi_strictMono {α β n : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hn : 0 < 1 + n) :
    (∀ k, 0 < k → StrictMono fun z => stochOLG_pi α β n z k) ∧
      ∀ z, 0 < z → StrictMonoOn (fun k => stochOLG_pi α β n z k) (Set.Ioi 0) := by
  have hc : 0 < β * (1 - α) / ((1 + n) * (1 + β)) := by
    have : 0 < 1 - α := by linarith
    positivity
  refine ⟨fun k hk z₁ z₂ h12 => ?_, fun z hz k₁ hk₁ k₂ _ h12 => ?_⟩
  · have hka := Real.rpow_pos_of_pos hk α
    simp only [stochOLG_pi]
    rw [div_lt_div_iff_of_pos_right (by positivity)]
    have : 0 < β * (1 - α) := mul_pos hβ (by linarith)
    nlinarith [mul_pos this hka]
  · have h := Real.rpow_lt_rpow (le_of_lt hk₁) h12 hα
    simp only [stochOLG_pi]
    rw [div_lt_div_iff_of_pos_right (by positivity)]
    have : 0 < β * (1 - α) * z := mul_pos (mul_pos hβ (by linarith)) hz
    nlinarith

/-- **Figure 17.1**: for `z ∈ [z_min, z_max]`, next period's capital lies between the `z_min`
and `z_max` curves of the stochastic correspondence. -/
theorem stochOLG_corr_between {α β n : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hn : 0 < 1 + n) {zmin zmax z k : ℝ} (hk : 0 < k) (hz : z ∈ Set.Icc zmin zmax) :
    stochOLG_pi α β n zmin k ≤ stochOLG_pi α β n z k ∧
      stochOLG_pi α β n z k ≤ stochOLG_pi α β n zmax k :=
  ⟨((stochOLG_pi_strictMono hα hα1 hβ hn).1 k hk).monotone hz.1,
    ((stochOLG_pi_strictMono hα hα1 hβ hn).1 k hk).monotone hz.2⟩

/-- **Figure 17.1**: each curve starts above the 45° line (the Inada property of Cobb–Douglas):
below its steady state `k*(z)`, `π(k, z) > k`. -/
theorem stochOLG_above_diagonal {α β n z k : ℝ} (hα1 : α < 1) (hA : 0 < stochOLG_A α β n z)
    (hk : 0 < k) (hlt : k < stochOLG_A α β n z ^ (1 / (1 - α))) :
    k < stochOLG_pi α β n z k := by
  rw [stochOLG_pi_eq]; exact (stochOLG_gt_iff hA hα1 hk).2 hlt

/-- **Figure 17.1**: above its steady state, each curve lies below the 45° line. -/
theorem stochOLG_below_diagonal {α β n z k : ℝ} (hα1 : α < 1) (hA : 0 < stochOLG_A α β n z)
    (hk : 0 < k) (hgt : stochOLG_A α β n z ^ (1 / (1 - α)) < k) :
    stochOLG_pi α β n z k < k := by
  rw [stochOLG_pi_eq]; exact (stochOLG_lt_iff hA hα1 hk).2 hgt

/-- **Figure 17.1**: the interval `[k*(z_min), k*(z_max)]` between the steady states of the
extreme curves is mapped into itself for every `z ∈ [z_min, z_max]`: once there, the stochastic
capital stock stays there. -/
theorem stochOLG_invariant_interval {α β n : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hn : 0 < 1 + n) {zmin zmax : ℝ} (hzmin : 0 < zmin) {z k : ℝ} (hz : z ∈ Set.Icc zmin zmax)
    (hk : k ∈ Set.Icc (stochOLG_A α β n zmin ^ (1 / (1 - α)))
      (stochOLG_A α β n zmax ^ (1 / (1 - α)))) :
    stochOLG_pi α β n z k ∈ Set.Icc (stochOLG_A α β n zmin ^ (1 / (1 - α)))
      (stochOLG_A α β n zmax ^ (1 / (1 - α))) := by
  have hpos : ∀ z, 0 < z → 0 < stochOLG_A α β n z := fun z hz => by
    simp only [stochOLG_A]
    have : 0 < 1 - α := by linarith
    positivity
  have hzmax : 0 < zmax := hzmin.trans_le (hz.1.trans hz.2)
  have hk1 : 0 < stochOLG_A α β n zmin ^ (1 / (1 - α)) := Real.rpow_pos_of_pos (hpos _ hzmin) _
  have hk0 : 0 < k := hk1.trans_le hk.1
  have hk2 : 0 < stochOLG_A α β n zmax ^ (1 / (1 - α)) := hk1.trans_le (hk.1.trans hk.2)
  have hfix1 := (equation_17_33 hα1 (hpos _ hzmin) hk1).2 rfl
  have hfix2 := (equation_17_33 hα1 (hpos _ hzmax) hk2).2 rfl
  have hmono := stochOLG_pi_strictMono hα hα1 hβ hn
  have hbet := stochOLG_corr_between hα hα1 hβ hn hk0 hz
  refine ⟨?_, ?_⟩
  · calc _ = stochOLG_pi α β n zmin (stochOLG_A α β n zmin ^ (1 / (1 - α))) := hfix1.symm
      _ ≤ stochOLG_pi α β n zmin k := ((hmono.2 zmin hzmin).monotoneOn) hk1 hk0 hk.1
      _ ≤ _ := hbet.1
  · calc _ ≤ stochOLG_pi α β n zmax k := hbet.2
      _ ≤ stochOLG_pi α β n zmax (stochOLG_A α β n zmax ^ (1 / (1 - α))) :=
        ((hmono.2 zmax hzmax).monotoneOn) hk0 hk2 hk.2
      _ = _ := hfix2

end StochOLG

end Acemoglu.StochasticGrowth
