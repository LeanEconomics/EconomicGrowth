/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluSolow

/-! # Development accounting (Acemoglu, §3.5, (3.28), Exercises 3.9–3.11)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 3, MS pp. 110–118 (the Mincerian
human-capital argument of §3.4 and the calibration of §3.5), (3.28) of §3.6 and
Exercises 3.9, 3.10 and 3.11 (analytic parts).

* (3.24): one more year of schooling multiplies the wage by `e^φ`: `equation_3_24`; the
  human-capital stock `H_j = Σ_S e^{φ(S) S} L_j(S)` (`humanCapitalStock`) reduces to
  `e^{φ S} L` when everybody has `S` years: `section_3_5_human_capital`.
* (3.25) and the Hall–Jones algebra for `Y = K^α (AH)^{1−α}` (`hallJonesOutput`, (3.26)):
  `equation_3_25` (`R = α (K/(AH))^{−(1−α)}`), `section_3_5_capital_ratio` (every firm has
  `K/(AH) = (α/R)^{1/(1−α)}`), `section_3_5_wage` (`w = (1−α) α^{α/(1−α)} A R^{−α/(1−α)}`),
  and total income `section_3_5_income` (`Y = α^{α/(1−α)} R^{−α/(1−α)} A H = w H/(1−α)`).
  The printed income formula carries an extra factor `1 − α` (it is labour income `wH`):
  `section_3_5_income_printed_false`.
* The Hall–Jones productivity ratio
  `A_j/A_US = (Y_j/Y_US)^{3/2} (K_US/K_j)^{1/2} (H_US/H_j)`: `section_3_5_productivity_ratio`;
  the predicted income fits the base country by construction: `section_3_5_predicted_base`.
* (3.28): `log Y = α log K + (1−α) log H + (1−α) log A`: `equation_3_28`; the printed last term
  `α log A` is wrong: `equation_3_28_printed_false`.
* Exercise 3.9 (Solow with `F(K, H)`, `H` fixed): `exercise_3_9_1` (the unique steady state is
  `K* = k* H`), `exercise_3_9_2` (earnings and steady-state output both rise 10% with a 10% rise
  in `h` resp. `H`, while the impact effect on output is strictly less than 10%).
* Exercise 3.10 (equal `K/Y` gives equal rental rates): `exercise_3_10`.
* Exercise 3.11 parts 1 and 4: `exercise_3_11_1` (with Cobb–Douglas the capital share is `σ` and
  levels accounting recovers `A_i/A_j` exactly), `exercise_3_11_4` (unmeasured schooling quality
  shows up one-for-one in the estimated productivity).
-/

namespace Acemoglu.SolowData

open Set Filter Topology Real Acemoglu.Solow

section DevelopmentAccounting

/-! ### Mincerian human capital -/

/-- Acemoglu, (3.24), MS p. 110: with `ln w = X'γ + φ S`, one more year of schooling multiplies
earnings by `e^φ`. -/
theorem equation_3_24 (xγ φ S : ℝ) : exp (xγ + φ * (S + 1)) = exp φ * exp (xγ + φ * S) := by
  rw [← exp_add]
  ring_nf

/-- Acemoglu, MS p. 114: the human-capital stock `H_j = Σ_S e^{φ(S) S} L_j(S)` over schooling
levels `S ∈ {0, …, S_max}`. -/
noncomputable def humanCapitalStock (φ : ℕ → ℝ) (L : ℕ → ℝ) (Smax : ℕ) : ℝ :=
  ∑ S ∈ Finset.range (Smax + 1), exp (φ S * S) * L S

/-- Acemoglu, MS p. 113: if every worker has `S` years of schooling and the return `φ` is
constant, `H_j = e^{φ S} L_j`. -/
theorem section_3_5_human_capital (φ : ℝ) (L : ℕ → ℝ) {S Smax : ℕ} (hS : S ≤ Smax)
    (hL : ∀ S', S' ≠ S → L S' = 0) :
    humanCapitalStock (fun _ => φ) L Smax = exp (φ * S) * L S := by
  unfold humanCapitalStock
  rw [Finset.sum_eq_single S (fun b _ hb => by rw [hL b hb, mul_zero])
    (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hS)) h)]

/-! ### Hall–Jones calibration -/

/-- Acemoglu, (3.26), MS p. 113: `Y = K^α (AH)^{1−α}`. -/
noncomputable def hallJonesOutput (α K A H : ℝ) : ℝ := K ^ α * (A * H) ^ (1 - α)

theorem hallJonesOutput_pos {α K A H : ℝ} (hK : 0 < K) (hA : 0 < A) (hH : 0 < H) :
    0 < hallJonesOutput α K A H := by unfold hallJonesOutput; positivity

theorem hallJonesOutput_log {α K A H : ℝ} (hK : 0 < K) (hA : 0 < A) (hH : 0 < H) :
    log (hallJonesOutput α K A H) = α * log K + (1 - α) * (log A + log H) := by
  unfold hallJonesOutput
  rw [log_mul (by positivity) (by positivity), log_rpow hK, log_rpow (by positivity),
    log_mul hA.ne' hH.ne']

/-- Equality of positive reals from equality of logarithms. -/
theorem hallJones_eq_of_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : log x = log y) : x = y :=
  log_injOn_pos (mem_Ioi.mpr hx) (mem_Ioi.mpr hy) h

/-- Acemoglu, (3.25), MS p. 111: the rental rate equals the marginal product of capital,
`R = α (K/(AH))^{−(1−α)}`. -/
theorem equation_3_25 {α K A H : ℝ} (hα : 0 < α) (hK : 0 < K) (hA : 0 < A) (hH : 0 < H) :
    deriv (fun K' => hallJonesOutput α K' A H) K = α * (K / (A * H)) ^ (-(1 - α)) := by
  have hd : HasDerivAt (fun K' => hallJonesOutput α K' A H)
      (α * K ^ (α - 1) * (A * H) ^ (1 - α)) K :=
    (Real.hasDerivAt_rpow_const (p := α) (Or.inl hK.ne')).mul_const _
  rw [hd.deriv]
  refine hallJones_eq_of_log (by positivity) (by positivity) ?_
  rw [log_mul (by positivity) (by positivity), log_mul hα.ne' (by positivity), log_rpow hK,
    log_rpow (by positivity), log_mul hα.ne' (by positivity), log_rpow (by positivity),
    log_div hK.ne' (by positivity)]
  ring

/-- Acemoglu, MS p. 112: from `R = α κ^{−(1−α)}`, every firm has the same
`κ = K/(AH) = (α/R)^{1/(1−α)}`. -/
theorem section_3_5_capital_ratio {α κ R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hκ : 0 < κ)
    (hR : R = α * κ ^ (-(1 - α))) : κ = (α / R) ^ (1 / (1 - α)) := by
  have hR0 : 0 < R := by rw [hR]; positivity
  have h1 : (1 - α) ≠ 0 := by linarith
  refine hallJones_eq_of_log hκ (by positivity) ?_
  rw [log_rpow (by positivity), log_div hα.ne' hR0.ne', hR, log_mul hα.ne' (by positivity),
    log_rpow hκ]
  field_simp
  ring

/-- Acemoglu, MS p. 112: the wage per unit of human capital is
`w = ∂Y/∂H = (1−α) α^{α/(1−α)} A R^{−α/(1−α)}` with `R = α (K/(AH))^{−(1−α)}`. -/
theorem section_3_5_wage {α K A H : ℝ} (hα : 0 < α) (hα1 : α < 1) (hK : 0 < K) (hA : 0 < A)
    (hH : 0 < H) :
    deriv (fun H' => hallJonesOutput α K A H') H =
      (1 - α) * α ^ (α / (1 - α)) * A * (α * (K / (A * H)) ^ (-(1 - α))) ^ (-(α / (1 - α))) := by
  have h1 : 0 < 1 - α := by linarith
  have hd : HasDerivAt (fun H' => hallJonesOutput α K A H')
      (K ^ α * (A * (1 - α) * (A * H) ^ (1 - α - 1))) H := by
    refine ((((hasDerivAt_id H).const_mul A).rpow_const (p := 1 - α)
      (Or.inl (mul_pos hA hH).ne')).const_mul (K ^ α)).congr_deriv ?_
    simp only [id, mul_one]
  rw [hd.deriv]
  refine hallJones_eq_of_log (by positivity) (by positivity) ?_
  rw [log_mul (by positivity) (by positivity), log_rpow hK, log_mul (by positivity) (by positivity),
    log_mul hA.ne' h1.ne', log_rpow (by positivity), log_mul hA.ne' hH.ne',
    log_mul (by positivity) (by positivity),
    log_mul (by positivity) hA.ne', log_mul h1.ne' (by positivity), log_rpow hα,
    log_rpow (by positivity), log_mul hα.ne' (by positivity), log_rpow (by positivity),
    log_div hK.ne' (by positivity), log_mul hA.ne' hH.ne']
  field_simp
  ring

/-- Acemoglu, MS p. 112, corrected: total income is
`Y = α^{α/(1−α)} R^{−α/(1−α)} A H`, i.e. `w H/(1−α)`. -/
theorem section_3_5_income {α K A H : ℝ} (hα : 0 < α) (hα1 : α < 1) (hK : 0 < K) (hA : 0 < A)
    (hH : 0 < H) :
    hallJonesOutput α K A H =
      α ^ (α / (1 - α)) * (α * (K / (A * H)) ^ (-(1 - α))) ^ (-(α / (1 - α))) * A * H := by
  have h1 : 0 < 1 - α := by linarith
  refine hallJones_eq_of_log (hallJonesOutput_pos hK hA hH) (by positivity) ?_
  rw [hallJonesOutput_log hK hA hH, log_mul (by positivity) hH.ne', log_mul (by positivity) hA.ne',
    log_mul (by positivity) (by positivity), log_rpow hα, log_rpow (by positivity),
    log_mul hα.ne' (by positivity), log_rpow (by positivity), log_div hK.ne' (by positivity),
    log_mul hA.ne' hH.ne']
  field_simp
  ring

/-- Acemoglu, MS p. 112, as printed: `Y_j = (1−α) α^{α/(1−α)} R_j^{−α/(1−α)} A_j H_j` is
labour income `w_j H_j`, not total income; it equals `(1−α) Y_j < Y_j`. (The conclusion drawn,
that `Y_j` is proportional to `H_j` at given `R_j` and `A_j`, is unaffected.) -/
theorem section_3_5_income_printed_false {α K A H : ℝ} (hα : 0 < α) (hα1 : α < 1) (hK : 0 < K)
    (hA : 0 < A) (hH : 0 < H) :
    hallJonesOutput α K A H ≠ (1 - α) * α ^ (α / (1 - α)) *
      (α * (K / (A * H)) ^ (-(1 - α))) ^ (-(α / (1 - α))) * A * H := by
  rw [section_3_5_income hα hα1 hK hA hH]
  intro h
  have hpos : 0 < α ^ (α / (1 - α)) * (α * (K / (A * H)) ^ (-(1 - α))) ^ (-(α / (1 - α))) * A *
      H := by positivity
  nlinarith

/-- Acemoglu, MS p. 115: with `Y = K^{1/3}(AH)^{2/3}` in every country,
`A_j/A_US = (Y_j/Y_US)^{3/2} (K_US/K_j)^{1/2} (H_US/H_j)`. -/
theorem section_3_5_productivity_ratio {Kj Aj Hj Ku Au Hu : ℝ} (hKj : 0 < Kj) (hAj : 0 < Aj)
    (hHj : 0 < Hj) (hKu : 0 < Ku) (hAu : 0 < Au) (hHu : 0 < Hu) :
    Aj / Au = (hallJonesOutput (1 / 3) Kj Aj Hj / hallJonesOutput (1 / 3) Ku Au Hu) ^ (3 / 2 : ℝ) *
      (Ku / Kj) ^ (1 / 2 : ℝ) * (Hu / Hj) := by
  have hYj := hallJonesOutput_pos (α := 1 / 3) hKj hAj hHj
  have hYu := hallJonesOutput_pos (α := 1 / 3) hKu hAu hHu
  refine hallJones_eq_of_log (by positivity) (by positivity) ?_
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow (by positivity), log_rpow (by positivity), log_div hYj.ne' hYu.ne',
    hallJonesOutput_log hKj hAj hHj, hallJonesOutput_log hKu hAu hHu, log_div hKu.ne' hKj.ne',
    log_div hHu.ne' hHj.ne', log_div hAj.ne' hAu.ne']
  ring

/-- Acemoglu, MS pp. 114–115: choosing `A_US` so that the base country is fitted exactly,
`A_US = Y_US^{3/2} K_US^{−1/2}/H_US`, the predicted income `K_US^{1/3}(A_US H_US)^{2/3}` equals
`Y_US`. -/
theorem section_3_5_predicted_base {Y K H : ℝ} (hY : 0 < Y) (hK : 0 < K) (hH : 0 < H) :
    hallJonesOutput (1 / 3) K (Y ^ (3 / 2 : ℝ) * K ^ (-(1 / 2) : ℝ) / H) H = Y := by
  refine hallJones_eq_of_log (hallJonesOutput_pos hK (by positivity) hH) hY ?_
  rw [hallJonesOutput_log hK (by positivity) hH, log_div (by positivity) hH.ne',
    log_mul (by positivity) (by positivity), log_rpow hY, log_rpow hK]
  ring

/-- Acemoglu, (3.28), MS p. 118, corrected: taking logs of (3.26),
`log Y = α log K + (1−α) log H + (1−α) log A`. -/
theorem equation_3_28 {α K A H : ℝ} (hK : 0 < K) (hA : 0 < A) (hH : 0 < H) :
    log (hallJonesOutput α K A H) = α * log K + (1 - α) * log H + (1 - α) * log A := by
  rw [hallJonesOutput_log hK hA hH]
  ring

/-- Acemoglu, (3.28), MS p. 118, is false as printed (last term `α log A_j`): with
`α = 1/3`, `K = H = 1`, `A = e`, `log Y = 2/3` but the printed right-hand side is `1/3`. -/
theorem equation_3_28_printed_false :
    ¬ ∀ α K A H : ℝ, 0 < α → α < 1 → 0 < K → 0 < A → 0 < H →
      log (hallJonesOutput α K A H) = α * log K + (1 - α) * log H + α * log A := by
  intro h
  have h1 := h (1 / 3) 1 (exp 1) 1 (by norm_num) (by norm_num) one_pos (exp_pos 1) one_pos
  rw [equation_3_28 one_pos (exp_pos 1) one_pos, log_one, log_exp] at h1
  norm_num at h1

/-! ### Exercises 3.9–3.11 -/

/-- Acemoglu, Exercise 3.9 part 1, MS p. 127: in the Solow model `K̇ = s F(K, H) − δ K` with
human capital `H > 0` fixed (no population growth or technical change), under Assumptions 1–2
of Chapter 2 with `F(0, 1) = 0`, there is `k* > 0` such that for every `H > 0` the unique
steady state with `K > 0` is `K* = k* H`. -/
theorem exercise_3_9_1 {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) (h2 : assumption_2 F)
    (h0 : F 0 1 1 = 0) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    ∃ ks, 0 < ks ∧ ∀ H K, 0 < H → 0 < K → (s * F K H 1 - δ * K = 0 ↔ K = ks * H) := by
  have hT := production_technology h1 h2 one_pos h0
  obtain ⟨ks, ⟨hks, hkse, _⟩, huniq⟩ := proposition_2_7 hT hs (show 0 < 0 + δ by linarith)
  refine ⟨ks, hks, fun H K hH hK => ?_⟩
  have hform := production_intensive_form h1 hK.le hH one_pos
  have hiff : s * F K H 1 - δ * K = 0 ↔ F (K / H) 1 1 / (K / H) = (0 + δ) / s := by
    rw [hform, div_eq_div_iff (by positivity) hs.ne']
    constructor
    · intro h
      field_simp
      nlinarith
    · intro h
      field_simp at h
      nlinarith
  rw [hiff]
  constructor
  · intro h
    have := huniq (K / H) ⟨by positivity, h, fun t => by
      have hfk : s * F (K / H) 1 1 - (0 + δ) * (K / H) = 0 := by
        field_simp at h ⊢
        nlinarith
      rw [hfk]
      exact hasDerivAt_const t _⟩
    rw [← this]
    field_simp
  · intro h
    rw [h, mul_div_cancel_right₀ ks hH.ne']
    exact hkse

/-- Acemoglu, Exercise 3.9 part 2, MS p. 127: (i) with competitive markets and no externalities
an individual's earnings are `w h_i` with a common wage `w = F_H(K, H)`, so 10% more `h_i`
means 10% more earnings (`a = 10`); (ii) at the steady state `K* = k* H`, a 10% rise in `H`
raises steady-state output by exactly 10%, i.e. by `a`%; (iii) the impact effect of the same
rise with `K` unchanged is positive but strictly less than 10%. -/
theorem exercise_3_9_2 {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) {ks K H h : ℝ} (hks : 0 < ks)
    (hK : 0 < K) (hH : 0 < H) :
    deriv (fun H' => F K H' 1) H * (1.1 * h) = 1.1 * (deriv (fun H' => F K H' 1) H * h) ∧
      F (ks * (1.1 * H)) (1.1 * H) 1 = 1.1 * F (ks * H) H 1 ∧
      F K H 1 < F K (1.1 * H) 1 ∧ F K (1.1 * H) 1 < 1.1 * F K H 1 := by
  have hmK : StrictMonoOn (fun K' => F K' H 1) (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun x hx => ?_) (fun x hx => ?_)
    · exact (differentiableAt_of_deriv_ne_zero
        (h1.FK_pos x H 1 hx hH one_pos).ne').continuousAt.continuousWithinAt
    · rw [interior_Ioi] at hx
      exact h1.FK_pos x H 1 hx hH one_pos
  have hmH : StrictMonoOn (fun H' => F K H' 1) (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun x hx => ?_) (fun x hx => ?_)
    · exact (differentiableAt_of_deriv_ne_zero
        (h1.FL_pos K x 1 hK hx one_pos).ne').continuousAt.continuousWithinAt
    · rw [interior_Ioi] at hx
      exact h1.FL_pos K x 1 hK hx one_pos
  refine ⟨by ring, ?_, hmH hH (show (0 : ℝ) < 1.1 * H by positivity) (by linarith), ?_⟩
  · rw [show ks * (1.1 * H) = 1.1 * (ks * H) by ring]
    exact h1.crs 1.1 (ks * H) H 1 (by norm_num) (by positivity) hH.le one_pos
  · have hc := h1.crs 1.1 (K / 1.1) H 1 (by norm_num) (by positivity) hH.le one_pos
    rw [show (1.1 : ℝ) * (K / 1.1) = K by ring] at hc
    rw [hc]
    have : F (K / 1.1) H 1 < F K H 1 :=
      hmK (show (0 : ℝ) < K / 1.1 by positivity) hK (by rw [div_lt_iff₀ (by norm_num)]; linarith)
    linarith

/-- Acemoglu, Exercise 3.10, MS pp. 127–128: with a constant-returns `Y = F(K, AH)` satisfying
Assumptions 1–2, equal capital–output ratios in two countries imply equal rental rates
`R = F_K`: `K/Y = k/f(k)` with `k = K/(AH)` and `f(k)/k` strictly decreasing. -/
theorem exercise_3_10 {F : ℝ → ℝ → ℝ → ℝ} (h1 : assumption_1 F) (h2 : assumption_2 F)
    {K A H K' A' H' : ℝ} (hK : 0 < K) (hA : 0 < A) (hH : 0 < H) (hK' : 0 < K') (hA' : 0 < A')
    (hH' : 0 < H') (heq : K / F K (A * H) 1 = K' / F K' (A' * H') 1) :
    deriv (fun x => F x (A * H) 1) K = deriv (fun x => F x (A' * H') 1) K' := by
  have hI := (production_intensiveTechnology h1 h2 one_pos).toWeak
  have hL : 0 < A * H := by positivity
  have hL' : 0 < A' * H' := by positivity
  have hk : 0 < K / (A * H) := by positivity
  have hk' : 0 < K' / (A' * H') := by positivity
  have hf : 0 < F (K / (A * H)) 1 1 := by
    have := production_intensive_form h1 hK.le hL one_pos
    have hFp : 0 < F K (A * H) 1 := by
      have hm : F 0 (A * H) 1 < F K (A * H) 1 := by
        refine strictMonoOn_of_deriv_pos (f := fun x => F x (A * H) 1) (convex_Ici 0) ?_ ?_
          (mem_Ici.mpr le_rfl) hK.le hK
        · exact (h1.continuous 1 one_pos).comp (continuous_id.prodMk
            continuous_const).continuousOn fun x hx => ⟨hx, mem_Ici.mpr hL.le⟩
        · intro x hx
          rw [interior_Ici] at hx
          exact h1.FK_pos x _ 1 hx hL one_pos
      linarith [h1.nonneg 0 (A * H) 1 le_rfl hL.le one_pos]
    rw [this] at hFp
    exact pos_of_mul_pos_right hFp hL.le
  have hf' : 0 < F (K' / (A' * H')) 1 1 := by
    have := production_intensive_form h1 hK'.le hL' one_pos
    have hFp : 0 < F K' (A' * H') 1 := by
      have hm : F 0 (A' * H') 1 < F K' (A' * H') 1 := by
        refine strictMonoOn_of_deriv_pos (f := fun x => F x (A' * H') 1) (convex_Ici 0) ?_ ?_
          (mem_Ici.mpr le_rfl) hK'.le hK'
        · exact (h1.continuous 1 one_pos).comp (continuous_id.prodMk
            continuous_const).continuousOn fun x hx => ⟨hx, mem_Ici.mpr hL'.le⟩
        · intro x hx
          rw [interior_Ici] at hx
          exact h1.FK_pos x _ 1 hx hL' one_pos
      linarith [h1.nonneg 0 (A' * H') 1 le_rfl hL'.le one_pos]
    rw [this] at hFp
    exact pos_of_mul_pos_right hFp hL'.le
  have hratio : F (K / (A * H)) 1 1 / (K / (A * H)) =
      F (K' / (A' * H')) 1 1 / (K' / (A' * H')) := by
    rw [production_intensive_form h1 hK.le hL one_pos,
      production_intensive_form h1 hK'.le hL' one_pos] at heq
    have e1 : K / (A * H * F (K / (A * H)) 1 1) = (K / (A * H)) / F (K / (A * H)) 1 1 := by
      field_simp
    have e2 : K' / (A' * H' * F (K' / (A' * H')) 1 1) =
        (K' / (A' * H')) / F (K' / (A' * H')) 1 1 := by field_simp
    rw [e1, e2] at heq
    rw [div_eq_div_iff hk.ne' hk'.ne']
    rw [div_eq_div_iff hf.ne' hf'.ne'] at heq
    linarith
  have hkeq : K / (A * H) = K' / (A' * H') := hI.average_strictAnti.injOn hk hk' hratio
  rw [(equation_2_14 h1 hK hL one_pos).1, (equation_2_14 h1 hK' hL' one_pos).1, hkeq]

/-- Acemoglu, Exercise 3.11 part 1, MS p. 128: with Cobb–Douglas `F = A K^σ L^{1−σ}` and
competitive markets, the observed capital share `R K/Y` is `σ`, and levels accounting with that
share recovers relative productivity exactly:
`log(A_i/A_j) = log(Y_i/Y_j) − σ log(K_i/K_j) − (1−σ) log(L_i/L_j)`. -/
theorem exercise_3_11_1 {σ Ki Li Ai Kj Lj Aj : ℝ} (hσ : 0 < σ) (hKi : 0 < Ki) (hLi : 0 < Li)
    (hAi : 0 < Ai) (hKj : 0 < Kj) (hLj : 0 < Lj) (hAj : 0 < Aj) :
    deriv (fun K' => productionCobbDouglas σ K' Li Ai) Ki * Ki / productionCobbDouglas σ Ki Li Ai
        = σ ∧
      log (Ai / Aj) = log (productionCobbDouglas σ Ki Li Ai / productionCobbDouglas σ Kj Lj Aj) -
        σ * log (Ki / Kj) - (1 - σ) * log (Li / Lj) := by
  have hYi : 0 < productionCobbDouglas σ Ki Li Ai := by unfold productionCobbDouglas; positivity
  have hYj : 0 < productionCobbDouglas σ Kj Lj Aj := by unfold productionCobbDouglas; positivity
  constructor
  · rw [(example_2_1_prices hKi hLi).1, div_eq_iff hYi.ne']
    unfold productionCobbDouglas
    refine hallJones_eq_of_log (by positivity) (by positivity) ?_
    rw [log_mul (by positivity) hKi.ne', log_mul (by positivity) (by positivity),
      log_mul hσ.ne' hAi.ne', log_rpow (by positivity), log_div hKi.ne' hLi.ne',
      log_mul hσ.ne' (by positivity), log_mul (by positivity) (by positivity),
      log_mul hAi.ne' (by positivity), log_rpow hKi, log_rpow hLi]
    ring
  · unfold productionCobbDouglas at hYi hYj ⊢
    have ei : log (Ai * Ki ^ σ * Li ^ (1 - σ)) = log Ai + σ * log Ki + (1 - σ) * log Li := by
      rw [log_mul (by positivity) (by positivity), log_mul hAi.ne' (by positivity), log_rpow hKi,
        log_rpow hLi]
    have ej : log (Aj * Kj ^ σ * Lj ^ (1 - σ)) = log Aj + σ * log Kj + (1 - σ) * log Lj := by
      rw [log_mul (by positivity) (by positivity), log_mul hAj.ne' (by positivity), log_rpow hKj,
        log_rpow hLj]
    rw [log_div hYi.ne' hYj.ne', ei, ej, log_div hAi.ne' hAj.ne', log_div hKi.ne' hKj.ne',
      log_div hLi.ne' hLj.ne']
    ring

/-- Acemoglu, Exercise 3.11 part 4, MS p. 128: if true efficiency units are `q_i H_i` (schooling
quality `q_i` unmeasured) and `Y_i = K_i^α (A q_i H_i)^{1−α}` with a common `A`, the
productivity estimated from measured `H_i`, `Â_i = (Y_i/K_i^α)^{1/(1−α)}/H_i`, equals `A q_i`;
so `Â_i/Â_j = q_i/q_j`, which differs from `1` whenever qualities differ. -/
theorem exercise_3_11_4 {α A Ki qi Hi Kj qj Hj : ℝ} (hα1 : α < 1) (hA : 0 < A) (hKi : 0 < Ki)
    (hqi : 0 < qi) (hHi : 0 < Hi) (hKj : 0 < Kj) (hqj : 0 < qj) (hHj : 0 < Hj) :
    (hallJonesOutput α Ki (A * qi) Hi / Ki ^ α) ^ (1 / (1 - α)) / Hi = A * qi ∧
      ((hallJonesOutput α Ki (A * qi) Hi / Ki ^ α) ^ (1 / (1 - α)) / Hi) /
          ((hallJonesOutput α Kj (A * qj) Hj / Kj ^ α) ^ (1 / (1 - α)) / Hj) = qi / qj := by
  have h1 : (1 - α) ≠ 0 := by linarith
  have est : ∀ {K q H' : ℝ}, 0 < K → 0 < q → 0 < H' →
      (hallJonesOutput α K (A * q) H' / K ^ α) ^ (1 / (1 - α)) / H' = A * q := by
    intro K q H' hK hq hH'
    have hY := hallJonesOutput_pos (α := α) hK (mul_pos hA hq) hH'
    refine hallJones_eq_of_log (by positivity) (by positivity) ?_
    rw [log_div (by positivity) hH'.ne', log_rpow (by positivity), log_div hY.ne' (by positivity),
      hallJonesOutput_log hK (mul_pos hA hq) hH', log_rpow hK, log_mul hA.ne' hq.ne']
    field_simp
    ring
  refine ⟨est hKi hqi hHi, ?_⟩
  rw [est hKi hqi hHi, est hKj hqj hHj]
  field_simp

end DevelopmentAccounting

end Acemoglu.SolowData
