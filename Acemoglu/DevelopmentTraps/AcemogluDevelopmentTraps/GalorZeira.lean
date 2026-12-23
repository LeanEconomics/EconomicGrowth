/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDevelopmentTraps.NoBorrowing

/-!
# Galor–Zeira: human capital with imperfect credit markets (Acemoglu §21.6.2, Exercises 21.10–21.12)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 21, subsection 21.6.2
(MS pp. 898–902), Exercise 21.10(3), 21.11 and 21.12 (MS pp. 918–919).

Wealth `x` (a bequest), lending rate `r`, borrowing rate `i > r`, unskilled wage `w_u` (earned in
both periods), skilled wage `w_s`, education cost `h`, bequest share `δ`.

* `section_21_6_2_indirect_utility`: the log warm-glow problem has value
  `log y + log((1-δ)^{1-δ}δ^δ)` and bequest `δ y` (the formulas for `U_s`, `b_s`, `U_u`, `b_u`,
  MS p. 899).
* `section_21_6_2_threshold`: a constrained agent (`x < h`) prefers to invest iff `x ≥ f`;
  `equation_21_55_unconstrained`: an unconstrained agent invests under (21.55);
  `section_21_6_2_f_lt_h`: `f < h` under (21.55).
* (21.56): `galorZeira_next`; `galorZeira_next_eq_max_min` (it is `max b_u (min b_s b_n)`),
  continuity and strict monotonicity.
* Steady states (survey error 8: they need `δ(1+r) < 1 < δ(1+i)`, `x̄_U < f` and `x̄_S > h`):
  `section_21_6_2_steady_states` (`x̄_U`, `x*`, `x̄_S` fixed, `f < x* < h`),
  `galorZeira_xS_gt_h_iff`
  (`x̄_S > h ⟺ δ w_s > h`).
* Basins (MS p. 901): `section_21_6_2_low_basin` (`x(0) < x*` ⇒ `x(t) → x̄_U`),
  `section_21_6_2_high_basin` (`x(0) > x*` ⇒ `x(t) → x̄_S`).
* "Such an intersection will exist when `i` is large enough" (MS p. 900) does not give two steady
  states: `section_21_6_2_large_i_printed_false` (with `δ w_s < h` no steady state `≥ h` exists for
  any `i`).
* Financial development (MS p. 901): `section_21_6_2_xstar_strictMono` (`x*` increases with `i`).
* Exercise 21.10(3): `exercise_21_10_3_poor`, `exercise_21_10_3_rich`.
* Exercise 21.11(1): `exercise_21_11_1` (small bounded wage noise keeps both traps);
  (2) partial: `exercise_21_11_2_reach`, `exercise_21_11_2_absorbing`; (3): `exercise_21_11_3`.
* Exercise 21.12: `exercise_21_12_1` (`i = r + m`), `exercise_21_12_2` (`i = r + M/(h - x)`, the
  investment decision no longer depends on `x`), `exercise_21_12_3` (credit limit from
  confiscation).
-/

namespace Acemoglu.DevelopmentTraps

open Set Filter Topology

section GalorZeira

/-- Acemoglu, §21.6.2, MS p. 899: the warm-glow log problem `max (1-δ) log c + δ log b`,
`c + b ≤ y`, has value `log y + log((1-δ)^{1-δ} δ^δ)`, attained at the bequest `b = δ y`. -/
theorem section_21_6_2_indirect_utility {δ y : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hy : 0 < y) :
    (1 - δ) * Real.log ((1 - δ) * y) + δ * Real.log (δ * y) =
        Real.log y + Real.log ((1 - δ) ^ (1 - δ) * δ ^ δ) ∧
      ∀ c b : ℝ, 0 < c → 0 < b → c + b ≤ y →
        (1 - δ) * Real.log c + δ * Real.log b ≤
          Real.log y + Real.log ((1 - δ) ^ (1 - δ) * δ ^ δ) := by
  have h1δ : 0 < 1 - δ := by linarith
  have heq : (1 - δ) * Real.log ((1 - δ) * y) + δ * Real.log (δ * y) =
      Real.log y + Real.log ((1 - δ) ^ (1 - δ) * δ ^ δ) := by
    rw [Real.log_mul h1δ.ne' hy.ne', Real.log_mul hδ0.ne' hy.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_rpow h1δ, Real.log_rpow hδ0]
    ring
  exact ⟨heq, fun c b hc hb hcb => heq ▸ noBorrowing_log_saving_optimal hδ0 hδ1 hc hb hcb⟩

/-- Income of a constrained agent who borrows `h - x` at rate `i` to invest. -/
def galorZeira_incomeS (i ws h x : ℝ) : ℝ := ws + (1 + i) * (x - h)

/-- Income of an agent who does not invest: saves `w_u + x` at `r`, earns `w_u` again. -/
def galorZeira_incomeU (r wu x : ℝ) : ℝ := (1 + r) * (wu + x) + wu

/-- Acemoglu, §21.6.2, MS p. 900: the threshold `f = ((2+r) w_u + (1+i) h - w_s)/(i - r)`. -/
noncomputable def galorZeira_f (r i wu ws h : ℝ) : ℝ := ((2 + r) * wu + (1 + i) * h - ws) / (i - r)

/-- Acemoglu, §21.6.2, MS p. 900: a constrained agent prefers investing iff `x ≥ f`
(comparison of incomes; equivalently of the indirect utilities `U_s ≥ U_u`, since both are
`log(income)` plus the same constant). -/
theorem section_21_6_2_threshold {r i wu ws h x : ℝ} (hir : r < i) :
    galorZeira_incomeU r wu x ≤ galorZeira_incomeS i ws h x ↔ galorZeira_f r i wu ws h ≤ x := by
  unfold galorZeira_incomeU galorZeira_incomeS galorZeira_f
  rw [div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- The same threshold for the indirect utilities when both incomes are positive. -/
theorem section_21_6_2_threshold_utility {r i wu ws h x : ℝ} (hir : r < i)
    (hS : 0 < galorZeira_incomeS i ws h x) (hU : 0 < galorZeira_incomeU r wu x) (K : ℝ) :
    Real.log (galorZeira_incomeU r wu x) + K ≤ Real.log (galorZeira_incomeS i ws h x) + K ↔
      galorZeira_f r i wu ws h ≤ x := by
  rw [add_le_add_iff_right, Real.log_le_log_iff hU hS, section_21_6_2_threshold hir]

/-- Acemoglu, (21.55), MS p. 899: an agent with `x ≥ h` (financing at `r`) strictly prefers to
invest iff `w_s - (1+r) h > (2+r) w_u`. -/
theorem equation_21_55_unconstrained {r wu ws h x : ℝ} :
    galorZeira_incomeU r wu x < ws + (1 + r) * (x - h) ↔ (2 + r) * wu < ws - (1 + r) * h := by
  unfold galorZeira_incomeU
  constructor <;> intro h <;> nlinarith

/-- Acemoglu, §21.6.2, MS p. 900 (Figure 21.9): under (21.55) and `i > r`, `f < h`. -/
theorem section_21_6_2_f_lt_h {r i wu ws h : ℝ} (hir : r < i)
    (h55 : (2 + r) * wu < ws - (1 + r) * h) : galorZeira_f r i wu ws h < h := by
  unfold galorZeira_f
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- Bequest of a non-investing agent. -/
def galorZeira_bu (δ r wu x : ℝ) : ℝ := δ * ((1 + r) * (wu + x) + wu)

/-- Bequest of a constrained investing agent. -/
def galorZeira_bs (δ i ws h x : ℝ) : ℝ := δ * (ws + (1 + i) * (x - h))

/-- Bequest of an unconstrained investing agent. -/
def galorZeira_bn (δ r ws h x : ℝ) : ℝ := δ * (ws + (1 + r) * (x - h))

/-- Acemoglu, (21.56), MS p. 900: the wealth dynamics. -/
noncomputable def galorZeira_next (δ r i wu ws h x : ℝ) : ℝ :=
  if x < galorZeira_f r i wu ws h then galorZeira_bu δ r wu x
  else if x < h then galorZeira_bs δ i ws h x else galorZeira_bn δ r ws h x

/-- Acemoglu, (21.56), MS p. 900: under (21.55) and `i > r` the map is
`max b_u (min b_s b_n)`; in particular it is continuous (the branches meet at `f` and `h`). -/
theorem galorZeira_next_eq_max_min {δ r i wu ws h : ℝ} (hδ : 0 < δ) (hir : r < i)
    (h55 : (2 + r) * wu < ws - (1 + r) * h) (x : ℝ) :
    galorZeira_next δ r i wu ws h x =
      max (galorZeira_bu δ r wu x) (min (galorZeira_bs δ i ws h x) (galorZeira_bn δ r ws h x)) := by
  have hfh := section_21_6_2_f_lt_h hir h55
  have hthr := fun y => section_21_6_2_threshold (wu := wu) (ws := ws) (h := h) (x := y) hir
  unfold galorZeira_next galorZeira_bu galorZeira_bs galorZeira_bn
  unfold galorZeira_incomeU galorZeira_incomeS at hthr
  split_ifs with h1 h2
  · have hlt : ws + (1 + i) * (x - h) < (1 + r) * (wu + x) + wu := by
      by_contra hc; exact absurd ((hthr x).mp (not_lt.mp hc)) (not_le.mpr h1)
    rw [min_eq_left (by nlinarith), max_eq_left (by nlinarith)]
  · have hle := (hthr x).mpr (not_lt.mp h1)
    have k0 : (i - r) * (x - h) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have k1 : δ * ((1 + i) * (x - h)) ≤ δ * ((1 + r) * (x - h)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hδ.le
    have k2 : δ * ((1 + r) * (wu + x) + wu) ≤ δ * (ws + (1 + i) * (x - h)) :=
      mul_le_mul_of_nonneg_left hle hδ.le
    rw [min_eq_left (by linarith), max_eq_right k2]
  · have k0 : 0 ≤ (i - r) * (x - h) := mul_nonneg (by linarith) (by linarith)
    have k1 : δ * ((1 + r) * (x - h)) ≤ δ * ((1 + i) * (x - h)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hδ.le
    have k2 : δ * ((1 + r) * (wu + x) + wu) ≤ δ * (ws + (1 + r) * (x - h)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hδ.le
    rw [min_eq_right (by linarith), max_eq_right k2]

theorem galorZeira_next_continuous {δ r i wu ws h : ℝ} (hδ : 0 < δ) (hir : r < i)
    (h55 : (2 + r) * wu < ws - (1 + r) * h) : Continuous (galorZeira_next δ r i wu ws h) := by
  have : galorZeira_next δ r i wu ws h = fun x =>
      max (galorZeira_bu δ r wu x) (min (galorZeira_bs δ i ws h x) (galorZeira_bn δ r ws h x)) :=
    funext (galorZeira_next_eq_max_min hδ hir h55)
  rw [this]
  unfold galorZeira_bu galorZeira_bs galorZeira_bn
  fun_prop

theorem galorZeira_next_strictMono {δ r i wu ws h : ℝ} (hδ : 0 < δ) (hr : -1 < r) (hir : r < i)
    (h55 : (2 + r) * wu < ws - (1 + r) * h) : StrictMono (galorZeira_next δ r i wu ws h) := by
  intro a b hab
  rw [galorZeira_next_eq_max_min hδ hir h55, galorZeira_next_eq_max_min hδ hir h55]
  unfold galorZeira_bu galorZeira_bs galorZeira_bn
  have h1 : 0 < δ * (1 + r) := mul_pos hδ (by linarith)
  have h2 : 0 < δ * (1 + i) := mul_pos hδ (by linarith)
  apply max_lt_max (by nlinarith)
  exact min_lt_min (by nlinarith) (by nlinarith)

/-- Acemoglu, §21.6.2, MS p. 900: the low steady state `x̄_U = δ(2+r) w_u/(1 - δ(1+r))`. -/
noncomputable def galorZeira_xU (δ r wu : ℝ) : ℝ := δ * (2 + r) * wu / (1 - δ * (1 + r))

/-- Acemoglu, §21.6.2, MS p. 900: the high steady state `x̄_S = δ(w_s - (1+r)h)/(1 - δ(1+r))`. -/
noncomputable def galorZeira_xS (δ r ws h : ℝ) : ℝ := δ * (ws - (1 + r) * h) / (1 - δ * (1 + r))

/-- Acemoglu, §21.6.2, MS p. 900: the unstable steady state `x* = δ(w_s - (1+i)h)/(1 - δ(1+i))`
(the fixed point of the steep branch `b_s`). -/
noncomputable def galorZeira_xstar (δ i ws h : ℝ) : ℝ :=
  δ * (ws - (1 + i) * h) / (1 - δ * (1 + i))

/-- `x̄_S > h` exactly when `δ w_s > h` (for `δ(1+r) < 1`). -/
theorem galorZeira_xS_gt_h_iff {δ r ws h : ℝ} (hc : δ * (1 + r) < 1) :
    h < galorZeira_xS δ r ws h ↔ h < δ * ws := by
  unfold galorZeira_xS
  rw [lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- The hypotheses under which (21.56) has the three steady states of Figure 21.9 (survey
error 8). -/
structure GalorZeiraParams (δ r i wu ws h : ℝ) : Prop where
  delta_pos : 0 < δ
  r_gt : -1 < r
  wage_pos : 0 < wu
  assumption_21_55 : (2 + r) * wu < ws - (1 + r) * h
  lending_contracts : δ * (1 + r) < 1
  borrowing_expands : 1 < δ * (1 + i)
  low_below_f : galorZeira_xU δ r wu < galorZeira_f r i wu ws h
  high_above_h : h < galorZeira_xS δ r ws h

theorem GalorZeiraParams.r_lt_i {δ r i wu ws h : ℝ} (P : GalorZeiraParams δ r i wu ws h) :
    r < i := by
  by_contra hc
  have : δ * (1 + i) ≤ δ * (1 + r) :=
    mul_le_mul_of_nonneg_left (by linarith [not_lt.mp hc]) P.delta_pos.le
  linarith [P.lending_contracts, P.borrowing_expands]

/-- Acemoglu, §21.6.2, MS pp. 900–901 (Figure 21.9): `x̄_U < f < x* < h < x̄_S`, and the three are
steady states of (21.56). -/
theorem section_21_6_2_steady_states {δ r i wu ws h : ℝ} (P : GalorZeiraParams δ r i wu ws h) :
    galorZeira_xU δ r wu < galorZeira_f r i wu ws h ∧
      galorZeira_f r i wu ws h < galorZeira_xstar δ i ws h ∧ galorZeira_xstar δ i ws h < h ∧
      h < galorZeira_xS δ r ws h ∧
      galorZeira_next δ r i wu ws h (galorZeira_xU δ r wu) = galorZeira_xU δ r wu ∧
      galorZeira_next δ r i wu ws h (galorZeira_xstar δ i ws h) = galorZeira_xstar δ i ws h ∧
      galorZeira_next δ r i wu ws h (galorZeira_xS δ r ws h) = galorZeira_xS δ r ws h := by
  have hir := P.r_lt_i
  have hc := P.lending_contracts
  have he := P.borrowing_expands
  have hδ := P.delta_pos
  have hU := P.low_below_f
  have hS := P.high_above_h
  have hfh := section_21_6_2_f_lt_h hir P.assumption_21_55
  set f := galorZeira_f r i wu ws h with hf
  have hfdef : f * (i - r) = (2 + r) * wu + (1 + i) * h - ws := by
    rw [hf, galorZeira_f, div_mul_cancel₀ _ (by linarith)]
  have hUdef : galorZeira_xU δ r wu * (1 - δ * (1 + r)) = δ * (2 + r) * wu := by
    unfold galorZeira_xU; field_simp [show (1 - δ * (1 + r)) ≠ 0 by linarith]
  have hSdef : galorZeira_xS δ r ws h * (1 - δ * (1 + r)) = δ * (ws - (1 + r) * h) := by
    unfold galorZeira_xS; field_simp [show (1 - δ * (1 + r)) ≠ 0 by linarith]
  have hstar : galorZeira_xstar δ i ws h * (1 - δ * (1 + i)) = δ * (ws - (1 + i) * h) := by
    unfold galorZeira_xstar; field_simp [show (1 - δ * (1 + i)) ≠ 0 by linarith]
  set xU := galorZeira_xU δ r wu
  set xS := galorZeira_xS δ r ws h
  set xs := galorZeira_xstar δ i ws h
  -- b_s(f) = b_u(f) < f, since f > x̄_U and b_u contracts
  have hbsf : δ * (ws + (1 + i) * (f - h)) < f := by nlinarith
  have hbsh : h < δ * ws := (galorZeira_xS_gt_h_iff hc).mp hS
  have hxs_gt_f : f < xs := by nlinarith
  have hxs_lt_h : xs < h := by nlinarith
  refine ⟨hU, hxs_gt_f, hxs_lt_h, hS, ?_, ?_, ?_⟩
  · rw [galorZeira_next, ite_eq_left hU, galorZeira_bu]; nlinarith
  · rw [galorZeira_next, ite_eq_right (not_lt.mpr hxs_gt_f.le), ite_eq_left hxs_lt_h,
      galorZeira_bs]; nlinarith
  · rw [galorZeira_next, ite_eq_right (by linarith), ite_eq_right (by linarith), galorZeira_bn]
    nlinarith

/-- Acemoglu, §21.6.2, MS p. 901: the position of the map relative to the 45° line. -/
theorem galorZeira_next_sign {δ r i wu ws h : ℝ} (P : GalorZeiraParams δ r i wu ws h) (x : ℝ) :
    (x < galorZeira_xU δ r wu → x < galorZeira_next δ r i wu ws h x) ∧
      (galorZeira_xU δ r wu < x → x < galorZeira_xstar δ i ws h →
        galorZeira_next δ r i wu ws h x < x) ∧
      (galorZeira_xstar δ i ws h < x → x < galorZeira_xS δ r ws h →
        x < galorZeira_next δ r i wu ws h x) ∧
      (galorZeira_xS δ r ws h < x → galorZeira_next δ r i wu ws h x < x) := by
  obtain ⟨hU, hfx, hxh, hS, -, -, -⟩ := section_21_6_2_steady_states P
  have hc := P.lending_contracts
  have he := P.borrowing_expands
  have hUdef : galorZeira_xU δ r wu * (1 - δ * (1 + r)) = δ * (2 + r) * wu := by
    unfold galorZeira_xU; field_simp [show (1 - δ * (1 + r)) ≠ 0 by linarith]
  have hSdef : galorZeira_xS δ r ws h * (1 - δ * (1 + r)) = δ * (ws - (1 + r) * h) := by
    unfold galorZeira_xS; field_simp [show (1 - δ * (1 + r)) ≠ 0 by linarith]
  have hstar : galorZeira_xstar δ i ws h * (1 - δ * (1 + i)) = δ * (ws - (1 + i) * h) := by
    unfold galorZeira_xstar; field_simp [show (1 - δ * (1 + i)) ≠ 0 by linarith]
  set f := galorZeira_f r i wu ws h
  set xU := galorZeira_xU δ r wu
  set xS := galorZeira_xS δ r ws h
  set xs := galorZeira_xstar δ i ws h
  unfold galorZeira_next galorZeira_bu galorZeira_bs galorZeira_bn
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
  · rw [ite_eq_left (by linarith)]; nlinarith
  · split_ifs with ha hb
    · nlinarith
    · nlinarith
    · exact absurd (h2.trans hxh) hb
  · rw [ite_eq_right (by linarith)]
    split_ifs with hb
    · nlinarith
    · nlinarith
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]; nlinarith

/-- Acemoglu, §21.6.2, MS p. 901: every dynasty with `x(0) < x*` converges to `x̄_U`. -/
theorem section_21_6_2_low_basin {δ r i wu ws h : ℝ} (P : GalorZeiraParams δ r i wu ws h)
    {x : ℕ → ℝ} (hsucc : ∀ t, x (t + 1) = galorZeira_next δ r i wu ws h (x t))
    (h0 : x 0 < galorZeira_xstar δ i ws h) :
    Tendsto x atTop (𝓝 (galorZeira_xU δ r wu)) ∧ ∀ t, x t < galorZeira_xstar δ i ws h := by
  obtain ⟨hU, hfx, _, _, hfixU, hfixs, _⟩ := section_21_6_2_steady_states P
  have hsign := galorZeira_next_sign P
  have hmono := galorZeira_next_strictMono P.delta_pos P.r_gt P.r_lt_i P.assumption_21_55
  have hcont := galorZeira_next_continuous P.delta_pos P.r_lt_i P.assumption_21_55
  set T := galorZeira_next δ r i wu ws h
  set xs := galorZeira_xstar δ i ws h
  set xU := galorZeira_xU δ r wu
  -- reflect about `x*`: `y = x* - x`
  let g : ℝ → ℝ := fun y => xs - T (xs - y)
  have hg_mono : StrictMonoOn g (Ioi 0) := fun a _ b _ hab => by
    simp only [g]; linarith [hmono (show xs - b < xs - a by linarith)]
  have hg_cont : ContinuousOn g (Ioi 0) := by
    exact (continuous_const.sub (hcont.comp (continuous_const.sub continuous_id))).continuousOn
  have hys : 0 < xs - xU := by linarith
  have hgfix : g (xs - xU) = xs - xU := by simp only [g, sub_sub_cancel, hfixU]
  have hbelow : ∀ y, 0 < y → y < xs - xU → y < g y := by
    intro y hy hy2
    have := (hsign (xs - y)).2.1 (by linarith) (by linarith)
    simp only [g]; linarith
  have habove : ∀ y, xs - xU < y → g y < y := by
    intro y hy
    have := (hsign (xs - y)).1 (by linarith)
    simp only [g]; linarith
  let z : ℕ → ℝ := fun t => xs - x t
  have hz0 : 0 < z 0 := by simp only [z]; linarith
  have hzs : ∀ t, z (t + 1) = g (z t) := fun t => by simp only [z, g, hsucc, sub_sub_cancel]
  obtain ⟨hpos, -, -, -, -, hlim⟩ := Solow1956.DiscreteTime.Map.attracting_orbit hg_mono hg_cont
    hys hgfix hbelow habove hz0 hzs
  refine ⟨?_, fun t => by have := hpos t; simp only [z] at this; linarith⟩
  have : Tendsto (fun t => xs - z t) atTop (𝓝 (xs - (xs - xU))) := tendsto_const_nhds.sub hlim
  simpa [z] using this

/-- Acemoglu, §21.6.2, MS p. 901: every dynasty with `x(0) > x*` converges to `x̄_S`. -/
theorem section_21_6_2_high_basin {δ r i wu ws h : ℝ} (P : GalorZeiraParams δ r i wu ws h)
    {x : ℕ → ℝ} (hsucc : ∀ t, x (t + 1) = galorZeira_next δ r i wu ws h (x t))
    (h0 : galorZeira_xstar δ i ws h < x 0) :
    Tendsto x atTop (𝓝 (galorZeira_xS δ r ws h)) ∧ ∀ t, galorZeira_xstar δ i ws h < x t := by
  obtain ⟨_, _, hxh, hS, _, hfixs, hfixS⟩ := section_21_6_2_steady_states P
  have hsign := galorZeira_next_sign P
  have hmono := galorZeira_next_strictMono P.delta_pos P.r_gt P.r_lt_i P.assumption_21_55
  have hcont := galorZeira_next_continuous P.delta_pos P.r_lt_i P.assumption_21_55
  set T := galorZeira_next δ r i wu ws h
  set xs := galorZeira_xstar δ i ws h
  set xS := galorZeira_xS δ r ws h
  let g : ℝ → ℝ := fun y => T (xs + y) - xs
  have hg_mono : StrictMonoOn g (Ioi 0) := fun a _ b _ hab => by
    simp only [g]; linarith [hmono (show xs + a < xs + b by linarith)]
  have hg_cont : ContinuousOn g (Ioi 0) :=
    ((hcont.comp (continuous_const.add continuous_id)).sub continuous_const).continuousOn
  have hys : 0 < xS - xs := by linarith
  have hgfix : g (xS - xs) = xS - xs := by simp only [g, add_sub_cancel, hfixS]
  have hbelow : ∀ y, 0 < y → y < xS - xs → y < g y := by
    intro y hy hy2
    have := (hsign (xs + y)).2.2.1 (by linarith) (by linarith)
    simp only [g]; linarith
  have habove : ∀ y, xS - xs < y → g y < y := by
    intro y hy
    have := (hsign (xs + y)).2.2.2 (by linarith)
    simp only [g]; linarith
  let z : ℕ → ℝ := fun t => x t - xs
  have hz0 : 0 < z 0 := by simp only [z]; linarith
  have hzs : ∀ t, z (t + 1) = g (z t) := fun t => by simp only [z, g, hsucc, add_sub_cancel]
  obtain ⟨hpos, -, -, -, -, hlim⟩ := Solow1956.DiscreteTime.Map.attracting_orbit hg_mono hg_cont
    hys hgfix hbelow habove hz0 hzs
  refine ⟨?_, fun t => by have := hpos t; simp only [z] at this; linarith⟩
  have : Tendsto (fun t => z t + xs) atTop (𝓝 ((xS - xs) + xs)) := hlim.add tendsto_const_nhds
  simpa [z] using this

/-- An economy satisfying all the hypotheses: `δ = 1/2`, `r = 0`, `i = 3`, `w_u = 1`, `w_s = 30`,
`h = 10` (`x̄_U = 2`, `f = 4`, `x* = 5`, `x̄_S = 20`). -/
theorem galorZeira_params_instance : GalorZeiraParams (1 / 2) 0 3 1 30 10 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · unfold galorZeira_xU galorZeira_f; norm_num
  · unfold galorZeira_xS; norm_num

/-- Acemoglu, §21.6.2, MS p. 900: "such an intersection will exist when the borrowing interest
rate, `i`, is large enough" — read as "for large `i` the map has the high steady state", false:
with `δ w_s < h` (here `δ = 1/2`, `r = 0`, `w_u = 1`, `w_s = 15`, `h = 10`, which satisfy (21.55)),
no `x ≥ h` is a steady state for any `i > r`. The high steady state needs `δ w_s > h`
(`galorZeira_xS_gt_h_iff`). -/
theorem section_21_6_2_large_i_printed_false :
    (2 + 0) * (1 : ℝ) < 15 - (1 + 0) * 10 ∧
      ¬ ∃ I : ℝ, ∀ i > I, ∃ x, 10 ≤ x ∧ galorZeira_next (1 / 2) 0 i 1 15 10 x = x := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨I, hI⟩
  obtain ⟨x, hx, hfix⟩ := hI (max I 0 + 1) (by linarith [le_max_left I 0])
  have hi : (0 : ℝ) < max I 0 + 1 := by linarith [le_max_right I 0]
  have hfh := section_21_6_2_f_lt_h (r := 0) (i := max I 0 + 1) (wu := 1) (ws := 15) (h := 10)
    hi (by norm_num)
  rw [galorZeira_next, ite_eq_right (by linarith), ite_eq_right (by linarith), galorZeira_bn]
    at hfix
  linarith

/-- Acemoglu, §21.6.2, MS p. 901 (financial development): when `δ w_s > h` the unstable steady
state `x*` is strictly increasing in the borrowing rate `i`, so a smaller wedge `i - r` shrinks
the basin of the poverty trap. -/
theorem section_21_6_2_xstar_strictMono {δ ws h i i' : ℝ} (hδ : 0 < δ) (hws : h < δ * ws)
    (hi : 1 < δ * (1 + i)) (hii : i < i') :
    galorZeira_xstar δ i ws h < galorZeira_xstar δ i' ws h := by
  have hi' : 1 < δ * (1 + i') := by nlinarith
  unfold galorZeira_xstar
  rw [← neg_div_neg_eq, ← neg_div_neg_eq (δ * (ws - (1 + i') * h)),
    div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos (mul_pos hδ (sub_pos.mpr hii)) (sub_pos.mpr hws)]

/-- Acemoglu, Exercise 21.10(3), MS p. 918, poor economy: in the Galor–Zeira model (limits `x̄_U`,
`x̄_S`, threshold `x*`), greater dispersion of a uniform initial wealth distribution raises
long-run average wealth when mean wealth is below `x*`. -/
theorem exercise_21_10_3_poor {δ r i wu ws h x0 ψ ψ' : ℝ} (P : GalorZeiraParams δ r i wu ws h)
    (hpoor : x0 < galorZeira_xstar δ i ws h) (hψ : galorZeira_xstar δ i ws h - x0 ≤ ψ)
    (hψψ : ψ < ψ') :
    noBorrowing_longRunMean (galorZeira_xU δ r wu) (galorZeira_xS δ r ws h)
        (noBorrowing_uniformShare x0 ψ (galorZeira_xstar δ i ws h)) <
      noBorrowing_longRunMean (galorZeira_xU δ r wu) (galorZeira_xS δ r ws h)
        (noBorrowing_uniformShare x0 ψ' (galorZeira_xstar δ i ws h)) := by
  obtain ⟨hU, hfx, hxh, hS, -⟩ := section_21_6_2_steady_states P
  exact exercise_21_10_poor (by linarith) hpoor hψ hψψ

/-- Acemoglu, Exercise 21.10(3), MS p. 918, rich economy (mean wealth above `x*`). -/
theorem exercise_21_10_3_rich {δ r i wu ws h x0 ψ ψ' : ℝ} (P : GalorZeiraParams δ r i wu ws h)
    (hrich : galorZeira_xstar δ i ws h < x0) (hψ : x0 - galorZeira_xstar δ i ws h ≤ ψ)
    (hψψ : ψ < ψ') :
    noBorrowing_longRunMean (galorZeira_xU δ r wu) (galorZeira_xS δ r ws h)
        (noBorrowing_uniformShare x0 ψ' (galorZeira_xstar δ i ws h)) <
      noBorrowing_longRunMean (galorZeira_xU δ r wu) (galorZeira_xS δ r ws h)
        (noBorrowing_uniformShare x0 ψ (galorZeira_xstar δ i ws h)) := by
  obtain ⟨hU, hfx, hxh, hS, -⟩ := section_21_6_2_steady_states P
  exact exercise_21_10_rich (by linarith) hrich hψ hψψ

/-- Exercise 21.11: wealth dynamics when the unskilled wage is `w_u + ε`. With the
risk-neutral utility (21.68) the investment decision compares expected incomes, so the
threshold stays at `f`; the bequest of a non-investor is `b_u(x) + δ(2+r)ε`. -/
noncomputable def galorZeira_noisyNext (δ r i wu ws h ε x : ℝ) : ℝ :=
  if x < galorZeira_f r i wu ws h then galorZeira_bu δ r wu x + δ * (2 + r) * ε
  else galorZeira_next δ r i wu ws h x

theorem galorZeira_noisyNext_close {δ r i wu ws h ε : ℝ} (hδ : 0 < δ) (hr : -1 < r) (x : ℝ) :
    |galorZeira_noisyNext δ r i wu ws h ε x - galorZeira_next δ r i wu ws h x| ≤
      δ * (2 + r) * |ε| := by
  unfold galorZeira_noisyNext
  split_ifs with hx
  · rw [galorZeira_next, ite_eq_left hx, add_sub_cancel_left, abs_mul,
      abs_of_pos (mul_pos hδ (by linarith))]
  · rw [sub_self, abs_zero]
    exact mul_nonneg (mul_pos hδ (by linarith)).le (abs_nonneg _)

/-- Acemoglu, Exercise 21.11(1), MS p. 918: with wage shocks in `[-ψ, ψ]` and `ψ` small enough,
the two traps survive: dynasties starting at or below `a = (x̄_U + f)/2` never invest, and those
starting at or above `b = (h + x̄_S)/2` always invest, whatever the realised shocks. -/
theorem exercise_21_11_1 {δ r i wu ws h : ℝ} (P : GalorZeiraParams δ r i wu ws h) :
    ∃ ψbar > 0, ∀ ψ, ψ < ψbar → ∀ (ε : ℕ → ℝ), (∀ t, |ε t| ≤ ψ) →
      ∀ x : ℕ → ℝ, (∀ t, x (t + 1) = galorZeira_noisyNext δ r i wu ws h (ε t) (x t)) →
        (x 0 ≤ (galorZeira_xU δ r wu + galorZeira_f r i wu ws h) / 2 →
          ∀ t, x t < galorZeira_f r i wu ws h) ∧
        (h + galorZeira_xS δ r ws h ≤ 2 * x 0 → ∀ t, h < x t) := by
  obtain ⟨hU, hfx, hxh, hS, -⟩ := section_21_6_2_steady_states P
  have hsign := galorZeira_next_sign P
  have hmono := galorZeira_next_strictMono P.delta_pos P.r_gt P.r_lt_i P.assumption_21_55
  set T := galorZeira_next δ r i wu ws h
  set a := (galorZeira_xU δ r wu + galorZeira_f r i wu ws h) / 2
  set b := (h + galorZeira_xS δ r ws h) / 2
  have hκ : 0 < δ * (2 + r) := mul_pos P.delta_pos (by linarith [P.r_gt])
  have hTa : T a < a := (hsign a).2.1 (by simp only [a]; linarith) (by simp only [a]; linarith)
  have hTb : b < T b := (hsign b).2.2.1 (by simp only [b]; linarith) (by simp only [b]; linarith)
  refine ⟨min (a - T a) (T b - b) / (δ * (2 + r)),
    div_pos (lt_min (by linarith) (by linarith)) hκ, fun ψ hψ ε hε x hx => ⟨?_, ?_⟩⟩
  · have hψ' : δ * (2 + r) * ψ < a - T a := by
      have := (lt_div_iff₀ hκ).mp hψ; nlinarith [min_le_left (a - T a) (T b - b)]
    intro h0
    have hall : ∀ t, x t ≤ a := by
      intro t
      induction t with
      | zero => exact h0
      | succ n ih =>
        rw [hx]
        have hc := (abs_le.mp (galorZeira_noisyNext_close (ε := ε n) (i := i) (wu := wu)
          (ws := ws) (h := h) P.delta_pos P.r_gt (x n))).2
        have hm : T (x n) ≤ T a := hmono.monotone ih
        have he : δ * (2 + r) * |ε n| ≤ δ * (2 + r) * ψ :=
          mul_le_mul_of_nonneg_left (hε n) hκ.le
        linarith
    exact fun t => (hall t).trans_lt (by simp only [a]; linarith)
  · have hψ' : δ * (2 + r) * ψ < T b - b := by
      have := (lt_div_iff₀ hκ).mp hψ; nlinarith [min_le_right (a - T a) (T b - b)]
    intro h0
    have hall : ∀ t, b ≤ x t := by
      intro t
      induction t with
      | zero => simp only [b]; linarith
      | succ n ih =>
        rw [hx]
        have hc := (abs_le.mp (galorZeira_noisyNext_close (ε := ε n) (i := i) (wu := wu)
          (ws := ws) (h := h) P.delta_pos P.r_gt (x n))).1
        have hm : T b ≤ T (x n) := hmono.monotone ih
        have he : δ * (2 + r) * |ε n| ≤ δ * (2 + r) * ψ :=
          mul_le_mul_of_nonneg_left (hε n) hκ.le
        linarith
    exact fun t => (show h < b by simp only [b]; linarith).trans_le (hall t)

/-- Acemoglu, Exercise 21.11(2), MS p. 919, deterministic core (partial): if shocks are unbounded
above, from any wealth `x < f` some shock value lifts next-period wealth to at least `h`. -/
theorem exercise_21_11_2_reach {δ r i wu ws h : ℝ} (hδ : 0 < δ) (hr : -1 < r) (x : ℝ) :
    ∃ ε0 : ℝ, ∀ ε ≥ ε0, x < galorZeira_f r i wu ws h →
      h ≤ galorZeira_noisyNext δ r i wu ws h ε x := by
  have hκ : 0 < δ * (2 + r) := mul_pos hδ (by linarith)
  refine ⟨(h - galorZeira_bu δ r wu x) / (δ * (2 + r)), fun ε hε hx => ?_⟩
  rw [galorZeira_noisyNext, ite_eq_left hx]
  have := (div_le_iff₀ hκ).mp hε
  linarith

/-- Acemoglu, Exercise 21.11(2), MS p. 919 (partial): skilled dynasties face no shock, and when
`δ w_s > h` the region `x ≥ h` is absorbing, so a dynasty that once reaches `h` stays skilled. -/
theorem exercise_21_11_2_absorbing {δ r i wu ws h ε x : ℝ} (hδ : 0 < δ) (hr : -1 < r)
    (hir : r < i) (h55 : (2 + r) * wu < ws - (1 + r) * h) (hws : h < δ * ws) (hx : h ≤ x) :
    h < galorZeira_noisyNext δ r i wu ws h ε x := by
  have hfh := section_21_6_2_f_lt_h hir h55
  rw [galorZeira_noisyNext, ite_eq_right (by linarith), galorZeira_next, ite_eq_right (by linarith),
    ite_eq_right (by linarith), galorZeira_bn]
  have : 0 ≤ δ * ((1 + r) * (x - h)) := mul_nonneg hδ.le (mul_nonneg (by linarith) (by linarith))
  nlinarith

/-- Acemoglu, Exercise 21.11(3), MS p. 919: with (21.68) the indirect utility is income itself,
`(1-δ)^{-(1-δ)} δ^{-δ} ((1-δ) y)^{1-δ} (δ y)^δ = y`, so investment under wage risk compares
expected incomes (risk neutrality), which keeps the threshold `f`. -/
theorem exercise_21_11_3 {δ y : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hy : 0 < y) :
    (1 - δ) ^ (-(1 - δ)) * δ ^ (-δ) * (((1 - δ) * y) ^ (1 - δ) * (δ * y) ^ δ) = y := by
  have h1δ : 0 < 1 - δ := by linarith
  rw [Real.mul_rpow h1δ.le hy.le, Real.mul_rpow hδ0.le hy.le, Real.rpow_neg h1δ.le,
    Real.rpow_neg hδ0.le]
  have hy' : y ^ (1 - δ) * y ^ δ = y := by
    rw [← Real.rpow_add hy, sub_add_cancel, Real.rpow_one]
  have ha : 0 < (1 - δ) ^ (1 - δ) := by positivity
  have hb : 0 < δ ^ δ := by positivity
  calc ((1 - δ) ^ (1 - δ))⁻¹ * (δ ^ δ)⁻¹ * ((1 - δ) ^ (1 - δ) * y ^ (1 - δ) * (δ ^ δ * y ^ δ))
      = y ^ (1 - δ) * y ^ δ := by field_simp
    _ = y := hy'

/-- Acemoglu, Exercise 21.12(1), MS p. 919: with monitoring cost `m` per unit lent and Bertrand
competition, a monitored loan of size `L > 0` makes zero profit iff `i = r + m`; an unmonitored
loan is never repaid and loses `(1+r) L`. Hence `i > r` iff `m > 0`. -/
theorem exercise_21_12_1 {r m i L : ℝ} (hr : -1 < r) (hL : 0 < L) :
    ((1 + i) * L - (1 + r) * L - m * L = 0 ↔ i = r + m) ∧ 0 - (1 + r) * L < 0 ∧
      (i = r + m → (r < i ↔ 0 < m)) := by
  refine ⟨⟨fun h => ?_, fun h => by rw [h]; ring⟩, by nlinarith, fun h => by rw [h]; constructor <;>
    intro <;> linarith⟩
  have : (i - r - m) * L = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · linarith
  · linarith

/-- Acemoglu, Exercise 21.12(2), MS p. 919: with a fixed monitoring cost `M`, zero profit on a loan
of `h - x > 0` gives `i = r + M/(h - x)` (the book writes `x - h`, the negative of the loan); the
constrained investor's income is `w_s - (1+r)(h - x) - M`, so investing beats not investing iff
`w_s - (1+r) h - M ≥ (2+r) w_u`, a condition independent of wealth `x`. -/
theorem exercise_21_12_2 {r M i h x wu ws : ℝ} (hx : x < h) :
    ((1 + i) * (h - x) - (1 + r) * (h - x) - M = 0 ↔ i = r + M / (h - x)) ∧
      (i = r + M / (h - x) →
        (galorZeira_incomeU r wu x ≤ galorZeira_incomeS i ws h x ↔
          (2 + r) * wu ≤ ws - (1 + r) * h - M)) := by
  have hL : 0 < h - x := by linarith
  refine ⟨⟨fun hz => ?_, fun hi => ?_⟩, fun hi => ?_⟩
  · field_simp; linarith
  · rw [hi]; field_simp; ring
  · unfold galorZeira_incomeU galorZeira_incomeS
    rw [hi]
    have : (1 + (r + M / (h - x))) * (x - h) = (1 + r) * (x - h) - M := by field_simp; ring
    rw [this]
    constructor <;> intro <;> linarith

/-- Acemoglu, Exercise 21.12(3), MS p. 919: if a defaulter keeps his income `w_s` but is caught with
probability `p` and loses a fraction `λ`, repaying a loan `h - x` at rate `r` is incentive
compatible iff `(1+r)(h - x) ≤ p λ w_s`, i.e. iff wealth is at least `h - pλw_s/(1+r)`: borrowing is
rationed at the lending rate instead of priced by a wedge. -/
theorem exercise_21_12_3 {r p lam ws h x : ℝ} (hr : -1 < r) :
    ((1 - p) * ws + p * (1 - lam) * ws ≤ ws - (1 + r) * (h - x) ↔
        (1 + r) * (h - x) ≤ p * lam * ws) ∧
      ((1 + r) * (h - x) ≤ p * lam * ws ↔ h - p * lam * ws / (1 + r) ≤ x) := by
  refine ⟨by constructor <;> intro <;> nlinarith, ?_⟩
  rw [show h - p * lam * ws / (1 + r) ≤ x ↔ h - x ≤ p * lam * ws / (1 + r) by
    constructor <;> intro <;> linarith, le_div_iff₀ (by linarith), mul_comm (h - x)]

end GalorZeira

end Acemoglu.DevelopmentTraps
