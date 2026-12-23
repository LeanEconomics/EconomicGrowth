/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluPoliticalInstitutions.SclerosisModel

/-!
# Entry barriers and multiple equilibrium wages; Exercises 23.1, 23.6, 23.13 (Acemoglu, §23.8)

Acemoglu, *Introduction to Modern Economic Growth*, Exercises 23.1, 23.6 and 23.13
(MS pp. 1090–1093).

* Exercise 23.13 (two-period entry model; each entrepreneur hires one worker and earns `ca` from
  talent `a`, entry cost `b`, talent CDF `G`).
  - (1) One period: with `G` continuous and strictly increasing the equilibrium wage exists and is
    unique (`exercise_23_13_1`). For a merely continuous CDF it need not be unique
    (`exercise_23_13_1_printed_false`: a CDF flat at the median).
  - (2) Second period without deaths: the equilibrium wages form the interval
    `[(cā − b)/2, cā/2]` (`exercise_23_13_2`); the first-period wage that makes the marginal type
    indifferent depends strictly on the selected second-period wage (`exercise_23_13_2_initial`).
  - (3) With deaths `ε ∈ (0, 1)` the second-period wage is unique, `(cā − b)/2`
    (`exercise_23_13_3`).
  - (4) The `ε → 0` limit selects the lower end, the only lower-hemicontinuous point
    (`exercise_23_13_4`).
* Exercise 23.6 (partial): with unbounded firm size, maximal profits are linear in `l`, unbounded
  above whenever `w < π` (`exercise_23_6_1`); with `l ∈ [L̲, L̄]` an operating firm hires `L̄`
  whenever `w < π` and does not operate when `w > π` (`exercise_23_6_3`).
* Exercise 23.1 (partial): a group facing expected tax share `s < 1` invests less and produces less
  than at the first best (`exercise_23_1_1_underinvest`, strict under first-order conditions:
  `exercise_23_1_1_strict`); without expropriation the asset stocks, hence output, are constant
  (`exercise_23_1_1_constant`); with expropriation the total stock is conserved
  (`exercise_23_1_2_conserved`); the group in power taxes the other at the cap
  (`exercise_23_1_1_tax`).
-/

namespace Acemoglu.PoliticalInstitutions

open Set Real Filter Topology Acemoglu.PoliticalEconomy

section OnePeriod

/-- Exercise 23.13(1): one-period equilibrium. Agents with talent `a` become entrepreneurs iff
`ca − w − b ≥ w`, i.e. `a ≥ (2w + b)/c`; their mass is `1 − G((2w + b)/c)`; each hires one worker
from the remaining agents. Labour demand at most supply, and a positive wage clears the market. -/
def entryBarrier_IsEqm1 (G : ℝ → ℝ) (c b w : ℝ) : Prop :=
  0 ≤ w ∧ 2 * (1 - G ((2 * w + b) / c)) ≤ 1 ∧ (0 < w → 2 * (1 - G ((2 * w + b) / c)) = 1)

/-- Acemoglu, Exercise 23.13(1), MS p. 1092: with `G` continuous and strictly increasing and some
talent level above the median, there is a unique equilibrium wage. -/
theorem exercise_23_13_1 {G : ℝ → ℝ} {c b : ℝ} (hc : 0 < c) (hG : StrictMono G)
    (hGc : Continuous G) (hhi : ∃ a, 1 / 2 ≤ G a) :
    (∃ w, entryBarrier_IsEqm1 G c b w) ∧
      ∀ w1 w2, entryBarrier_IsEqm1 G c b w1 → entryBarrier_IsEqm1 G c b w2 → w1 = w2 := by
  constructor
  · by_cases h0 : 1 / 2 ≤ G (b / c)
    · refine ⟨0, le_rfl, ?_, fun h => absurd h (lt_irrefl _)⟩
      rw [mul_zero, zero_add]; linarith
    · push Not at h0
      obtain ⟨a, ha⟩ := hhi
      have hab : b / c ≤ a := by
        by_contra hn; push Not at hn; linarith [hG hn]
      obtain ⟨x, hx, hGx⟩ := intermediate_value_Icc hab hGc.continuousOn ⟨h0.le, ha⟩
      have hxb : b / c < x := lt_of_le_of_ne hx.1 (fun h => by rw [← h] at hGx; linarith)
      have hw : 0 < (c * x - b) / 2 := by
        rw [div_lt_iff₀ hc] at hxb; linarith
      have hx' : (2 * ((c * x - b) / 2) + b) / c = x := by field_simp; ring
      refine ⟨(c * x - b) / 2, hw.le, ?_, fun _ => ?_⟩ <;> rw [hx', hGx] <;> norm_num
  · intro w1 w2 h1 h2
    have key : ∀ u v, entryBarrier_IsEqm1 G c b u → entryBarrier_IsEqm1 G c b v → u < v →
        False := by
      intro u v hu hv huv
      have hv0 : 0 < v := lt_of_le_of_lt hu.1 huv
      have hGv := hv.2.2 hv0
      have hlt : (2 * u + b) / c < (2 * v + b) / c := by
        apply div_lt_div_of_pos_right _ hc; linarith
      have := hG hlt
      linarith [hu.2.1]
    rcases lt_trichotomy w1 w2 with h | h | h
    · exact (key _ _ h1 h2 h).elim
    · exact h
    · exact (key _ _ h2 h1 h).elim

/-- The CDF with no mass on `[1, 2]`: uniform half-mass on `[0, 1]` and on `[2, 3]`. -/
noncomputable def entryBarrier_flatG (a : ℝ) : ℝ :=
  min (max a 0) 1 / 2 + min (max (a - 2) 0) 1 / 2

/-- Acemoglu, Exercise 23.13(1), MS p. 1092, as printed ("a continuous cumulative density
function"; uniqueness claimed): false. For the continuous CDF `entryBarrier_flatG`, flat at the
median on `[1, 2]`, with `c = 1`, `b = 0`, both `w = 1/2` and `w = 1` are equilibrium wages. -/
theorem exercise_23_13_1_printed_false :
    ¬ ∀ G : ℝ → ℝ, Continuous G → Monotone G → (∀ a ≤ 0, G a = 0) → (∀ a ≥ 3, G a = 1) →
      ∀ w1 w2, entryBarrier_IsEqm1 G 1 0 w1 → entryBarrier_IsEqm1 G 1 0 w2 → w1 = w2 := by
  intro h
  have hc : Continuous entryBarrier_flatG := by
    unfold entryBarrier_flatG
    fun_prop
  have hm : Monotone entryBarrier_flatG := by
    intro x y hxy
    unfold entryBarrier_flatG
    gcongr
  have h0 : ∀ a ≤ 0, entryBarrier_flatG a = 0 := by
    intro a ha
    unfold entryBarrier_flatG
    rw [max_eq_right ha, max_eq_right (by linarith)]
    norm_num
  have h3 : ∀ a ≥ 3, entryBarrier_flatG a = 1 := by
    intro a ha
    unfold entryBarrier_flatG
    rw [max_eq_left (by linarith), max_eq_left (by linarith), min_eq_right (by linarith),
      min_eq_right (by linarith)]
    norm_num
  have e1 : entryBarrier_IsEqm1 entryBarrier_flatG 1 0 (1 / 2) := by
    refine ⟨by norm_num, ?_, fun _ => ?_⟩ <;> norm_num [entryBarrier_flatG]
  have e2 : entryBarrier_IsEqm1 entryBarrier_flatG 1 0 1 := by
    refine ⟨by norm_num, ?_, fun _ => ?_⟩ <;> norm_num [entryBarrier_flatG]
  have := h _ hc hm h0 h3 _ _ e1 e2
  norm_num at this

end OnePeriod

section TwoPeriods

/-- Exercise 23.13(2)–(3): second-period mass of entrepreneurs at wage `w`, when first-period
entrants are the agents with talent `≥ ā`, a fraction `ε` died and was replaced by newborns of
talent distribution `G`: surviving incumbents stay iff `a ≥ 2w/c`, surviving outsiders and
newborns enter iff `a ≥ (2w + b)/c`. -/
noncomputable def entryBarrier_E2 (G : ℝ → ℝ) (c b abar ε w : ℝ) : ℝ :=
  (1 - ε) * ((1 - G (max abar (2 * w / c))) + max 0 (G abar - G ((2 * w + b) / c))) +
    ε * (1 - G ((2 * w + b) / c))

/-- Second-period labour-market equilibrium. -/
def entryBarrier_IsEqm2 (G : ℝ → ℝ) (c b abar ε w : ℝ) : Prop :=
  0 ≤ w ∧ 2 * entryBarrier_E2 G c b abar ε w ≤ 1 ∧ (0 < w → 2 * entryBarrier_E2 G c b abar ε w = 1)

/-- The excess demand at the three kinds of wages, for `ε ∈ [0, 1)`, `G` strictly increasing,
`G(ā) = 1/2`. -/
theorem entryBarrier_E2_cases {G : ℝ → ℝ} {c b abar ε w : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hG : StrictMono G) (hmed : G abar = 1 / 2) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (w < (c * abar - b) / 2 → 1 < 2 * entryBarrier_E2 G c b abar ε w) ∧
      (w ∈ Icc ((c * abar - b) / 2) (c * abar / 2) →
        2 * entryBarrier_E2 G c b abar ε w = 1 - ε + 2 * ε * (1 - G ((2 * w + b) / c))) ∧
      (c * abar / 2 < w → 2 * entryBarrier_E2 G c b abar ε w < 1) := by
  unfold entryBarrier_E2
  refine ⟨fun hw => ?_, fun hw => ?_, fun hw => ?_⟩
  · have hx : (2 * w + b) / c < abar := by rw [div_lt_iff₀ hc]; linarith
    have hi : 2 * w / c ≤ abar := by rw [div_le_iff₀ hc]; linarith
    have hGx := hG hx
    rw [max_eq_left hi, max_eq_right (by linarith), hmed]
    nlinarith
  · have hx : abar ≤ (2 * w + b) / c := by rw [le_div_iff₀ hc]; linarith [hw.1]
    have hi : 2 * w / c ≤ abar := by rw [div_le_iff₀ hc]; linarith [hw.2]
    have hGx := hG.monotone hx
    rw [max_eq_left hi, max_eq_left (by linarith), hmed]
    ring
  · have hx : abar < (2 * w + b) / c := by rw [lt_div_iff₀ hc]; linarith
    have hi : abar < 2 * w / c := by rw [lt_div_iff₀ hc]; linarith
    have hGx := hG hx
    have hGi := hG hi
    rw [hmed] at hGx hGi
    rw [max_eq_right hi.le, max_eq_left (by linarith)]
    nlinarith

/-- Acemoglu, Exercise 23.13(2), MS p. 1092: without deaths the second-period equilibrium wages
are exactly the interval `[(cā − b)/2, cā/2]` (nondegenerate for `b > 0`): incumbents stay and
outsiders stay out for every wage in it. -/
theorem exercise_23_13_2 {G : ℝ → ℝ} {c b abar : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hG : StrictMono G) (hmed : G abar = 1 / 2) (hpos : b < c * abar) (w : ℝ) :
    entryBarrier_IsEqm2 G c b abar 0 w ↔ w ∈ Icc ((c * abar - b) / 2) (c * abar / 2) := by
  obtain ⟨h1, h2, h3⟩ := entryBarrier_E2_cases (w := w) hc hb hG hmed le_rfl one_pos
  constructor
  · rintro ⟨hw0, hle, hfull⟩
    refine ⟨?_, ?_⟩
    · by_contra hn; push Not at hn; linarith [h1 hn]
    · by_contra hn; push Not at hn
      have := hfull (by linarith)
      linarith [h3 hn]
  · intro hw
    have := h2 hw
    simp only [mul_zero, zero_mul, sub_zero, add_zero] at this
    exact ⟨by linarith [hw.1], by linarith, fun _ => this⟩

/-- Acemoglu, Exercise 23.13(2), MS p. 1092, first period: for a second-period wage `w₂` in the
equilibrium interval, the marginal first-period type `ā` (enter: `cā − w₁ − b + β·max(cā − w₂, w₂)`;
stay out: `w₁ + β·max(cā − w₂ − b, w₂)`) is indifferent iff
`w₁ = (cā − b + β(cā − 2w₂))/2`; this is strictly decreasing in `w₂`, so distinct second-period
equilibrium wages give distinct first-period wages. -/
theorem exercise_23_13_2_initial {c b abar β w2 w2' : ℝ} (hβ : 0 < β)
    (hw : w2 ∈ Icc ((c * abar - b) / 2) (c * abar / 2)) (hlt : w2 < w2') :
    (∀ w1, c * abar - w1 - b + β * max (c * abar - w2) w2 = w1 + β * max (c * abar - w2 - b) w2 ↔
      w1 = (c * abar - b + β * (c * abar - 2 * w2)) / 2) ∧
      (c * abar - b + β * (c * abar - 2 * w2')) / 2 <
        (c * abar - b + β * (c * abar - 2 * w2)) / 2 := by
  have m1 : max (c * abar - w2) w2 = c * abar - w2 := max_eq_left (by linarith [hw.2])
  have m2 : max (c * abar - w2 - b) w2 = w2 := max_eq_right (by linarith [hw.1])
  refine ⟨fun w1 => ?_, by nlinarith⟩
  rw [m1, m2]
  constructor <;> intro h <;> linarith

/-- Acemoglu, Exercise 23.13(3), MS p. 1093: with deaths `ε ∈ (0, 1)` (newborns pay the entry
cost) the second-period equilibrium wage is unique: `(cā − b)/2`. -/
theorem exercise_23_13_3 {G : ℝ → ℝ} {c b abar ε : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hG : StrictMono G) (hmed : G abar = 1 / 2) (hpos : b < c * abar) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (w : ℝ) : entryBarrier_IsEqm2 G c b abar ε w ↔ w = (c * abar - b) / 2 := by
  obtain ⟨h1, h2, h3⟩ := entryBarrier_E2_cases (w := w) hc hb hG hmed hε.1.le hε.2
  constructor
  · rintro ⟨hw0, hle, hfull⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hg
    · linarith [h1 hl]
    · have hf := hfull (by linarith)
      by_cases hw2 : w ≤ c * abar / 2
      · have e := h2 ⟨hg.le, hw2⟩
        have hx : abar < (2 * w + b) / c := by rw [lt_div_iff₀ hc]; linarith
        have := hG hx
        rw [hmed] at this
        nlinarith [hε.1]
      · push Not at hw2
        linarith [h3 hw2]
  · rintro rfl
    have e := h2 ⟨le_rfl, by linarith⟩
    have hx : (2 * ((c * abar - b) / 2) + b) / c = abar := by field_simp; ring
    rw [hx, hmed] at e
    exact ⟨by linarith, by linarith, fun _ => by linarith⟩

/-- Acemoglu, Exercise 23.13(4), MS p. 1093: the limit `ε → 0` selects the lower end
`(cā − b)/2` of the interval of equilibrium wages at `ε = 0`; it is the only point at which the
equilibrium correspondence is lower hemicontinuous. -/
theorem exercise_23_13_4 {G : ℝ → ℝ} {c b abar : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hG : StrictMono G) (hmed : G abar = 1 / 2) (hpos : b < c * abar) (w : ℝ) :
    sclerosis_IsLhcPoint (fun ε => {x | entryBarrier_IsEqm2 G c b abar ε x}) w ↔
      w = (c * abar - b) / 2 := by
  apply sclerosis_lhc_selection
  intro ε hε
  ext x
  exact exercise_23_13_3 hc hb hG hmed hpos hε x

end TwoPeriods

section FirmSize

/-- Acemoglu, Exercise 23.6(1), MS p. 1091: with firm size `l` unbounded, the maximal profit at
size `l` is `l(π − w)` (constant returns), so whenever `w < π` profits are unbounded and labour
demand is infinite: no equilibrium can have `w < π` for an active type. -/
theorem exercise_23_6_1 {α β τ w a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (ha : 0 < a)
    (hτ : τ < 1) :
    (∀ l, 0 < l → sclerosis_profit α β τ w l a (sclerosis_kStar α β τ l a) =
      l * (elite_netRev α β a τ - w)) ∧
      (w < elite_netRev α β a τ → ∀ B, ∃ l, 0 < l ∧
        B < sclerosis_profit α β τ w l a (sclerosis_kStar α β τ l a)) := by
  have hl : ∀ l, 0 < l → sclerosis_profit α β τ w l a (sclerosis_kStar α β τ l a) =
      l * (elite_netRev α β a τ - w) := fun l hl => (equation_23_10 hα0 hα1 hβ ha hl hτ).1
  refine ⟨hl, fun hw B => ?_⟩
  have hd : 0 < elite_netRev α β a τ - w := by linarith
  refine ⟨max 1 (B / (elite_netRev α β a τ - w) + 1), by positivity, ?_⟩
  rw [hl _ (by positivity)]
  have h1 : B / (elite_netRev α β a τ - w) + 1 ≤ max 1 (B / (elite_netRev α β a τ - w) + 1) :=
    le_max_right _ _
  have h2 : B < (B / (elite_netRev α β a τ - w) + 1) * (elite_netRev α β a τ - w) := by
    rw [add_mul, div_mul_cancel₀ _ hd.ne']; linarith
  nlinarith

/-- Acemoglu, Exercise 23.6(3), MS p. 1091: with `l ∈ [L̲, L̄]`, `0 < L̲`, and the option not to
operate (profit 0), the best profit is `L̄ max(π − w, 0)`: an operating firm hires `L̄` when
`w < π`, and when `w > π` not operating is strictly better than any size. -/
theorem exercise_23_6_3 {Llow Lbar p w l : ℝ} (hlow : 0 < Llow) (hl : l ∈ Icc Llow Lbar) :
    l * (p - w) ≤ Lbar * max (p - w) 0 ∧ (w < p → l < Lbar → l * (p - w) < Lbar * (p - w)) ∧
      (p < w → l * (p - w) < 0) := by
  have hl0 : 0 < l := lt_of_lt_of_le hlow hl.1
  refine ⟨?_, fun h h' => mul_lt_mul_of_pos_right h' (by linarith),
    fun h => mul_neg_of_pos_of_neg hl0 (by linarith)⟩
  rcases le_total 0 (p - w) with h | h
  · rw [max_eq_left h]; exact mul_le_mul_of_nonneg_right hl.2 h
  · rw [max_eq_right h, mul_zero]; exact mul_nonpos_of_nonneg_of_nonpos hl0.le h

end FirmSize

section Expropriation

/-- Acemoglu, Exercise 23.1(1), MS p. 1090 (partial): a group that keeps a share `s < 1` of its
output in expectation (taxed with some probability) chooses investment `I_s` maximising
`sAf(I) − I`; the first best `I*` maximises `Af(I) − I`. Then `I_s ≤ I*` and output is lower:
`f(I_s) ≤ f(I*)`. -/
theorem exercise_23_1_1_underinvest {f : ℝ → ℝ} {A s Is Istar : ℝ} (hA : 0 < A) (hs : s < 1)
    (hIs : s * A * f Istar - Istar ≤ s * A * f Is - Is)
    (hIstar : A * f Is - Is ≤ A * f Istar - Istar) (hs0 : 0 ≤ s) :
    f Is ≤ f Istar ∧ Is ≤ Istar := by
  have h1 : f Is ≤ f Istar := by
    by_contra hn
    push Not at hn
    nlinarith [mul_lt_mul_of_pos_left hn (mul_pos (by linarith : (0 : ℝ) < 1 - s) hA)]
  refine ⟨h1, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hs0 hA.le)]

/-- Acemoglu, Exercise 23.1(1) (partial): output is strictly below the first best when `f` is
strictly increasing and differentiable at an interior first best `I* > 0` with `I_s ≥ 0` also
optimal (first-order conditions `Af'(I*) = 1`, and `sAf'(I*) = 1` if `I_s = I*`). -/
theorem exercise_23_1_1_strict {f : ℝ → ℝ} {A s Is Istar d : ℝ} (hA : 0 < A) (hs0 : 0 ≤ s)
    (hs : s < 1) (hf : StrictMono f) (hd : HasDerivAt f d Istar) (hpos : 0 < Istar)
    (hIs0 : 0 ≤ Is) (hIs : ∀ I, 0 ≤ I → s * A * f I - I ≤ s * A * f Is - Is)
    (hIstar : ∀ I, 0 ≤ I → A * f I - I ≤ A * f Istar - Istar) : f Is < f Istar := by
  have hle := (exercise_23_1_1_underinvest hA hs (hIs Istar hpos.le) (hIstar Is hIs0) hs0).1
  refine lt_of_le_of_ne hle fun heq => ?_
  have hI : Is = Istar := hf.injective heq
  have hloc : ∀ c : ℝ, (∀ I, 0 ≤ I → c * f I - I ≤ c * f Istar - Istar) → c * d - 1 = 0 := by
    intro c hc
    have hmax : IsLocalMax (fun I => c * f I - I) Istar := by
      filter_upwards [Ioi_mem_nhds hpos] with I hI using hc I (le_of_lt hI)
    have hD : HasDerivAt (fun I => c * f I - I) (c * d - 1) Istar :=
      (hd.const_mul c).sub (hasDerivAt_id Istar)
    exact hmax.hasDerivAt_eq_zero hD
  have e1 := hloc A hIstar
  have e2 := hloc (s * A) (fun I hI0 => by rw [← hI]; exact hIs I hI0)
  have : (1 - s) * (A * d) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

/-- Acemoglu, Exercise 23.1(1), MS p. 1090: the group in power taxes the other group at the
highest feasible rate `τ` (hiding caps the tax): revenue `τ'Af(I)` with `Af(I) > 0` is strictly
increasing in `τ' ∈ [0, τ]`. -/
theorem exercise_23_1_1_tax {τ τ' Y : ℝ} (hY : 0 < Y) (hτ : τ' ∈ Icc 0 τ) (hne : τ' ≠ τ) :
    τ' * Y < τ * Y :=
  mul_lt_mul_of_pos_right (lt_of_le_of_ne hτ.2 hne) hY

/-- The asset law of motion of Exercise 23.1: `A₁(t) = A₁(t − 1) − e₁A₁(t − 1) + e₂A₂(t − 1)`. -/
def entryBarrier_assets (e1 e2 : ℕ → ℝ) (A0 : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => A0
  | t + 1 => ((entryBarrier_assets e1 e2 A0 t).1 - e1 (t + 1) * (entryBarrier_assets e1 e2 A0 t).1 +
      e2 (t + 1) * (entryBarrier_assets e1 e2 A0 t).2,
    (entryBarrier_assets e1 e2 A0 t).2 - e2 (t + 1) * (entryBarrier_assets e1 e2 A0 t).2 +
      e1 (t + 1) * (entryBarrier_assets e1 e2 A0 t).1)

/-- Acemoglu, Exercise 23.1(1), MS p. 1090: without expropriation the asset stocks stay at their
initial levels, so (with stationary Markov investment rules) output is constant over time. -/
theorem exercise_23_1_1_constant (A0 : ℝ × ℝ) (t : ℕ) :
    entryBarrier_assets (fun _ => 0) (fun _ => 0) A0 t = A0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [entryBarrier_assets, ih]

/-- Acemoglu, Exercise 23.1(2), MS p. 1090: expropriation only redistributes assets: the total
stock `A₁(t) + A₂(t)` is constant. -/
theorem exercise_23_1_2_conserved (e1 e2 : ℕ → ℝ) (A0 : ℝ × ℝ) (t : ℕ) :
    (entryBarrier_assets e1 e2 A0 t).1 + (entryBarrier_assets e1 e2 A0 t).2 = A0.1 + A0.2 := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [entryBarrier_assets]; linarith

end Expropriation

end Acemoglu.PoliticalInstitutions
