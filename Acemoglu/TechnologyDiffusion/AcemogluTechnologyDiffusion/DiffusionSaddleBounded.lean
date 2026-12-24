/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluTechnologyDiffusion.DiffusionSaddleBarriers

/-! # Global saddle path of the diffusion Ramsey system: shooting and convergence

Acemoglu, *Introduction to Modern Economic Growth*, Proposition 18.3, MS pp. 709–710.

* `gsp_bounded_path`: **shooting in `ln c(0)`**. For every `k(0) > 0` there is a path of the
  truncated system that stays, for all `t ≥ 0`, in a compact box strictly inside the region where
  the truncation is inactive. The initial values that lead below the low barrier (with high
  consumption) and those that lead above the upper barrier (with low consumption) form two
  disjoint nonempty open sets, so by connectedness of `ℝ` some value is in neither.
* `gsp_converges`: every such path converges to `(k*, ln c*)`: the set of its cluster points is
  invariant under the limiting autonomous system, and at a cluster point with the largest
  (smallest) `k` the second-order condition for `k(·)` gives `f'(k) ≥ r` (`f'(k) ≤ r`).
  No linearisation is used, so `f''(k*) = 0` is allowed.
-/

namespace Acemoglu.TechnologyDiffusion

open Set Filter Topology
open RamseyCassKoopmans
open scoped NNReal

section DiffusionSaddleBounded

/-- The barrier curves in the form used by the persistence lemmas: `κ = x₀e^h`,
`ℓ = ln(f(κ) − (m + ν)κ)`. -/
theorem gsp_log_curve {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {μ h ν ν' : ℝ → ℝ} (hh : ∀ t, HasDerivAt h (ν t - μ t) t) (hν : ∀ t, HasDerivAt ν (ν' t) t)
    {x₀ : ℝ} (hx₀ : 0 < x₀) {t : ℝ}
    (hγ : 0 < f (x₀ * Real.exp (h t)) - (m + ν t) * (x₀ * Real.exp (h t))) :
    HasDerivAt (fun s => x₀ * Real.exp (h s))
      (f (x₀ * Real.exp (h t)) -
        Real.exp (Real.log (f (x₀ * Real.exp (h t)) - (m + ν t) * (x₀ * Real.exp (h t)))) -
        (m + μ t) * (x₀ * Real.exp (h t))) t ∧
    HasDerivAt
      (fun s => Real.log (f (x₀ * Real.exp (h s)) - (m + ν s) * (x₀ * Real.exp (h s))))
      ((deriv f (x₀ * Real.exp (h t)) * ((ν t - μ t) * (x₀ * Real.exp (h t))) -
        (ν' t * (x₀ * Real.exp (h t)) +
          (m + ν t) * ((ν t - μ t) * (x₀ * Real.exp (h t))))) /
        (f (x₀ * Real.exp (h t)) - (m + ν t) * (x₀ * Real.exp (h t)))) t := by
  obtain ⟨h1, h2⟩ := gsp_curve_deriv P hh hν hx₀ t
  refine ⟨h1.congr_deriv ?_, h2.log hγ.ne'⟩
  rw [Real.exp_log hγ]
  ring

/-- A uniform bound for capital: every path of the truncated system from `k₀` stays below `C`,
whatever consumption does, provided the truncation level `b` is at least `C`. -/
theorem gsp_capital_bound {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m) {B : ℝ}
    {μ : ℝ → ℝ} (hB : ∀ t, |μ t| ≤ B) (hlim : Tendsto μ atTop (𝓝 0)) (k₀ : ℝ) :
    ∃ C, 0 < C ∧ k₀ < C ∧ ∀ a b Q : ℝ, 0 < a → a ≤ k₀ → C ≤ b → ∀ k q : ℝ → ℝ, k 0 = k₀ →
      (∀ t, HasDerivAt k
        (f (gspClamp a b (k t)) - Real.exp (min (q t) Q) - (m + μ t) * k t) t) →
      ∀ t, 0 ≤ t → k t < C := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hm := P.m_pos
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (Metric.ball_mem_nhds 0 (half_pos hm)))
  have P' : CassPrimitives f U d (m / 2) := { P with m_pos := half_pos hm }
  obtain ⟨B₀, hB₀, hcap⟩ := P'.exists_capacity (max k₀ 0 + 1)
  have hB₀k : k₀ < B₀ := by linarith [le_max_left k₀ 0]
  have hB₀0 : 0 < B₀ := by linarith [le_max_right k₀ 0]
  set H : ℝ → ℝ := fun t => B * Real.exp T * (1 - Real.exp (-t))
  have hH : ∀ t, HasDerivAt H (B * Real.exp T * Real.exp (-t)) t := fun t => by
    have := ((hasDerivAt_neg t).exp.const_sub 1).const_mul (B * Real.exp T)
    exact this.congr_deriv (by ring)
  have hBT : 0 ≤ B * Real.exp T := by positivity
  have hH0 : ∀ t, 0 ≤ t → 0 ≤ H t := fun t ht =>
    mul_nonneg hBT (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)))
  have hH1 : ∀ t, H t ≤ B * Real.exp T := fun t => by
    have := mul_nonneg hBT (Real.exp_pos (-t)).le
    simp only [H]; linarith
  have hE1 : 1 ≤ Real.exp (B * Real.exp T) := Real.one_le_exp hBT
  refine ⟨B₀ * Real.exp (B * Real.exp T), by positivity, by nlinarith,
    fun a b Q ha hak hCb k q hk0 hk t ht => ?_⟩
  have hκ : ∀ u, HasDerivAt (fun u => B₀ * Real.exp (H u))
      (B * Real.exp T * Real.exp (-u) * (B₀ * Real.exp (H u))) u := fun u =>
    ((hH u).exp.const_mul B₀).congr_deriv (by ring)
  have hκC : ∀ u, B₀ * Real.exp (H u) ≤ B₀ * Real.exp (B * Real.exp T) := fun u =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hH1 u)) hB₀0.le
  have := gsp_barrier (w := fun u => B₀ * Real.exp (H u) - k u) (s := 0) (t := t)
    (fun u => (hκ u).sub (hk u)) (by simp [H, hk0, hB₀k]) (fun u hu _ hw => ?_) ht
  · linarith [hκC t]
  · have hku : k u = B₀ * Real.exp (H u) := by linarith
    set κ := B₀ * Real.exp (H u)
    have hκB : B₀ ≤ κ := le_mul_of_one_le_right hB₀0.le (Real.one_le_exp (hH0 u hu))
    have hκ0 : 0 < κ := hB₀0.trans_le hκB
    rw [hku, gspClamp_of_mem (by linarith) ((hκC u).trans hCb)]
    have h1 := hcap κ hκB
    have h2 : -(m / 2) - μ u ≤ B * Real.exp T * Real.exp (-u) := by
      rcases le_total T u with h | h
      · have := hT u h
        rw [Real.dist_eq, sub_zero, abs_lt] at this
        have := mul_nonneg hBT (Real.exp_pos (-u)).le
        linarith
      · have h3 : 1 ≤ Real.exp T * Real.exp (-u) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
        have := (abs_le.1 (hB u)).1
        nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 hκ0.le
    have := Real.exp_pos (min (q u) Q)
    linarith

/-- **Shooting.** From every `k₀ > 0` there is a path of the truncated system that stays, for all
`t ≥ 0`, in a compact box on which the truncation is inactive (`a < k₁ ≤ k ≤ k₂ < b`,
`q₁ ≤ ln c ≤ q₂ < Q`). -/
theorem gsp_bounded_path {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m) {θ B : ℝ}
    (hθ : 0 < θ) {μ : ℝ → ℝ} (hμ : Continuous μ) (hB : ∀ t, |μ t| ≤ B)
    (hlim : Tendsto μ atTop (𝓝 0)) {k₀ : ℝ} (hk₀ : 0 < k₀) :
    ∃ a b Q k₁ k₂ q₁ q₂ : ℝ, 0 < a ∧ a < k₁ ∧ k₂ < b ∧ q₂ < Q ∧ ∃ X : ℝ → ℝ × ℝ,
      (X 0).1 = k₀ ∧ (∀ t, HasDerivAt X (gspField f θ m (d + m) a b Q μ (X t) t) t) ∧
      ∀ t, 0 ≤ t → X t ∈ Icc k₁ k₂ ×ˢ Icc q₁ q₂ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hm := P.m_pos
  have hr : 0 < d + m := add_pos P.d_pos P.m_pos
  obtain ⟨h, ν, ν', hh, hν, hhB, hνB, hν'B, hh0, hν0, hν'0⟩ := gsp_average hμ hB hlim
  obtain ⟨K₁, K₂, Γ, m₂, T, hK₁, hΓ, hm₂, hK₂, hT0, hup⟩ :=
    gsp_up_curve P hθ hlim hh0 hν0 hν'0
  obtain ⟨κ₀, hκ₀, hlow⟩ := gsp_low_curve P (d + m) hθ hB0
  obtain ⟨C, hC0, hkC, hcapb⟩ := gsp_capital_bound P hB hlim k₀
  -- the low barrier
  set ε := min (min κ₀ k₀) (K₁ / 2) * Real.exp (-B)
  have hmin0 : 0 < min (min κ₀ k₀) (K₁ / 2) := by positivity
  have hε : 0 < ε := mul_pos hmin0 (Real.exp_pos _)
  have hεB : ε * Real.exp B = min (min κ₀ k₀) (K₁ / 2) := by
    simp only [ε]; rw [mul_assoc, ← Real.exp_add]; simp
  have hεK : ε < K₁ := by
    have h1 : ε ≤ min (min κ₀ k₀) (K₁ / 2) :=
      mul_le_of_le_one_right hmin0.le (Real.exp_le_one_iff.2 (by linarith))
    linarith [h1.trans (min_le_right _ _)]
  set κl : ℝ → ℝ := fun t => ε * Real.exp (h t)
  have hκl0 : ∀ t, 0 < κl t := fun t => mul_pos hε (Real.exp_pos _)
  have hκl1 : ∀ t, ε * Real.exp (-B) ≤ κl t := fun t =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (abs_le.1 (hhB t)).1) hε.le
  have hκl2 : ∀ t, κl t ≤ min (min κ₀ k₀) (K₁ / 2) := fun t => by
    rw [← hεB]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (abs_le.1 (hhB t)).2) hε.le
  have hκl3 : ∀ t, κl t ≤ k₀ := fun t =>
    (hκl2 t).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hlow' := fun t => hlow (κl t) (hκl0 t)
    ((hκl2 t).trans ((min_le_left _ _).trans (min_le_left _ _))) (μ t) (ν t) (ν' t) (hB t)
    (hνB t) (hν'B t)
  set ℓl : ℝ → ℝ := fun t => Real.log (f (κl t) - (m + ν t) * κl t)
  have hlc := fun t => gsp_log_curve P hh hν hε (hlow' t).1
  -- the truncation levels
  set k₁ := ε * Real.exp (-B)
  have hk₁ : 0 < k₁ := mul_pos hε (Real.exp_pos _)
  have hk₁k : k₁ ≤ k₀ := (hκl1 0).trans (hκl3 0)
  set a := min k₁ K₂ / 2
  have ha : 0 < a := by positivity
  have hak₁ : a < k₁ := by
    have := min_le_left k₁ K₂
    simp only [a]; linarith
  have haK₂ : a ≤ K₂ := by
    have := min_le_right k₁ K₂
    simp only [a]; linarith
  set b := max C K₂ + 1
  have hCb : C < b := by have := le_max_left C K₂; simp only [b]; linarith
  have hK₂b : K₂ < b := by have := le_max_right C K₂; simp only [b]; linarith
  have hab : a ≤ b := haK₂.trans hK₂b.le
  have hb0 : 0 < b := hK₂.trans hK₂b
  set R := (deriv f a + (d + m)) / θ + B
  have hfa := P.f_prime_pos a ha
  have hR0 : 0 ≤ R := by positivity
  have hfb := gsp_f_pos P hb0
  set Q₀ := R + Real.log (f b + B * b + b + 1)
  have hM : 0 < f b + B * b + b + 1 := by positivity
  have hQ₀ : Real.exp (Q₀ - R) = f b + B * b + b + 1 := by
    simp only [Q₀]; rw [add_sub_cancel_left, Real.exp_log hM]
  set Q := Q₀ + 1
  have hℓlQ : ∀ t, ℓl t < Q₀ - R := fun t => by
    rw [← Real.exp_lt_exp, hQ₀]
    simp only [ℓl]
    rw [Real.exp_log (hlow' t).1]
    have h1 := gsp_f_mono P (hκl0 t) ((hκl3 t).trans (hkC.trans hCb).le)
    have h2 : -(m + ν t) * κl t ≤ B * κl t :=
      mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (hνB t)).1]) (hκl0 t).le
    have h3 := mul_le_mul_of_nonneg_left ((hκl3 t).trans (hkC.trans hCb).le) hB0
    linarith
  -- the family of solutions
  obtain ⟨K, hK⟩ := gspField_lipschitz P (r := d + m) (Q := Q) hθ ha hab hB
  have hsol := fun p : ℝ => gsp_exists_global (gspField f θ m (d + m) a b Q μ)
    (gspField_continuous f θ m (d + m) a b Q hμ) hK (k₀, p)
  choose S hS0 hS using hsol
  have hk : ∀ p t, HasDerivAt (fun t => (S p t).1) (f (gspClamp a b (S p t).1) -
      Real.exp (min (S p t).2 Q) - (m + μ t) * (S p t).1) t := fun p t => (hS p t).fst
  have hq : ∀ p t, HasDerivAt (fun t => (S p t).2)
      ((deriv f (gspClamp a b (S p t).1) - (d + m)) / θ - μ t) t := fun p t => (hS p t).snd
  have hqR : ∀ p t, |(deriv f (gspClamp a b (S p t).1) - (d + m)) / θ - μ t| ≤ R := fun p t => by
    have h0 : 0 < gspClamp a b (S p t).1 := ha.trans_le (gspClamp_ge _ _ _)
    have h1 := P.f_prime_pos _ h0
    have h2 := gsp_deriv_anti_le P ha (gspClamp_ge a b (S p t).1)
    have h3 : (deriv f (gspClamp a b (S p t).1) - (d + m)) / θ ≤ (deriv f a + (d + m)) / θ :=
      div_le_div_of_nonneg_right (by linarith) hθ.le
    have h4 : -((deriv f a + (d + m)) / θ) ≤
        (deriv f (gspClamp a b (S p t).1) - (d + m)) / θ := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hθ.le
    obtain ⟨h5, h6⟩ := abs_le.1 (hB t)
    rw [abs_le]
    constructor <;> simp only [R] <;> linarith
  have hkCp : ∀ p t, 0 ≤ t → (S p t).1 < C := fun p =>
    hcapb a b Q ha (hak₁.le.trans hk₁k) hCb.le _ _ (by simp [hS0]) (hk p)
  -- the upper barrier
  set κu : ℝ → ℝ := fun t => K₁ * Real.exp (h t)
  set ℓu : ℝ → ℝ := fun t => Real.log (f (κu t) - (m + ν t) * κu t)
  have hκu0 : ∀ t, 0 < κu t := fun t => mul_pos hK₁ (Real.exp_pos _)
  have huc := fun t (ht : T ≤ t) => gsp_log_curve P hh hν hK₁ (hΓ.trans (hup t ht).2.2.2.1)
  have hlu : ∀ t, κl t < κu t := fun t => mul_lt_mul_of_pos_right hεK (Real.exp_pos _)
  -- persistence, for every initial value
  have hUp : ∀ p s t, s ≤ t → (S p s).1 < κl s → ℓl s < (S p s).2 →
      (S p t).1 < κl t ∧ ℓl t < (S p t).2 := fun p s t hst h1 h2 =>
    gsp_low_persist P hθ ha hB (hk p) (hq p) (fun t => (hlc t).1) (fun t => (hlc t).2)
      (fun t => by
        rw [div_lt_iff₀ (hlow' t).1]
        exact (hlow' t).2.trans_eq (mul_comm _ _))
      (fun t => hak₁.le.trans (hκl1 t))
      (fun t => (hℓlQ t).le.trans (by simp only [Q]; linarith)) hst h1 h2
  have hVp : ∀ p s t, T ≤ s → s ≤ t → κu s < (S p s).1 → (S p s).2 < ℓu s →
      κu t < (S p t).1 ∧ (S p t).2 < ℓu t := fun p s t hs hst h1 h2 =>
    gsp_up_persist P hθ hB (hk p) (hq p) (fun t ht => (huc t ht).1) (fun t ht => (huc t ht).2)
      (fun t ht => by
        rw [lt_div_iff₀ (hΓ.trans (hup t ht).2.2.2.1)]
        exact (mul_comm _ _).trans_lt (hup t ht).2.2.2.2)
      hκu0 (fun t ht => (hup t ht).2.2.1.le.trans hK₂b.le) hs hst h1 h2
  -- the two bad sets
  set Ulow : Set ℝ := {p | ∃ t, 0 ≤ t ∧ (S p t).1 < κl t ∧ ℓl t < (S p t).2}
  set Vup : Set ℝ := {p | ∃ t, T ≤ t ∧ κu t < (S p t).1 ∧ (S p t).2 < ℓu t}
  have hcS : ∀ t, 0 ≤ t → Continuous fun p => S p t := fun t ht =>
    gsp_dep_continuous hK (x₀ := fun p => (k₀, p)) (by fun_prop) hS0 hS ht
  have hUo : IsOpen Ulow := by
    have : Ulow = ⋃ t, ⋃ (_ : 0 ≤ t), {p | (S p t).1 < κl t ∧ ℓl t < (S p t).2} := by
      ext p; simp only [Ulow, mem_iUnion, mem_ofPred_eq, exists_prop]
    rw [this]
    refine isOpen_iUnion fun t => isOpen_iUnion fun ht => ?_
    exact (isOpen_lt (hcS t ht).fst continuous_const).inter
      (isOpen_lt continuous_const (hcS t ht).snd)
  have hVo : IsOpen Vup := by
    have : Vup = ⋃ t, ⋃ (_ : T ≤ t), {p | κu t < (S p t).1 ∧ (S p t).2 < ℓu t} := by
      ext p; simp only [Vup, mem_iUnion, mem_ofPred_eq, exists_prop]
    rw [this]
    refine isOpen_iUnion fun t => isOpen_iUnion fun ht => ?_
    exact (isOpen_lt continuous_const (hcS t (hT0.trans ht)).fst).inter
      (isOpen_lt (hcS t (hT0.trans ht)).snd continuous_const)
  have hdisj : ∀ p, p ∈ Ulow → p ∈ Vup → False := by
    rintro p ⟨t, ht, h1, h2⟩ ⟨s, hs, h3, h4⟩
    rcases le_total t s with hts | hts
    · linarith [(hUp p t s hts h1 h2).1, hlu s]
    · linarith [(hVp p s t hs hts h3 h4).1, hlu t]
  -- high and low consumption
  have hhigh : ∀ p t, 0 ≤ t → Q₀ ≤ (S p t).2 → p ∈ Ulow := fun p t ht hqt => by
    obtain ⟨s, hs, h1, h2⟩ := gsp_under P (Q := Q) ha hab hQ₀.ge (by simp only [Q]; linarith) hR0
      hB hκl0 hℓlQ (hk p) (hq p) (hqR p) (fun s hs => ((hkCp p s (ht.trans hs)).trans hCb).le) hqt
    exact ⟨s, ht.trans hs, h1, h2⟩
  obtain ⟨q₀, hq₀⟩ := gsp_over P (a := a) (b := b) (Q := Q) (κ := κu) (ℓ := ℓu)
    (Λ := Real.log Γ) ha haK₂ hK₂b.le hm₂ (fun t ht => ⟨(hup t ht).1, (hup t ht).2.1⟩)
    (fun t ht => (hup t ht).2.2.1) (fun t ht => Real.log_le_log hΓ (hup t ht).2.2.2.1.le) hR0
  have hUn : Q₀ ∈ Ulow := hhigh Q₀ 0 le_rfl (by simp [hS0])
  have hfa0 := gsp_f_pos P ha
  have hVn : min q₀ (Real.log (f a) - 1) - R * T ∈ Vup := by
    set p := min q₀ (Real.log (f a) - 1) - R * T
    have hqp : ∀ t, 0 ≤ t → t ≤ T → (S p t).2 ≤ min q₀ (Real.log (f a) - 1) := fun t h0 h1 => by
      have h2 := gsp_growth_le (hq p) h0 fun u _ _ => (abs_le.1 (hqR p u)).2
      have h3 : R * (t - 0) ≤ R * T := mul_le_mul_of_nonneg_left (by linarith) hR0
      have h4 : (S p 0).2 = p := by simp [hS0]
      rw [h4] at h2
      simp only [p] at h2 ⊢
      linarith
    refine hq₀ _ _ _ (hk p) (hq p) (hqR p) T le_rfl ?_ ((hqp T hT0 le_rfl).trans (min_le_left _ _))
    refine (gsp_barrier (hk p) (by simp [hS0, hk₀]) (fun u hu huT hu0 => ?_) hT0).le
    have h1 : gspClamp a b 0 = a := max_eq_left ((min_le_right _ _).trans ha.le)
    rw [hu0, h1, mul_zero, sub_zero, sub_pos]
    calc _ ≤ Real.exp (Real.log (f a) - 1) := Real.exp_le_exp.2
          ((min_le_left _ _).trans ((hqp u hu huT).trans (min_le_right _ _)))
      _ < Real.exp (Real.log (f a)) := Real.exp_lt_exp.2 (by linarith)
      _ = f a := Real.exp_log hfa0
  -- an initial value in neither set
  obtain ⟨p, hpU, hpV⟩ : ∃ p, p ∉ Ulow ∧ p ∉ Vup := by
    by_contra hcon
    push Not at hcon
    obtain ⟨p, -, h1, h2⟩ := isPreconnected_univ Ulow Vup hUo hVo
      (fun p _ => or_iff_not_imp_left.2 (hcon p)) ⟨_, trivial, hUn⟩ ⟨_, trivial, hVn⟩
    exact hdisj p h1 h2
  have hkl : ∀ t, 0 ≤ t → κl t ≤ (S p t).1 := fun t ht => by
    by_contra hn
    refine hpU ⟨t, ht, not_le.1 hn, ?_⟩
    exact gsp_low_cross P hθ ha (hk p) (hq p) (fun t => (hlc t).1) (fun t => (hlc t).2)
      (fun t => by
        rw [div_lt_iff₀ (hlow' t).1]
        exact (hlow' t).2.trans_eq (mul_comm _ _))
      (fun t => hak₁.le.trans (hκl1 t)) (fun t => (hκl3 t).trans (hkC.trans hCb).le) ht
      (by simpa [hS0] using hκl3 0) (not_le.1 hn)
  have hqlow : ∀ t, T ≤ t → q₀ < (S p t).2 := fun t ht => by
    by_contra hn
    exact hpV (hq₀ _ _ _ (hk p) (hq p) (hqR p) t ht
      ((hκl0 t).le.trans (hkl t (hT0.trans ht))) (not_lt.1 hn))
  refine ⟨a, b, Q, k₁, C, q₀ - R * T, Q₀, ha, hak₁, hCb, by simp only [Q]; linarith, S p,
    by simp [hS0], hS p, fun t ht => ⟨⟨(hκl1 t).trans (hkl t ht), (hkCp p t ht).le⟩, ?_, ?_⟩⟩
  · have hRT : 0 ≤ R * T := mul_nonneg hR0 hT0
    rcases le_total T t with h1 | h1
    · linarith [hqlow t h1]
    · have h2 := gsp_growth_le (hq p) h1 fun u _ _ => (abs_le.1 (hqR p u)).2
      have h3 : R * (T - t) ≤ R * T := mul_le_mul_of_nonneg_left (by linarith) hR0
      linarith [hqlow T le_rfl]
  · by_contra hn
    exact hpU (hhigh p t ht (not_le.1 hn).le)

/-- The second derivative of `k` along a solution of the limiting autonomous system, at a point
where the truncation is inactive. -/
theorem gsp_second_deriv {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {θ r a b Q : ℝ} {Y : ℝ → ℝ × ℝ} {t : ℝ}
    (hY : HasDerivAt Y (gspField f θ m r a b Q (fun _ => 0) (Y t) 0) t) (ha : 0 < a)
    (h1 : a < (Y t).1) (h2 : (Y t).1 < b) (h3 : (Y t).2 < Q)
    (h0 : (gspField f θ m r a b Q (fun _ => 0) (Y t) 0).1 = 0) :
    HasDerivAt (fun s => (gspField f θ m r a b Q (fun _ => 0) (Y s) 0).1)
      (-(Real.exp (Y t).2 * ((deriv f (Y t).1 - r) / θ))) t := by
  have hk : HasDerivAt (fun s => (Y s).1) (gspField f θ m r a b Q (fun _ => 0) (Y t) 0).1 t :=
    hY.fst
  have hq : HasDerivAt (fun s => (Y s).2) (gspField f θ m r a b Q (fun _ => 0) (Y t) 0).2 t :=
    hY.snd
  rw [h0] at hk
  have hcl : (fun s => gspClamp a b (Y s).1) =ᶠ[𝓝 t] fun s => (Y s).1 := by
    filter_upwards [hk.continuousAt.eventually (lt_mem_nhds h1),
      hk.continuousAt.eventually (gt_mem_nhds h2)] with s h4 h5
      using gspClamp_of_mem h4.le h5.le
  have hmn : (fun s => min (Y s).2 Q) =ᶠ[𝓝 t] fun s => (Y s).2 := by
    filter_upwards [hq.continuousAt.eventually (gt_mem_nhds h3)] with s h4 using min_eq_left h4.le
  have hf := (P.f_diff (Y t).1 (ha.trans h1)).hasDerivAt.comp t hk
  have hall := (hf.sub hq.exp).sub (hk.const_mul (m + 0))
  have hev : (fun s => (gspField f θ m r a b Q (fun _ => 0) (Y s) 0).1) =ᶠ[𝓝 t]
      fun s => f (Y s).1 - Real.exp (Y s).2 - (m + 0) * (Y s).1 := by
    filter_upwards [hcl, hmn] with s h4 h5
    simp only [gspField, h4, h5]
  refine (hall.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [gspField, gspClamp_of_mem h1.le h2.le]
  ring

/-- **Convergence.** A path of the truncated system that stays, for `t ≥ 0`, in a compact box on
which the truncation is inactive converges to the steady state `(k*, ln c*)`. -/
theorem gsp_converges {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m) {θ : ℝ}
    (hθ : 0 < θ) {μ : ℝ → ℝ} (hlim : Tendsto μ atTop (𝓝 0)) {a b Q k₁ k₂ q₁ q₂ : ℝ}
    (ha : 0 < a) (hak : a < k₁) (hkb : k₂ < b) (hqQ : q₂ < Q) {X : ℝ → ℝ × ℝ}
    (hX : ∀ t, HasDerivAt X (gspField f θ m (d + m) a b Q μ (X t) t) t)
    (hXS : ∀ t, 0 ≤ t → X t ∈ Icc k₁ k₂ ×ˢ Icc q₁ q₂) :
    Tendsto X atTop (𝓝 (cassSteady P, Real.log (cassSteadyConsumption P))) := by
  obtain ⟨hks, hks'⟩ := cassSteady_spec P
  have hcs := cassSteadyConsumption_pos P
  set S := Icc k₁ k₂ ×ˢ Icc q₁ q₂
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hab : a ≤ b := (hak.le.trans (hXS 0 le_rfl).1.1).trans
    ((hXS 0 le_rfl).1.2.trans hkb.le)
  obtain ⟨K, hK⟩ := gspField_lipschitz P (θ := θ) (r := d + m) (a := a) (b := b) (Q := Q) (B := 0)
    (μ := fun _ => 0) hθ ha hab (by simp)
  have hev : ∀ᶠ t in atTop, X t ∈ S := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hXS t ht
  -- cluster points and their invariance
  set Ω : Set (ℝ × ℝ) := {p | MapClusterPt p atTop X}
  have hΩc : IsClosed Ω := isClosed_setOfPred_clusterPt
  have hΩS : Ω ⊆ S := fun p hp => by
    by_contra hn
    obtain ⟨t, h1, h2⟩ := ((mapClusterPt_iff_frequently.1 hp _
      (hS.isClosed.isOpen_compl.mem_nhds hn)).and_eventually hev).exists
    exact h1 h2
  have hΩk : IsCompact Ω := hS.of_isClosed_subset hΩc hΩS
  have hΩn : Ω.Nonempty := by
    obtain ⟨p, -, hp⟩ := hS.exists_mapClusterPt (f := atTop) (u := X) (tendsto_principal.2 hev)
    exact ⟨p, hp⟩
  have hinv := fun (p : ℝ × ℝ) (hp : p ∈ Ω) => gsp_omega_invariant (g := gspField f θ m (d + m)
    a b Q μ) (G := fun x => gspField f θ m (d + m) a b Q (fun _ => 0) x 0) (hK 0) hS hX hXS
    (fun ε hε => by
      set N := max |k₁| |k₂| + 1
      have hN : 0 < N := by positivity
      obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (Metric.ball_mem_nhds 0
        (show 0 < ε / N by positivity)))
      refine ⟨T, fun t ht x hx => ?_⟩
      have hμt := hT t ht
      rw [Real.dist_eq, sub_zero] at hμt
      have hN1 : 1 ≤ N := by
        have : 0 ≤ max |k₁| |k₂| := by positivity
        simp only [N]; linarith
      have hx1 : |x.1| ≤ N := by
        have := abs_le_max_abs_abs hx.1.1 hx.1.2
        simp only [N]; linarith
      have h1 : |μ t| * N ≤ ε := by rw [lt_div_iff₀ hN] at hμt; exact hμt.le
      refine max_le ?_ ?_
      · rw [Real.dist_eq]
        simp only [gspField]
        rw [show f (gspClamp a b x.1) - Real.exp (min x.2 Q) - (m + μ t) * x.1 -
          (f (gspClamp a b x.1) - Real.exp (min x.2 Q) - (m + 0) * x.1) = -(μ t * x.1) by ring,
          abs_neg, abs_mul]
        exact (mul_le_mul_of_nonneg_left hx1 (abs_nonneg _)).trans h1
      · rw [Real.dist_eq]
        simp only [gspField]
        rw [show (deriv f (gspClamp a b x.1) - (d + m)) / θ - μ t -
          ((deriv f (gspClamp a b x.1) - (d + m)) / θ - 0) = -(μ t) by ring, abs_neg]
        exact (le_mul_of_one_le_right (abs_nonneg _) hN1).trans h1) hp
  have hbox : ∀ p ∈ Ω, a < p.1 ∧ p.1 < b ∧ p.2 < Q := fun p hp =>
    ⟨hak.trans_le (hΩS hp).1.1, (hΩS hp).1.2.trans_lt hkb, (hΩS hp).2.2.trans_lt hqQ⟩
  have hnhds : Icc (0 : ℝ) 2 ∈ 𝓝 (1 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hanti := gsp_deriv_anti P
  -- the largest `k` among the cluster points is at most `k*`
  have hmax : ∀ p ∈ Ω, p.1 ≤ cassSteady P := by
    obtain ⟨p, hp, hpm⟩ := hΩk.exists_isMaxOn hΩn continuous_fst.continuousOn
    suffices h : p.1 ≤ cassSteady P from fun q hq => (hpm hq).trans h
    obtain ⟨Y, hY1, hY, hYΩ⟩ := hinv p hp
    obtain ⟨h1, h2, h3⟩ := hbox p hp
    have hloc : IsLocalMax (fun s => (Y s).1) 1 := by
      filter_upwards [hnhds] with s hs
      rw [hY1]; exact hpm (hYΩ s hs.1 hs.2)
    have hd := fun s => (hY s).fst
    have h0 : (gspField f θ m (d + m) a b Q (fun _ => 0) (Y 1) 0).1 = 0 :=
      hloc.hasDerivAt_eq_zero (hd 1)
    rw [← hY1] at h1 h2 h3 ⊢
    have h4 := (gsp_no_interior_max
      (y' := fun s => (gspField f θ m (d + m) a b Q (fun _ => 0) (Y s) 0).1) hd
      (gsp_second_deriv P (hY 1) ha h1 h2 h3 h0) hloc).2
    by_contra hn
    have h5 := hanti (mem_Ioi.2 hks) (mem_Ioi.2 (ha.trans h1)) (not_le.1 hn)
    rw [hks'] at h5
    have := mul_neg_of_pos_of_neg (Real.exp_pos (Y 1).2)
      (div_neg_of_neg_of_pos (sub_neg.2 h5) hθ)
    linarith
  have hmin : ∀ p ∈ Ω, cassSteady P ≤ p.1 := by
    obtain ⟨p, hp, hpm⟩ := hΩk.exists_isMinOn hΩn continuous_fst.continuousOn
    suffices h : cassSteady P ≤ p.1 from fun q hq => h.trans (hpm hq)
    obtain ⟨Y, hY1, hY, hYΩ⟩ := hinv p hp
    obtain ⟨h1, h2, h3⟩ := hbox p hp
    have hloc : IsLocalMax (fun s => -(Y s).1) 1 := by
      filter_upwards [hnhds] with s hs
      rw [hY1]; exact neg_le_neg (hpm (hYΩ s hs.1 hs.2))
    have hd0 : ∀ s, HasDerivAt (fun s => (Y s).1)
        (gspField f θ m (d + m) a b Q (fun _ => 0) (Y s) 0).1 s := fun s => (hY s).fst
    have hd := fun s => (hd0 s).fun_neg
    have h0 : (gspField f θ m (d + m) a b Q (fun _ => 0) (Y 1) 0).1 = 0 :=
      neg_eq_zero.1 (hloc.hasDerivAt_eq_zero (hd 1))
    rw [← hY1] at h1 h2 h3 ⊢
    have h4 := (gsp_no_interior_max
      (y' := fun s => -(gspField f θ m (d + m) a b Q (fun _ => 0) (Y s) 0).1) hd
      (gsp_second_deriv P (hY 1) ha h1 h2 h3 h0).neg hloc).2
    by_contra hn
    have h5 := hanti (mem_Ioi.2 (ha.trans h1)) (mem_Ioi.2 hks) (not_le.1 hn)
    rw [hks'] at h5
    have := mul_pos (Real.exp_pos (Y 1).2) (div_pos (sub_pos.2 h5) hθ)
    linarith
  -- so there is a single cluster point
  refine hS.tendsto_nhds_of_unique_mapClusterPt hev fun p _ hp => ?_
  have hpk : p.1 = cassSteady P := le_antisymm (hmax p hp) (hmin p hp)
  obtain ⟨Y, hY1, hY, hYΩ⟩ := hinv p hp
  obtain ⟨h1, h2, h3⟩ := hbox p hp
  have hloc : IsLocalMax (fun s => (Y s).1) 1 := by
    filter_upwards [hnhds] with s hs
    rw [hY1, hpk]; exact hmax _ (hYΩ s hs.1 hs.2)
  have h0 : (gspField f θ m (d + m) a b Q (fun _ => 0) (Y 1) 0).1 = 0 :=
    hloc.hasDerivAt_eq_zero (hY 1).fst
  rw [hY1] at h0
  simp only [gspField, gspClamp_of_mem h1.le h2.le, min_eq_left h3.le, add_zero] at h0
  rw [hpk] at h0
  have hc : Real.exp p.2 = cassSteadyConsumption P := by
    change _ = f (cassSteady P) - m * cassSteady P
    linarith
  exact Prod.ext hpk (by rw [← hc, Real.log_exp])

end DiffusionSaddleBounded

end Acemoglu.TechnologyDiffusion
