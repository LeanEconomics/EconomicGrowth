/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluPoliticalInstitutions.OligarchyVsDemocracy

/-!
# First thoughts on regime change (Acemoglu, §23.3.5)

Acemoglu, *Introduction to Modern Economic Growth*, §23.3.5, MS pp. 1054–1057, and Exercises
23.11(3) and 23.14 (MS pp. 1092–1093). The current elite may vote `d(t) = 1` to disband
oligarchy; democracy is then permanent.

* The regime law of motion `D(t) = 0` iff `d(t − n) = 0` for all `n ≥ 0`
  (`regimeDynamics_D`, `regimeDynamics_D_eq_zero_iff`, `regimeDynamics_D_eq_one_iff`,
  `regimeDynamics_D_succ`, `regimeDynamics_D_absorbing`).
* The elite vote (`regimeDynamics_democratise`): democracy wins iff a group of elite mass at least
  `1/2` strictly prefers it (ties at `μ = 1/2` go to the low-skill elite, as in the book's
  `μ(t̃) ≤ 1/2`).
* Proposition 23.8 / Exercises 23.11(3), 23.14: without (23.32) the society stays oligarchic for
  ever (`proposition_23_8_1`); with the corrected (23.32) and `M < 1/2` the first date
  `t̃ = min{t : μ(t) ≤ 1/2}` exists and the oligarchy disbands exactly at `t̃`
  (`proposition_23_8_2`, `regimeDynamics_ttilde_spec`). The threshold `β̄`
  (`regimeDynamics_betaBar`):
  for `β ≤ β̄` the current wage cost to a high-skill incumbent of admitting entrants exceeds any
  discounted gain from delaying democracy (`regimeDynamics_no_deviation`). As in the book, only
  the existence of `β̄` (with an explicit formula here) is shown; the full Markov perfect
  equilibrium with barrier deviations is not formalised (see the notes).
-/

namespace Acemoglu.PoliticalInstitutions

open Set Filter Topology Acemoglu.PoliticalEconomy

section RegimeDynamicsLaw

/-- Acemoglu, MS p. 1055: the regime, `D(t) = 1` (democracy) iff `d(t − n) = 1` for some `n ≥ 0`
(with `t − n ≥ 0`), and `D(t) = 0` (oligarchy) otherwise. -/
noncomputable def regimeDynamics_D (d : ℕ → Prop) (t : ℕ) : ℕ := by
  classical exact if ∃ n ≤ t, d n then 1 else 0

theorem regimeDynamics_D_eq_one_iff (d : ℕ → Prop) (t : ℕ) :
    regimeDynamics_D d t = 1 ↔ ∃ n ≤ t, d n := by
  unfold regimeDynamics_D
  split_ifs with h <;> simp [h]

theorem regimeDynamics_D_eq_zero_iff (d : ℕ → Prop) (t : ℕ) :
    regimeDynamics_D d t = 0 ↔ ∀ n ≤ t, ¬ d n := by
  unfold regimeDynamics_D
  split_ifs with h
  · simp only [false_iff, not_forall, not_not]
    obtain ⟨n, hn, hd⟩ := h
    exact ⟨n, hn, hd⟩
  · push Not at h
    simpa using h

/-- The recursive form `D(t + 1) = max{D(t), d(t + 1)}`. -/
theorem regimeDynamics_D_succ (d : ℕ → Prop) [DecidablePred d] (t : ℕ) :
    regimeDynamics_D d (t + 1) = max (regimeDynamics_D d t) (if d (t + 1) then 1 else 0) := by
  by_cases h : ∃ n ≤ t, d n
  · have h1 : regimeDynamics_D d (t + 1) = 1 :=
      (regimeDynamics_D_eq_one_iff d _).2 (by obtain ⟨n, hn, hd⟩ := h; exact ⟨n, by omega, hd⟩)
    rw [h1, (regimeDynamics_D_eq_one_iff d t).2 h]
    split_ifs <;> simp
  · have h0 : regimeDynamics_D d t = 0 := (regimeDynamics_D_eq_zero_iff d t).2 (by
      push Not at h; exact h)
    rw [h0]
    by_cases ht : d (t + 1)
    · simp only [ht, ↓reduceIte, (regimeDynamics_D_eq_one_iff d _).2 ⟨t + 1, le_rfl, ht⟩]; rfl
    · simp only [ht, ↓reduceIte]
      rw [(regimeDynamics_D_eq_zero_iff d _).2 (by
        intro n hn
        rcases Nat.lt_or_ge n (t + 1) with h' | h'
        · push Not at h; exact h n (by omega)
        · have : n = t + 1 := by omega
          subst this; exact ht)]
      rfl

/-- Democracy is absorbing: `D(t) = 1` implies `D(t + k) = 1`. -/
theorem regimeDynamics_D_absorbing (d : ℕ → Prop) {t : ℕ} (h : regimeDynamics_D d t = 1)
    (k : ℕ) : regimeDynamics_D d (t + k) = 1 := by
  rw [regimeDynamics_D_eq_one_iff] at *
  obtain ⟨n, hn, hd⟩ := h
  exact ⟨n, by omega, hd⟩

end RegimeDynamicsLaw

section RegimeDynamicsVote

/-- The elite vote over `d(t)` when a share `μ` of the elite is high skill: democracy is chosen iff
the high-skill elite (mass share `μ ≥ 1/2`) or the low-skill elite (`μ ≤ 1/2`) strictly prefers
the democratic value `W` to its oligarchic value. -/
def regimeDynamics_democratise (μ VH VL W : ℝ) : Prop :=
  (VH < W ∧ 1 / 2 ≤ μ) ∨ (VL < W ∧ μ ≤ 1 / 2)

/-- The first date of an oligarchic `μ` path with `μ(t) ≤ 1/2`, when it exists. -/
noncomputable def regimeDynamics_ttilde (σH σL μ0 : ℝ) : ℕ := by
  classical exact
    if h : ∃ t, oligDemoc_mu σH σL μ0 t ≤ 1 / 2 then Nat.find h else 0

/-- With `M < 1/2`, `t̃ = min{t : μ(t) ≤ 1/2}` exists: `μ(t̃) ≤ 1/2` and `μ(t) > 1/2` before;
if `μ(0) = 1`, `t̃ ≥ 1`. -/
theorem regimeDynamics_ttilde_spec {σH σL μ0 : ℝ} (hσH0 : 0 < σH) (hσH1 : σH < 1)
    (hσL0 : 0 < σL) (hσL1 : σL < 1) (hM : oligDemoc_M σH σL < 1 / 2) :
    oligDemoc_mu σH σL μ0 (regimeDynamics_ttilde σH σL μ0) ≤ 1 / 2 ∧
    ∀ t < regimeDynamics_ttilde σH σL μ0, 1 / 2 < oligDemoc_mu σH σL μ0 t := by
  classical
  have hev : ∃ t, oligDemoc_mu σH σL μ0 t ≤ 1 / 2 :=
    ((oligDemoc_mu_tendsto hσH0 hσH1 hσL0 hσL1).eventually (ge_mem_nhds hM)).exists
  have e : regimeDynamics_ttilde σH σL μ0 = Nat.find hev := by
    unfold regimeDynamics_ttilde; simp only [hev, ↓reduceDIte]
  rw [e]
  exact ⟨Nat.find_spec hev, fun t ht => not_le.1 (Nat.find_min hev ht)⟩

/-- Acemoglu, Proposition 23.8, first part, and Exercises 23.11(3), 23.14, MS p. 1056: if (23.32)
fails (`W^L ≤ Ṽ^L`), no elite group strictly prefers democracy (high-skill elites never do,
`oligDemoc_WD_lt_VH`), so `d(t) = 0` and `D(t) = 0` at every date along the Proposition 23.5
path. -/
theorem proposition_23_8_1 {α β σH σL AH AL Lbar τh μ0 : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσH1 : σH < 1) (hσL0 : 0 < σL) (hAL : 0 < AL)
    (hA : AL < AH) (hML : 1 < oligDemoc_M σH σL * Lbar) (hτh1 : τh < 1)
    (h : ¬ oligDemoc_eq2332 α β σH σL AH AL Lbar τh) :
    (∀ t, ¬ regimeDynamics_democratise (oligDemoc_mu σH σL μ0 t)
      (oligDemoc_VH α β σH σL AH AL Lbar) (oligDemoc_VL α β σH σL AH AL Lbar)
      (oligDemoc_WD α β τh AH)) ∧
    ∀ t, regimeDynamics_D (fun s => regimeDynamics_democratise (oligDemoc_mu σH σL μ0 s)
      (oligDemoc_VH α β σH σL AH AL Lbar) (oligDemoc_VL α β σH σL AH AL Lbar)
      (oligDemoc_WD α β τh AH)) t = 0 := by
  rw [← proposition_23_7_iff hα0 hα1 hβ0 hβ1 hσH1 hσL0 hAL hA hτh1, not_lt] at h
  have hH := oligDemoc_WD_lt_VH hα0 hα1 hβ0 hβ1 hσH1 hσL0 hAL hA hML hτh1
  have hno : ∀ t, ¬ regimeDynamics_democratise (oligDemoc_mu σH σL μ0 t)
      (oligDemoc_VH α β σH σL AH AL Lbar) (oligDemoc_VL α β σH σL AH AL Lbar)
      (oligDemoc_WD α β τh AH) := by
    intro t hd
    rcases hd with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  exact ⟨hno, fun t => (regimeDynamics_D_eq_zero_iff _ t).2 fun n _ => hno n⟩

/-- Acemoglu, Proposition 23.8, second part (vote timing), and Exercises 23.11(3), 23.14,
MS p. 1056: if the corrected (23.32) holds (low-skill elites prefer democracy; the printed
(23.32) suffices, `proposition_23_7`), `M < 1/2`, and the high-skill elites keep the barrier
`b^E` (see `regimeDynamics_no_deviation`), then along the oligarchic path from `μ(0) = 1` the
elite votes `d(t) = 0` for `t < t̃` and `d(t̃) = 1`; the regime (with votes held only while the
society is oligarchic) is `D(t) = 0` for `t < t̃` and `D(t) = 1` for `t ≥ t̃`. -/
theorem proposition_23_8_2 {α β σH σL AH AL Lbar τh : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσH0 : 0 < σH) (hσH1 : σH < 1) (hσL0 : 0 < σL)
    (hσL1 : σL < 1) (hAL : 0 < AL) (hA : AL < AH) (hML : 1 < oligDemoc_M σH σL * Lbar)
    (hτh1 : τh < 1) (h : oligDemoc_eq2332 α β σH σL AH AL Lbar τh)
    (hM : oligDemoc_M σH σL < 1 / 2) :
    1 ≤ regimeDynamics_ttilde σH σL 1 ∧
    (∀ t, t ≤ regimeDynamics_ttilde σH σL 1 →
      (regimeDynamics_democratise (oligDemoc_mu σH σL 1 t)
        (oligDemoc_VH α β σH σL AH AL Lbar) (oligDemoc_VL α β σH σL AH AL Lbar)
        (oligDemoc_WD α β τh AH) ↔ t = regimeDynamics_ttilde σH σL 1)) ∧
    ∀ t, regimeDynamics_D (fun s => s ≤ regimeDynamics_ttilde σH σL 1 ∧
      regimeDynamics_democratise (oligDemoc_mu σH σL 1 s)
        (oligDemoc_VH α β σH σL AH AL Lbar) (oligDemoc_VL α β σH σL AH AL Lbar)
        (oligDemoc_WD α β τh AH)) t = if t < regimeDynamics_ttilde σH σL 1 then 0 else 1 := by
  rw [← proposition_23_7_iff hα0 hα1 hβ0 hβ1 hσH1 hσL0 hAL hA hτh1] at h
  have hH := oligDemoc_WD_lt_VH hα0 hα1 hβ0 hβ1 hσH1 hσL0 hAL hA hML hτh1
  obtain ⟨hlast, hbefore⟩ := regimeDynamics_ttilde_spec (μ0 := 1) hσH0 hσH1 hσL0 hσL1 hM
  set tt := regimeDynamics_ttilde σH σL 1 with htt
  have h1 : 1 ≤ tt := by
    by_contra hc
    have h0 : tt = 0 := by omega
    rw [h0] at hlast
    simp only [oligDemoc_mu] at hlast
    linarith
  have hvote : ∀ t, t ≤ tt → (regimeDynamics_democratise (oligDemoc_mu σH σL 1 t)
      (oligDemoc_VH α β σH σL AH AL Lbar) (oligDemoc_VL α β σH σL AH AL Lbar)
      (oligDemoc_WD α β τh AH) ↔ t = tt) := by
    intro t ht
    constructor
    · intro hd
      by_contra hne
      have hlt : t < tt := lt_of_le_of_ne ht hne
      have := hbefore t hlt
      rcases hd with ⟨h2, _⟩ | ⟨_, h3⟩ <;> linarith
    · intro he
      rw [he]
      exact Or.inr ⟨h, hlast⟩
  refine ⟨h1, hvote, fun t => ?_⟩
  split_ifs with ht
  · rw [regimeDynamics_D_eq_zero_iff]
    rintro n hn ⟨hn', hd⟩
    have := (hvote n hn').1 hd
    omega
  · rw [regimeDynamics_D_eq_one_iff]
    exact ⟨tt, by omega, le_rfl, (hvote tt le_rfl).2 rfl⟩

end RegimeDynamicsVote

section RegimeDynamicsDeviation

/-- The discount-factor threshold of Proposition 23.8,
`β̄ = (L̄ − 1)A^L/(2[(L̄ − 1)A^L + L̄A^H])`. -/
noncomputable def regimeDynamics_betaBar (Lbar AH AL : ℝ) : ℝ :=
  (Lbar - 1) * AL / ((Lbar - 1) * AL + Lbar * AH) / 2

theorem regimeDynamics_betaBar_mem {Lbar AH AL : ℝ} (hAL : 0 < AL) (hAH : 0 < AH)
    (hL : 1 < Lbar) : regimeDynamics_betaBar Lbar AH AL ∈ Ioo (0 : ℝ) 1 := by
  unfold regimeDynamics_betaBar
  have h1 : 0 < (Lbar - 1) * AL := mul_pos (by linarith) hAL
  have h2 : 0 < Lbar * AH := mul_pos (by linarith) hAH
  have h3 : (Lbar - 1) * AL / ((Lbar - 1) * AL + Lbar * AH) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have h4 : 0 < (Lbar - 1) * AL / ((Lbar - 1) * AL + Lbar * AH) := div_pos h1 (by linarith)
  constructor <;> linarith

/-- `Ṽ^H ≤ (1 − α)α⁻¹β^{α/(1−α)}A^H L̄/(1 − β)`: the value of staying a high-skill entrepreneur
for ever is at most that of producing with `A^H` for ever. -/
theorem regimeDynamics_VH_le {α β σH σL AH AL Lbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσH1 : σH < 1) (hσL0 : 0 < σL) (hA : AL < AH)
    (hL : 0 < Lbar) :
    oligDemoc_VH α β σH σL AH AL Lbar ≤ oligDemoc_coef α β * AH * Lbar / (1 - β) := by
  have hc := oligDemoc_coef_pos hα0 hα1 hβ0
  have hden := oligDemoc_den_pos hβ0 hβ1 hσH1 hσL0
  have h1β : 0 < 1 - β := by linarith
  unfold oligDemoc_VH
  rw [show 1 / (1 - β) * (((1 - β * (1 - σL)) * AH + β * (1 - σH) * AL) /
      (1 - β * (σH - σL)) * (oligDemoc_coef α β * Lbar)) =
      (((1 - β * (1 - σL)) * AH + β * (1 - σH) * AL) / (1 - β * (σH - σL))) *
      (oligDemoc_coef α β * Lbar) / (1 - β) by ring,
    show oligDemoc_coef α β * AH * Lbar / (1 - β) = AH * (oligDemoc_coef α β * Lbar) / (1 - β)
      by ring]
  apply div_le_div_of_nonneg_right _ h1β.le
  apply mul_le_mul_of_nonneg_right _ (mul_pos hc hL).le
  rw [div_le_iff₀ hden]
  nlinarith [mul_pos (mul_pos hβ0 (show 0 < 1 - σH by linarith)) (sub_pos.2 hA)]

/-- Acemoglu, Proposition 23.8, MS p. 1056, the role of `β ≤ β̄`. To keep a high-skill majority a
high-skill incumbent would have to lower the barrier so that low-skill incumbents exit, which
needs a wage at least the low-skill incumbents' per-worker profit `π^L` (`w^L ≥ π^L`, (23.17));
on its `L̄ − 1` hired workers this costs at least `(L̄ − 1)π^L` now. The gain, delaying
democracy, accrues from next period and is at most `βṼ^H`. For `β ≤ β̄` the cost exceeds the
gain, whatever the other parameters. -/
theorem regimeDynamics_no_deviation {α β σH σL AH AL Lbar w G : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ0 : 0 < β) (hσH1 : σH < 1) (hσL0 : 0 < σL) (hAL : 0 < AL)
    (hA : AL < AH) (hL : 1 < Lbar) (hβ : β ≤ regimeDynamics_betaBar Lbar AH AL)
    (hw : elite_netRev α β AL 0 ≤ w) (hG : G ≤ β * oligDemoc_VH α β σH σL AH AL Lbar) :
    G < (Lbar - 1) * w := by
  have hAH : 0 < AH := hAL.trans hA
  have hb := regimeDynamics_betaBar_mem hAL hAH hL
  have hβ1 : β < 1 := hβ.trans_lt hb.2
  have hc := oligDemoc_coef_pos hα0 hα1 hβ0
  have hVH := regimeDynamics_VH_le (σH := σH) (σL := σL) hα0 hα1 hβ0 hβ1 hσH1 hσL0 hA
    (by linarith : (0 : ℝ) < Lbar)
  rw [oligDemoc_netRev_zero hα0 hα1 hβ0 hAL] at hw
  have h1β : 0 < 1 - β := by linarith
  -- `β L̄ A^H < (1 − β)(L̄ − 1)A^L`
  have hkey : β * (Lbar * AH) < (1 - β) * ((Lbar - 1) * AL) := by
    unfold regimeDynamics_betaBar at hβ
    have hS : 0 < (Lbar - 1) * AL + Lbar * AH := by
      have := mul_pos (show 0 < Lbar - 1 by linarith) hAL
      have := mul_pos (show 0 < Lbar by linarith) hAH
      linarith
    have hβ' : β * ((Lbar - 1) * AL + Lbar * AH) ≤ (Lbar - 1) * AL / 2 := by
      have := mul_le_mul_of_nonneg_right hβ hS.le
      rw [show (Lbar - 1) * AL / ((Lbar - 1) * AL + Lbar * AH) / 2 *
        ((Lbar - 1) * AL + Lbar * AH) = (Lbar - 1) * AL / 2 by field_simp] at this
      exact this
    have := mul_pos (show 0 < Lbar - 1 by linarith) hAL
    nlinarith
  have hGle : G ≤ β * (oligDemoc_coef α β * AH * Lbar / (1 - β)) :=
    hG.trans (mul_le_mul_of_nonneg_left hVH hβ0.le)
  have e : β * (oligDemoc_coef α β * AH * Lbar / (1 - β)) =
      oligDemoc_coef α β * (β * (Lbar * AH)) / (1 - β) := by ring
  rw [e, le_div_iff₀ h1β] at hGle
  have hw' : (Lbar - 1) * (oligDemoc_coef α β * AL) ≤ (Lbar - 1) * w :=
    mul_le_mul_of_nonneg_left hw (by linarith)
  have : G * (1 - β) < (Lbar - 1) * (oligDemoc_coef α β * AL) * (1 - β) := by
    nlinarith [mul_lt_mul_of_pos_left hkey hc]
  have h2 : G < (Lbar - 1) * (oligDemoc_coef α β * AL) := lt_of_mul_lt_mul_right this h1β.le
  linarith

end RegimeDynamicsDeviation

end Acemoglu.PoliticalInstitutions
