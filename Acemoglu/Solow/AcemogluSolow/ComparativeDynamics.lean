/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Solow1956

/-!
# Comparative dynamics in the Solow model (Acemoglu §2.7)

Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript), Chapter 2, MS pp. 76–77.
The law of motion is (2.46), `k̇ = s f(k) - m k` with `m = δ + g + n`, written with
EconomicGrowth's `rate f s m k` and `Technology f`. The section's claims are made from Figure 2.13;
here they are theorems about classical trajectories (the economy starts at the old steady state,
`k` being a state variable).

* Permanent rise in `s` (unanticipated, one-time): `comparativeDynamics_saving_increase`
  (EconomicGrowth's `saving_increase_transition`, with `m = δ + g + n`).
* Permanent fall in `δ` or `n` ("identical" dynamics): `comparativeDynamics_dilution_decrease`,
  `comparativeDynamics_depreciation_decrease`, `comparativeDynamics_population_decrease`.
* Temporary rise of `s` on `[t′, t″)` (normalised to `[0, T)`):
  `comparativeDynamics_temporary_saving_increase`. The path is the concatenation of the
  high-saving flow from `k*(s)` on `[0, T]` and the original flow from `k(T)` afterwards: it
  rises strictly up to `T`, then falls strictly and converges back to `k*(s)`, staying above it.
-/

open Set Filter Topology
open Solow1956.Neoclassical

namespace Acemoglu.Solow

section ComparativeDynamics

variable {f : ℝ → ℝ}

/-- From a positive stock below the steady state the unique path rises strictly to it. -/
theorem compDyn_rise_from_below (h : Technology f) {s m k0 : ℝ} (hs : 0 < s) (hm : 0 < m)
    (hk0 : 0 < k0) (hlt : k0 < steadyCapital h s m) :
    ∃ k : ℝ → ℝ, k 0 = k0 ∧ (∀ t, 0 ≤ t → 0 < k t ∧ HasDerivAt k (rate f s m (k t)) t) ∧
      StrictMonoOn k (Ici 0) ∧ (∀ t, 0 ≤ t → k t < steadyCapital h s m) ∧
      Tendsto k atTop (𝓝 (steadyCapital h s m)) := by
  obtain ⟨ks, hks, he, _, k, hk0', hk, hlow, _, _, _, hlim, _⟩ := general_solow h hs hm hk0
  have heq := steadyCapital_eq h hs hm hks he
  rw [heq] at hlt ⊢
  exact ⟨k, hk0', hk, (hlow hlt).1, (hlow hlt).2, hlim⟩

/-- From a stock above the steady state the unique path falls strictly to it. -/
theorem compDyn_fall_from_above (h : Technology f) {s m k0 : ℝ} (hs : 0 < s) (hm : 0 < m)
    (hgt : steadyCapital h s m < k0) :
    ∃ k : ℝ → ℝ, k 0 = k0 ∧ (∀ t, 0 ≤ t → 0 < k t ∧ HasDerivAt k (rate f s m (k t)) t) ∧
      StrictAntiOn k (Ici 0) ∧ (∀ t, 0 ≤ t → steadyCapital h s m < k t) ∧
      Tendsto k atTop (𝓝 (steadyCapital h s m)) := by
  have hk0 := (steadyCapital_spec h hs hm).1.trans hgt
  obtain ⟨ks, hks, he, _, k, hk0', hk, _, hhigh, _, _, hlim, _⟩ := general_solow h hs hm hk0
  have heq := steadyCapital_eq h hs hm hks he
  rw [heq] at hgt ⊢
  exact ⟨k, hk0', hk, (hhigh hgt).1, (hhigh hgt).2, hlim⟩

/-- Acemoglu §2.7, MS pp. 76–77 (Figure 2.13): after a one-time, unanticipated, permanent rise
in the saving rate from `s` to `s'`, effective capital starts at the old `k*`, rises strictly,
stays below and converges to the new `k**`; consumption per effective worker drops on impact. -/
theorem comparativeDynamics_saving_increase (h : Technology f) {s s' δ g n : ℝ} (hs : 0 < s)
    (hss : s < s') (hm : 0 < δ + g + n) :
    ∃ k : ℝ → ℝ, k 0 = steadyCapital h s (δ + g + n) ∧
      (∀ t, 0 ≤ t → 0 < k t ∧ HasDerivAt k (rate f s' (δ + g + n) (k t)) t) ∧
      StrictMonoOn k (Ici 0) ∧ (∀ t, 0 ≤ t → k t < steadyCapital h s' (δ + g + n)) ∧
      Tendsto k atTop (𝓝 (steadyCapital h s' (δ + g + n))) ∧
      (1 - s') * f (k 0) < (1 - s) * f (k 0) :=
  saving_increase_transition h hs hss hm

/-- Acemoglu §2.7, MS p. 77: a permanent fall in the effective dilution rate from `m₀` to `m₁`
produces the same dynamics as a saving rise: from the old `k*` effective capital rises strictly
to the new, higher steady state. -/
theorem comparativeDynamics_dilution_decrease (h : Technology f) {s m₀ m₁ : ℝ} (hs : 0 < s)
    (hm₁ : 0 < m₁) (hlt : m₁ < m₀) :
    steadyCapital h s m₀ < steadyCapital h s m₁ ∧
    ∃ k : ℝ → ℝ, k 0 = steadyCapital h s m₀ ∧
      (∀ t, 0 ≤ t → 0 < k t ∧ HasDerivAt k (rate f s m₁ (k t)) t) ∧
      StrictMonoOn k (Ici 0) ∧ (∀ t, 0 ≤ t → k t < steadyCapital h s m₁) ∧
      Tendsto k atTop (𝓝 (steadyCapital h s m₁)) := by
  have hm₀ := hm₁.trans hlt
  have hgap : steadyCapital h s m₀ < steadyCapital h s m₁ :=
    steadyCapital_strictAnti_dilution h hs hm₁ hm₀ hlt
  exact ⟨hgap, compDyn_rise_from_below h hs hm₁ (steadyCapital_spec h hs hm₀).1 hgap⟩

/-- Acemoglu §2.7, MS p. 77: a permanent fall in depreciation from `δ` to `δ'`. -/
theorem comparativeDynamics_depreciation_decrease (h : Technology f) {s δ δ' g n : ℝ}
    (hs : 0 < s) (hm : 0 < δ' + g + n) (hδ : δ' < δ) :
    steadyCapital h s (δ + g + n) < steadyCapital h s (δ' + g + n) ∧
    ∃ k : ℝ → ℝ, k 0 = steadyCapital h s (δ + g + n) ∧
      (∀ t, 0 ≤ t → 0 < k t ∧ HasDerivAt k (rate f s (δ' + g + n) (k t)) t) ∧
      StrictMonoOn k (Ici 0) ∧ (∀ t, 0 ≤ t → k t < steadyCapital h s (δ' + g + n)) ∧
      Tendsto k atTop (𝓝 (steadyCapital h s (δ' + g + n))) :=
  comparativeDynamics_dilution_decrease h hs hm (by linarith)

/-- Acemoglu §2.7, MS p. 77: a permanent fall in population growth from `n` to `n'`. -/
theorem comparativeDynamics_population_decrease (h : Technology f) {s δ g n n' : ℝ}
    (hs : 0 < s) (hm : 0 < δ + g + n') (hn : n' < n) :
    steadyCapital h s (δ + g + n) < steadyCapital h s (δ + g + n') ∧
    ∃ k : ℝ → ℝ, k 0 = steadyCapital h s (δ + g + n) ∧
      (∀ t, 0 ≤ t → 0 < k t ∧ HasDerivAt k (rate f s (δ + g + n') (k t)) t) ∧
      StrictMonoOn k (Ici 0) ∧ (∀ t, 0 ≤ t → k t < steadyCapital h s (δ + g + n')) ∧
      Tendsto k atTop (𝓝 (steadyCapital h s (δ + g + n'))) :=
  comparativeDynamics_dilution_decrease h hs hm (by linarith)

/-- Acemoglu §2.7, MS p. 77: an unanticipated temporary rise of the saving rate from `s` to
`s'` on `[t′, t″) = [0, T)`, reverting to `s` from `T` on. Starting from `k*(s)`, there is a
continuous path solving the `s'`-equation on `[0, T)` and the `s`-equation on `(T, ∞)` (with
right derivative at `T`) that rises strictly on `[0, T]`, then falls strictly on `[T, ∞)`,
staying above `k*(s)` and converging back to it. -/
theorem comparativeDynamics_temporary_saving_increase (h : Technology f) {s s' m T : ℝ}
    (hs : 0 < s) (hss : s < s') (hm : 0 < m) (hT : 0 < T) :
    ∃ k : ℝ → ℝ, k 0 = steadyCapital h s m ∧
      (∀ t, 0 ≤ t → t < T → HasDerivAt k (rate f s' m (k t)) t) ∧
      (∀ t, T < t → HasDerivAt k (rate f s m (k t)) t) ∧
      HasDerivWithinAt k (rate f s m (k T)) (Ici T) T ∧ ContinuousAt k T ∧
      (∀ t, 0 ≤ t → 0 < k t) ∧
      StrictMonoOn k (Icc 0 T) ∧ StrictAntiOn k (Ici T) ∧
      (∀ t, 0 ≤ t → t ≤ T → k t < steadyCapital h s' m) ∧
      (∀ t, T ≤ t → steadyCapital h s m < k t) ∧
      Tendsto k atTop (𝓝 (steadyCapital h s m)) := by
  have hs' := hs.trans hss
  have hk0 := (steadyCapital_spec h hs hm).1
  have hlt : steadyCapital h s m < steadyCapital h s' m :=
    steadyCapital_strictMono_saving h hm hs hs' hss
  obtain ⟨k₁, h₁0, h₁, h₁mono, h₁below, -⟩ := compDyn_rise_from_below h hs' hm hk0 hlt
  have hk₁T : steadyCapital h s m < k₁ T := by
    rw [← h₁0]; exact h₁mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT.le) hT
  obtain ⟨k₂, h₂0, h₂, h₂anti, h₂above, h₂lim⟩ := compDyn_fall_from_above h hs hm hk₁T
  let k : ℝ → ℝ := fun t => if t ≤ T then k₁ t else k₂ (t - T)
  have hkle : ∀ t, t ≤ T → k t = k₁ t := fun t ht => by simp [k, ht]
  have hkge : ∀ t, T ≤ t → k t = k₂ (t - T) := by
    intro t ht
    rcases ht.eq_or_lt with he | he
    · subst he; rw [hkle T le_rfl, sub_self, h₂0]
    · simp [k, not_le.mpr he]
  have hd₂ : ∀ t, T ≤ t → HasDerivAt (fun u => k₂ (u - T)) (rate f s m (k t)) t := by
    intro t ht
    rw [hkge t ht]
    exact (h₂ (t - T) (sub_nonneg.mpr ht)).2.comp_sub_const t T
  refine ⟨k, by rw [hkle 0 hT.le, h₁0], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht0 htT
    have hev : k =ᶠ[𝓝 t] k₁ := by
      filter_upwards [Iio_mem_nhds htT] with u hu using hkle u (le_of_lt hu)
    rw [hkle t htT.le]
    exact (h₁ t ht0).2.congr_of_eventuallyEq hev
  · intro t ht
    have hev : k =ᶠ[𝓝 t] fun u => k₂ (u - T) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu using hkge u (le_of_lt hu)
    exact (hd₂ t ht.le).congr_of_eventuallyEq hev
  · exact (hd₂ T le_rfl).hasDerivWithinAt.congr (fun u hu => hkge u hu) (hkge T le_rfl)
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · exact (h₁ T hT.le).2.continuousAt.continuousWithinAt.congr (fun u hu => hkle u hu)
        (hkle T le_rfl)
    · exact (hd₂ T le_rfl).continuousAt.continuousWithinAt.congr (fun u hu => hkge u hu)
        (hkge T le_rfl)
  · intro t ht
    rcases le_total t T with htT | htT
    · rw [hkle t htT]; exact (h₁ t ht).1
    · rw [hkge t htT]; exact (h₂ (t - T) (sub_nonneg.mpr htT)).1
  · intro a ha b hb hab
    rw [hkle a ha.2, hkle b hb.2]
    exact h₁mono ha.1 hb.1 hab
  · intro a ha b hb hab
    rw [hkge a ha, hkge b hb]
    exact h₂anti (mem_Ici.mpr (sub_nonneg.mpr ha)) (mem_Ici.mpr (sub_nonneg.mpr hb))
      (by linarith)
  · intro t ht htT
    rw [hkle t htT]
    exact h₁below t ht
  · intro t ht
    rw [hkge t ht]
    exact h₂above (t - T) (sub_nonneg.mpr ht)
  · have hsh : Tendsto (fun t => t - T) atTop atTop := by
      exact (tendsto_atTop_add_const_right atTop (-T) tendsto_id).congr
        (fun t => by simp [sub_eq_add_neg])
    apply (h₂lim.comp hsh).congr'
    filter_upwards [eventually_ge_atTop T] with t ht
    exact (hkge t ht).symm

end ComparativeDynamics

end Acemoglu.Solow
