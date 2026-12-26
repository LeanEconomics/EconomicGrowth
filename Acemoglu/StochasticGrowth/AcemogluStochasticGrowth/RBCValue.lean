/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStochasticGrowth.BrockMirman

/-!
# The value function of the RBC model (Acemoglu, Proposition 17.4, Exercise 17.17)

(17.22) has two controls, `L ∈ [0, L̄]` and `K′ ∈ [0, F(K, L, z) + (1 − δ)K]`. We reduce it to
the one-control form of Chapter 16 with the **reduced return**
`Ũ(K, K′, z) = max {u(F(K, L, z) + (1 − δ)K − K′, L) : L ∈ [0, L̄], consumption ≥ 0}` and
`G(K, z) = [0, F(K, L̄, z) + (1 − δ)K]` (`brockMirman_G` with `f(K, z) = F(K, L̄, z)`).

* `rbc_Hyp`: the hypotheses of §17.3, with `u` **strictly** jointly concave (the book assumes only
  joint concavity, which does not give strict concavity of `V` or unique policies) and `F`
  strictly increasing in `L`; instance `rbc_Hyp_instance` (`u = √C − L²`,
  `F = √K + L + z_j`).
* `rbc_Ured_spec` (the labour problem has a maximiser), `rbc_Ured_tendsto` (continuity of `Ũ`:
  the upper half from compactness, the lower half by moving labour towards `L̄`),
  `rbc_Ured_concave` (concave, strictly in `K`), `rbc_Ured_strictMono_K`, `rbc_Ured_strictMono_z`.
* `rbc_assumption_16_2`, `_16_3`, `_16_4`, `_16_6`: Chapter 16's assumptions for `(G, Ũ)`.
* `proposition_17_4`: the bounded continuous solution `V` of (17.22) is unique, equals `V*`, is
  strictly concave and strictly increasing in `K`, strictly increasing in `z`; the policies
  `π^k` (continuous) and `π^l` are unique: `(L, K′)` attains the maximum in (17.22) iff
  `(L, K′) = (π^l, π^k)`; `proposition_17_4_deriv`: `V(·, z)` is differentiable at `K > 0` with
  positive consumption, `V_K = u_c(F_K + 1 − δ)`. `exercise_17_17` restates it.
-/

namespace Acemoglu.StochasticGrowth

open Real Set Filter Topology BoundedContinuousFunction
open Acemoglu.StochasticDynamicProgramming StokeyLucasPrescott.StochasticDP

section ReducedReturn

variable {N : ℕ}

/-- Consumption `F(K, L, z) + (1 − δ)K − K′`. -/
def rbc_C (F : Fin N → ℝ → ℝ → ℝ) (δ : ℝ) (z : Fin N) (K K' L : ℝ) : ℝ :=
  F z K L + (1 - δ) * K - K'

/-- Feasible labour: `L ∈ [0, L̄]` with nonnegative consumption. -/
def rbc_Lset (F : Fin N → ℝ → ℝ → ℝ) (δ Lbar : ℝ) (z : Fin N) (K K' : ℝ) : Set ℝ :=
  {L | L ∈ Icc 0 Lbar ∧ 0 ≤ rbc_C F δ z K K' L}

/-- The payoff of hours `L`: `u(F(K, L, z) + (1 − δ)K − K′, L)`. -/
def rbc_phi (u : ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ → ℝ) (δ : ℝ) (z : Fin N) (K K' L : ℝ) : ℝ :=
  u (rbc_C F δ z K K' L) L

/-- The reduced return `Ũ(K, K′, z) = sup_L u(F(K, L, z) + (1 − δ)K − K′, L)`. -/
noncomputable def rbc_Ured (u : ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ → ℝ) (δ Lbar : ℝ) (z : Fin N)
    (K K' : ℝ) : ℝ :=
  sSup (rbc_phi u F δ z K K' '' rbc_Lset F δ Lbar z K K')

/-- **The hypotheses of §17.3 (MS p. 660)**, as needed: `0 ≤ δ ≤ 1`, `K̄, L̄ ≥ 0`; `u` continuous,
strictly increasing in `C` and **strictly** jointly concave on `[0, ∞) × [0, L̄]`; `F(·, ·, z)`
continuous and jointly concave, strictly concave and strictly increasing in `K`, strictly
increasing in `L`, `F(0, L, z) ≥ 0`, strictly increasing in `z`; and `F(K, L̄, z) + (1 − δ)K ≤ K̄`
on `[0, K̄]`. -/
structure rbc_Hyp (u : ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ → ℝ) (δ Kbar Lbar : ℝ) : Prop where
  delta_nonneg : 0 ≤ δ
  delta_le_one : δ ≤ 1
  Kbar_nonneg : 0 ≤ Kbar
  Lbar_nonneg : 0 ≤ Lbar
  u_cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Ici 0 ×ˢ Icc 0 Lbar)
  u_strictMono : ∀ L ∈ Icc 0 Lbar, StrictMonoOn (fun C => u C L) (Ici 0)
  u_strictConcave : StrictConcaveOn ℝ (Ici 0 ×ˢ Icc 0 Lbar) (fun p : ℝ × ℝ => u p.1 p.2)
  F_cont : ∀ z, ContinuousOn (fun p : ℝ × ℝ => F z p.1 p.2) (Ici 0 ×ˢ Icc 0 Lbar)
  F_concave : ∀ z, ConcaveOn ℝ (Ici 0 ×ˢ Icc 0 Lbar) (fun p : ℝ × ℝ => F z p.1 p.2)
  F_strictConcave_K : ∀ z, ∀ L ∈ Icc 0 Lbar, StrictConcaveOn ℝ (Ici 0) (fun K => F z K L)
  F_strictMono_K : ∀ z, ∀ L ∈ Icc 0 Lbar, StrictMonoOn (fun K => F z K L) (Ici 0)
  F_strictMono_L : ∀ z K, 0 ≤ K → StrictMonoOn (F z K) (Icc 0 Lbar)
  F_nonneg : ∀ z, ∀ L ∈ Icc 0 Lbar, 0 ≤ F z 0 L
  F_strictMono_z : ∀ K L, 0 ≤ K → L ∈ Icc 0 Lbar → StrictMono fun z => F z K L
  Kbar_max : ∀ z K, 0 ≤ K → K ≤ Kbar → F z K Lbar + (1 - δ) * K ≤ Kbar

variable {u : ℝ → ℝ → ℝ} {F : Fin N → ℝ → ℝ → ℝ} {δ Kbar Lbar : ℝ}

theorem rbc_F_tendsto (h : rbc_Hyp u F δ Kbar Lbar) (z : Fin N) {a ℓ : ℕ → ℝ} {K L : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hℓ : ∀ n, ℓ n ∈ Icc 0 Lbar) (hK : 0 ≤ K) (hL : L ∈ Icc 0 Lbar)
    (hta : Tendsto a atTop (𝓝 K)) (htℓ : Tendsto ℓ atTop (𝓝 L)) :
    Tendsto (fun n => F z (a n) (ℓ n)) atTop (𝓝 (F z K L)) := by
  have hc := ((h.F_cont z) (K, L) ⟨hK, hL⟩).tendsto
  exact hc.comp (tendsto_nhdsWithin_iff.2 ⟨hta.prodMk_nhds htℓ,
    Eventually.of_forall fun n => ⟨ha n, hℓ n⟩⟩)

theorem rbc_u_tendsto (h : rbc_Hyp u F δ Kbar Lbar) {c ℓ : ℕ → ℝ} {C L : ℝ}
    (hc : ∀ n, 0 ≤ c n) (hℓ : ∀ n, ℓ n ∈ Icc 0 Lbar) (hC : 0 ≤ C) (hL : L ∈ Icc 0 Lbar)
    (htc : Tendsto c atTop (𝓝 C)) (htℓ : Tendsto ℓ atTop (𝓝 L)) :
    Tendsto (fun n => u (c n) (ℓ n)) atTop (𝓝 (u C L)) := by
  have hu := (h.u_cont (C, L) ⟨hC, hL⟩).tendsto
  exact hu.comp (tendsto_nhdsWithin_iff.2 ⟨htc.prodMk_nhds htℓ,
    Eventually.of_forall fun n => ⟨hc n, hℓ n⟩⟩)

theorem rbc_C_concave_L (h : rbc_Hyp u F δ Kbar Lbar) (z : Fin N) {K K' L₁ L₂ t : ℝ}
    (hK : 0 ≤ K) (hL₁ : L₁ ∈ Icc 0 Lbar) (hL₂ : L₂ ∈ Icc 0 Lbar) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * rbc_C F δ z K K' L₁ + t * rbc_C F δ z K K' L₂ ≤
      rbc_C F δ z K K' ((1 - t) * L₁ + t * L₂) := by
  have := (h.F_concave z).2 (x := (K, L₁)) (y := (K, L₂)) ⟨hK, hL₁⟩ ⟨hK, hL₂⟩
    (by linarith : 0 ≤ 1 - t) ht0 (by ring)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this
  rw [show (1 - t) * K + t * K = K by ring] at this
  unfold rbc_C
  nlinarith

/-- **The labour problem has a maximiser.** If `K ≥ 0` and `K′ ≤ F(K, L̄, z) + (1 − δ)K`, some
feasible `L` attains `Ũ(K, K′, z)`, which bounds every feasible payoff. -/
theorem rbc_Ured_spec (h : rbc_Hyp u F δ Kbar Lbar) (z : Fin N) {K K' : ℝ} (hK : 0 ≤ K)
    (hfeas : 0 ≤ rbc_C F δ z K K' Lbar) :
    ∃ L ∈ rbc_Lset F δ Lbar z K K', rbc_Ured u F δ Lbar z K K' = rbc_phi u F δ z K K' L ∧
      ∀ L' ∈ rbc_Lset F δ Lbar z K K', rbc_phi u F δ z K K' L' ≤ rbc_Ured u F δ Lbar z K K' := by
  have hFc : ContinuousOn (F z K) (Icc 0 Lbar) :=
    (h.F_cont z).comp (continuousOn_const.prodMk continuousOn_id) fun L hL => ⟨hK, hL⟩
  have hCc : ContinuousOn (rbc_C F δ z K K') (Icc 0 Lbar) :=
    (hFc.add continuousOn_const).sub continuousOn_const
  have hclosed : IsClosed (rbc_Lset F δ Lbar z K K') := by
    have := hCc.preimage_isClosed_of_isClosed (t := Ici (0 : ℝ)) isClosed_Icc isClosed_Ici
    convert this using 1
    ext L; simp [rbc_Lset, and_comm]
  have hcpt : IsCompact (rbc_Lset F δ Lbar z K K') :=
    isCompact_Icc.of_isClosed_subset hclosed fun L hL => hL.1
  have hne : (rbc_Lset F δ Lbar z K K').Nonempty :=
    ⟨Lbar, ⟨h.Lbar_nonneg, le_rfl⟩, hfeas⟩
  have hφc : ContinuousOn (rbc_phi u F δ z K K') (rbc_Lset F δ Lbar z K K') :=
    h.u_cont.comp ((hCc.mono fun L hL => hL.1).prodMk continuousOn_id) fun L hL => ⟨hL.2, hL.1⟩
  obtain ⟨L, hL, hmax⟩ := hcpt.exists_isMaxOn hne hφc
  have hG : IsGreatest (rbc_phi u F δ z K K' '' rbc_Lset F δ Lbar z K K')
      (rbc_phi u F δ z K K' L) :=
    ⟨⟨L, hL, rfl⟩, by rintro _ ⟨L', hL', rfl⟩; exact hmax hL'⟩
  have heq : rbc_Ured u F δ Lbar z K K' = rbc_phi u F δ z K K' L := hG.csSup_eq
  exact ⟨L, hL, heq, fun L' hL' => heq ▸ hmax hL'⟩

/-- **Lower semicontinuity of the feasible labour set.** Along `(a_n, b_n) → (K, K′)` with
`K′ ≤ F(K, L̄) + (1 − δ)K` (and likewise for each `n`), every feasible `L*` at the limit is the
limit of feasible `L̃_n`: move from `L*` towards `L̄` just enough to restore nonnegative
consumption. -/
theorem rbc_Lset_lsc (h : rbc_Hyp u F δ Kbar Lbar) (z : Fin N) {a b : ℕ → ℝ} {K K' Ls : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hab : ∀ n, 0 ≤ rbc_C F δ z (a n) (b n) Lbar) (hK : 0 ≤ K)
    (hLs : Ls ∈ rbc_Lset F δ Lbar z K K') (hta : Tendsto a atTop (𝓝 K))
    (htb : Tendsto b atTop (𝓝 K')) :
    ∃ Lt : ℕ → ℝ, (∀ n, Lt n ∈ rbc_Lset F δ Lbar z (a n) (b n)) ∧
      Tendsto Lt atTop (𝓝 Ls) := by
  have hLbar : Lbar ∈ Icc 0 Lbar := ⟨h.Lbar_nonneg, le_rfl⟩
  have hCt : ∀ L ∈ Icc 0 Lbar, Tendsto (fun n => rbc_C F δ z (a n) (b n) L) atTop
      (𝓝 (rbc_C F δ z K K' L)) := fun L hL =>
    ((rbc_F_tendsto h z ha (fun _ => hL) hK hL hta tendsto_const_nhds).add
      (hta.const_mul (1 - δ))).sub htb
  have hfeas : 0 ≤ rbc_C F δ z K K' Lbar := hLs.2.trans (by
    unfold rbc_C
    have := (h.F_strictMono_L z K hK).monotoneOn hLs.1 hLbar hLs.1.2
    linarith)
  rcases hfeas.lt_or_eq with hpos | hzero
  · -- slack at `L̄`: `L̃_n = L* + t_n(L̄ − L*)`, `t_n → 0`
    set m : ℕ → ℝ := fun n => max 0 (-rbc_C F δ z (a n) (b n) Ls)
    set d : ℕ → ℝ := fun n => rbc_C F δ z (a n) (b n) Lbar
    set t : ℕ → ℝ := fun n => m n / (m n + d n)
    have hm0 : ∀ n, 0 ≤ m n := fun n => le_max_left _ _
    have ht0 : ∀ n, 0 ≤ t n := fun n => div_nonneg (hm0 n) (add_nonneg (hm0 n) (hab n))
    have ht1 : ∀ n, t n ≤ 1 := fun n => div_le_one_of_le₀ (by linarith [hab n])
      (add_nonneg (hm0 n) (hab n))
    refine ⟨fun n => (1 - t n) * Ls + t n * Lbar, fun n => ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · nlinarith [ht0 n, ht1 n, hLs.1.1, hLs.1.2]
    · nlinarith [ht0 n, ht1 n, hLs.1.1, hLs.1.2]
    · refine le_trans ?_ (rbc_C_concave_L h z (ha n) hLs.1 hLbar (ht0 n) (ht1 n))
      by_cases hmd : m n + d n = 0
      · have hm : m n = 0 := by linarith [hm0 n, hab n]
        have : t n = 0 := by simp only [t, hmd, div_zero]
        rw [this]
        have : 0 ≤ rbc_C F δ z (a n) (b n) Ls := by
          have := le_max_right 0 (-rbc_C F δ z (a n) (b n) Ls)
          change _ ≤ m n at this
          linarith
        linarith
      · have hpos' : 0 < m n + d n := lt_of_le_of_ne (add_nonneg (hm0 n) (hab n)) (Ne.symm hmd)
        have e : (1 - t n) * rbc_C F δ z (a n) (b n) Ls + t n * d n =
            d n * (rbc_C F δ z (a n) (b n) Ls + m n) / (m n + d n) := by
          simp only [t]; field_simp; ring
        change 0 ≤ (1 - t n) * rbc_C F δ z (a n) (b n) Ls + t n * d n
        rw [e]
        have : 0 ≤ rbc_C F δ z (a n) (b n) Ls + m n := by
          have := le_max_right 0 (-rbc_C F δ z (a n) (b n) Ls)
          change _ ≤ m n at this
          linarith
        exact div_nonneg (mul_nonneg (hab n) this) hpos'.le
    · have hmt : Tendsto m atTop (𝓝 (max 0 (-rbc_C F δ z K K' Ls))) :=
        tendsto_const_nhds.max (hCt Ls hLs.1).neg
      rw [max_eq_left (by linarith [hLs.2])] at hmt
      have hdt : Tendsto d atTop (𝓝 (rbc_C F δ z K K' Lbar)) := hCt Lbar hLbar
      have htt : Tendsto t atTop (𝓝 0) := by
        have := hmt.div (hmt.add hdt) (by linarith)
        rw [zero_add, zero_div] at this
        exact this
      have := (((tendsto_const_nhds (x := (1 : ℝ))).sub htt).mul
        (tendsto_const_nhds (x := Ls))).add (htt.mul (tendsto_const_nhds (x := Lbar)))
      simpa using this
  · -- no slack at `L̄`: then `L* = L̄`
    have hLsbar : Ls = Lbar := by
      by_contra hne
      have hlt := (h.F_strictMono_L z K hK) hLs.1 hLbar (lt_of_le_of_ne hLs.1.2 hne)
      have := hLs.2
      unfold rbc_C at this hzero
      linarith
    exact ⟨fun _ => Lbar, fun n => ⟨hLbar, hab n⟩, hLsbar ▸ tendsto_const_nhds⟩

/-- **Continuity of the reduced return** along sequences in the graph of `G`. -/
theorem rbc_Ured_tendsto (h : rbc_Hyp u F δ Kbar Lbar) (z : Fin N) {a b : ℕ → ℝ} {K K' : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hab : ∀ n, 0 ≤ rbc_C F δ z (a n) (b n) Lbar) (hK : 0 ≤ K)
    (hKK : 0 ≤ rbc_C F δ z K K' Lbar) (hta : Tendsto a atTop (𝓝 K))
    (htb : Tendsto b atTop (𝓝 K')) :
    Tendsto (fun n => rbc_Ured u F δ Lbar z (a n) (b n)) atTop
      (𝓝 (rbc_Ured u F δ Lbar z K K')) := by
  choose L hL hLeq hLmax using fun n => rbc_Ured_spec h z (ha n) (hab n)
  obtain ⟨Ls, hLs, hLseq, -⟩ := rbc_Ured_spec h z hK hKK
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨Lℓ, hLℓ, ms, hms, hlim⟩ := isCompact_Icc.tendsto_subseq (x := fun n => L (ns n))
    fun n => (hL (ns n)).1
  refine ⟨ms, ?_⟩
  have hns' : Tendsto (fun n => ns (ms n)) atTop atTop := hns.comp hms.tendsto_atTop
  have hta' := hta.comp hns'
  have htb' := htb.comp hns'
  have hCt : Tendsto (fun n => rbc_C F δ z (a (ns (ms n))) (b (ns (ms n))) (L (ns (ms n))))
      atTop (𝓝 (rbc_C F δ z K K' Lℓ)) :=
    ((rbc_F_tendsto h z (fun n => ha _) (fun n => (hL _).1) hK hLℓ hta' hlim).add
      (hta'.const_mul (1 - δ))).sub htb'
  have hC0 : 0 ≤ rbc_C F δ z K K' Lℓ := ge_of_tendsto' hCt fun n => (hL _).2
  have hφt : Tendsto (fun n => rbc_Ured u F δ Lbar z (a (ns (ms n))) (b (ns (ms n)))) atTop
      (𝓝 (rbc_phi u F δ z K K' Lℓ)) := by
    simp only [hLeq]
    exact rbc_u_tendsto h (fun n => (hL _).2) (fun n => (hL _).1) hC0 hLℓ hCt hlim
  have hup : rbc_phi u F δ z K K' Lℓ ≤ rbc_Ured u F δ Lbar z K K' :=
    (rbc_Ured_spec h z hK hKK).choose_spec.2.2 Lℓ ⟨hLℓ, hC0⟩
  obtain ⟨Lt, hLt, htLt⟩ := rbc_Lset_lsc h z (a := fun n => a (ns (ms n)))
    (b := fun n => b (ns (ms n))) (fun n => ha _) (fun n => hab _) hK hLs hta' htb'
  have hCt' : Tendsto (fun n => rbc_C F δ z (a (ns (ms n))) (b (ns (ms n))) (Lt n))
      atTop (𝓝 (rbc_C F δ z K K' Ls)) :=
    ((rbc_F_tendsto h z (fun n => ha _) (fun n => (hLt n).1) hK hLs.1 hta' htLt).add
      (hta'.const_mul (1 - δ))).sub htb'
  have hlow := rbc_u_tendsto h (fun n => (hLt n).2) (fun n => (hLt n).1) hLs.2 hLs.1 hCt' htLt
  have hdown : rbc_Ured u F δ Lbar z K K' ≤ rbc_phi u F δ z K K' Lℓ := by
    rw [hLseq]
    exact le_of_tendsto_of_tendsto' hlow hφt fun n => hLmax _ _ (hLt n)
  rw [le_antisymm hup hdown] at hφt
  exact hφt

/-- **Concavity of the reduced return**, strict when the capital stocks differ. -/
theorem rbc_Ured_concave (h : rbc_Hyp u F δ Kbar Lbar) (z : Fin N) {K₁ K₁' K₂ K₂' θ : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hf₁ : 0 ≤ rbc_C F δ z K₁ K₁' Lbar)
    (hf₂ : 0 ≤ rbc_C F δ z K₂ K₂' Lbar) (h0 : 0 < θ) (h1 : θ < 1) :
    θ * rbc_Ured u F δ Lbar z K₁ K₁' + (1 - θ) * rbc_Ured u F δ Lbar z K₂ K₂' ≤
        rbc_Ured u F δ Lbar z (θ * K₁ + (1 - θ) * K₂) (θ * K₁' + (1 - θ) * K₂') ∧
      (K₁ ≠ K₂ → θ * rbc_Ured u F δ Lbar z K₁ K₁' + (1 - θ) * rbc_Ured u F δ Lbar z K₂ K₂' <
        rbc_Ured u F δ Lbar z (θ * K₁ + (1 - θ) * K₂) (θ * K₁' + (1 - θ) * K₂')) := by
  obtain ⟨L₁, hL₁, he₁, -⟩ := rbc_Ured_spec h z hK₁ hf₁
  obtain ⟨L₂, hL₂, he₂, -⟩ := rbc_Ured_spec h z hK₂ hf₂
  set Kθ := θ * K₁ + (1 - θ) * K₂
  set Kθ' := θ * K₁' + (1 - θ) * K₂'
  set Lθ := θ * L₁ + (1 - θ) * L₂
  have hKθ : 0 ≤ Kθ := by positivity
  have hLθ : Lθ ∈ Icc 0 Lbar := ⟨by nlinarith [hL₁.1.1, hL₂.1.1], by nlinarith [hL₁.1.2, hL₂.1.2]⟩
  have hF := (h.F_concave z).2 (x := (K₁, L₁)) (y := (K₂, L₂)) ⟨hK₁, hL₁.1⟩ ⟨hK₂, hL₂.1⟩ h0.le
    (by linarith : 0 ≤ 1 - θ) (by ring)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hF
  set C₁ := rbc_C F δ z K₁ K₁' L₁
  set C₂ := rbc_C F δ z K₂ K₂' L₂
  have hCθ : θ * C₁ + (1 - θ) * C₂ ≤ rbc_C F δ z Kθ Kθ' Lθ := by
    simp only [C₁, C₂, rbc_C, Kθ, Kθ', Lθ]; nlinarith
  have hmix0 : 0 ≤ θ * C₁ + (1 - θ) * C₂ := by
    have := mul_nonneg h0.le hL₁.2; have := mul_nonneg (by linarith : 0 ≤ 1 - θ) hL₂.2; linarith
  have hfθ : 0 ≤ rbc_C F δ z Kθ Kθ' Lbar := by
    have := (h.F_strictMono_L z Kθ hKθ).monotoneOn hLθ ⟨h.Lbar_nonneg, le_rfl⟩ hLθ.2
    have := hmix0.trans hCθ
    unfold rbc_C at this ⊢; linarith
  obtain ⟨-, -, -, hθmax⟩ := rbc_Ured_spec h z hKθ hfθ
  have hLθmem : Lθ ∈ rbc_Lset F δ Lbar z Kθ Kθ' := ⟨hLθ, hmix0.trans hCθ⟩
  have hbound := hθmax Lθ hLθmem
  have hu := h.u_strictConcave.concaveOn.2 (x := (C₁, L₁)) (y := (C₂, L₂)) ⟨hL₁.2, hL₁.1⟩
    ⟨hL₂.2, hL₂.1⟩ h0.le (by linarith : 0 ≤ 1 - θ) (by ring)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hu
  have hmono : u (θ * C₁ + (1 - θ) * C₂) Lθ ≤ rbc_phi u F δ z Kθ Kθ' Lθ :=
    (h.u_strictMono Lθ hLθ).monotoneOn hmix0 (hmix0.trans hCθ) hCθ
  rw [he₁, he₂]
  refine ⟨by
    change θ * u C₁ L₁ + (1 - θ) * u C₂ L₂ ≤ _
    linarith, fun hne => ?_⟩
  change θ * u C₁ L₁ + (1 - θ) * u C₂ L₂ < _
  by_cases hp : (C₁, L₁) = (C₂, L₂)
  · obtain ⟨hC, hL⟩ := Prod.mk.inj hp
    have hFs := (h.F_strictConcave_K z L₁ hL₁.1).2 (mem_Ici.2 hK₁) (mem_Ici.2 hK₂) hne h0
      (by linarith : 0 < 1 - θ) (by ring)
    simp only [smul_eq_mul] at hFs
    have hLθ' : Lθ = L₁ := by simp only [Lθ, ← hL]; ring
    have hCθs : θ * C₁ + (1 - θ) * C₂ < rbc_C F δ z Kθ Kθ' Lθ := by
      rw [hLθ']
      simp only [C₁, C₂, rbc_C, Kθ, Kθ', ← hL] at hC ⊢
      nlinarith
    have hlt : u (θ * C₁ + (1 - θ) * C₂) Lθ < rbc_phi u F δ z Kθ Kθ' Lθ :=
      h.u_strictMono Lθ hLθ hmix0 (hmix0.trans hCθs.le) hCθs
    linarith
  · have hus := h.u_strictConcave.2 (x := (C₁, L₁)) (y := (C₂, L₂)) ⟨hL₁.2, hL₁.1⟩
      ⟨hL₂.2, hL₂.1⟩ hp h0 (by linarith : 0 < 1 - θ) (by ring)
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hus
    linarith

/-- The reduced return is strictly increasing in `K`. -/
theorem rbc_Ured_strictMono_K (h : rbc_Hyp u F δ Kbar Lbar) (z : Fin N) {K₁ K₂ K' : ℝ}
    (hK₁ : 0 ≤ K₁) (hlt : K₁ < K₂) (hf₁ : 0 ≤ rbc_C F δ z K₁ K' Lbar)
    (hf₂ : 0 ≤ rbc_C F δ z K₂ K' Lbar) :
    rbc_Ured u F δ Lbar z K₁ K' < rbc_Ured u F δ Lbar z K₂ K' := by
  obtain ⟨L₁, hL₁, he₁, -⟩ := rbc_Ured_spec h z hK₁ hf₁
  obtain ⟨-, -, -, hmax⟩ := rbc_Ured_spec h z (hK₁.trans hlt.le) hf₂
  have hF := h.F_strictMono_K z L₁ hL₁.1 (mem_Ici.2 hK₁) (mem_Ici.2 (hK₁.trans hlt.le)) hlt
  have hδ : (1 - δ) * K₁ ≤ (1 - δ) * K₂ :=
    mul_le_mul_of_nonneg_left hlt.le (by linarith [h.delta_le_one])
  have hC : rbc_C F δ z K₁ K' L₁ < rbc_C F δ z K₂ K' L₁ := by
    unfold rbc_C; simp only at hF; linarith
  have hmem : L₁ ∈ rbc_Lset F δ Lbar z K₂ K' := ⟨hL₁.1, hL₁.2.trans hC.le⟩
  rw [he₁]
  exact (h.u_strictMono L₁ hL₁.1 hL₁.2 (hL₁.2.trans hC.le) hC).trans_le (hmax L₁ hmem)

/-- The reduced return is strictly increasing in `z`. -/
theorem rbc_Ured_strictMono_z (h : rbc_Hyp u F δ Kbar Lbar) {z z' : Fin N} (hzz : z < z')
    {K K' : ℝ} (hK : 0 ≤ K) (hf : 0 ≤ rbc_C F δ z K K' Lbar)
    (hf' : 0 ≤ rbc_C F δ z' K K' Lbar) :
    rbc_Ured u F δ Lbar z K K' < rbc_Ured u F δ Lbar z' K K' := by
  obtain ⟨L₁, hL₁, he₁, -⟩ := rbc_Ured_spec h z hK hf
  obtain ⟨-, -, -, hmax⟩ := rbc_Ured_spec h z' hK hf'
  have hF := h.F_strictMono_z K L₁ hK hL₁.1 hzz
  have hC : rbc_C F δ z K K' L₁ < rbc_C F δ z' K K' L₁ := by
    unfold rbc_C; simp only at hF; linarith
  have hmem : L₁ ∈ rbc_Lset F δ Lbar z' K K' := ⟨hL₁.1, hL₁.2.trans hC.le⟩
  rw [he₁]
  exact (h.u_strictMono L₁ hL₁.1 hL₁.2 (hL₁.2.trans hC.le) hC).trans_le (hmax L₁ hmem)

/-- At most one optimal labour supply: `L ↦ u(C(L), L)` is strictly concave on the feasible set. -/
theorem rbc_labour_unique' (h : rbc_Hyp u F δ Kbar Lbar) (z : Fin N) {K K' L₁ L₂ : ℝ}
    (hK : 0 ≤ K) (hL₁ : L₁ ∈ rbc_Lset F δ Lbar z K K') (hL₂ : L₂ ∈ rbc_Lset F δ Lbar z K K')
    (hmax : ∀ L ∈ rbc_Lset F δ Lbar z K K', rbc_phi u F δ z K K' L ≤ rbc_phi u F δ z K K' L₁)
    (heq : rbc_phi u F δ z K K' L₂ = rbc_phi u F δ z K K' L₁) : L₂ = L₁ := by
  by_contra hne
  have hmid : (1 - 1 / 2) * L₁ + 1 / 2 * L₂ ∈ Icc 0 Lbar :=
    ⟨by nlinarith [hL₁.1.1, hL₂.1.1], by nlinarith [hL₁.1.2, hL₂.1.2]⟩
  have hC := rbc_C_concave_L h z (K' := K') hK hL₁.1 hL₂.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmix0 : 0 ≤ (1 - 1 / 2) * rbc_C F δ z K K' L₁ + 1 / 2 * rbc_C F δ z K K' L₂ := by
    have := hL₁.2; have := hL₂.2; linarith
  have hp : (rbc_C F δ z K K' L₁, L₁) ≠ (rbc_C F δ z K K' L₂, L₂) := fun e =>
    hne (Prod.mk.inj e).2.symm
  have hus := h.u_strictConcave.2 (x := (rbc_C F δ z K K' L₁, L₁))
    (y := (rbc_C F δ z K K' L₂, L₂)) ⟨hL₁.2, hL₁.1⟩ ⟨hL₂.2, hL₂.1⟩ hp
    (by norm_num : (0 : ℝ) < 1 - 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hus
  have hmono := (h.u_strictMono _ hmid).monotoneOn hmix0 (hmix0.trans hC) hC
  have := hmax _ ⟨hmid, hmix0.trans hC⟩
  unfold rbc_phi at this heq
  linarith

end ReducedReturn

section Assumptions

variable {N : ℕ} {u : ℝ → ℝ → ℝ} {F : Fin N → ℝ → ℝ → ℝ} {δ Kbar Lbar : ℝ}

/-- The return of the reduced problem on `X = [0, K̄]`: `Ũ(K, K′, z)`. -/
noncomputable def rbc_U (u : ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ → ℝ) (δ Kbar Lbar : ℝ)
    (p : brockMirman_SX Kbar × brockMirman_SX Kbar × Fin N) : ℝ :=
  rbc_Ured u F δ Lbar p.2.2 (p.1.1 0) (p.2.1.1 0)

/-- The capital correspondence `G(K, z) = [0, F(K, L̄, z) + (1 − δ)K]`. -/
abbrev rbc_G (F : Fin N → ℝ → ℝ → ℝ) (δ Kbar Lbar : ℝ) :=
  brockMirman_G (fun z K => F z K Lbar) δ Kbar

/-- The resource side of `rbc_Hyp` is a Brock–Mirman technology `f(K, z) = F(K, L̄, z)` (with
`u = id`), so `G` inherits `brockMirman_assumption_16_2`–`16_6`. -/
theorem rbc_bm_Hyp (h : rbc_Hyp u F δ Kbar Lbar) :
    brockMirman_Hyp id (fun z K => F z K Lbar) δ Kbar where
  delta_nonneg := h.delta_nonneg
  delta_le_one := h.delta_le_one
  kbar_nonneg := h.Kbar_nonneg
  u_cont := continuousOn_id
  u_strictMono := strictMono_id.strictMonoOn _
  u_concave := concaveOn_id (convex_Ici 0)
  f_cont := fun z =>
    (h.F_cont z).comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hK => ⟨hK, h.Lbar_nonneg, le_rfl⟩
  f_strictMono := fun z => h.F_strictMono_K z Lbar ⟨h.Lbar_nonneg, le_rfl⟩
  f_strictConcave := fun z => h.F_strictConcave_K z Lbar ⟨h.Lbar_nonneg, le_rfl⟩
  f_nonneg := fun z => h.F_nonneg z Lbar ⟨h.Lbar_nonneg, le_rfl⟩
  f_strictMono_z := fun K hK => h.F_strictMono_z K Lbar hK ⟨h.Lbar_nonneg, le_rfl⟩
  kbar_max := h.Kbar_max

theorem rbc_G_iff (y x : brockMirman_SX Kbar) (z : Fin N) :
    y ∈ rbc_G F δ Kbar Lbar (x, z) ↔ 0 ≤ rbc_C F δ z (x.1 0) (y.1 0) Lbar := by
  change y.1 0 ≤ F z (x.1 0) Lbar + (1 - δ) * (x.1 0) ↔ _
  unfold rbc_C
  constructor <;> intro <;> linarith

/-- **Assumption 16.2 holds for the reduced problem** (continuity of `Ũ` is
`rbc_Ured_tendsto`). -/
theorem rbc_assumption_16_2 (h : rbc_Hyp u F δ Kbar Lbar) :
    assumption_16_2 (rbc_G F δ Kbar Lbar) (rbc_U u F δ Kbar Lbar) := by
  have hB := brockMirman_assumption_16_2 (rbc_bm_Hyp h)
  refine ⟨hB.compact, hB.nonempty, hB.compact_valued, hB.lhc, hB.uhc, ?_⟩
  have hg : ContinuousOn
      (fun q : Fin N × (brockMirman_SX Kbar × brockMirman_SX Kbar) =>
        rbc_Ured u F δ Lbar q.1 (q.2.1.1 0) (q.2.2.1 0))
      {q | 0 ≤ rbc_C F δ q.1 (q.2.1.1 0) (q.2.2.1 0) Lbar} := by
    refine continuousOn_prod_of_discrete_left.2 fun z => ?_
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro xs x hxs
    have hc0 := brockMirman_coord_continuous Kbar
    have h1 : Tendsto (fun n => (xs n).1.1.1 0) atTop (𝓝 (x.1.1.1 0)) :=
      ((hc0.comp (continuous_fst.comp continuous_subtype_val)).tendsto x).comp hxs
    have h2 : Tendsto (fun n => (xs n).1.2.1 0) atTop (𝓝 (x.1.2.1 0)) :=
      ((hc0.comp (continuous_snd.comp continuous_subtype_val)).tendsto x).comp hxs
    exact rbc_Ured_tendsto h z (fun n => (brockMirman_mem (xs n).1.1).1) (fun n => (xs n).2)
      (brockMirman_mem x.1.1).1 x.2 h1 h2
  have he : Continuous fun p : brockMirman_SX Kbar × brockMirman_SX Kbar × Fin N =>
      (p.2.2, (p.1, p.2.1)) :=
    continuous_snd.snd.prodMk (continuous_fst.prodMk continuous_snd.fst)
  have hmaps : MapsTo (fun p : brockMirman_SX Kbar × brockMirman_SX Kbar × Fin N =>
      (p.2.2, (p.1, p.2.1))) (stochBellman_XG (rbc_G F δ Kbar Lbar))
      {q | 0 ≤ rbc_C F δ q.1 (q.2.1.1 0) (q.2.2.1 0) Lbar} := fun p hp =>
    (rbc_G_iff p.2.1 p.1 p.2.2).1 hp
  change ContinuousOn ((fun q : Fin N × (brockMirman_SX Kbar × brockMirman_SX Kbar) =>
      rbc_Ured u F δ Lbar q.1 (q.2.1.1 0) (q.2.2.1 0)) ∘
    (fun p : brockMirman_SX Kbar × brockMirman_SX Kbar × Fin N => (p.2.2, (p.1, p.2.1)))) _
  exact ContinuousOn.comp hg he.continuousOn hmaps

/-- **Assumption 16.3 holds for the reduced problem.** -/
theorem rbc_assumption_16_3 (h : rbc_Hyp u F δ Kbar Lbar) :
    assumption_16_3 (brockMirman_SX_convex Kbar) (rbc_G F δ Kbar Lbar)
      (rbc_U u F δ Kbar Lbar) := by
  refine ⟨fun z x y x' y' hy hy' θ h0 h1 => ?_,
    (brockMirman_assumption_16_3 (rbc_bm_Hyp h)).convex⟩
  simp only [rbc_U, brockMirman_cmb_apply]
  have hc := rbc_Ured_concave h z (u := u) (brockMirman_mem x).1 (brockMirman_mem x').1
    ((rbc_G_iff y x z).1 hy) ((rbc_G_iff y' x' z).1 hy') h0 h1
  exact ⟨hc.1, fun hne => hc.2 fun e => hne (brockMirman_ext e)⟩

/-- **Assumption 16.4 holds for the reduced problem.** -/
theorem rbc_assumption_16_4 (h : rbc_Hyp u F δ Kbar Lbar) :
    assumption_16_4 (rbc_G F δ Kbar Lbar) (rbc_U u F δ Kbar Lbar) := by
  refine ⟨fun x x' y z hlt hy => ?_, (brockMirman_assumption_16_4 (rbc_bm_Hyp h)).mono⟩
  have hy' : y ∈ rbc_G F δ Kbar Lbar (x', z) :=
    (brockMirman_assumption_16_4 (rbc_bm_Hyp h)).mono x x' z hlt.le hy
  exact rbc_Ured_strictMono_K h z (brockMirman_mem x).1 (brockMirman_lt_iff.1 hlt)
    ((rbc_G_iff y x z).1 hy) ((rbc_G_iff y x' z).1 hy')

/-- **Assumption 16.6 holds for the reduced problem** (monotone chain). -/
theorem rbc_assumption_16_6 (h : rbc_Hyp u F δ Kbar Lbar) {q : Fin N → Fin N → ℝ}
    (hchain : assumption_16_6_iii q) :
    assumption_16_6 q (rbc_G F δ Kbar Lbar) (rbc_U u F δ Kbar Lbar) := by
  refine ⟨(brockMirman_assumption_16_6 (rbc_bm_Hyp h) hchain).mono, fun x y z z' hzz hy => ?_,
    hchain⟩
  have hy' : y ∈ rbc_G F δ Kbar Lbar (x, z') :=
    (brockMirman_assumption_16_6 (rbc_bm_Hyp h) hchain).mono x z z' hzz.le hy
  exact rbc_Ured_strictMono_z h hzz (brockMirman_mem x).1 ((rbc_G_iff y x z).1 hy)
    ((rbc_G_iff y x z').1 hy')

end Assumptions

section Proposition174

variable {N : ℕ} {u : ℝ → ℝ → ℝ} {F : Fin N → ℝ → ℝ → ℝ} {δ Kbar Lbar β : ℝ}
  {q : Fin N → Fin N → ℝ}

/-- **Acemoglu, Proposition 17.4, MS p. 660 (with `u` strictly jointly concave).** On
`X = [0, K̄]`, the RBC Bellman equation (17.22) has a bounded continuous solution `V`, the only
bounded solution of its reduced form, with `V = V*`; `V` is strictly concave and strictly
increasing in `K` and strictly increasing in `z`. There are policies `π^k` (continuous) and `π^l`
such that, at every `(K, z)`: every feasible `(L, K′)` gives
`u(F(K, L, z) + (1 − δ)K − K′, L) + βE[V(K′, z′) | z] ≤ V(K, z)`, `(π^l, π^k)` attains it, and
it is the **only** pair that does. (The book assumes `u` only jointly concave; strict joint
concavity is what makes `V` strictly concave and `π^l` unique.) From Theorems 16.3–16.7 for the
reduced return `Ũ` (`rbc_assumption_16_2`–`16_6`). -/
theorem proposition_17_4 (hq : finiteChain_IsTransition q) (hchain : assumption_16_6_iii q)
    (h : rbc_Hyp u F δ Kbar Lbar) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ V : brockMirman_SX Kbar × Fin N →ᵇ ℝ,
      stochBellman_ProblemB2 q (rbc_G F δ Kbar Lbar) (rbc_U u F δ Kbar Lbar) β V ∧
      (∀ W : brockMirman_SX Kbar × Fin N → ℝ, (∃ B, ∀ s, |W s| ≤ B) →
        stochBellman_ProblemB2 q (rbc_G F δ Kbar Lbar) (rbc_U u F δ Kbar Lbar) β W → W = V) ∧
      (∀ x z, stochBellman_Vstar q (rbc_G F δ Kbar Lbar) (rbc_U u F δ Kbar Lbar) β x z =
        V (x, z)) ∧
      (∀ z, StrictMono fun x => V (x, z)) ∧ (∀ x, StrictMono fun z => V (x, z)) ∧
      (∀ z, IsStrictConcaveS (brockMirman_SX_convex Kbar) fun x => V (x, z)) ∧
      ∃ polk : brockMirman_SX Kbar × Fin N → brockMirman_SX Kbar, Continuous polk ∧
        ∃ poll : brockMirman_SX Kbar × Fin N → ℝ, ∀ s : brockMirman_SX Kbar × Fin N,
          (∀ L ∈ Icc 0 Lbar, ∀ K' : brockMirman_SX Kbar,
            0 ≤ rbc_C F δ s.2 (s.1.1 0) (K'.1 0) L →
            u (rbc_C F δ s.2 (s.1.1 0) (K'.1 0) L) L +
              β * finiteChain_E q (fun j => V (K', j)) s.2 ≤ V s) ∧
          (poll s ∈ Icc 0 Lbar ∧ 0 ≤ rbc_C F δ s.2 (s.1.1 0) ((polk s).1 0) (poll s) ∧
            V s = u (rbc_C F δ s.2 (s.1.1 0) ((polk s).1 0) (poll s)) (poll s) +
              β * finiteChain_E q (fun j => V (polk s, j)) s.2) ∧
          ∀ L ∈ Icc 0 Lbar, ∀ K' : brockMirman_SX Kbar,
            0 ≤ rbc_C F δ s.2 (s.1.1 0) (K'.1 0) L →
            V s = u (rbc_C F δ s.2 (s.1.1 0) (K'.1 0) L) L +
              β * finiteChain_E q (fun j => V (K', j)) s.2 →
            K' = polk s ∧ L = poll s := by
  have h162 := rbc_assumption_16_2 h
  have : Nonempty (brockMirman_SX Kbar) := ⟨brockMirman_pt h.Kbar_nonneg 0⟩
  obtain ⟨V, hB2, huniq, hstar, -⟩ := theorem_16_3 hq h162 hβ0 hβ1
  have hVb : ∃ B, ∀ s, |V s| ≤ B :=
    ⟨‖V‖, fun s => by rw [← Real.norm_eq_abs]; exact V.norm_coe_le_norm s⟩
  obtain ⟨polk, hπc, hV', -, -⟩ := theorem_16_4 hq h162 hβ0 hβ1 (rbc_assumption_16_3 h)
  have hpol := (hV' V hVb hB2).2
  refine ⟨V, hB2, huniq, hstar,
    fun z => theorem_16_5 hq h162 hβ0 hβ1 (rbc_assumption_16_4 h) hVb hB2 z,
    fun x => theorem_16_7 hq h162 hβ0 hβ1 (rbc_assumption_16_6 h hchain) hVb hB2 x,
    (hV' V hVb hB2).1, polk, hπc, ?_⟩
  have hspec : ∀ s, polk s ∈ rbc_G F δ Kbar Lbar s ∧
      V s = stochBellman_rhs q (rbc_U u F δ Kbar Lbar) β V s (polk s) := fun s => by
    have : polk s ∈ stochBellman_policy q (rbc_G F δ Kbar Lbar) (rbc_U u F δ Kbar Lbar) β V s :=
      by rw [hpol s]; exact mem_singleton _
    exact this
  have hfeas : ∀ s, 0 ≤ rbc_C F δ s.2 (s.1.1 0) ((polk s).1 0) Lbar := fun s =>
    (rbc_G_iff (polk s) s.1 s.2).1 (hspec s).1
  choose poll hpollmem hpolleq hpollmax using fun s =>
    rbc_Ured_spec h s.2 (brockMirman_mem s.1).1 (hfeas s)
  have hle : ∀ s, ∀ L ∈ Icc 0 Lbar, ∀ K' : brockMirman_SX Kbar,
      0 ≤ rbc_C F δ s.2 (s.1.1 0) (K'.1 0) L →
      u (rbc_C F δ s.2 (s.1.1 0) (K'.1 0) L) L ≤ rbc_Ured u F δ Lbar s.2 (s.1.1 0) (K'.1 0) ∧
      K' ∈ rbc_G F δ Kbar Lbar s := by
    intro s L hL K' hC
    have hG : 0 ≤ rbc_C F δ s.2 (s.1.1 0) (K'.1 0) Lbar := by
      have := (h.F_strictMono_L s.2 _ (brockMirman_mem s.1).1).monotoneOn hL
        ⟨h.Lbar_nonneg, le_rfl⟩ hL.2
      unfold rbc_C at hC ⊢; linarith
    exact ⟨(rbc_Ured_spec h s.2 (brockMirman_mem s.1).1 hG).choose_spec.2.2 L ⟨hL, hC⟩,
      (rbc_G_iff K' s.1 s.2).2 hG⟩
  refine ⟨poll, fun s => ⟨fun L hL K' hC => ?_, ⟨(hpollmem s).1, (hpollmem s).2, ?_⟩,
    fun L hL K' hC hVs => ?_⟩⟩
  · obtain ⟨h1, hG⟩ := hle s L hL K' hC
    have := (hB2 s).1 ⟨K', hG, rfl⟩
    change rbc_Ured u F δ Lbar s.2 (s.1.1 0) (K'.1 0) +
      β * finiteChain_E q (fun j => V (K', j)) s.2 ≤ V s at this
    linarith
  · have := (hspec s).2
    change V s = rbc_Ured u F δ Lbar s.2 (s.1.1 0) ((polk s).1 0) +
      β * finiteChain_E q (fun j => V (polk s, j)) s.2 at this
    rw [this, hpolleq s]
    rfl
  · obtain ⟨h1, hG⟩ := hle s L hL K' hC
    have hup := (hB2 s).1 ⟨K', hG, rfl⟩
    change rbc_Ured u F δ Lbar s.2 (s.1.1 0) (K'.1 0) +
      β * finiteChain_E q (fun j => V (K', j)) s.2 ≤ V s at hup
    have hmem : K' ∈ stochBellman_policy q (rbc_G F δ Kbar Lbar) (rbc_U u F δ Kbar Lbar) β V s :=
      ⟨hG, by
        change V s = rbc_Ured u F δ Lbar s.2 (s.1.1 0) (K'.1 0) +
          β * finiteChain_E q (fun j => V (K', j)) s.2
        linarith⟩
    rw [hpol s, mem_singleton_iff] at hmem
    subst hmem
    refine ⟨rfl, ?_⟩
    have hφ : rbc_phi u F δ s.2 (s.1.1 0) ((polk s).1 0) L =
        rbc_phi u F δ s.2 (s.1.1 0) ((polk s).1 0) (poll s) := by
      rw [← hpolleq s]
      change u _ L = _
      linarith
    exact rbc_labour_unique' h s.2 (brockMirman_mem s.1).1 (hpollmem s) ⟨hL, hC⟩
      (fun L' hL' => hpolleq s ▸ hpollmax s L' hL') hφ

/-- **Acemoglu, Proposition 17.4, MS p. 660: differentiability in `K`.** Let `V` solve (17.22)
(reduced form), strictly concave in `K`, with capital policy `π^k`, and let `L₀` be optimal hours at
`(k₀, π^k(k₀, z))`, `k₀ ∈ (0, K̄)`, with positive consumption `c₀`. If `u(·, L₀)` has derivative
`u_c` at `c₀` and `F(·, L₀, z)` has derivative `F_K` at `k₀`, then `V(·, z)` is differentiable at
`k₀` with `V_K = u_c(F_K + 1 − δ)` (Benveniste–Scheinkman, `brockMirman_envelope`'s argument). -/
theorem proposition_17_4_deriv (h : rbc_Hyp u F δ Kbar Lbar)
    {V : brockMirman_SX Kbar × Fin N → ℝ}
    (hV : stochBellman_ProblemB2 q (rbc_G F δ Kbar Lbar) (rbc_U u F δ Kbar Lbar) β V)
    {z : Fin N} (hconc : IsStrictConcaveS (brockMirman_SX_convex Kbar) fun x => V (x, z))
    {polk : brockMirman_SX Kbar × Fin N → brockMirman_SX Kbar}
    (hpol : ∀ s, stochBellman_policy q (rbc_G F δ Kbar Lbar) (rbc_U u F δ Kbar Lbar) β V s =
      {polk s}) {k₀ L₀ : ℝ} (hk0 : 0 < k₀) (hk1 : k₀ < Kbar) (hL₀ : L₀ ∈ Icc 0 Lbar)
    (hopt : rbc_Ured u F δ Lbar z k₀ ((polk (brockMirman_pt h.Kbar_nonneg k₀, z)).1 0) =
      rbc_phi u F δ z k₀ ((polk (brockMirman_pt h.Kbar_nonneg k₀, z)).1 0) L₀)
    (hc : 0 < rbc_C F δ z k₀ ((polk (brockMirman_pt h.Kbar_nonneg k₀, z)).1 0) L₀)
    {uc fK : ℝ} (hu : HasDerivAt (fun c => u c L₀) uc
      (rbc_C F δ z k₀ ((polk (brockMirman_pt h.Kbar_nonneg k₀, z)).1 0) L₀))
    (hF : HasDerivAt (fun k => F z k L₀) fK k₀) :
    HasDerivAt (fun k => V (brockMirman_pt h.Kbar_nonneg k, z)) (uc * (fK + (1 - δ))) k₀ := by
  have hk := h.Kbar_nonneg
  set y₀ := polk (brockMirman_pt hk k₀, z)
  set w := β * finiteChain_E q (fun j => V (y₀, j)) z
  have hI : Icc 0 Kbar ∈ 𝓝 k₀ := Icc_mem_nhds hk0 hk1
  have hk₀I : k₀ ∈ Icc 0 Kbar := ⟨hk0.le, hk1.le⟩
  have hspec : V (brockMirman_pt hk k₀, z) = rbc_Ured u F δ Lbar z k₀ (y₀.1 0) + w := by
    have : y₀ ∈ stochBellman_policy q (rbc_G F δ Kbar Lbar) (rbc_U u F δ Kbar Lbar) β V
        (brockMirman_pt hk k₀, z) := by rw [hpol]; exact mem_singleton _
    have h2 := this.2
    change _ = rbc_Ured u F δ Lbar z ((brockMirman_pt hk k₀).1 0) (y₀.1 0) + w at h2
    rwa [brockMirman_pt_apply hk hk₀I] at h2
  have hFc : ContinuousAt (fun k => F z k L₀) k₀ :=
    ((h.F_cont z).comp (continuousOn_id.prodMk continuousOn_const)
      fun k hk' => ⟨hk', hL₀⟩).continuousAt (Ici_mem_nhds hk0)
  have hCc : ContinuousAt (fun k => rbc_C F δ z k (y₀.1 0) L₀) k₀ :=
    (hFc.add (continuousAt_const.mul continuousAt_id)).sub continuousAt_const
  have hev : ∀ᶠ k in 𝓝 k₀, 0 < rbc_C F δ z k (y₀.1 0) L₀ := hCc.eventually (lt_mem_nhds hc)
  have hC1 : HasDerivAt (fun k => F z k L₀ + (1 - δ) * k) (fK + (1 - δ) * 1) k₀ :=
    hF.add ((hasDerivAt_id' k₀).const_mul (1 - δ))
  have hC : HasDerivAt (fun k => rbc_C F δ z k (y₀.1 0) L₀) (fK + (1 - δ)) k₀ := by
    have := hC1.sub_const (y₀.1 0)
    rw [mul_one] at this
    exact this
  have hL : HasDerivAt (fun k => u (rbc_C F δ z k (y₀.1 0) L₀) L₀ + w) (uc * (fK + (1 - δ))) k₀ :=
    (HasDerivAt.comp (h₂ := fun c => u c L₀) k₀ hu hC).add_const w
  refine (theorem_4_10 (brockMirman_slice_strictConcave hk hconc).concaveOn hI hL.hasFDerivAt
    ?_ ?_).hasDerivAt.congr_deriv (by simp)
  · rw [hspec, hopt]
    rfl
  · filter_upwards [hev, hI] with k hk' hkI
    have hG : 0 ≤ rbc_C F δ z k (y₀.1 0) Lbar := by
      have := (h.F_strictMono_L z k hkI.1).monotoneOn hL₀ ⟨h.Lbar_nonneg, le_rfl⟩ hL₀.2
      unfold rbc_C at hk' ⊢; linarith
    have hmem : y₀ ∈ rbc_G F δ Kbar Lbar (brockMirman_pt hk k, z) := by
      rw [rbc_G_iff, brockMirman_pt_apply hk hkI]; exact hG
    have hle := (hV (brockMirman_pt hk k, z)).1 ⟨y₀, hmem, rfl⟩
    change rbc_Ured u F δ Lbar z ((brockMirman_pt hk k).1 0) (y₀.1 0) + w ≤ _ at hle
    rw [brockMirman_pt_apply hk hkI] at hle
    have := (rbc_Ured_spec h z hkI.1 hG).choose_spec.2.2 L₀ ⟨hL₀, hk'.le⟩
    change u (rbc_C F δ z k (y₀.1 0) L₀) L₀ + w ≤ _
    unfold rbc_phi at this
    linarith

/-- **Acemoglu, Exercise 17.17, MS p. 693:** prove Proposition 17.4 (`proposition_17_4`, with the
corrected hypothesis that `u` is strictly jointly concave). -/
theorem exercise_17_17 (hq : finiteChain_IsTransition q) (hchain : assumption_16_6_iii q)
    (h : rbc_Hyp u F δ Kbar Lbar) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ V : brockMirman_SX Kbar × Fin N →ᵇ ℝ,
      stochBellman_ProblemB2 q (rbc_G F δ Kbar Lbar) (rbc_U u F δ Kbar Lbar) β V ∧
      (∀ z, StrictMono fun x => V (x, z)) ∧ (∀ x, StrictMono fun z => V (x, z)) ∧
      (∀ z, IsStrictConcaveS (brockMirman_SX_convex Kbar) fun x => V (x, z)) := by
  obtain ⟨V, hB2, -, -, h1, h2, h3, -⟩ := proposition_17_4 hq hchain h hβ0 hβ1
  exact ⟨V, hB2, h1, h2, h3⟩

end Proposition174

section Instance

/-- **Non-vacuity of `rbc_Hyp`.** `u(C, L) = √C − L²`, `F(K, L, z_j) = √K + L + j` (`j = 0, 1`),
`δ = 1`, `K̄ = 9`, `L̄ = 1`. -/
theorem rbc_Hyp_instance :
    rbc_Hyp (fun C L => Real.sqrt C - L ^ 2) (fun (j : Fin 2) K L => Real.sqrt K + L + (j : ℕ))
      1 9 1 := by
  have hsm : StrictMonoOn Real.sqrt (Ici 0) := fun a ha b _ hab =>
    Real.sqrt_lt_sqrt (mem_Ici.1 ha) hab
  have hsc := Real.strictConcaveOn_sqrt
  exact
    { delta_nonneg := zero_le_one
      delta_le_one := le_rfl
      Kbar_nonneg := by norm_num
      Lbar_nonneg := zero_le_one
      u_cont := ((Real.continuous_sqrt.comp continuous_fst).sub
        (continuous_snd.pow 2)).continuousOn
      u_strictMono := fun L _ a ha b hb hab => by
        change Real.sqrt a - L ^ 2 < Real.sqrt b - L ^ 2
        linarith [hsm ha hb hab]
      u_strictConcave := ⟨(convex_Ici 0).prod (convex_Icc 0 1),
        fun p hp p' hp' hne a b ha hb hab => by
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
          have hs := hsc.concaveOn.2 hp.1 hp'.1 ha.le hb.le hab
          simp only [smul_eq_mul] at hs
          have hq : a * p.2 ^ 2 + b * p'.2 ^ 2 - (a * p.2 + b * p'.2) ^ 2 =
              a * b * (p.2 - p'.2) ^ 2 := by
            have : b = 1 - a := by linarith
            subst this; ring
          by_cases h1 : p.1 = p'.1
          · have h2 : p.2 ≠ p'.2 := fun e => hne (Prod.ext h1 e)
            have := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.2 h2))
            nlinarith
          · have hs' := hsc.2 hp.1 hp'.1 h1 ha hb hab
            simp only [smul_eq_mul] at hs'
            have := mul_nonneg (mul_pos ha hb).le (sq_nonneg (p.2 - p'.2))
            nlinarith⟩
      F_cont := fun _ => (((Real.continuous_sqrt.comp continuous_fst).add continuous_snd).add
        continuous_const).continuousOn
      F_concave := fun _ => ⟨(convex_Ici 0).prod (convex_Icc 0 1),
        fun p hp p' hp' a b ha hb hab => by
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
          have hs := hsc.concaveOn.2 hp.1 hp'.1 ha hb hab
          simp only [smul_eq_mul] at hs
          have : b = 1 - a := by linarith
          subst this
          nlinarith⟩
      F_strictConcave_K := fun j L _ =>
        (hsc.add_concaveOn (concaveOn_const _ (convex_Ici 0)) :
          StrictConcaveOn ℝ (Ici 0) fun K => Real.sqrt K + (L + (j : ℕ))).congr
            (fun K _ => by simp only [Pi.add_apply]; ring)
      F_strictMono_K := fun j L _ a ha b hb hab => by
        change Real.sqrt a + L + _ < Real.sqrt b + L + _
        linarith [hsm ha hb hab]
      F_strictMono_L := fun j K _ a _ b _ hab => by
        change Real.sqrt K + a + _ < Real.sqrt K + b + _
        linarith
      F_nonneg := fun j L hL => by
        rw [Real.sqrt_zero]
        have := hL.1
        positivity
      F_strictMono_z := fun K L _ _ a b hab => by
        change Real.sqrt K + L + _ < Real.sqrt K + L + _
        have : ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ) := Nat.cast_lt.2 hab
        linarith
      Kbar_max := fun j K _ hK9 => by
        have h3 : Real.sqrt K ≤ 3 := by
          rw [show (3 : ℝ) = Real.sqrt 9 by
            rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt hK9
        have hj : ((j : ℕ) : ℝ) ≤ 1 := by
          have := j.2; exact_mod_cast Nat.lt_succ_iff.1 this
        linarith }

end Instance

end Acemoglu.StochasticGrowth
