/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluTradeAndGrowth.ArmingtonStability

/-! # Global stability of the Acemoglu–Ventura world economy for every `J` (Acemoglu, §19.4)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 19, Proposition 19.10 (stability
part, MS pp. 777–778), Exercise 19.14 (MS p. 803), Proposition 19.12 (stability part, MS
p. 782) and Exercise 19.18 (MS p. 803), for any number `J ≥ 1` of countries. The module
`ArmingtonStability` proves these for `J = 2`; here the argument is a max/min consensus
argument on the growth rates `g_j = r_j^τ/ζ_j − ρ_j`.

* `armington_consensus_max_rate` (pointwise algebra): if `e_i x_i = L − g_i` with
  `0 < e_lo ≤ e_i ≤ ε` and `Σ s_i x_i = 0` (`s_i > 0`, `Σ s_i = 1`), then at a country with
  the highest growth rate `x_j ≤ −(e_lo/ε²) s_k (g_j − g_k)` for every `k`.
* `armington_max_barrier`: a finite family whose leaders satisfy `ġ_j ≤ −κ(g_j − g*)`, with
  some member at or above `g*`, obeys `max_j g_j(t) ≤ g* + C e^{−κ(t−a)/2}` (comparison with
  a barrier, `image_le_of_liminf_slope_right_lt_deriv_boundary'`).
* `armington_growth_bracket`: along any path with `Σ μ_j r_j^{1−ε} = 1` some growth rate is
  `≤ g*` and some is `≥ g*` (the `J`-country form of `armington_two_bracket`).
* `armington_consensus_convergence`: from the identities of the model (rate `x_j = ṙ_j/r_j`,
  elasticities `e_j ∈ [e_lo, ε]`) every growth rate tends to `g*`: the leader's share
  partner `k` (a country at or below `g*`) has share at least `s_k*`, which bounds the leader's
  decline from below; this gives the upper barrier and hence a uniform upper bound on all
  rates, which bounds every share from below and gives the lower barrier.
* AK model: `armington_global_stability` proves `armingtonGlobalStability J` for every
  `J ≥ 1` (`proposition_19_10_stability`, `exercise_19_14`).
* General model: `armington_general_global_stability` proves
  `armingtonGeneralGlobalStability J` for every `J ≥ 1` (`proposition_19_12_stability`,
  `exercise_19_18_stability`).
-/

namespace Acemoglu.TradeAndGrowth

open Filter Topology Set Real

section ArmingtonGlobalStability

/-- The pointwise algebra of the consensus argument: with `e_i x_i = L − g_i`,
`0 < e_lo ≤ e_i ≤ ε`, `Σ s_i x_i = 0`, `s_i > 0`, `Σ s_i = 1`, at a country `j` with the
highest `g`, `x_j ≤ 0` and `x_j ≤ −(e_lo/ε²) s_k (g_j − g_k)` for every `k`. -/
theorem armington_consensus_max_rate {J : ℕ} {s e x g : Fin J → ℝ} {L elo ε : ℝ}
    (hs : ∀ i, 0 < s i) (hsum : ∑ i, s i = 1) (helo : 0 < elo)
    (he : ∀ i, elo ≤ e i ∧ e i ≤ ε) (hB : ∀ i, e i * x i = L - g i)
    (hA : ∑ i, s i * x i = 0) {j : Fin J} (hj : ∀ i, g i ≤ g j) (k : Fin J) :
    x j ≤ 0 ∧ x j ≤ -(elo / ε ^ 2 * s k * (g j - g k)) := by
  have hepos : ∀ i, 0 < e i := fun i => helo.trans_le (he i).1
  have hε : 0 < ε := (hepos j).trans_le (he j).2
  have hx : ∀ i, x i = (L - g i) / e i := fun i => by
    rw [eq_div_iff (hepos i).ne']; linarith [hB i]
  have hq : ∀ i, s i * x i = s i / e i * (g j - g i) - s i / e i * (g j - L) := fun i => by
    rw [hx i]; ring
  rw [Finset.sum_congr rfl (fun i _ => hq i), Finset.sum_sub_distrib, ← Finset.sum_mul] at hA
  set Q := ∑ i, s i / e i with hQdef
  set T := ∑ i, s i / e i * (g j - g i) with hTdef
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ =>
    mul_nonneg (div_pos (hs i) (hepos i)).le (sub_nonneg.2 (hj i))
  have hTk : s k / e k * (g j - g k) ≤ T :=
    Finset.single_le_sum (f := fun i => s i / e i * (g j - g i))
      (fun i _ => mul_nonneg (div_pos (hs i) (hepos i)).le (sub_nonneg.2 (hj i)))
      (Finset.mem_univ k)
  have hQ : Q ≤ 1 / elo := by
    calc Q ≤ ∑ i, s i / elo :=
          Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_left (hs i).le helo (he i).1
      _ = 1 / elo := by rw [← Finset.sum_div, hsum]
  have hQpos : 0 < Q :=
    Finset.sum_pos (fun i _ => div_pos (hs i) (hepos i)) ⟨j, Finset.mem_univ _⟩
  have hTQ : T = Q * (g j - L) := by linarith
  have hD : 0 ≤ g j - L := by
    by_contra h
    push Not at h
    nlinarith
  have hk : s k / ε * (g j - g k) ≤ s k / e k * (g j - g k) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (hs k).le (hepos k) (he k).2)
      (sub_nonneg.2 (hj k))
  have hDl : s k / ε * (g j - g k) ≤ (g j - L) / elo := by
    calc s k / ε * (g j - g k) ≤ T := hk.trans hTk
      _ = Q * (g j - L) := hTQ
      _ ≤ 1 / elo * (g j - L) := mul_le_mul_of_nonneg_right hQ hD
      _ = (g j - L) / elo := by ring
  have hD2 : elo * (s k / ε * (g j - g k)) ≤ g j - L := by
    rw [le_div_iff₀ helo] at hDl; linarith
  have hxj : x j = -((g j - L) / e j) := by rw [hx j]; ring
  have hxle : (g j - L) / ε ≤ (g j - L) / e j :=
    div_le_div_of_nonneg_left hD (hepos j) (he j).2
  refine ⟨by rw [hxj]; exact neg_nonpos.2 (div_nonneg hD (hepos j).le), ?_⟩
  rw [hxj, neg_le_neg_iff]
  refine le_trans ?_ hxle
  rw [le_div_iff₀ hε]
  calc elo / ε ^ 2 * s k * (g j - g k) * ε = elo * (s k / ε * (g j - g k)) := by
        field_simp
    _ ≤ g j - L := hD2

/-- The barrier argument: if every member of a finite family that attains the maximum at `t`
satisfies `ġ_j(t) ≤ −κ(g_j(t) − g*)` (`κ > 0`), and some member is at or above `g*` at the
start `a`, then `g_j(t) ≤ g* + C e^{−κ(t−a)/2}` for all `j` and `t ≥ a`, with `C > 0`. -/
theorem armington_max_barrier {J : ℕ} (hJ : 0 < J) {g g' : Fin J → ℝ → ℝ} {gs κ a : ℝ}
    (hκ : 0 < κ) (hd : ∀ j t, a ≤ t → HasDerivAt (g j) (g' j t) t)
    (hmax : ∀ j t, a ≤ t → (∀ i, g i t ≤ g j t) → g' j t ≤ -(κ * (g j t - gs)))
    (hbr : ∃ k, gs ≤ g k a) :
    ∃ C, 0 < C ∧ ∀ j t, a ≤ t → g j t ≤ gs + C * Real.exp (-(κ / 2) * (t - a)) := by
  have hne : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
  set M : ℝ → ℝ := fun t => Finset.univ.sup' hne (fun i => g i t) with hM
  have hgM : ∀ i t, g i t ≤ M t := fun i t =>
    Finset.le_sup' (fun i => g i t) (Finset.mem_univ i)
  obtain ⟨k, hk⟩ := hbr
  set C := M a - gs + 1 with hC
  have hCpos : 0 < C := by linarith [hgM k a]
  refine ⟨C, hCpos, fun j t ht => (hgM j t).trans ?_⟩
  set B : ℝ → ℝ := fun u => gs + C * Real.exp (-(κ / 2) * (u - a)) with hB
  have hBd : ∀ u, HasDerivAt B (-(κ / 2) * (B u - gs)) u := by
    intro u
    have h1 : HasDerivAt (fun u => -(κ / 2) * (u - a)) (-(κ / 2)) u := by
      simpa using ((hasDerivAt_id u).sub_const a).const_mul (-(κ / 2))
    have := (h1.exp.const_mul C).const_add gs
    refine this.congr_deriv ?_
    simp only [hB]
    ring
  have hMc : ContinuousOn M (Icc a t) := fun u hu =>
    (ContinuousAt.finset_sup'_apply hne fun i _ => (hd i u hu.1).continuousAt).continuousWithinAt
  refine image_le_of_liminf_slope_right_lt_deriv_boundary' (f' := fun u => -(κ * (M u - gs)))
    hMc ?_ ?_ (fun u _ => (hBd u).continuousAt.continuousWithinAt)
    (fun u _ => (hBd u).hasDerivWithinAt) ?_ (right_mem_Icc.2 ht)
  · intro x hx q hq
    refine Eventually.frequently ?_
    have hxa : a ≤ x := hx.1
    have hall : ∀ i, ∀ᶠ z in 𝓝[>] x, g i z < M x + q * (z - x) := by
      intro i
      rcases (hgM i x).lt_or_eq with hlt | heq
      · have hc : ContinuousAt (fun z => g i z - q * (z - x)) x :=
          (hd i x hxa).continuousAt.sub
            (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
        have hev : ∀ᶠ z in 𝓝 x, g i z - q * (z - x) < M x :=
          hc.eventually_lt continuousAt_const (by simpa using hlt)
        filter_upwards [nhdsWithin_le_nhds hev] with z hz
        linarith
      · have hact : ∀ l, g l x ≤ g i x := fun l => heq ▸ hgM l x
        have hlt : g' i x < q := (hmax i x hxa hact).trans_lt (by rw [heq]; exact hq)
        have hs := ((hd i x hxa).hasDerivWithinAt (s := Ioi x)).limsup_slope_le'
          (lt_irrefl x) hlt
        filter_upwards [hs, self_mem_nhdsWithin] with z hz hzx
        rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hzx)] at hz
        linarith
    filter_upwards [Filter.eventually_all.2 hall, self_mem_nhdsWithin] with z hz hzx
    have hMz : M z < M x + q * (z - x) := (Finset.sup'_lt_iff hne).2 fun i _ => hz i
    rw [slope_def_field, div_lt_iff₀ (sub_pos.2 (show x < z from hzx))]
    linarith
  · simp only [hB, sub_self, mul_zero, Real.exp_zero, mul_one, hC]
    linarith
  · intro x _ hMB
    have hpos : 0 < B x - gs := by
      have e : B x - gs = C * Real.exp (-(κ / 2) * (x - a)) := by simp only [hB]; ring
      rw [e]
      exact mul_pos hCpos (Real.exp_pos _)
    change -(κ * (M x - gs)) < -(κ / 2) * (B x - gs)
    rw [hMB]
    nlinarith

/-- Acemoglu, Proof of Proposition 19.10, MS p. 778 (the bracket, `J` countries): if `g`
solves (19.37) and the shares `μ_j r_j^{1−ε}` sum to one, some country grows at most at `g`
and some at least at `g` (`g_j = r_j^τ/ζ_j − ρ_j`; the share of each country falls in its
growth rate). -/
theorem armington_growth_bracket {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε g : ℝ} {r : Fin J → ℝ}
    (hJ : 0 < J) (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hε : 1 < ε)
    (hg : ∀ j, 0 < ρ j + g) (hF : armingtonF μ ζ ρ τ ε g = 1) (hr : ∀ j, 0 < r j)
    (hn : ∑ j, μ j * r j ^ (1 - ε) = 1) :
    (∃ k, armingtonAKGrowth ζ ρ τ k (r k) ≤ g) ∧ ∃ k, g ≤ armingtonAKGrowth ζ ρ τ k (r k) := by
  have hne : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
  have he : (1 - ε) / τ < 0 := div_neg_of_neg_of_pos (by linarith) hτ
  have h38 := fun k => equation_19_38 (ε := ε) (hζ k) hτ (hr k)
    (show r k ^ τ / ζ k - ρ k = armingtonAKGrowth ζ ρ τ k (r k) from rfl)
  unfold armingtonF at hF
  constructor
  · by_contra h
    push Not at h
    have : ∑ j, μ j * r j ^ (1 - ε) < ∑ j, μ j * (ζ j * (ρ j + g)) ^ ((1 - ε) / τ) := by
      refine Finset.sum_lt_sum_of_nonempty hne fun k _ => ?_
      rw [(h38 k).2.2]
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg (mul_pos (hζ k) (hg k))
        (mul_lt_mul_of_pos_left (by linarith [h k]) (hζ k)) he) (hμ k)
    linarith
  · by_contra h
    push Not at h
    have : ∑ j, μ j * (ζ j * (ρ j + g)) ^ ((1 - ε) / τ) < ∑ j, μ j * r j ^ (1 - ε) := by
      refine Finset.sum_lt_sum_of_nonempty hne fun k _ => ?_
      rw [(h38 k).2.2]
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg (mul_pos (hζ k) (h38 k).1)
        (mul_lt_mul_of_pos_left (by linarith [h k]) (hζ k)) he) (hμ k)
    linarith

/-- A country growing at most at `G` has income share at least `μ [ζ(ρ + G)]^{(1−ε)/τ}`:
`r^τ/ζ − ρ ≤ G` gives `μ r^{1−ε} ≥ μ [ζ(ρ+G)]^{(1−ε)/τ}` (`ε > 1`). -/
theorem armington_share_lower {μ ζ ρ τ ε G r : ℝ} (hμ : 0 < μ) (hζ : 0 < ζ) (hτ : 0 < τ)
    (hε : 1 < ε) (hr : 0 < r) (hle : r ^ τ / ζ - ρ ≤ G) :
    μ * (ζ * (ρ + G)) ^ ((1 - ε) / τ) ≤ μ * r ^ (1 - ε) := by
  have he : (1 - ε) / τ < 0 := div_neg_of_neg_of_pos (by linarith) hτ
  have h38 := equation_19_38 (ε := ε) hζ hτ hr (rfl : r ^ τ / ζ - ρ = r ^ τ / ζ - ρ)
  rw [h38.2.2]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (mul_pos hζ h38.1)
    (mul_le_mul_of_nonneg_left (by linarith) hζ.le) he.le) hμ.le

/-- A rental rate whose AK growth rate `r_j^τ/ζ_j − ρ_j` tends to `g` (with `ρ_j + g > 0`)
tends to the steady-state rate (19.38). -/
theorem armington_rate_tendsto_of_growth {J : ℕ} {ζ ρ : Fin J → ℝ} {τ g : ℝ} {j : Fin J}
    {r : ℝ → ℝ} (hζ : 0 < ζ j) (hτ : 0 < τ) (hg : 0 < ρ j + g) (hr : ∀ t, 0 ≤ t → 0 < r t)
    (hgj : Tendsto (fun t => armingtonAKGrowth ζ ρ τ j (r t)) atTop (𝓝 g)) :
    Tendsto r atTop (𝓝 (armingtonSteadyRate ζ ρ τ g j)) := by
  have hcont : ContinuousAt (fun x => (ζ j * (ρ j + x)) ^ (1 / τ)) g :=
    (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).rpow_const
      (Or.inl (mul_pos hζ hg).ne')
  refine (hcont.tendsto.comp hgj).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact ((equation_19_38 (ε := 0) hζ hτ (hr t ht) rfl).2.1).symm

/-- The consensus argument (Propositions 19.10 and 19.12, any `J`): suppose that along a path
with positive rental rates and shares `s_j = μ_j r_j^{1−ε}` summing to one, the growth rates
`g_j = r_j^τ/ζ_j − ρ_j` have derivative `τ (r_j^τ/ζ_j) x_j`, where `e_j x_j = L − g_j` with
`e_j ∈ [e_lo, ε]`, `e_lo > 0`, and `Σ s_j x_j = 0` (all for `t ≥ 1`). Then every `g_j` tends
to the root `g*` of (19.37). The leader's rate falls at least at `κ(g_max − g*)`, giving an
exponential upper barrier; the resulting bound on all rates bounds every share from below and
gives the lower barrier. -/
theorem armington_consensus_convergence {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε g elo : ℝ}
    (hJ : 0 < J) (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hε : 1 < ε)
    (hg : ∀ j, 0 < ρ j + g) (hF : armingtonF μ ζ ρ τ ε g = 1) (helo : 0 < elo)
    {r x e : Fin J → ℝ → ℝ} {L : ℝ → ℝ} (hr : ∀ j t, 1 ≤ t → 0 < r j t)
    (hn : ∀ t, 1 ≤ t → ∑ j, μ j * r j t ^ (1 - ε) = 1)
    (hd : ∀ j t, 1 ≤ t → HasDerivAt (fun u => armingtonAKGrowth ζ ρ τ j (r j u))
      (τ * (r j t ^ τ / ζ j) * x j t) t)
    (he : ∀ j t, 1 ≤ t → elo ≤ e j t ∧ e j t ≤ ε)
    (hB : ∀ j t, 1 ≤ t → e j t * x j t = L t - armingtonAKGrowth ζ ρ τ j (r j t))
    (hA : ∀ t, 1 ≤ t → ∑ j, μ j * r j t ^ (1 - ε) * x j t = 0) :
    ∀ j, Tendsto (fun t => armingtonAKGrowth ζ ρ τ j (r j t)) atTop (𝓝 g) := by
  set G : Fin J → ℝ → ℝ := fun j t => armingtonAKGrowth ζ ρ τ j (r j t) with hGdef
  set A : Fin J → ℝ → ℝ := fun j t => τ * (r j t ^ τ / ζ j) with hAdef
  set s : Fin J → ℝ → ℝ := fun j t => μ j * r j t ^ (1 - ε) with hsdef
  have hne : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
  have hεpos : 0 < ε := by linarith
  have hspos : ∀ j t, 1 ≤ t → 0 < s j t := fun j t ht =>
    mul_pos (hμ j) (Real.rpow_pos_of_pos (hr j t ht) _)
  have hsum : ∀ t, 1 ≤ t → ∑ j, s j t = 1 := hn
  have hsle : ∀ j t, 1 ≤ t → s j t ≤ 1 := fun j t ht => by
    rw [← hsum t ht]
    exact Finset.single_le_sum (f := fun i => s i t) (fun i _ => (hspos i t ht).le)
      (Finset.mem_univ j)
  -- the lower bound on the coefficient `τ r_j^τ/ζ_j`
  set cf : Fin J → ℝ := fun j => τ * (μ j ^ (τ / (ε - 1)) / ζ j) with hcf
  set c := Finset.univ.inf' hne cf with hcdef
  have hcpos : 0 < c := (Finset.lt_inf'_iff hne).2 fun j _ => by
    have := hμ j; have := hζ j; simp only [hcf]; positivity
  have hcoef : ∀ j t, 1 ≤ t → c ≤ A j t := fun j t ht =>
    (Finset.inf'_le cf (Finset.mem_univ j)).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (armington_rpow_tau_lower (hμ j) (hr j t ht) hε hτ.le
        (hsle j t ht)) (hζ j).le) hτ.le)
  have hbr : ∀ t, 1 ≤ t → (∃ k, G k t ≤ g) ∧ ∃ k, g ≤ G k t := fun t ht =>
    armington_growth_bracket hJ hμ hζ hτ hε hg hF (fun j => hr j t ht) (hn t ht)
  -- shares of countries growing at most at a level `U` are bounded below
  have hshare : ∀ U, (∀ j, 0 < ρ j + U) → ∃ σ, 0 < σ ∧
      ∀ k t, 1 ≤ t → G k t ≤ U → σ ≤ s k t := by
    intro U hU
    set sf : Fin J → ℝ := fun k => μ k * (ζ k * (ρ k + U)) ^ ((1 - ε) / τ) with hsf
    refine ⟨Finset.univ.inf' hne sf, (Finset.lt_inf'_iff hne).2 fun k _ => ?_,
      fun k t ht hk => (Finset.inf'_le sf (Finset.mem_univ k)).trans ?_⟩
    · have := hμ k
      have := Real.rpow_pos_of_pos (mul_pos (hζ k) (hU k)) ((1 - ε) / τ)
      positivity
    · exact armington_share_lower (hμ k) (hζ k) hτ hε (hr k t ht) hk
  have hratio : 0 < elo / ε ^ 2 := by positivity
  -- stage 1: the upper barrier
  obtain ⟨σ, hσ, hσs⟩ := hshare g hg
  set κ := c * (elo / ε ^ 2) * σ with hκ
  have hκpos : 0 < κ := by positivity
  obtain ⟨C1, hC1, hup⟩ := armington_max_barrier (g := G) (gs := g) (a := 1) hJ hκpos hd
    (fun j t ht hj => by
      obtain ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩ := hbr t ht
      obtain ⟨hx0, hxk⟩ := armington_consensus_max_rate (fun i => hspos i t ht) (hsum t ht) helo
        (fun i => he i t ht) (fun i => hB i t ht) (hA t ht) hj k
      have hgj : g ≤ G j t := hk'.trans (hj k')
      have hsk := hσs k t ht hk
      have h1 : elo / ε ^ 2 * σ * (G j t - g) ≤ elo / ε ^ 2 * s k t * (G j t - G k t) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsk hratio.le) (by linarith)
          (by linarith) (mul_pos hratio (hspos k t ht)).le
      have h2 : A j t * x j t ≤ c * x j t := mul_le_mul_of_nonpos_right (hcoef j t ht) hx0
      have h3 : c * x j t ≤ c * -(elo / ε ^ 2 * σ * (G j t - g)) :=
        mul_le_mul_of_nonneg_left (by linarith) hcpos.le
      change A j t * x j t ≤ -(κ * (G j t - g))
      calc A j t * x j t ≤ c * -(elo / ε ^ 2 * σ * (G j t - g)) := h2.trans h3
        _ = -(κ * (G j t - g)) := by rw [hκ]; ring)
    ((hbr 1 le_rfl).2)
  -- stage 2: the lower barrier
  have hU : ∀ j, 0 < ρ j + (g + C1) := fun j => by linarith [hg j]
  obtain ⟨σ', hσ', hσs'⟩ := hshare (g + C1) hU
  have hGU : ∀ k t, 1 ≤ t → G k t ≤ g + C1 := fun k t ht => by
    have := hup k t ht
    have : Real.exp (-(κ / 2) * (t - 1)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ t - 1 := by linarith
      nlinarith)
    nlinarith
  set κ' := c * (elo / ε ^ 2) * σ' with hκ'
  have hκ'pos : 0 < κ' := by positivity
  obtain ⟨C2, -, hlo⟩ := armington_max_barrier (g := fun j t => -G j t)
    (g' := fun j t => -(A j t * x j t)) (gs := -g) (a := 1) hJ hκ'pos
    (fun j t ht => (hd j t ht).neg)
    (fun j t ht hj => by
      have hj' : ∀ i, G j t ≤ G i t := fun i => by linarith [hj i]
      obtain ⟨⟨k', hk'⟩, ⟨k, hk⟩⟩ := hbr t ht
      obtain ⟨hx0, hxk⟩ := armington_consensus_max_rate (x := fun i => -x i t)
        (g := fun i => -G i t) (L := -L t) (fun i => hspos i t ht) (hsum t ht) helo
        (fun i => he i t ht) (fun i => by rw [mul_neg, hB i t ht]; ring)
        (by rw [← neg_eq_zero, ← hA t ht, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring) hj k
      have hgj : G j t ≤ g := (hj' k').trans hk'
      have hsk := hσs' k t ht (hGU k t ht)
      have h1 : elo / ε ^ 2 * σ' * (g - G j t) ≤ elo / ε ^ 2 * s k t * (G k t - G j t) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsk hratio.le) (by linarith)
          (by linarith) (mul_pos hratio (hspos k t ht)).le
      have h2 : c * x j t ≤ A j t * x j t :=
        mul_le_mul_of_nonneg_right (hcoef j t ht) (by linarith)
      have h3 : c * (elo / ε ^ 2 * σ' * (g - G j t)) ≤ c * x j t :=
        mul_le_mul_of_nonneg_left (by linarith) hcpos.le
      change -(A j t * x j t) ≤ -(κ' * (-G j t - -g))
      have : κ' * (-G j t - -g) = c * (elo / ε ^ 2 * σ' * (g - G j t)) := by rw [hκ']; ring
      rw [this]
      linarith)
    (by obtain ⟨k, hk⟩ := (hbr 1 le_rfl).1; exact ⟨k, show -g ≤ -G k 1 by linarith⟩)
  -- squeeze
  intro j
  have hE : ∀ (C k : ℝ), 0 < k →
      Tendsto (fun t : ℝ => C * Real.exp (-(k / 2) * (t - 1))) atTop (𝓝 0) := by
    intro C k hk
    have h0 : Tendsto (fun t : ℝ => t - 1) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1) tendsto_id
    have h1 : Tendsto (fun t : ℝ => -(k / 2) * (t - 1)) atTop atBot :=
      h0.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
  have hupper := (hE C1 κ hκpos).const_add g
  have hlower := (hE C2 κ' hκ'pos).const_sub g
  rw [add_zero] at hupper
  rw [sub_zero] at hlower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have := hlo j t ht
    linarith
  · filter_upwards [eventually_ge_atTop 1] with t ht
    exact hup j t ht

/-- Acemoglu, Proposition 19.10 (global stability) and Exercise 19.14, MS pp. 777–778, 803,
for every number `J ≥ 1` of countries: along every AK world path with differentiable rental
rates, each country's growth rate tends to `g*` (the root of (19.37)) and each rental rate to
(19.38). The identities `ε ṙ_j/r_j = Ẏ/Y − g_j`, `Σ s_j ṙ_j/r_j = 0`
(`armington_log_derivative_identities`) feed `armington_consensus_convergence` with
`e_j = ε`. -/
theorem armington_global_stability {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hε : 1 < ε) :
    armingtonGlobalStability J μ ζ ρ τ ε := by
  intro r K r' hw hr'
  obtain ⟨g, hg, hF⟩ := armingtonF_root_exists (ρ := ρ) hJ hμ hζ hτ hε
  have h1 : ∀ t : ℝ, 1 ≤ t → 0 < t := fun t ht => by linarith
  have hgj := armington_consensus_convergence (x := fun j t => r' j t / r j t)
    (e := fun _ _ => ε) (elo := ε)
    (L := fun t => (∑ i, (r' i t * K i t + r i t * (K i t *
      armingtonAKGrowth ζ ρ τ i (r i t)))) / (∑ i, r i t * K i t))
    hJ hμ hζ hτ hε hg hF (by linarith) (fun j t ht => hw.r_pos j t (h1 t ht).le)
    (fun t ht => armington_world_normalisation hw (fun _ _ hx => hx) hJ (h1 t ht).le)
    (fun j t ht => armington_growth_hasDerivAt (hw.r_pos j t (h1 t ht).le)
      (hr' j t (h1 t ht).le))
    (fun _ _ _ => ⟨le_rfl, le_rfl⟩)
    (fun j t ht => (armington_log_derivative_identities hw hr' hμ hJ hε (h1 t ht)).1 j)
    (fun t ht => (armington_log_derivative_identities hw hr' hμ hJ hε (h1 t ht)).2)
  exact ⟨g, hg, hF, fun j => ⟨armington_rate_tendsto_of_growth (hζ j) hτ (hg j)
    (fun t ht => hw.r_pos j t ht) (hgj j), hgj j⟩⟩

/-- Acemoglu, Proposition 19.10, MS p. 777 (global stability), every `J ≥ 1`
(`armington_global_stability`); unconditional form of the `J`-country claim
`armingtonGlobalStability`. -/
theorem proposition_19_10_stability {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hε : 1 < ε) :
    armingtonGlobalStability J μ ζ ρ τ ε :=
  armington_global_stability hJ hμ hζ hτ hε

/-- Acemoglu, Exercise 19.14, MS p. 803: a rigorous proof of the global stability in
Proposition 19.10, every `J ≥ 1` (`armington_global_stability`). -/
theorem exercise_19_14 {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hε : 1 < ε) :
    armingtonGlobalStability J μ ζ ρ τ ε :=
  armington_global_stability hJ hμ hζ hτ hε

/-- `armingtonGlobalStability` needs `J ≥ 1`: with no countries the conditions of a world path
hold trivially but (19.37) has no root (its left side is the empty sum `0`). -/
theorem armington_global_stability_zero_false {μ ζ ρ : Fin 0 → ℝ} {τ ε : ℝ} :
    ¬ armingtonGlobalStability 0 μ ζ ρ τ ε := by
  intro h
  obtain ⟨g, -, hF, -⟩ := h (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 0)
    ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
    (fun j => j.elim0)
  simp [armingtonF] at hF

/-- Acemoglu, Proposition 19.12 (global stability) and Exercise 19.18, MS pp. 782, 803, for
every `J ≥ 1`, in the general model with income `Y_j = K_j(r_j + β_j r_j^{1−τ})`
(`β_j > 0`, `0 < τ < 1`, `ε > 1`): growth rates tend to `g*` and rental rates to (19.38).
The identities (`armington_general_log_derivative_identities`) have
`e_j = ε − 1 + η_j`, `η_j = r_j h_j'/h_j ∈ (0, 1]`, so `e_j ∈ [ε − 1, ε]`, and
`armington_consensus_convergence` applies. -/
theorem armington_general_global_stability {J : ℕ} {μ ζ ρ β : Fin J → ℝ} {τ ε : ℝ}
    (hJ : 0 < J) (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hβ : ∀ j, 0 < β j) (hτ : 0 < τ)
    (hτ1 : τ < 1) (hε : 1 < ε) : armingtonGeneralGlobalStability J μ ζ ρ β τ ε := by
  intro r K r' hw hr'
  have hh : ∀ j x, 0 < x → 0 < armingtonGeneralIncome β τ j x := fun j x hx => by
    unfold armingtonGeneralIncome
    have := hβ j
    positivity
  set h' : Fin J → ℝ → ℝ := fun j x => 1 + β j * ((1 - τ) * x ^ (-τ)) with hh'
  have hhd : ∀ j x, 0 < x → HasDerivAt (armingtonGeneralIncome β τ j) (h' j x) x :=
    fun j x hx => armington_general_income_hasDerivAt j hx
  obtain ⟨g, hg, hF⟩ := armingtonF_root_exists (ρ := ρ) hJ hμ hζ hτ hε
  have h1 : ∀ t : ℝ, 1 ≤ t → 0 < t := fun t ht => by linarith
  have heb : ∀ j u, 0 ≤ u → ε - 1 ≤ ε - 1 + r j u * h' j (r j u) /
      armingtonGeneralIncome β τ j (r j u) ∧ ε - 1 + r j u * h' j (r j u) /
      armingtonGeneralIncome β τ j (r j u) ≤ ε := by
    intro j u hu
    have hr := hw.r_pos j u hu
    have hb := hβ j
    have hx : 0 < r j u ^ (1 - τ) := Real.rpow_pos_of_pos hr _
    have hhpos := hh j _ hr
    have hη : r j u * h' j (r j u) = r j u + β j * (1 - τ) * r j u ^ (1 - τ) := by
      simp only [hh']
      rw [Real.rpow_sub hr, Real.rpow_one, Real.rpow_neg hr.le]
      have := (Real.rpow_pos_of_pos hr τ).ne'
      field_simp
    have hηpos : 0 < r j u * h' j (r j u) / armingtonGeneralIncome β τ j (r j u) := by
      rw [hη]
      have : 0 < 1 - τ := by linarith
      positivity
    have hηle : r j u * h' j (r j u) / armingtonGeneralIncome β τ j (r j u) ≤ 1 := by
      rw [hη, div_le_one hhpos]
      unfold armingtonGeneralIncome
      nlinarith [mul_pos hb hx]
    constructor <;> linarith
  have hgj := armington_consensus_convergence (x := fun j t => r' j t / r j t)
    (e := fun j u => ε - 1 + r j u * h' j (r j u) / armingtonGeneralIncome β τ j (r j u))
    (elo := ε - 1)
    (L := fun t => (∑ i, (K i t * armingtonAKGrowth ζ ρ τ i (r i t) *
      armingtonGeneralIncome β τ i (r i t) + K i t * (h' i (r i t) * r' i t))) /
        (∑ i, K i t * armingtonGeneralIncome β τ i (r i t)))
    hJ hμ hζ hτ hε hg hF (by linarith) (fun j t ht => hw.r_pos j t (h1 t ht).le)
    (fun t ht => armington_world_normalisation hw hh hJ (h1 t ht).le)
    (fun j t ht => armington_growth_hasDerivAt (hw.r_pos j t (h1 t ht).le)
      (hr' j t (h1 t ht).le))
    (fun j t ht => heb j t (h1 t ht).le)
    (fun j t ht =>
      (armington_general_log_derivative_identities hw hh hhd hr' hμ hJ hε (h1 t ht)).1 j)
    (fun t ht => (armington_general_log_derivative_identities hw hh hhd hr' hμ hJ hε
      (h1 t ht)).2)
  exact ⟨g, hg, hF, fun j => ⟨armington_rate_tendsto_of_growth (hζ j) hτ (hg j)
    (fun t ht => hw.r_pos j t ht) (hgj j), hgj j⟩⟩

/-- Acemoglu, Proposition 19.12, MS p. 782 (global stability), every `J ≥ 1`
(`armington_general_global_stability`); unconditional form of
`armingtonGeneralGlobalStability`. -/
theorem proposition_19_12_stability {J : ℕ} {μ ζ ρ β : Fin J → ℝ} {τ ε : ℝ}
    (hJ : 0 < J) (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hβ : ∀ j, 0 < β j) (hτ : 0 < τ)
    (hτ1 : τ < 1) (hε : 1 < ε) : armingtonGeneralGlobalStability J μ ζ ρ β τ ε :=
  armington_general_global_stability hJ hμ hζ hβ hτ hτ1 hε

/-- Acemoglu, Exercise 19.18, MS p. 803 (stability part of Proposition 19.12), every `J ≥ 1`
(`armington_general_global_stability`). -/
theorem exercise_19_18_stability {J : ℕ} {μ ζ ρ β : Fin J → ℝ} {τ ε : ℝ}
    (hJ : 0 < J) (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hβ : ∀ j, 0 < β j) (hτ : 0 < τ)
    (hτ1 : τ < 1) (hε : 1 < ε) : armingtonGeneralGlobalStability J μ ζ ρ β τ ε :=
  armington_general_global_stability hJ hμ hζ hβ hτ hτ1 hε

end ArmingtonGlobalStability

end Acemoglu.TradeAndGrowth
