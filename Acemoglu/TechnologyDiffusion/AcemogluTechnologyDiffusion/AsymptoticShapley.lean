/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import MWGWelfareBargaining.Shapley
import AcemogluTechnologyDiffusion.AAHContracting

/-!
# The asymptotic Shapley value and the proof of Proposition 18.10 (Acemoglu, §18.5.4)

MS pp. 739–741. The Shapley value (18.53) is MWG's Definition 22.F.6
(`MWG.WelfareBargaining.shapley`, reused). For the game between the firm (player 0) and `T`
suppliers in which a coalition produces only if it contains the firm, `F_IN(n)` / `F_OUT(n)`
being the revenue of a coalition of the firm and `n` suppliers with / without supplier `j`:

* `shapley_position_formula`: the Shapley value of supplier `j` is
  `(1/((T+1)T)) ∑_{i=1}^T i [F_IN(i) − F_OUT(i−1)]` (the book's counting of the positions of `j` and
  of the firm in a random ordering), proved from MWG's permutation average.
* Riemann sums: `∑_{k<T} k^r / T^{r+1} → 1/(r+1)` (`shapley_powerSum_tendsto`, sum–integral
  comparison with `∫₀^T x^r dx`), the first-order Taylor step
  `(k+1)[(ku+v)^r − (ku)^r]/k^r → r v u^{r−1}` (`shapley_increment_tendsto`), and their combination
  (`shapley_weightedSum_tendsto`).
* `proposition_18_10`: with `T` suppliers each controlling a range `ξ = N/T` of inputs, the
  supplier's Shapley value per unit of range tends, as `T → ∞`, to (18.43),
  `aah_supplierShapley`.
-/

namespace Acemoglu.TechnologyDiffusion

open Real Set Filter Topology Finset

section ShapleyRiemann

/-- Riemann sums for `∫₀¹ z^r dz` (MS p. 741): `∑_{k<T} k^r / T^{r+1} → 1/(r+1)` for `r > 0`, from
`∑_{k<T} k^r ≤ ∫₀^T x^r dx ≤ ∑_{k<T} (k+1)^r`. -/
theorem shapley_powerSum_tendsto {r : ℝ} (hr : 0 < r) :
    Tendsto (fun T : ℕ => (∑ k ∈ range T, (k : ℝ) ^ r) / (T : ℝ) ^ (r + 1)) atTop
      (𝓝 (1 / (r + 1))) := by
  have hmono : ∀ T : ℕ, MonotoneOn (fun x : ℝ => x ^ r) (Icc 0 (0 + (T : ℝ))) :=
    fun T x hx y _ hxy => rpow_le_rpow hx.1 hxy hr.le
  have hint : ∀ T : ℕ, ∫ x in (0 : ℝ)..(T : ℝ), x ^ r = (T : ℝ) ^ (r + 1) / (r + 1) := by
    intro T
    rw [integral_rpow (Or.inl (by linarith)), zero_rpow (by linarith), sub_zero]
  have hup : ∀ T : ℕ, ∑ k ∈ range T, (k : ℝ) ^ r ≤ (T : ℝ) ^ (r + 1) / (r + 1) := by
    intro T
    have := (hmono T).sum_le_integral
    simp only [zero_add] at this
    rwa [hint T] at this
  have hlow : ∀ T : ℕ, (T : ℝ) ^ (r + 1) / (r + 1) ≤ ∑ k ∈ range T, (k : ℝ) ^ r + (T : ℝ) ^ r := by
    intro T
    have h1 := (hmono T).integral_le_sum
    simp only [zero_add] at h1
    rw [hint T] at h1
    have h2 : ∑ i ∈ range T, (((i + 1 : ℕ) : ℝ)) ^ r =
        ∑ k ∈ range T, (k : ℝ) ^ r + (T : ℝ) ^ r := by
      have := sum_range_succ' (fun k : ℕ => (k : ℝ) ^ r) T
      simp only [Nat.cast_zero, zero_rpow hr.ne', add_zero] at this
      rw [← this, sum_range_succ]
    linarith
  have hT : ∀ᶠ T : ℕ in atTop, 1 / (r + 1) - 1 / (T : ℝ) ≤
      (∑ k ∈ range T, (k : ℝ) ^ r) / (T : ℝ) ^ (r + 1) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
    have hTr : (T : ℝ) ^ (r + 1) = (T : ℝ) ^ r * T := by rw [rpow_add_one hTpos.ne']
    have hpos : 0 < (T : ℝ) ^ (r + 1) := by positivity
    rw [le_div_iff₀ hpos]
    have := hlow T
    have e : (1 / (r + 1) - 1 / (T : ℝ)) * (T : ℝ) ^ (r + 1) =
        (T : ℝ) ^ (r + 1) / (r + 1) - (T : ℝ) ^ r := by
      rw [hTr]; field_simp
    linarith
  have hT2 : ∀ᶠ T : ℕ in atTop, (∑ k ∈ range T, (k : ℝ) ^ r) / (T : ℝ) ^ (r + 1) ≤
      1 / (r + 1) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
    rw [div_le_iff₀ (by positivity)]
    have := hup T
    rw [div_eq_mul_one_div, mul_comm] at this
    linarith
  have hlim : Tendsto (fun T : ℕ => 1 / (r + 1) - 1 / (T : ℝ)) atTop (𝓝 (1 / (r + 1))) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hT hT2

/-- The first-order Taylor step of MS p. 740: with `u, v > 0`,
`(k+1)[(ku + v)^r − (ku)^r]/k^r → r v u^{r−1}` as `k → ∞` (the derivative of `(1+h)^r` at 0). -/
theorem shapley_increment_tendsto {r u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) * (((k : ℝ) * u + v) ^ r - ((k : ℝ) * u) ^ r) /
      (k : ℝ) ^ r) atTop (𝓝 (r * v * u ^ (r - 1))) := by
  set f : ℝ → ℝ := fun h => (1 + h) ^ r with hf
  have hd : HasDerivAt f r 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := r) (Or.inl (by norm_num))
    simpa using this
  have hslope := hasDerivAt_iff_tendsto_slope.1 hd
  set h : ℕ → ℝ := fun k => v / (u * k) with hh
  have hh0 : Tendsto h atTop (𝓝 0) := by
    have : Tendsto (fun k : ℕ => (u * (k : ℝ))) atTop atTop :=
      Tendsto.const_mul_atTop hu tendsto_natCast_atTop_atTop
    exact this.const_div_atTop v
  have hhw : Tendsto h atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hh0, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with k hk
    have : (0 : ℝ) < k := by exact_mod_cast hk
    simp only [hh, mem_compl_iff, mem_singleton_iff]
    positivity
  have hs := hslope.comp hhw
  have hk1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / k) atTop (𝓝 1) := by
    have : Tendsto (fun k : ℕ => 1 + 1 / (k : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at this
    apply this.congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    have : (0 : ℝ) < k := by exact_mod_cast hk
    field_simp
  have hprod := (hk1.mul (tendsto_const_nhds (x := u ^ (r - 1) * v))).mul hs
  rw [one_mul, show u ^ (r - 1) * v * r = r * v * u ^ (r - 1) by ring] at hprod
  apply hprod.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [Function.comp, hh, hf, slope_def_field, sub_zero, add_zero, one_rpow]
  have hku : (k : ℝ) * u + v = (k * u) * (1 + v / (u * k)) := by field_simp
  rw [hku, mul_rpow (by positivity) (by positivity), mul_rpow hkpos.le hu.le]
  have hur : u ^ r = u ^ (r - 1) * u := by rw [← rpow_add_one hu.ne', sub_add_cancel]
  rw [hur]
  have hkr : 0 < (k : ℝ) ^ r := by positivity
  field_simp

/-- Combining the two limits (MS pp. 740–741): with `D_k = (ku + v)^r − (ku)^r`,
`∑_{k<T} (k+1) D_k / T^{r+1} → r v u^{r−1}/(r+1)`. -/
theorem shapley_weightedSum_tendsto {r u v : ℝ} (hr : 0 < r) (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun T : ℕ => (∑ k ∈ range T, ((k : ℝ) + 1) * (((k : ℝ) * u + v) ^ r -
      ((k : ℝ) * u) ^ r)) / (T : ℝ) ^ (r + 1)) atTop (𝓝 (r * v * u ^ (r - 1) / (r + 1))) := by
  set L := r * v * u ^ (r - 1) with hL
  set c : ℕ → ℝ := fun k => ((k : ℝ) + 1) * (((k : ℝ) * u + v) ^ r - ((k : ℝ) * u) ^ r)
    with hc
  set g : ℕ → ℝ := fun k => (k : ℝ) ^ r with hg
  have hinc := shapley_increment_tendsto (r := r) hu hv
  have ho : (fun k => c k - L * g k) =o[atTop] g := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have : Tendsto (fun k : ℕ => c k / g k - L) atTop (𝓝 (L - L)) :=
        hinc.sub tendsto_const_nhds
      rw [sub_self] at this
      apply this.congr'
      filter_upwards [eventually_ge_atTop 1] with k hk
      have : (0 : ℝ) < k := by exact_mod_cast hk
      have : g k ≠ 0 := by simp only [hg]; positivity
      field_simp
    · filter_upwards [eventually_ge_atTop 1] with k hk h0
      have : (0 : ℝ) < k := by exact_mod_cast hk
      exact absurd h0 (by simp only [hg]; positivity)
  have hg0 : 0 ≤ g := fun k => by simp only [hg]; positivity
  have hsum_top : Tendsto (fun T => ∑ i ∈ range T, g i) atTop atTop := by
    have h1 : Tendsto (fun T : ℕ => ((T : ℝ) - 1) ^ r) atTop atTop := by
      have : Tendsto (fun T : ℕ => (T : ℝ) - 1) atTop atTop :=
        tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop
      exact (tendsto_rpow_atTop hr).comp this
    apply tendsto_atTop_mono' atTop _ h1
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hmem : T - 1 ∈ range T := mem_range.2 (by omega)
    have := single_le_sum (fun i _ => hg0 i) hmem
    simp only [hg] at this
    rwa [Nat.cast_sub hT, Nat.cast_one] at this
  have hos := (ho.sum_range hg0 hsum_top).tendsto_div_nhds_zero
  have hpow := shapley_powerSum_tendsto hr
  have hcomb := (hpow.const_mul L).add (hos.mul hpow)
  rw [zero_mul, add_zero, ← mul_div_assoc, mul_one] at hcomb
  apply hcomb.congr'
  filter_upwards [eventually_ge_atTop 2] with T hT
  have hpos : 0 < ∑ i ∈ range T, g i := by
    have hmem : 1 ∈ range T := mem_range.2 (by omega)
    have := single_le_sum (fun i _ => hg0 i) hmem
    simp only [hg, Nat.cast_one, one_rpow] at this
    linarith
  have hTpos : (0 : ℝ) < (T : ℝ) ^ (r + 1) := by
    have : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    positivity
  simp only [hg] at hpos ⊢
  rw [sum_sub_distrib, ← mul_sum]
  field_simp
  ring

end ShapleyRiemann

section ShapleyLimit

/-- MS p. 739: revenue `F_IN(n, N; ξ)` of the coalition of the firm and `n` suppliers, supplier `j`
among them, each supplier controlling a range `ξ` of inputs; `j` invests `xj`, the others `xm`, in
each noncontractible activity. -/
noncomputable def shapley_FIN (A β κ α μ N xc xm xj ξ n : ℝ) : ℝ :=
  A ^ (1 - β) * N ^ (β * (κ + 1 - 1 / α)) * xc ^ (β * μ) *
    ((n - 1) * ξ * xm ^ ((1 - μ) * α) + ξ * xj ^ ((1 - μ) * α)) ^ (β / α)

/-- MS p. 739: revenue `F_OUT(n, N; ξ)` of the coalition of the firm and `n` suppliers without
supplier `j`. -/
noncomputable def shapley_FOUT (A β κ α μ N xc xm ξ n : ℝ) : ℝ :=
  A ^ (1 - β) * N ^ (β * (κ + 1 - 1 / α)) * xc ^ (β * μ) * (n * ξ * xm ^ ((1 - μ) * α)) ^ (β / α)

/-- Acemoglu, MS p. 740: the Shapley value of supplier `j` with `T` suppliers, each of range
`ξ = N/T`: `s_j = (1/((T+1)T)) ∑_{i=1}^T i [F_IN(i) − F_OUT(i−1)]` (written with `i = k + 1`). -/
noncomputable def shapley_supplierValue (A β κ α μ N xc xm xj : ℝ) (T : ℕ) : ℝ :=
  1 / (((T : ℝ) + 1) * T) * ∑ k ∈ range T, ((k : ℝ) + 1) *
    (shapley_FIN A β κ α μ N xc xm xj (N / T) ((k : ℝ) + 1) -
      shapley_FOUT A β κ α μ N xc xm (N / T) k)

/-- The limit constant of the asymptotic Shapley value is (18.43); `(β/α)/(β/α + 1) = 1 − γ`. -/
theorem shapley_limit_constant {A β κ α μ N xc xm xj : ℝ} (hA : 0 < A) (hβ : 0 < β)
    (hα : 0 < α) (hN : 0 < N) (hxc : 0 < xc) (hxm : 0 < xm) (hxj : 0 < xj) :
    A ^ (1 - β) * N ^ (β * (κ + 1 - 1 / α)) * xc ^ (β * μ) * N ^ (β / α - 1) *
        (β / α / (β / α + 1) * xj ^ ((1 - μ) * α) * (xm ^ ((1 - μ) * α)) ^ (β / α - 1)) =
      aah_supplierShapley A β κ α μ N xc xm xj := by
  have hg : 1 - aah_gamma α β = β / α / (β / α + 1) := by
    unfold aah_gamma; field_simp; ring
  unfold aah_supplierShapley
  rw [hg]
  have hw : 0 < β / α / (β / α + 1) := by positivity
  generalize β / α / (β / α + 1) = w at hw ⊢
  apply Real.log_injOn_pos (mem_Ioi.2 (by positivity)) (mem_Ioi.2 (by positivity))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hA, Real.log_rpow hN, Real.log_rpow hxc, Real.log_rpow hN, Real.log_rpow hxj,
    Real.log_rpow (by positivity), Real.log_rpow hxm,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hA,
    Real.log_rpow (by positivity), Real.log_div hxj.ne' hxm.ne', Real.log_rpow hxc,
    Real.log_rpow hxm, Real.log_rpow hN]
  field_simp
  ring

/-- **Proposition 18.10 (proof in §18.5.4)**, MS pp. 739–741: as the number `T` of suppliers grows,
each controlling a range `ξ = N/T`, supplier `j`'s Shapley value per unit of range, `s_j/ξ`,
converges to (18.43), `(1−γ)A^{1−β}[x_n(j)/x_n(−j)]^{(1−μ)α}x_c^{βμ}x_n(−j)^{β(1−μ)}N^{β(κ+1)−1}`.
The proof is the book's: first-order Taylor expansion of `F_IN − F_OUT` and the Riemann sum for
`∫₀^N z^{β/α} dz`. -/
theorem proposition_18_10 {A β κ α μ N xc xm xj : ℝ} (hA : 0 < A) (hβ : 0 < β) (hα : 0 < α)
    (hN : 0 < N) (hxc : 0 < xc) (hxm : 0 < xm) (hxj : 0 < xj) :
    Tendsto (fun T : ℕ => shapley_supplierValue A β κ α μ N xc xm xj T / (N / T)) atTop
      (𝓝 (aah_supplierShapley A β κ α μ N xc xm xj)) := by
  set r := β / α with hr
  have hr0 : 0 < r := by positivity
  set u := xm ^ ((1 - μ) * α) with hu
  set v := xj ^ ((1 - μ) * α) with hv
  have hu0 : 0 < u := by positivity
  have hv0 : 0 < v := by positivity
  set C := A ^ (1 - β) * N ^ (β * (κ + 1 - 1 / α)) * xc ^ (β * μ) with hC
  have hW := shapley_weightedSum_tendsto hr0 hu0 hv0
  have hT1 : Tendsto (fun T : ℕ => (T : ℝ) / ((T : ℝ) + 1)) atTop (𝓝 1) := by
    have : Tendsto (fun T : ℕ => 1 - 1 / ((T : ℝ) + 1)) atTop (𝓝 (1 - 0)) := by
      apply tendsto_const_nhds.sub
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using this
    rw [sub_zero] at this
    apply this.congr'
    filter_upwards with T
    have : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    field_simp; ring
  have hlim := (tendsto_const_nhds (x := C * N ^ (r - 1))).mul (hT1.mul hW)
  have hconst : C * N ^ (r - 1) * (1 * (r * v * u ^ (r - 1) / (r + 1))) =
      aah_supplierShapley A β κ α μ N xc xm xj := by
    rw [← shapley_limit_constant hA hβ hα hN hxc hxm hxj]
    simp only [hC, hr, hu, hv]
    ring
  rw [hconst] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hξ : 0 < N / T := by positivity
  have hterm : ∀ k : ℕ, shapley_FIN A β κ α μ N xc xm xj (N / T) ((k : ℝ) + 1) -
      shapley_FOUT A β κ α μ N xc xm (N / T) k =
        C * ((N / T) ^ r * (((k : ℝ) * u + v) ^ r - ((k : ℝ) * u) ^ r)) := by
    intro k
    unfold shapley_FIN shapley_FOUT
    rw [← hr, ← hu, ← hv, ← hC]
    have e1 : ((k : ℝ) + 1 - 1) * (N / T) * u + N / T * v = N / T * ((k : ℝ) * u + v) := by ring
    have e2 : (k : ℝ) * (N / T) * u = N / T * ((k : ℝ) * u) := by ring
    rw [e1, e2, mul_rpow hξ.le (by positivity), mul_rpow hξ.le (by positivity)]
    ring
  unfold shapley_supplierValue
  simp_rw [hterm]
  have hs : ∑ k ∈ range T, ((k : ℝ) + 1) * (C * ((N / T) ^ r * (((k : ℝ) * u + v) ^ r -
      ((k : ℝ) * u) ^ r))) = C * (N / T) ^ r * ∑ k ∈ range T, ((k : ℝ) + 1) *
        (((k : ℝ) * u + v) ^ r - ((k : ℝ) * u) ^ r) := by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  rw [hs]
  generalize ∑ k ∈ range T, ((k : ℝ) + 1) * (((k : ℝ) * u + v) ^ r - ((k : ℝ) * u) ^ r) = S
  have hTr : (T : ℝ) ^ (r + 1) = (T : ℝ) ^ r * T := by rw [rpow_add_one hTpos.ne']
  have hNr : N ^ (r - 1) = N ^ r / N := by rw [rpow_sub_one hN.ne']
  rw [div_rpow hN.le hTpos.le, hTr, hNr]
  have : (0 : ℝ) < (T : ℝ) ^ r := by positivity
  field_simp

end ShapleyLimit

section ShapleyPosition

open MWG.WelfareBargaining

/-- In an ordering `σ`, the number of predecessors of `i` is its position `σ i`. -/
theorem shapley_card_preds {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (preds σ i).card = (σ i : ℕ) := by
  have : preds σ i = (Finset.Iio (σ i)).map σ.symm.toEmbedding := by
    ext h
    simp [preds, Finset.mem_map_equiv]
  rw [this, card_map, Fin.card_Iio]

/-- Swapping two values `a, a' ≠ b` gives a bijection between the orderings with
`(σ i₀, σ j) = (a, b)` and those with `(σ i₀, σ j) = (a', b)`. -/
theorem shapley_card_pair_swap {n : ℕ} {i0 j a a' b : Fin n} (ha : a ≠ b) (ha' : a' ≠ b) :
    (univ.filter fun σ : Equiv.Perm (Fin n) => σ i0 = a ∧ σ j = b).card =
      (univ.filter fun σ : Equiv.Perm (Fin n) => σ i0 = a' ∧ σ j = b).card := by
  apply Finset.card_nbij' (fun σ => Equiv.swap a a' * σ) (fun σ => Equiv.swap a a' * σ)
  · intro σ hσ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hσ.1, hσ.2, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne ha.symm ha'.symm]
    exact ⟨rfl, rfl⟩
  · intro σ hσ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hσ.1, hσ.2, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne ha.symm ha'.symm]
    exact ⟨rfl, rfl⟩
  · intro σ _; exact Equiv.swap_mul_self_mul a a' σ
  · intro σ _; exact Equiv.swap_mul_self_mul a a' σ

/-- Every position `b` of `j` is equally likely: the orderings with `σ j = b` and with
`σ j = b'` are in bijection. -/
theorem shapley_card_fiber_swap {n : ℕ} {j b b' : Fin n} :
    (univ.filter fun σ : Equiv.Perm (Fin n) => σ j = b).card =
      (univ.filter fun σ : Equiv.Perm (Fin n) => σ j = b').card := by
  apply Finset.card_nbij' (fun σ => Equiv.swap b b' * σ) (fun σ => Equiv.swap b b' * σ)
  · intro σ hσ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    rw [Equiv.Perm.mul_apply, hσ, Equiv.swap_apply_left]
  · intro σ hσ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    rw [Equiv.Perm.mul_apply, hσ, Equiv.swap_apply_right]
  · intro σ _; exact Equiv.swap_mul_self_mul b b' σ
  · intro σ _; exact Equiv.swap_mul_self_mul b b' σ

/-- The counting behind MS p. 740: for players `i₀ ≠ j` and positions `a ≠ b`, the number `c` of
orderings with `σ i₀ = a`, `σ j = b` satisfies `c (n − 1) = (n − 1)!` (so `c = (n−2)!`). -/
theorem shapley_card_pair {n : ℕ} {i0 j : Fin n} (hij : i0 ≠ j) {a b : Fin n} (hab : a ≠ b) :
    (univ.filter fun σ : Equiv.Perm (Fin n) => σ i0 = a ∧ σ j = b).card * (n - 1) =
      (n - 1).factorial := by
  have hn : 1 ≤ n := by have := a.isLt; omega
  -- the fibre of `σ j = b`
  have hF : (univ.filter fun σ : Equiv.Perm (Fin n) => σ j = b).card =
      (univ.filter fun σ : Equiv.Perm (Fin n) => σ i0 = a ∧ σ j = b).card * (n - 1) := by
    rw [card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) => σ i0) (t := univ)
      (fun _ _ => mem_univ _)]
    rw [← sum_erase_add _ _ (mem_univ b)]
    have hbb : ((univ.filter fun σ : Equiv.Perm (Fin n) => σ j = b).filter fun σ => σ i0 = b).card =
        0 := by
      rw [card_eq_zero, filter_filter, filter_eq_empty_iff]
      rintro σ - ⟨h1, h2⟩
      exact hij (σ.injective (h2.trans h1.symm))
    rw [hbb, add_zero]
    have hconst : ∀ a' ∈ univ.erase b,
        ((univ.filter fun σ : Equiv.Perm (Fin n) => σ j = b).filter fun σ => σ i0 = a').card =
          (univ.filter fun σ : Equiv.Perm (Fin n) => σ i0 = a ∧ σ j = b).card := by
      intro a' ha'
      rw [filter_filter]
      have : (fun σ : Equiv.Perm (Fin n) => σ j = b ∧ σ i0 = a') =
          (fun σ : Equiv.Perm (Fin n) => σ i0 = a' ∧ σ j = b) := by
        funext σ; exact propext and_comm
      simp only [this]
      exact shapley_card_pair_swap (ne_of_mem_erase ha') hab
    rw [sum_congr rfl hconst, sum_const, card_erase_of_mem (mem_univ b), card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm]
  have hsum : ∑ b' : Fin n, (univ.filter fun σ : Equiv.Perm (Fin n) => σ j = b').card =
      n.factorial := by
    rw [← card_eq_sum_card_fiberwise (fun _ _ => mem_univ _), card_univ, Fintype.card_perm,
      Fintype.card_fin]
  have hall : ∀ b' : Fin n, (univ.filter fun σ : Equiv.Perm (Fin n) => σ j = b').card =
      (univ.filter fun σ : Equiv.Perm (Fin n) => σ j = b).card := fun b' => shapley_card_fiber_swap
  rw [sum_congr rfl fun b' _ => hall b', sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  rw [← hF]
  have h2 : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred (by omega)
  have : n * (univ.filter fun σ : Equiv.Perm (Fin n) => σ j = b).card = n * (n - 1).factorial := by
    rw [hsum, h2]
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

/-- Acemoglu, MS p. 739: the coalitional game between the firm (player 0) and `T` suppliers. A
coalition produces only if it contains the firm; with `n` suppliers it is worth `F_IN(n)` if
supplier `j` is among them and `F_OUT(n)` otherwise. -/
noncomputable def shapley_aahGame (T : ℕ) (j : Fin (T + 1)) (FIN FOUT : ℕ → ℝ) :
    Game (T + 1) :=
  fun S => if (0 : Fin (T + 1)) ∈ S then (if j ∈ S then FIN (S.card - 1) else FOUT (S.card - 1))
    else 0

/-- **Acemoglu, (18.53) and the position formula of MS p. 740**: in the game `shapley_aahGame`,
the Shapley value (MWG Definition 22.F.6) of supplier `j ≠ 0` is
`(1/((T+1)T)) ∑_{i=1}^T i [F_IN(i) − F_OUT(i−1)]`. -/
theorem shapley_position_formula (T : ℕ) (hT : 1 ≤ T) (j : Fin (T + 1)) (hj : j ≠ 0)
    (FIN FOUT : ℕ → ℝ) :
    shapley (shapley_aahGame T j FIN FOUT) j =
      1 / (((T : ℝ) + 1) * T) * ∑ k ∈ range T, ((k : ℝ) + 1) * (FIN (k + 1) - FOUT k) := by
  set g : ℕ → ℝ := fun k => FIN k - FOUT (k - 1) with hg
  -- the marginal contribution
  have hmarg : ∀ σ : Equiv.Perm (Fin (T + 1)), margContrib (shapley_aahGame T j FIN FOUT) σ j =
      if σ 0 < σ j then g (σ j) else 0 := by
    intro σ
    have hjP : j ∉ preds σ j := by simp [preds]
    have h0 : (0 : Fin (T + 1)) ∈ preds σ j ↔ σ 0 < σ j := by simp [preds]
    have h0' : (0 : Fin (T + 1)) ∈ insert j (preds σ j) ↔ σ 0 < σ j := by
      rw [Finset.mem_insert, h0]; exact ⟨fun h => h.resolve_left (Ne.symm hj), Or.inr⟩
    have hc : (insert j (preds σ j)).card = (σ j : ℕ) + 1 := by
      rw [card_insert_of_notMem hjP, shapley_card_preds]
    unfold margContrib shapley_aahGame
    simp only [h0, h0', Finset.mem_insert_self, ite_true, hjP, ite_false, hc, shapley_card_preds,
      Nat.add_sub_cancel, hg]
    split_ifs <;> simp
  -- the count of orderings
  have hcount : ∀ a b : Fin (T + 1), a < b →
      (univ.filter fun σ : Equiv.Perm (Fin (T + 1)) => (σ 0, σ j) = (a, b)).card * T =
        T.factorial := by
    intro a b hab
    have := shapley_card_pair (Ne.symm hj) (ne_of_lt hab)
    simpa [Prod.mk.injEq] using this
  have hsum : ∑ σ : Equiv.Perm (Fin (T + 1)), margContrib (shapley_aahGame T j FIN FOUT) σ j =
      ((T.factorial : ℕ) : ℝ) / (T : ℝ) * ∑ b : Fin (T + 1), (b : ℝ) * g b := by
    simp_rw [hmarg]
    rw [← sum_fiberwise univ (fun σ : Equiv.Perm (Fin (T + 1)) => (σ 0, σ j))]
    have hin : ∀ p : Fin (T + 1) × Fin (T + 1),
        ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin (T + 1)) => (σ 0, σ j) = p),
          (if σ 0 < σ j then g (σ j) else 0) =
          (univ.filter fun σ : Equiv.Perm (Fin (T + 1)) => (σ 0, σ j) = p).card *
            (if p.1 < p.2 then g p.2 else 0) := by
      intro p
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro σ hσ
      rw [mem_filter] at hσ
      rw [← hσ.2]
    rw [sum_congr rfl fun p _ => hin p, Fintype.sum_prod_type]
    have hrow : ∀ b : Fin (T + 1), ∑ a : Fin (T + 1),
        ((univ.filter fun σ : Equiv.Perm (Fin (T + 1)) => (σ 0, σ j) = (a, b)).card : ℝ) *
          (if a < b then g b else 0) =
            ((T.factorial : ℕ) : ℝ) / (T : ℝ) * ((b : ℝ) * g b) := by
      intro b
      have hterm : ∀ a : Fin (T + 1),
          ((univ.filter fun σ : Equiv.Perm (Fin (T + 1)) => (σ 0, σ j) = (a, b)).card : ℝ) *
            (if a < b then g b else 0) =
              if a < b then ((T.factorial : ℕ) : ℝ) / (T : ℝ) * g b else 0 := by
        intro a
        split_ifs with hab
        · have h := hcount a b hab
          have hpos : (T : ℝ) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
          have h' : ((univ.filter fun σ : Equiv.Perm (Fin (T + 1)) =>
              (σ 0, σ j) = (a, b)).card : ℝ) = ((T.factorial : ℕ) : ℝ) / (T : ℝ) := by
            rw [eq_div_iff hpos]; exact_mod_cast h
          rw [h']
        · ring
      rw [sum_congr rfl fun a _ => hterm a, ← sum_filter, sum_const]
      have hcard : (univ.filter fun a : Fin (T + 1) => a < b).card = (b : ℕ) := by
        have : (univ.filter fun a : Fin (T + 1) => a < b) = Finset.Iio b := by
          ext; simp
        rw [this, Fin.card_Iio]
      rw [hcard, nsmul_eq_mul]
      ring
    rw [sum_comm, sum_congr rfl fun b _ => hrow b, ← mul_sum]
  unfold shapley
  rw [hsum]
  -- reindex the sum over positions
  have hre : ∑ b : Fin (T + 1), (b : ℝ) * g b =
      ∑ k ∈ range T, ((k : ℝ) + 1) * (FIN (k + 1) - FOUT k) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ) * g k) (T + 1), sum_range_succ']
    simp [hg]
  rw [hre]
  have hfac : (((T + 1).factorial : ℕ) : ℝ) = ((T : ℝ) + 1) * (T.factorial : ℕ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac]
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hf : (0 : ℝ) < ((T.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  field_simp

/-- The Shapley value of §18.5.4 is MWG's: `shapley_supplierValue` is the Shapley value (18.53) of
supplier `j` in the game with the revenues `F_IN`, `F_OUT` of MS p. 739 and `ξ = N/T`. -/
theorem equation_18_53 (A β κ α μ N xc xm xj : ℝ) (T : ℕ) (hT : 1 ≤ T) (j : Fin (T + 1))
    (hj : j ≠ 0) :
    shapley (shapley_aahGame T j (fun n => shapley_FIN A β κ α μ N xc xm xj (N / T) n)
        (fun n => shapley_FOUT A β κ α μ N xc xm (N / T) n)) j =
      shapley_supplierValue A β κ α μ N xc xm xj T := by
  rw [shapley_position_formula T hT j hj]
  unfold shapley_supplierValue
  push_cast
  rfl

end ShapleyPosition

end Acemoglu.TechnologyDiffusion
