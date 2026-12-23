/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

/-!
# De jure and de facto power: the model of Section 23.5.1 (Acemoglu, pp. 1069–1076)

Acemoglu, *Introduction to Modern Economic Growth*, Section 23.5.1 (the Acemoglu–Robinson
"persistence of power" model), MS pp. 1069–1076: primitives, factor prices, power
probabilities, Bellman objectives and first-order conditions.

* Factor prices (23.34)–(23.39): `deFacto_wc`, `deFacto_Rc`, `deFacto_we`, `deFacto_Re`,
  `equation_23_38`, `equation_23_39`.
* The economy `PersistenceEconomy` (distribution `F` with density `f`, technologies of de facto
  power `φ^E_s, φ^C_s`, de jure bonus `η`, group sizes `M, L`, discount factor `β`, factor
  prices `R^e, R^c, w^e, w^c`).
* Power indices (23.42)–(23.43), (23.47): `deFacto_eliteIndexN`, `deFacto_eliteIndexD`,
  `deFacto_citizenIndexN`, `deFacto_citizenIndexD`; at the symmetric point they coincide
  (`deFacto_eliteIndexN_self`, …), which gives (23.53).
* One-period objective of (23.44), (23.46), (23.49), (23.51): `deFacto_stagePayoff`.
* Symmetric MPE (p. 1076), with best responses as *global* maximisers over `θ_i ≥ 0`
  (one-stage deviation form of (23.44)–(23.52)): `IsSymmetricMPEWith`, `IsSymmetricMPE`.
* First-order conditions (23.45), (23.48), (23.50), (23.52) as derivatives:
  `equation_23_45`, `equation_23_48`; necessary conditions at a maximum
  (`deFacto_deriv_nonpos_of_max`, `deFacto_deriv_eq_zero_of_max`); the "second-order"
  requirement as membership in the decreasing branch of `f` (`deFacto_on_decreasing_branch`).
* Sufficiency (correction to the FOC + local SOC definition of `Γ^E`, `Γ^C`): an elite
  FOC point is a global best response when the marginal benefit is above one on the whole
  path from `θ_i = 0` to it and below one after it (`deFacto_elite_global_max`); a citizen
  never gains by investing when `φ^C · (Lipschitz bound of F) · (Δw + βΔV^C) ≤ 1`
  (`deFacto_citizen_global_max`).
* Value differences in a two-state Markov chain: `deFacto_value_diff`.
* A concrete distribution satisfying all the shape assumptions (the logistic):
  `deFacto_logisticF`, `deFacto_logisticDensity`, `deFacto_logistic_shape`,
  `deFacto_logistic_lipschitz`.
-/

namespace Acemoglu.PoliticalInstitutions

open Set Filter Topology

section FactorPrices

/-- Acemoglu, (23.34), MS p. 1070: competitive wage `w^c = A`. -/
def deFacto_wc (A : ℝ) : ℝ := A

/-- Acemoglu, (23.35), MS p. 1070: elite return under competitive institutions `R^c = 0`. -/
def deFacto_Rc : ℝ := 0

/-- Acemoglu, (23.36), MS p. 1070: wage under labour repression `w^e = λ(1 − δ)A`. -/
def deFacto_we (lam δ A : ℝ) : ℝ := lam * (1 - δ) * A

/-- Acemoglu, (23.37), MS p. 1070: elite return under labour repression
`R^e = (1 − λ)(1 − δ)AL/M`. -/
noncomputable def deFacto_Re (lam δ A L M : ℝ) : ℝ := (1 - lam) * (1 - δ) * A * L / M

/-- Acemoglu, (23.38), MS p. 1071: `ΔR = R^e − R^c = (1 − λ)(1 − δ)AL/M > 0`. -/
theorem equation_23_38 {lam δ A L M : ℝ} (hlam : lam < 1) (hδ : δ < 1) (hA : 0 < A)
    (hL : 0 < L) (hM : 0 < M) :
    deFacto_Re lam δ A L M - deFacto_Rc = (1 - lam) * (1 - δ) * A * L / M ∧
      0 < deFacto_Re lam δ A L M - deFacto_Rc := by
  refine ⟨by unfold deFacto_Re deFacto_Rc; ring, ?_⟩
  have h1 : 0 < 1 - lam := by linarith
  have h2 : 0 < 1 - δ := by linarith
  simp only [deFacto_Re, deFacto_Rc, sub_zero]
  positivity

/-- Acemoglu, (23.39), MS p. 1071: `Δw = w^c − w^e = (1 − λ(1 − δ))A > 0` (for `λ < 1`,
`δ ∈ [0, 1)`, `A > 0`; the book only needs `λ(1 − δ) < 1`). -/
theorem equation_23_39 {lam δ A : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam < 1) (hδ0 : 0 ≤ δ)
    (hA : 0 < A) :
    deFacto_wc A - deFacto_we lam δ A = (1 - lam * (1 - δ)) * A ∧
      0 < deFacto_wc A - deFacto_we lam δ A := by
  refine ⟨by simp only [deFacto_wc, deFacto_we]; ring, ?_⟩
  have : lam * (1 - δ) < 1 := by nlinarith
  simp only [deFacto_wc, deFacto_we]
  nlinarith

end FactorPrices

section Model

/-- Acemoglu, Section 23.5.1, MS pp. 1069–1072: the persistence-of-power economy. `F` is the
distribution of the citizens' collective-action shock `ω` with density `f`; `φEN, φED`
(`φCN, φCD`) are the elite's (citizens') technologies of de facto power in nondemocracy and
democracy ((23.40)–(23.41)); `η` is the citizens' de jure advantage in democracy; `M` elites,
`L` citizens; `β` the discount factor; `Re, Rc, we, wc` the factor prices (23.34)–(23.37). -/
structure PersistenceEconomy where
  F : ℝ → ℝ
  f : ℝ → ℝ
  φEN : ℝ
  φED : ℝ
  φCN : ℝ
  φCD : ℝ
  η : ℝ
  M : ℝ
  L : ℝ
  β : ℝ
  Re : ℝ
  Rc : ℝ
  we : ℝ
  wc : ℝ

/-- Acemoglu, (23.42)–(23.43), MS pp. 1073–1074, state `N`: the elite hold power iff
`ω ≤ φ^E_N((M − 1)θ^E_N + θ_i) − φ^C_N L θ^C_N`; this is the right-hand side when elite `i`
invests `t`. -/
def deFacto_eliteIndexN (E : PersistenceEconomy) (θE θC t : ℝ) : ℝ :=
  E.φEN * ((E.M - 1) * θE + t) - E.φCN * E.L * θC

/-- Acemoglu, (23.43), MS p. 1074, state `D` (citizens' de jure bonus `η`). -/
def deFacto_eliteIndexD (E : PersistenceEconomy) (θE θC t : ℝ) : ℝ :=
  E.φED * ((E.M - 1) * θE + t) - E.φCD * E.L * θC - E.η

/-- Acemoglu, (23.47), MS p. 1075, state `N`: the index when citizen `i` invests `t`. -/
def deFacto_citizenIndexN (E : PersistenceEconomy) (θE θC t : ℝ) : ℝ :=
  E.φEN * E.M * θE - E.φCN * ((E.L - 1) * θC + t)

/-- Acemoglu, (23.47), MS p. 1075, state `D`. -/
def deFacto_citizenIndexD (E : PersistenceEconomy) (θE θC t : ℝ) : ℝ :=
  E.φED * E.M * θE - E.φCD * ((E.L - 1) * θC + t) - E.η

theorem deFacto_eliteIndexN_self (E : PersistenceEconomy) (θE θC : ℝ) :
    deFacto_eliteIndexN E θE θC θE = E.φEN * E.M * θE - E.φCN * E.L * θC := by
  unfold deFacto_eliteIndexN; ring

theorem deFacto_eliteIndexD_self (E : PersistenceEconomy) (θE θC : ℝ) :
    deFacto_eliteIndexD E θE θC θE = E.φED * E.M * θE - E.φCD * E.L * θC - E.η := by
  unfold deFacto_eliteIndexD; ring

theorem deFacto_citizenIndexN_self (E : PersistenceEconomy) (θE θC : ℝ) :
    deFacto_citizenIndexN E θE θC θC = E.φEN * E.M * θE - E.φCN * E.L * θC := by
  unfold deFacto_citizenIndexN; ring

theorem deFacto_citizenIndexD_self (E : PersistenceEconomy) (θE θC : ℝ) :
    deFacto_citizenIndexD E θE θC θC = E.φED * E.M * θE - E.φCD * E.L * θC - E.η := by
  unfold deFacto_citizenIndexD; ring

/-- The one-period objective inside the maximisations (23.44), (23.46), (23.49), (23.51),
MS pp. 1074–1076: cost `t`, payoff `hi` with probability `F x` (the elite keep power) and
`lo` otherwise. -/
def deFacto_stagePayoff (F : ℝ → ℝ) (x t hi lo : ℝ) : ℝ := -t + F x * hi + (1 - F x) * lo

theorem deFacto_stagePayoff_eq (F : ℝ → ℝ) (x t hi lo : ℝ) :
    deFacto_stagePayoff F x t hi lo = lo - t + F x * (hi - lo) := by
  unfold deFacto_stagePayoff; ring

/-- Acemoglu, Section 23.5.1, MS pp. 1073–1076: a symmetric Markov perfect equilibrium with
values `VN, VD` (elite) and `UN, UD` (citizens). Each investment level is a best response
over all `θ_i ≥ 0` given the continuation values (the one-stage deviation form of
(23.44), (23.46), (23.49), (23.51)); after power is decided, `I(e) = e`, `s'(e) = N`,
`I(c) = c`, `s'(c) = D` are built in. Unlike the book's sets `Γ^E`, `Γ^C` (FOC plus strict
local SOC, footnote 6) this requires *global* optimality. -/
def IsSymmetricMPEWith (E : PersistenceEconomy) (θEN θED θCN θCD VN VD UN UD : ℝ) : Prop :=
  0 ≤ θEN ∧ 0 ≤ θED ∧ 0 ≤ θCN ∧ 0 ≤ θCD ∧
  VN = deFacto_stagePayoff E.F (deFacto_eliteIndexN E θEN θCN θEN) θEN
      (E.Re + E.β * VN) (E.Rc + E.β * VD) ∧
  VD = deFacto_stagePayoff E.F (deFacto_eliteIndexD E θED θCD θED) θED
      (E.Re + E.β * VN) (E.Rc + E.β * VD) ∧
  UN = deFacto_stagePayoff E.F (deFacto_citizenIndexN E θEN θCN θCN) θCN
      (E.we + E.β * UN) (E.wc + E.β * UD) ∧
  UD = deFacto_stagePayoff E.F (deFacto_citizenIndexD E θED θCD θCD) θCD
      (E.we + E.β * UN) (E.wc + E.β * UD) ∧
  (∀ t, 0 ≤ t → deFacto_stagePayoff E.F (deFacto_eliteIndexN E θEN θCN t) t
      (E.Re + E.β * VN) (E.Rc + E.β * VD) ≤ VN) ∧
  (∀ t, 0 ≤ t → deFacto_stagePayoff E.F (deFacto_eliteIndexD E θED θCD t) t
      (E.Re + E.β * VN) (E.Rc + E.β * VD) ≤ VD) ∧
  (∀ t, 0 ≤ t → deFacto_stagePayoff E.F (deFacto_citizenIndexN E θEN θCN t) t
      (E.we + E.β * UN) (E.wc + E.β * UD) ≤ UN) ∧
  (∀ t, 0 ≤ t → deFacto_stagePayoff E.F (deFacto_citizenIndexD E θED θCD t) t
      (E.we + E.β * UN) (E.wc + E.β * UD) ≤ UD)

/-- Acemoglu, Section 23.5.1, MS p. 1076: symmetric MPE (some equilibrium values exist). -/
def IsSymmetricMPE (E : PersistenceEconomy) (θEN θED θCN θCD : ℝ) : Prop :=
  ∃ VN VD UN UD, IsSymmetricMPEWith E θEN θED θCN θCD VN VD UN UD

/-- The shape assumptions on `F` of Section 23.5.1, MS p. 1072, on the support `(ωlo, ∞)`:
`F' = f`, `f > 0`, `0 < F < 1`, `f` continuous, single peaked at `ωs` (strictly increasing
on `(ωlo, ωs]`, strictly decreasing on `[ωs, ∞)`), `f → 0` at infinity. -/
def deFacto_ShapeAssumptions (F f : ℝ → ℝ) (ωlo ωs : ℝ) : Prop :=
  (∀ x, ωlo < x → HasDerivAt F (f x) x) ∧ (∀ x, ωlo < x → 0 < f x) ∧
  (∀ x, ωlo < x → 0 < F x ∧ F x < 1) ∧ ContinuousOn f (Ioi ωlo) ∧
  StrictMonoOn f (Ioc ωlo ωs) ∧ StrictAntiOn f (Ici ωs) ∧ Tendsto f atTop (𝓝 0)

end Model

section Calculus

/-- Derivative of the one-period objective when the power index is affine in own investment:
`d/dt [−t + F(a + c t)·hi + (1 − F(a + c t))·lo] = −1 + c f(a + c t)(hi − lo)`. -/
theorem deFacto_hasDerivAt_payoff {F f : ℝ → ℝ} {x : ℝ → ℝ} {a c hi lo t : ℝ}
    (hx : ∀ s, x s = a + c * s) (hF : HasDerivAt F (f (x t)) (x t)) :
    HasDerivAt (fun s => deFacto_stagePayoff F (x s) s hi lo)
      (-1 + c * f (x t) * (hi - lo)) t := by
  have hxfun : x = fun s => a + c * s := funext hx
  have hlin : HasDerivAt (fun s => a + c * s) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add a
  have hF' : HasDerivAt F (f (a + c * t)) (a + c * t) := by rw [← hx t]; exact hF
  have hcomp : HasDerivAt (fun s => F (a + c * s)) (f (a + c * t) * c) t := hF'.comp t hlin
  have h := ((hcomp.mul_const (hi - lo)).const_add (lo)).sub (hasDerivAt_id t)
  have heq : (fun s => deFacto_stagePayoff F (x s) s hi lo) =
      fun s => lo + F (a + c * s) * (hi - lo) - id s := by
    funext s; rw [deFacto_stagePayoff_eq, hx s]; simp only [id]; ring
  rw [heq, hx t]
  convert h using 1
  ring

/-- Acemoglu, (23.45), MS p. 1074: the derivative of elite `i`'s objective in (23.44) is
`−1 + φ^E_N f[φ^E_N((M − 1)θ^E_N + θ_i) − φ^C_N Lθ^C_N](ΔR + βΔV^E)`. -/
theorem equation_23_45 (E : PersistenceEconomy) (θE θC VN VD t : ℝ)
    (hF : HasDerivAt E.F (E.f (deFacto_eliteIndexN E θE θC t)) (deFacto_eliteIndexN E θE θC t)) :
    HasDerivAt (fun s => deFacto_stagePayoff E.F (deFacto_eliteIndexN E θE θC s) s
        (E.Re + E.β * VN) (E.Rc + E.β * VD))
      (-1 + E.φEN * E.f (deFacto_eliteIndexN E θE θC t) * ((E.Re - E.Rc) + E.β * (VN - VD)))
      t := by
  have h := deFacto_hasDerivAt_payoff (F := E.F) (f := E.f) (hi := E.Re + E.β * VN)
    (lo := E.Rc + E.β * VD) (a := E.φEN * ((E.M - 1) * θE) - E.φCN * E.L * θC) (c := E.φEN)
    (x := deFacto_eliteIndexN E θE θC) (fun s => by unfold deFacto_eliteIndexN; ring) hF
  convert h using 1
  ring

/-- Acemoglu, (23.48), MS p. 1075: the derivative of citizen `i`'s objective in (23.46) is
`−1 + φ^C_N f[φ^E_N Mθ^E_N − φ^C_N((L − 1)θ^C_N + θ_i)](Δw + βΔV^C)` with
`ΔV^C = V^C(D) − V^C(N)` (printed `V^C(D) − V^C(E)`, a misprint). -/
theorem equation_23_48 (E : PersistenceEconomy) (θE θC UN UD t : ℝ)
    (hF : HasDerivAt E.F (E.f (deFacto_citizenIndexN E θE θC t))
      (deFacto_citizenIndexN E θE θC t)) :
    HasDerivAt (fun s => deFacto_stagePayoff E.F (deFacto_citizenIndexN E θE θC s) s
        (E.we + E.β * UN) (E.wc + E.β * UD))
      (-1 + E.φCN * E.f (deFacto_citizenIndexN E θE θC t) *
        ((E.wc - E.we) + E.β * (UD - UN))) t := by
  have h := deFacto_hasDerivAt_payoff (F := E.F) (f := E.f) (hi := E.we + E.β * UN)
    (lo := E.wc + E.β * UD) (a := E.φEN * E.M * θE - E.φCN * ((E.L - 1) * θC)) (c := -E.φCN)
    (x := deFacto_citizenIndexN E θE θC) (fun s => by unfold deFacto_citizenIndexN; ring) hF
  convert h using 1
  ring

/-- Necessary condition at a maximum over `[0, ∞)`: the derivative is `≤ 0` (complementary
slackness form of (23.45), (23.48), (23.50), (23.52)). -/
theorem deFacto_deriv_nonpos_of_max {g : ℝ → ℝ} {g' t0 : ℝ} (ht0 : 0 ≤ t0)
    (hmax : ∀ t, 0 ≤ t → g t ≤ g t0) (hg : HasDerivAt g g' t0) : g' ≤ 0 := by
  have hloc : IsLocalMaxOn g (Ici 0) t0 :=
    Filter.eventually_of_mem self_mem_nhdsWithin (fun t ht => hmax t ht)
  have hy : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) t0 := by
    apply mem_posTangentConeAt_of_segment_subset
    intro z hz
    rw [segment_eq_Icc (by linarith)] at hz
    exact le_trans ht0 hz.1
  have := hloc.hasFDerivWithinAt_nonpos hg.hasFDerivAt.hasFDerivWithinAt hy
  simpa using this

/-- Necessary condition at an interior maximum: the derivative vanishes. -/
theorem deFacto_deriv_eq_zero_of_max {g : ℝ → ℝ} {g' t0 : ℝ} (ht0 : 0 < t0)
    (hmax : ∀ t, 0 ≤ t → g t ≤ g t0) (hg : HasDerivAt g g' t0) : g' = 0 := by
  have hloc : IsLocalMax g t0 :=
    Filter.eventually_of_mem (Ici_mem_nhds ht0) (fun t ht => hmax t ht)
  exact hloc.hasDerivAt_eq_zero hg

/-- Quasi-concavity of a single-peaked density: on `[y₁, y₂] ⊆ (ωlo, ∞)`,
`f ≥ min (f y₁) (f y₂)`. -/
theorem deFacto_singlePeaked_ge_min {f : ℝ → ℝ} {ωlo ωs y₁ y₂ y : ℝ}
    (hmono : StrictMonoOn f (Ioc ωlo ωs)) (hanti : StrictAntiOn f (Ici ωs))
    (h₁ : ωlo < y₁) (hy₁ : y₁ ≤ y) (hy₂ : y ≤ y₂) : min (f y₁) (f y₂) ≤ f y := by
  rcases le_total y ωs with h | h
  · exact le_trans (min_le_left _ _)
      (hmono.monotoneOn ⟨h₁, le_trans hy₁ h⟩ ⟨lt_of_lt_of_le h₁ hy₁, h⟩ hy₁)
  · exact le_trans (min_le_right _ _)
      (hanti.antitoneOn (mem_Ici.2 h) (mem_Ici.2 (le_trans h hy₂)) hy₂)

/-- Sufficiency for the elite (correction to footnote 6, MS p. 1075): if the marginal benefit
`c f(y) B` is at least one on the whole path of indices from `θ_i = 0` to the candidate and at
most one beyond it, the candidate is a global best response over `θ_i ≥ 0`. -/
theorem deFacto_elite_global_max {F f : ℝ → ℝ} {x : ℝ → ℝ} {a c B t0 hi lo : ℝ}
    (hx : ∀ t, x t = a + c * t) (hc : 0 < c) (hB : hi - lo = B) (ht0 : 0 ≤ t0)
    (hF : ∀ y, a ≤ y → HasDerivAt F (f y) y)
    (hlow : ∀ y, a ≤ y → y ≤ x t0 → 1 ≤ c * f y * B)
    (hhigh : ∀ y, x t0 ≤ y → c * f y * B ≤ 1) :
    ∀ t, 0 ≤ t → deFacto_stagePayoff F (x t) t hi lo ≤ deFacto_stagePayoff F (x t0) t0 hi lo := by
  set g := fun s => deFacto_stagePayoff F (x s) s hi lo with hg
  have hxa : ∀ s, 0 ≤ s → a ≤ x s := fun s hs => by rw [hx s]; nlinarith
  have hder : ∀ s, 0 ≤ s → HasDerivAt g (-1 + c * f (x s) * B) s := fun s hs => by
    have := deFacto_hasDerivAt_payoff (hi := hi) (lo := lo) hx (hF _ (hxa s hs))
    rw [hB] at this; exact this
  have hcont : ContinuousOn g (Ici 0) := fun s hs => (hder s hs).continuousAt.continuousWithinAt
  have hmono : MonotoneOn g (Icc 0 t0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t0)
      (hcont.mono Icc_subset_Ici_self)
    · intro s hs
      rw [interior_Icc] at hs
      exact (hder s hs.1.le).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have h1 : x s ≤ x t0 := by rw [hx s, hx t0]; nlinarith [hs.2]
      linarith [hlow (x s) (hxa s hs.1.le) h1]
  have hanti : AntitoneOn g (Ici t0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t0)
      (hcont.mono (Ici_subset_Ici.2 ht0))
    · intro s hs
      rw [interior_Ici] at hs
      exact (hder s (le_trans ht0 (le_of_lt hs))).hasDerivWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have h1 : x t0 ≤ x s := by rw [hx s, hx t0]; nlinarith [mem_Ioi.1 hs]
      linarith [hhigh (x s) h1]
  intro t ht
  rcases le_total t t0 with h | h
  · exact hmono ⟨ht, h⟩ ⟨ht0, le_refl _⟩ h
  · exact hanti (mem_Ici.2 (le_refl _)) (mem_Ici.2 h) h

/-- Sufficiency for a citizen at `θ_i = 0`: if `F` grows at most at rate `fbar` and
`c · fbar · B ≤ 1` (with `B = lo − hi = Δw + βΔV^C ≥ 0`), investing never pays. This replaces
the local condition behind Proposition 23.9 by a global one. -/
theorem deFacto_citizen_global_max {F : ℝ → ℝ} {x : ℝ → ℝ} {x0 c B fbar hi lo : ℝ}
    (hx : ∀ t, x t = x0 - c * t) (hc : 0 ≤ c) (hB : lo - hi = B) (hB0 : 0 ≤ B)
    (hlip : ∀ y z, z ≤ y → F y - F z ≤ fbar * (y - z)) (hbound : c * fbar * B ≤ 1) :
    ∀ t, 0 ≤ t → deFacto_stagePayoff F (x t) t hi lo ≤ deFacto_stagePayoff F (x 0) 0 hi lo := by
  intro t ht
  rw [deFacto_stagePayoff_eq, deFacto_stagePayoff_eq, hx t, hx 0]
  have hl := hlip x0 (x0 - c * t) (by nlinarith)
  have h1 : (F x0 - F (x0 - c * t)) * B ≤ fbar * (x0 - (x0 - c * t)) * B :=
    mul_le_mul_of_nonneg_right hl hB0
  have h2 : fbar * (x0 - (x0 - c * t)) * B = t * (c * fbar * B) := by ring
  have h3 : t * (c * fbar * B) ≤ t := by nlinarith
  have h4 : hi - lo = -B := by linarith
  rw [h4]
  simp only [mul_zero, sub_zero]
  nlinarith

/-- Necessity of the decreasing branch (the content of the book's second-order condition): at
an interior global best response the index lies weakly above the mode `ωs` of `f`. -/
theorem deFacto_on_decreasing_branch {F f : ℝ → ℝ} {x : ℝ → ℝ} {a c B t0 hi lo ωlo ωs : ℝ}
    (hx : ∀ t, x t = a + c * t) (hc : 0 < c) (hB : hi - lo = B) (hB0 : 0 < B) (ht0 : 0 ≤ t0)
    (hmax : ∀ t, 0 ≤ t → deFacto_stagePayoff F (x t) t hi lo ≤
      deFacto_stagePayoff F (x t0) t0 hi lo)
    (hF : ∀ y, ωlo < y → HasDerivAt F (f y) y) (hxt0 : ωlo < x t0)
    (hfoc : c * f (x t0) * B = 1) (hmono : StrictMonoOn f (Ioc ωlo ωs)) : ωs ≤ x t0 := by
  by_contra hlt'
  have hlt := not_le.1 hlt'
  set t1 := t0 + (ωs - x t0) / c with ht1
  have hd : 0 < (ωs - x t0) / c := div_pos (by linarith) hc
  have ht01 : t0 < t1 := by linarith
  have hxt1 : x t1 = ωs := by
    have h := hx t0
    rw [hx t1, ht1, mul_add, mul_div_cancel₀ _ hc.ne']; linarith
  set g := fun s => deFacto_stagePayoff F (x s) s hi lo
  have hxin : ∀ s, t0 ≤ s → s ≤ t1 → x t0 ≤ x s ∧ x s ≤ ωs := fun s h1 h2 => by
    constructor
    · rw [hx s, hx t0]; nlinarith
    · rw [← hxt1, hx s, hx t1]; nlinarith
  have hder : ∀ s, t0 ≤ s → s ≤ t1 → HasDerivAt g (-1 + c * f (x s) * B) s := fun s h1 h2 => by
    have := deFacto_hasDerivAt_payoff (hi := hi) (lo := lo) hx
      (hF _ (lt_of_lt_of_le hxt0 (hxin s h1 h2).1))
    rw [hB] at this; exact this
  have hsm : StrictMonoOn g (Icc t0 t1) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc t0 t1)
    · exact fun s hs => (hder s hs.1 hs.2).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hder s hs.1.le hs.2.le).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hlt' : x t0 < x s := by rw [hx s, hx t0]; nlinarith [hs.1]
      have hle : x s ≤ ωs := (hxin s hs.1.le hs.2.le).2
      have hfs : f (x t0) < f (x s) := hmono ⟨hxt0, hlt.le⟩ ⟨lt_trans hxt0 hlt', hle⟩ hlt'
      have : c * f (x t0) * B < c * f (x s) * B := by
        have := mul_lt_mul_of_pos_left hfs hc
        exact mul_lt_mul_of_pos_right this hB0
      linarith
  have := hsm ⟨le_refl _, ht01.le⟩ ⟨ht01.le, le_refl _⟩ ht01
  have h2 := hmax t1 (by linarith)
  exact absurd h2 (not_le.2 this)

/-- Value differences in the two-state chain: if `V_s = lo − θ_s + p_s B` with
`B = hi − lo`, then `ΔV = V_N − V_D = θ_D − θ_N + (p_N − p_D) B`. -/
theorem deFacto_value_diff {F : ℝ → ℝ} {xN xD θN θD hi lo VN VD : ℝ}
    (hVN : VN = deFacto_stagePayoff F xN θN hi lo)
    (hVD : VD = deFacto_stagePayoff F xD θD hi lo) :
    VN - VD = θD - θN + (F xN - F xD) * (hi - lo) := by
  rw [hVN, hVD, deFacto_stagePayoff_eq, deFacto_stagePayoff_eq]; ring

end Calculus

section Logistic

/-- The logistic distribution `F(x) = 1/(1 + e^{−x})`: a concrete `F` satisfying the shape
assumptions of MS p. 1072 (with any `ωlo`, mode `0`). -/
noncomputable def deFacto_logisticF (x : ℝ) : ℝ := 1 / (1 + Real.exp (-x))

/-- Its density `f(x) = 1/(e^x + 2 + e^{−x})`. -/
noncomputable def deFacto_logisticDensity (x : ℝ) : ℝ := 1 / (Real.exp x + 2 + Real.exp (-x))

theorem deFacto_logistic_hasDerivAt (x : ℝ) :
    HasDerivAt deFacto_logisticF (deFacto_logisticDensity x) x := by
  have h1 : HasDerivAt (fun y => 1 + Real.exp (-y)) (-Real.exp (-x)) x := by
    have := ((hasDerivAt_neg x).exp).const_add 1
    simpa using this
  have hpos : 1 + Real.exp (-x) ≠ 0 := by positivity
  have h2 := h1.inv hpos
  have heq : (fun y => 1 + Real.exp (-y))⁻¹ = deFacto_logisticF := by
    funext y; simp [deFacto_logisticF]
  rw [heq] at h2
  convert h2 using 1
  unfold deFacto_logisticDensity
  have hx : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hpos2 : Real.exp x + 2 + Real.exp (-x) ≠ 0 := by positivity
  field_simp
  nlinarith [hx]

theorem deFacto_logisticDensity_pos (x : ℝ) : 0 < deFacto_logisticDensity x := by
  unfold deFacto_logisticDensity; positivity

theorem deFacto_logisticDensity_eq_cosh (x : ℝ) :
    deFacto_logisticDensity x = 1 / (2 * Real.cosh x + 2) := by
  unfold deFacto_logisticDensity; rw [Real.cosh_eq]; ring_nf

theorem deFacto_logisticDensity_le (x : ℝ) : deFacto_logisticDensity x ≤ 1 / 4 := by
  rw [deFacto_logisticDensity_eq_cosh]
  have := Real.one_le_cosh x
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem deFacto_logisticF_bounds (x : ℝ) : 0 < deFacto_logisticF x ∧ deFacto_logisticF x < 1 := by
  unfold deFacto_logisticF
  have he := Real.exp_pos (-x)
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]; linarith

/-- The logistic distribution satisfies the shape assumptions with mode `0`, for every `ωlo`. -/
theorem deFacto_logistic_shape (ωlo : ℝ) :
    deFacto_ShapeAssumptions deFacto_logisticF deFacto_logisticDensity ωlo 0 := by
  refine ⟨fun x _ => deFacto_logistic_hasDerivAt x, fun x _ => deFacto_logisticDensity_pos x,
    fun x _ => deFacto_logisticF_bounds x, ?_, ?_, ?_, ?_⟩
  · have : Continuous deFacto_logisticDensity :=
      continuous_const.div (by fun_prop) (fun x => by positivity)
    exact this.continuousOn
  · intro x hx y hy hxy
    rw [deFacto_logisticDensity_eq_cosh, deFacto_logisticDensity_eq_cosh]
    have : Real.cosh y < Real.cosh x := by
      rw [Real.cosh_lt_cosh, abs_of_nonpos hx.2, abs_of_nonpos hy.2]; linarith
    apply one_div_lt_one_div_of_lt (by positivity); linarith
  · intro x hx y hy hxy
    rw [deFacto_logisticDensity_eq_cosh, deFacto_logisticDensity_eq_cosh]
    have : Real.cosh x < Real.cosh y := by
      rw [Real.cosh_lt_cosh, abs_of_nonneg (mem_Ici.1 hx), abs_of_nonneg (mem_Ici.1 hy)]
      exact hxy
    apply one_div_lt_one_div_of_lt (by positivity); linarith
  · have hle : ∀ x, deFacto_logisticDensity x ≤ Real.exp (-x) := fun x => by
      unfold deFacto_logisticDensity
      rw [div_le_iff₀ (by positivity), Real.exp_neg]
      have := Real.exp_pos x
      have hx : (Real.exp x)⁻¹ * Real.exp x = 1 := inv_mul_cancel₀ this.ne'
      have : 0 < (Real.exp x)⁻¹ := inv_pos.2 this
      nlinarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      Real.tendsto_exp_neg_atTop_nhds_zero (fun x => (deFacto_logisticDensity_pos x).le) hle

/-- The logistic `F` is `1/4`-Lipschitz (its density is at most `1/4`). -/
theorem deFacto_logistic_lipschitz (y z : ℝ) (hzy : z ≤ y) :
    deFacto_logisticF y - deFacto_logisticF z ≤ 1 / 4 * (y - z) := by
  have hd : Differentiable ℝ deFacto_logisticF :=
    fun x => (deFacto_logistic_hasDerivAt x).differentiableAt
  apply image_sub_le_mul_sub_of_deriv_le hd _ hzy
  intro x
  rw [(deFacto_logistic_hasDerivAt x).deriv]
  exact deFacto_logisticDensity_le x

end Logistic

end Acemoglu.PoliticalInstitutions
