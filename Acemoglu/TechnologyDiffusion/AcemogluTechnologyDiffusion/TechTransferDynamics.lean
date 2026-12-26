/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluTechnologyDiffusion.TechTransfer

/-! # Technology transfer: transitional dynamics and stability (Proposition 18.4, second part)

Acemoglu, *Introduction to Modern Economic Growth*, Proposition 18.4 (MS p. 715), stability
half, and Exercise 18.11 (MS p. 746).

Along an equilibrium in which free entry binds (positive research at every date), write
`m = (N_j/N)^φ` (the state, so `V_j = ζm/η`) and `c = C_j/N_j` (the jump variable).

* The equilibrium conditions reduce to the autonomous planar system
  `ṁ = φ(η(κ−c)/ζ − gm)`, `ċ = c([π̄η/(ζm) + φ(n−g) − ρ]/θ − n)`, `n = η(κ−c)/(ζm)`
  (`techTransfer_reduced_dynamics`, fields `techTransfer_F1`, `techTransfer_F2`; the growth
  rate of `m` is `techTransfer_m_hasDerivAt`). The interest rate is `r = π̄/V + V̇/V`.
* Its unique interior steady state is `m* = ηπ̄/(ζr*) = (ν*)^φ`, `c* = κ − gπ̄/r*`
  (`techTransfer_steady_FG`).
* **Local saddle-path stability** (`proposition_18_4_local`): the Jacobian at the steady state
  (`techTransfer_jacobian`, partial derivatives proved) has determinant `−φc*r*η/(θζm*) < 0`, so
  one negative and one positive eigenvalue (`techTransfer_saddle_eigen`) for one state and one
  jump variable — the saddle-path criterion of Theorem 7.18.
* **Global stability** (deferred): stated as `techTransfer_GlobalStability` — every equilibrium
  with binding free entry has `N_j/N → ν*`. The book gives only a sketch. Proved instance
  (`techTransfer_globalStability_instance`): logarithmic utility (`θ = 1`) and no labour income
  (`κ = π̄`); then the TVC gives `C = ρN_jV_j`, and `m` obeys the linear equation
  `ṁ = φ(ηπ̄/ζ − (ρ+g)m)`, so it converges for every initial condition; the hypothesis is not
  vacuous there (`techTransfer_globalStability_instance_nonvacuous`).
  `proposition_18_4_stability` and `exercise_18_11` apply the hypothesis.
-/

namespace Acemoglu.TechnologyDiffusion

open Filter Topology Set MeasureTheory
open Acemoglu.ExpandingVariety

section TechTransferDynamics

/-- `(a/b)^φ = 1/(b/a)^φ` for `a, b > 0`. -/
theorem techTransfer_rpow_div_flip {a b φ : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a / b) ^ φ = 1 / (b / a) ^ φ := by
  rw [one_div, ← Real.inv_rpow (by positivity), inv_div]

/-- The growth of `m = (N_j/N)^φ`: `ṁ = φm(Ṅ_j/N_j − g)`, with `Ṅ_j = η(N/N_j)^φZ_j` (18.9). -/
theorem techTransfer_m_hasDerivAt {η ζ φ prof κ ρ θ Nj0 N0 g : ℝ} {Nj C Z r V : ℝ → ℝ}
    (hE : TechTransferEquilibrium η ζ φ prof κ ρ θ Nj0 (techTransfer_world N0 g) Nj C Z r V)
    (hN0 : 0 < N0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => (Nj s / techTransfer_world N0 g s) ^ φ)
      (φ * (Nj t / techTransfer_world N0 g t) ^ φ *
        (η * (techTransfer_world N0 g t / Nj t) ^ φ * Z t / Nj t - g)) t := by
  have hw := techTransfer_world_pos hN0 (g := g) t
  have hn := hE.nj_pos t ht
  have hf := (hE.ndot t ht).div (equation_18_10 N0 g t) hw.ne'
  have ha : 0 < Nj t / techTransfer_world N0 g t := by positivity
  have h := hf.rpow_const (p := φ) (Or.inl ha.ne')
  simp only [Pi.div_apply] at h
  convert h using 1
  rw [Real.rpow_sub_one ha.ne']
  generalize (Nj t / techTransfer_world N0 g t) ^ φ = P
  generalize (techTransfer_world N0 g t / Nj t) ^ φ = Q
  field_simp

/-- The first component of the reduced system: `ṁ = φ(η(κ−c)/ζ − gm)`. -/
noncomputable def techTransfer_F1 (η ζ φ κ g m c : ℝ) : ℝ := φ * (η * (κ - c) / ζ - g * m)

/-- The second component of the reduced system:
`ċ = c([π̄η/(ζm) + φ(η(κ−c)/(ζm) − g) − ρ]/θ − η(κ−c)/(ζm))`. -/
noncomputable def techTransfer_F2 (η ζ φ prof κ ρ θ g m c : ℝ) : ℝ :=
  c * ((prof * η / (ζ * m) + φ * (η * (κ - c) / (ζ * m) - g) - ρ) / θ -
    η * (κ - c) / (ζ * m))

/-- Acemoglu, Proposition 18.4 and Exercise 18.11, MS pp. 715, 746: **the reduced dynamics**.
Along an equilibrium in which free entry binds at every date, `m = (N_j/N)^φ` and
`c = C_j/N_j` solve `ṁ = F₁(m, c)`, `ċ = F₂(m, c)` at every `t > 0`. The interest rate is
recovered from (13.8) and `V_j = ζm/η`: `r = π̄η/(ζm) + ṁ/m`. -/
theorem techTransfer_reduced_dynamics {η ζ φ prof κ ρ θ Nj0 N0 g : ℝ} {Nj C Z r V : ℝ → ℝ}
    (hE : TechTransferEquilibrium η ζ φ prof κ ρ θ Nj0 (techTransfer_world N0 g) Nj C Z r V)
    (hη : 0 < η) (hζ : 0 < ζ) (hθ : 0 < θ) (hN0 : 0 < N0)
    (hbind : ∀ t, 0 ≤ t → η * (techTransfer_world N0 g t / Nj t) ^ φ * V t = ζ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => (Nj s / techTransfer_world N0 g s) ^ φ)
        (techTransfer_F1 η ζ φ κ g ((Nj t / techTransfer_world N0 g t) ^ φ) (C t / Nj t)) t ∧
      HasDerivAt (fun s => C s / Nj s)
        (techTransfer_F2 η ζ φ prof κ ρ θ g ((Nj t / techTransfer_world N0 g t) ^ φ)
          (C t / Nj t)) t := by
  have hmd0 := techTransfer_m_hasDerivAt hE hN0 ht.le
  set m : ℝ → ℝ := fun s => (Nj s / techTransfer_world N0 g s) ^ φ with hmdef
  clear_value m
  rw [show (Nj t / techTransfer_world N0 g t) ^ φ = m t by rw [hmdef]] at hmd0 ⊢
  have hw : ∀ s, 0 < techTransfer_world N0 g s := techTransfer_world_pos hN0
  have hmpos : ∀ s, 0 ≤ s → 0 < m s := fun s hs => by
    have := hE.nj_pos s hs; have := hw s; rw [hmdef]; positivity
  have hflip : ∀ s, 0 ≤ s → (techTransfer_world N0 g s / Nj s) ^ φ = 1 / m s := fun s hs => by
    rw [hmdef]; exact techTransfer_rpow_div_flip (hw s) (hE.nj_pos s hs)
  have hn := hE.nj_pos t ht.le
  have hmt := hmpos t ht.le
  have hC := hE.c_pos t ht.le
  have hZ : Z t = (κ * Nj t - C t) / ζ := by
    rw [eq_div_iff hζ.ne']; linarith [hE.resource t ht.le]
  -- the growth of `N_j`
  have hNj' : η * (techTransfer_world N0 g t / Nj t) ^ φ * Z t =
      Nj t * (η * (κ - C t / Nj t) / (ζ * m t)) := by
    rw [hflip t ht.le, hZ]; field_simp
  have hmd := hmd0
  rw [hNj'] at hmd
  have hF1 : φ * m t * (Nj t * (η * (κ - C t / Nj t) / (ζ * m t)) / Nj t - g) =
      techTransfer_F1 η ζ φ κ g (m t) (C t / Nj t) := by
    unfold techTransfer_F1; field_simp
  rw [hF1] at hmd
  refine ⟨hmd, ?_⟩
  -- the interest rate from the HJB equation
  have hVeq : ∀ s, 0 ≤ s → V s = ζ * m s / η := fun s hs => by
    have h := hbind s hs
    rw [hflip s hs] at h
    have := hmpos s hs
    field_simp at h ⊢
    linarith
  have hVm : HasDerivAt V (ζ * techTransfer_F1 η ζ φ κ g (m t) (C t / Nj t) / η) t := by
    have h1 := (hmd.const_mul ζ).div_const η
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with s hs using hVeq s hs.le
  have hhjb := (equation_13_8 hE.r_cont continuous_const hE.value ht.le).2 ht
  have hr := hhjb.unique hVm
  rw [hVeq t ht.le] at hr
  have hr' : r t = prof * η / (ζ * m t) +
      φ * (η * (κ - C t / Nj t) / (ζ * m t) - g) := by
    unfold techTransfer_F1 at hr
    field_simp at hr ⊢
    linarith
  have hc := (hE.euler t ht.le).div (hE.ndot t ht.le) hn.ne'
  rw [hNj', hr'] at hc
  convert hc using 1
  unfold techTransfer_F2
  field_simp

/-- The steady state of the reduced system: `m* = ηπ̄/(ζr*)` (`= (ν*)^φ`). -/
noncomputable def techTransfer_mstar (η ζ prof r : ℝ) : ℝ := η * prof / (ζ * r)

/-- The steady state of the reduced system: `c* = κ − gπ̄/r*`. -/
noncomputable def techTransfer_cstar (κ prof g r : ℝ) : ℝ := κ - g * prof / r

/-- Acemoglu, Proposition 18.4, MS p. 715: `(m*, c*)` is a steady state of the reduced system,
and `m* = (ν*)^φ`. -/
theorem techTransfer_steady_FG {η ζ φ prof κ ρ θ g : ℝ} (hη : 0 < η) (hζ : 0 < ζ) (hφ : 0 < φ)
    (hprof : 0 < prof) (hθ : 0 < θ) (hr : 0 < techTransfer_rstar ρ θ g) :
    techTransfer_F1 η ζ φ κ g (techTransfer_mstar η ζ prof (techTransfer_rstar ρ θ g))
        (techTransfer_cstar κ prof g (techTransfer_rstar ρ θ g)) = 0 ∧
      techTransfer_F2 η ζ φ prof κ ρ θ g (techTransfer_mstar η ζ prof (techTransfer_rstar ρ θ g))
        (techTransfer_cstar κ prof g (techTransfer_rstar ρ θ g)) = 0 ∧
      techTransfer_mstar η ζ prof (techTransfer_rstar ρ θ g) =
        techTransfer_nu η ζ φ prof (techTransfer_rstar ρ θ g) ^ φ := by
  set rs := techTransfer_rstar ρ θ g with hrs
  have hrs' : rs = ρ + θ * g := rfl
  refine ⟨?_, ?_, (techTransfer_nu_rpow hη hζ hφ hprof hr).symm⟩
  · unfold techTransfer_F1 techTransfer_mstar techTransfer_cstar
    field_simp; ring
  · unfold techTransfer_F2 techTransfer_mstar techTransfer_cstar
    have e1 : prof * η / (ζ * (η * prof / (ζ * rs))) = rs := by field_simp
    have e2 : η * (κ - (κ - g * prof / rs)) / (ζ * (η * prof / (ζ * rs))) = g := by
      field_simp; ring
    rw [e1, e2, hrs']
    field_simp
    ring

/-- A real `2 × 2` matrix `[[a, b], [c, d]]` with negative determinant has one negative and one
positive real eigenvalue: its characteristic polynomial factors as `(λ − λ₁)(λ − λ₂)` with
`λ₁ < 0 < λ₂`. -/
theorem techTransfer_saddle_eigen {a b c d : ℝ} (hdet : a * d - b * c < 0) :
    ∃ l1 l2 : ℝ, l1 < 0 ∧ 0 < l2 ∧ ∀ l, (a - l) * (d - l) - b * c = (l - l1) * (l - l2) := by
  set τ := a + d
  set D := a * d - b * c
  have hdisc : 0 ≤ τ ^ 2 - 4 * D := by nlinarith [sq_nonneg τ]
  set s := Real.sqrt (τ ^ 2 - 4 * D)
  have hs : s ^ 2 = τ ^ 2 - 4 * D := Real.sq_sqrt hdisc
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsτ : |τ| < s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  refine ⟨(τ - s) / 2, (τ + s) / 2, ?_, ?_, fun l => ?_⟩
  · have := le_abs_self τ; linarith
  · have := neg_abs_le τ; linarith
  · have e : (l - (τ - s) / 2) * (l - (τ + s) / 2) = l ^ 2 - τ * l + (τ ^ 2 - s ^ 2) / 4 := by
      ring
    rw [e, hs]
    simp only [τ, D]
    ring

/-- Acemoglu, Proposition 18.4, MS p. 715: **the Jacobian of the reduced system at the steady
state**. The four partial derivatives at `(m*, c*)` are `∂F₁/∂m = −φg`, `∂F₁/∂c = −φη/ζ`,
`∂F₂/∂m = c*(g − (r* + φg)/θ)/m*`, `∂F₂/∂c = c*(η/(ζm*))(1 − φ/θ)`. -/
theorem techTransfer_jacobian {η ζ φ prof κ ρ θ g : ℝ} (hη : 0 < η) (hζ : 0 < ζ)
    (hprof : 0 < prof) (hθ : 0 < θ) (hr : 0 < techTransfer_rstar ρ θ g) :
    let rs := techTransfer_rstar ρ θ g
    let ms := techTransfer_mstar η ζ prof rs
    let cs := techTransfer_cstar κ prof g rs
    HasDerivAt (fun m => techTransfer_F1 η ζ φ κ g m cs) (-(φ * g)) ms ∧
      HasDerivAt (fun c => techTransfer_F1 η ζ φ κ g ms c) (-(φ * η / ζ)) cs ∧
      HasDerivAt (fun m => techTransfer_F2 η ζ φ prof κ ρ θ g m cs)
        (cs * (g - (rs + φ * g) / θ) / ms) ms ∧
      HasDerivAt (fun c => techTransfer_F2 η ζ φ prof κ ρ θ g ms c)
        (cs * (η / (ζ * ms)) * (1 - φ / θ)) cs := by
  intro rs ms cs
  have hrs0 : 0 < rs := hr
  have hms : 0 < ms := by simp only [ms, techTransfer_mstar]; positivity
  have e1 : prof * η / (ζ * ms) = rs := by simp only [ms, techTransfer_mstar]; field_simp
  have e2 : η * (κ - cs) / (ζ * ms) = g := by
    simp only [ms, cs, techTransfer_mstar, techTransfer_cstar]; field_simp; ring
  have hrs' : rs = ρ + θ * g := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold techTransfer_F1
    have h := (((hasDerivAt_id' ms).const_mul g).const_sub (η * (κ - cs) / ζ)).const_mul φ
    convert h using 1; ring
  · unfold techTransfer_F1
    have h := ((((hasDerivAt_id' cs).const_sub κ).const_mul η).div_const ζ |>.sub_const
      (g * ms)).const_mul φ
    convert h using 1; ring
  · unfold techTransfer_F2
    -- `F₂(m, c*) = c*((π̄η/ζ + φη(κ−c*)/ζ)/(θ m) − (φg + ρ)/θ − η(κ−c*)/(ζ m))`
    have hinv := (hasDerivAt_inv hms.ne')
    have h := ((hinv.const_mul ((prof * η / ζ + φ * (η * (κ - cs) / ζ)) / θ -
      η * (κ - cs) / ζ)).sub_const ((φ * g + ρ) / θ)).const_mul cs
    have heq : (fun m => cs * ((prof * η / (ζ * m) + φ * (η * (κ - cs) / (ζ * m) - g) - ρ) / θ -
        η * (κ - cs) / (ζ * m))) = fun m => cs * (((prof * η / ζ + φ * (η * (κ - cs) / ζ)) / θ -
        η * (κ - cs) / ζ) * m⁻¹ - (φ * g + ρ) / θ) := by
      funext m
      rcases eq_or_ne m 0 with hm | hm
      · subst hm; simp; ring
      · field_simp; ring
    rw [heq]
    convert h using 1
    have e1' : prof * η / ζ = rs * ms := by rw [← e1]; field_simp
    have e2' : η * (κ - cs) / ζ = g * ms := by rw [← e2]; field_simp
    rw [e1', e2']
    field_simp
    ring
  · unfold techTransfer_F2
    have hlin : HasDerivAt (fun c => (prof * η / (ζ * ms) + φ * (η * (κ - c) / (ζ * ms) - g) - ρ)
        / θ - η * (κ - c) / (ζ * ms)) ((φ * (η * (-1) / (ζ * ms))) / θ - η * (-1) / (ζ * ms))
        cs := by
      have hk := (((hasDerivAt_id' cs).const_sub κ).const_mul η).div_const (ζ * ms)
      have h := (((hk.sub_const g).const_mul φ).const_add (prof * η / (ζ * ms))).sub_const ρ
        |>.div_const θ |>.sub hk
      convert h using 1
    have h := (hasDerivAt_id' cs).mul hlin
    convert h using 1
    rw [e1, e2, hrs']
    field_simp
    ring

/-- Acemoglu, Proposition 18.4 and Exercise 18.11, MS pp. 715, 746: **local saddle-path
stability**. If `g > 0`, `r* = ρ + θg > 0` and `gπ̄ < r*κ` (so `c* > 0`), the Jacobian of the
reduced system at `(m*, c*)` has determinant `−φ c* (η/(ζm*)) r*/θ < 0`; hence it has one
negative and one positive eigenvalue, matching the one state variable `m` and the one jump
variable `c` (Theorem 7.18): the steady state is locally saddle-path stable. -/
theorem proposition_18_4_local {η ζ φ prof κ ρ θ g : ℝ} (hη : 0 < η) (hζ : 0 < ζ) (hφ : 0 < φ)
    (hprof : 0 < prof) (hθ : 0 < θ) (hr : 0 < techTransfer_rstar ρ θ g)
    (hκ : g * prof < techTransfer_rstar ρ θ g * κ) :
    let rs := techTransfer_rstar ρ θ g
    let ms := techTransfer_mstar η ζ prof rs
    let cs := techTransfer_cstar κ prof g rs
    (-(φ * g)) * (cs * (η / (ζ * ms)) * (1 - φ / θ)) -
        (-(φ * η / ζ)) * (cs * (g - (rs + φ * g) / θ) / ms) =
        -(φ * cs * (η / (ζ * ms)) * rs / θ) ∧
      (-(φ * g)) * (cs * (η / (ζ * ms)) * (1 - φ / θ)) -
        (-(φ * η / ζ)) * (cs * (g - (rs + φ * g) / θ) / ms) < 0 ∧
      ∃ l1 l2 : ℝ, l1 < 0 ∧ 0 < l2 ∧ ∀ l, (-(φ * g) - l) *
        (cs * (η / (ζ * ms)) * (1 - φ / θ) - l) - (-(φ * η / ζ)) *
        (cs * (g - (rs + φ * g) / θ) / ms) = (l - l1) * (l - l2) := by
  intro rs ms cs
  have hms : 0 < ms := by simp only [ms, techTransfer_mstar]; positivity
  have hcs : 0 < cs := by
    simp only [cs, techTransfer_cstar]; rw [sub_pos, div_lt_iff₀ hr]; linarith
  have hdet : (-(φ * g)) * (cs * (η / (ζ * ms)) * (1 - φ / θ)) -
      (-(φ * η / ζ)) * (cs * (g - (rs + φ * g) / θ) / ms) =
      -(φ * cs * (η / (ζ * ms)) * rs / θ) := by
    field_simp; ring
  have hneg : -(φ * cs * (η / (ζ * ms)) * rs / θ) < 0 := by
    have : 0 < φ * cs * (η / (ζ * ms)) * rs / θ := by positivity
    linarith
  exact ⟨hdet, hdet ▸ hneg, techTransfer_saddle_eigen (hdet ▸ hneg)⟩

/-- Acemoglu, Proposition 18.4 (second part), MS p. 715: **global stability, as a hypothesis**
(deferred: the book gives only a sketch, and the global phase-plane argument for the planar
system of `techTransfer_reduced_dynamics` is not formalised). For the world path
`N(t) = N(0)e^{gt}`, every country equilibrium in which free entry binds at every date (positive
research) has `N_j(t)/N(t) → ν*`. Instance: `techTransfer_globalStability_instance`. -/
def techTransfer_GlobalStability (η ζ φ prof κ ρ θ N0 g : ℝ) : Prop :=
  ∀ (Nj0 : ℝ) (Nj C Z r V : ℝ → ℝ),
    TechTransferEquilibrium η ζ φ prof κ ρ θ Nj0 (techTransfer_world N0 g) Nj C Z r V →
    (∀ t, 0 ≤ t → η * (techTransfer_world N0 g t / Nj t) ^ φ * V t = ζ) →
    Tendsto (fun t => Nj t / techTransfer_world N0 g t) atTop
      (𝓝 (techTransfer_nu η ζ φ prof (techTransfer_rstar ρ θ g)))

/-- **A proved instance of `techTransfer_GlobalStability`**: logarithmic utility (`θ = 1`) and
no labour income (`κ = π̄`). The Euler equation gives `C = C(0)e^{R(t)−ρt}`
(`R = ∫_0 r`); free entry gives `Ṅ_jV_j = ζZ_j`, so the discounted wealth `e^{−R}N_jV_j` falls at
rate `C(0)e^{−ρt}`; the TVC then forces `C = ρN_jV_j`, and `m = (N_j/N)^φ` solves the linear
equation `ṁ = φ(ηπ̄/ζ − (ρ+g)m)`, converging to `m* = (ν*)^φ` from any `m(0) > 0`. -/
theorem techTransfer_globalStability_instance {η ζ φ prof ρ N0 g : ℝ} (hη : 0 < η)
    (hζ : 0 < ζ) (hφ : 0 < φ) (hprof : 0 < prof) (hρ : 0 < ρ) (hN0 : 0 < N0) (hg : 0 < g) :
    techTransfer_GlobalStability η ζ φ prof prof ρ 1 N0 g := by
  intro Nj0 Nj C Z r V hE hbind
  have hw : ∀ s, 0 < techTransfer_world N0 g s := techTransfer_world_pos hN0
  set m : ℝ → ℝ := fun s => (Nj s / techTransfer_world N0 g s) ^ φ with hmdef
  have hmpos : ∀ s, 0 ≤ s → 0 < m s := fun s hs => by
    have := hE.nj_pos s hs; have := hw s; simp only [hmdef]; positivity
  have hflip : ∀ s, 0 ≤ s → (techTransfer_world N0 g s / Nj s) ^ φ = 1 / m s := fun s hs =>
    techTransfer_rpow_div_flip (hw s) (hE.nj_pos s hs)
  have hVeq : ∀ s, 0 ≤ s → V s = ζ * m s / η := fun s hs => by
    have h := hbind s hs
    rw [hflip s hs] at h
    have := hmpos s hs
    field_simp at h ⊢
    linarith
  set R : ℝ → ℝ := fun x => ∫ τ in (0 : ℝ)..x, r τ with hRdef
  have hRd : ∀ x, HasDerivAt R (r x) x := fun x => labEquip_cum_hasDerivAt hE.r_cont x
  -- (a) the Euler equation with `θ = 1`
  have hCsol : ∀ t, 0 ≤ t → C t = C 0 * Real.exp (R t - ρ * t) := fun t ht => by
    have h := Acemoglu.NeoclassicalGrowth.household_linear_ode (b := fun s => r s - ρ)
      (hE.r_cont.sub continuous_const) (y := C)
      (fun s hs => (hE.euler s hs).congr_deriv (by ring)) ht
    rw [h, intervalIntegral.integral_sub (hE.r_cont.intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      mul_comm t]
  -- the growth of `m`
  have hmd : ∀ t, 0 ≤ t → HasDerivAt m (φ * m t *
      (η * (techTransfer_world N0 g t / Nj t) ^ φ * Z t / Nj t - g)) t := fun t ht =>
    techTransfer_m_hasDerivAt hE hN0 ht
  -- (b) discounted wealth `D = e^{−R} N_j ζ m/η` (equal to `e^{−R} N_j V_j` on `[0, ∞)`)
  set A : ℝ → ℝ := fun s => Nj s * (ζ * m s / η) with hAdef
  set D : ℝ → ℝ := fun s => Real.exp (-R s) * A s with hDdef
  have hAd : ∀ t, 0 ≤ t → HasDerivAt A (r t * A t - prof * Nj t + ζ * Z t) t := fun t ht => by
    have hn := hE.nj_pos t ht
    have hmt := hmpos t ht
    have h1 := (hE.ndot t ht).mul (((hmd t ht).const_mul ζ).div_const η)
    -- the HJB equation identifies `ṁ`: `ζṁ/η = rV − π̄` from the right
    have hV1 : HasDerivWithinAt V (ζ * (φ * m t * (η * (techTransfer_world N0 g t / Nj t) ^ φ *
        Z t / Nj t - g)) / η) (Ici t) t :=
      (((hmd t ht).const_mul ζ).div_const η).hasDerivWithinAt.congr_of_mem
        (fun y hy => hVeq y (ht.trans hy)) (Set.mem_Ici.mpr le_rfl)
    have hV2 := (equation_13_8 hE.r_cont continuous_const hE.value ht).1
    have heq := (uniqueDiffWithinAt_Ici t).eq_deriv _ hV1 hV2
    rw [hVeq t ht] at heq
    convert h1 using 1
    rw [heq, hflip t ht]
    simp only [A]
    field_simp
    ring
  have hDd : ∀ t, 0 ≤ t → HasDerivAt D (-(C 0 * Real.exp (-(ρ * t)))) t := fun t ht => by
    have h := ((hRd t).neg.exp).mul (hAd t ht)
    convert h using 1
    have hres := hE.resource t ht
    have hC := hCsol t ht
    have hZ : ζ * Z t = prof * Nj t - C t := by linarith
    simp only [Pi.neg_apply]
    rw [hZ, hC, show R t - ρ * t = R t + -(ρ * t) by ring, Real.exp_add]
    have : Real.exp (-R t) * Real.exp (R t) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (C 0 * Real.exp (-(ρ * t))) * this
  have hGd : ∀ t, 0 ≤ t → HasDerivAt (fun s => D s - C 0 * Real.exp (-(ρ * s)) / ρ) 0 t :=
    fun t ht => by
      have h := (hDd t ht).sub
        (((((hasDerivAt_id' t).const_mul ρ).neg).exp.const_mul (C 0)).div_const ρ)
      convert h using 1
      simp only [Pi.neg_apply]
      field_simp
      ring
  have hDsol : ∀ t, 0 ≤ t →
      D t = D 0 - C 0 / ρ + C 0 * Real.exp (-(ρ * t)) / ρ := fun t ht => by
    have hcont : ContinuousOn (fun s => D s - C 0 * Real.exp (-(ρ * s)) / ρ) (Icc 0 t) :=
      fun x hx => (hGd x hx.1).continuousAt.continuousWithinAt
    have h := constant_of_has_deriv_right_zero hcont
      (fun x hx => (hGd x hx.1).hasDerivWithinAt) t (Set.mem_Icc.mpr ⟨ht, le_rfl⟩)
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at h
    linarith
  -- (c) the TVC: `D → D(0) − C(0)/ρ`, so `C(0) = ρD(0)`
  have hlim : Tendsto D atTop (𝓝 (D 0 - C 0 / ρ)) := by
    have h : Tendsto (fun t => D 0 - C 0 / ρ + C 0 * Real.exp (-(ρ * t)) / ρ) atTop
        (𝓝 (D 0 - C 0 / ρ + C 0 * 0 / ρ)) := by
      refine (tendsto_const_nhds.add ((tendsto_const_nhds.mul ?_).div_const ρ))
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hρ)
    rw [mul_zero, zero_div, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (hDsol t ht).symm
  have htvc : Tendsto D atTop (𝓝 0) := by
    refine hE.tvc.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [D, A, hRdef]
    rw [hVeq t ht]
  have hC0 : C 0 = ρ * D 0 := by
    have := tendsto_nhds_unique hlim htvc
    field_simp at this
    linarith
  -- (d) hence `C = ρA` on `[0, ∞)`
  have hCA : ∀ t, 0 ≤ t → C t = ρ * A t := fun t ht => by
    have h1 := hDsol t ht
    rw [hC0] at h1
    have h2 : D t = D 0 * Real.exp (-(ρ * t)) := by rw [h1]; field_simp; ring
    have h3 : A t = Real.exp (R t) * D t := by
      simp only [D]; rw [← mul_assoc, ← Real.exp_add]; simp
    rw [hCsol t ht, hC0, h3, h2]
    have hR0 : R 0 = 0 := by simp [hRdef]
    have hD0 : D 0 = A 0 := by simp [D, hR0]
    rw [show R t - ρ * t = R t + -(ρ * t) by ring, Real.exp_add]
    ring
  -- (e) `m` solves `ṁ = φ(ηπ̄/ζ − (ρ+g)m)`
  set ms := η * prof / (ζ * (ρ + g)) with hmsdef
  have hmlin : ∀ t, 0 ≤ t → HasDerivAt (fun s => m s - ms)
      ((-(φ * (ρ + g))) * (m t - ms)) t := fun t ht => by
    have hn := hE.nj_pos t ht
    have hmt := hmpos t ht
    have h := (hmd t ht).sub_const ms
    convert h using 1
    have hres := hE.resource t ht
    have hCt := hCA t ht
    have hZ : Z t = (prof * Nj t - ρ * (Nj t * (ζ * m t / η))) / ζ := by
      rw [eq_div_iff hζ.ne']; linarith
    rw [hflip t ht, hZ, hmsdef]
    field_simp
    ring
  have hmsol : ∀ t, 0 ≤ t → m t - ms = (m 0 - ms) * Real.exp (-(φ * (ρ + g)) * t) :=
    fun t ht => by
      have h := Acemoglu.NeoclassicalGrowth.household_linear_ode (b := fun _ => -(φ * (ρ + g)))
        continuous_const (y := fun s => m s - ms) hmlin ht
      rw [h, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t]
  have hmlim : Tendsto m atTop (𝓝 ms) := by
    have h : Tendsto (fun t => ms + (m 0 - ms) * Real.exp (-(φ * (ρ + g)) * t)) atTop
        (𝓝 (ms + (m 0 - ms) * 0)) := by
      refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (show 0 < φ * (ρ + g) by positivity))
      refine this.congr fun t => ?_
      simp [neg_mul]
    rw [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    linarith [hmsol t ht]
  -- (f) `N_j/N = m^{1/φ} → ms^{1/φ} = ν*`
  have hms : 0 < ms := by rw [hmsdef]; positivity
  have hlim2 := hmlim.rpow_const (p := 1 / φ) (Or.inl hms.ne')
  have hnu : techTransfer_nu η ζ φ prof (techTransfer_rstar ρ 1 g) = ms ^ (1 / φ) := by
    unfold techTransfer_nu techTransfer_rstar; rw [one_mul]
  rw [hnu]
  refine hlim2.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have := hE.nj_pos t ht
  have := hw t
  simp only [hmdef]
  rw [one_div, Real.rpow_rpow_inv (by positivity) hφ.ne']

/-- **The instance of `techTransfer_GlobalStability` is not vacuous**: for `θ = 1`, `κ = π̄`
the balanced path of `proposition_18_4` is an equilibrium in which free entry binds at every
date (by `techTransfer_steady_core`). -/
theorem techTransfer_globalStability_instance_nonvacuous {η ζ φ prof ρ N0 g : ℝ} (hη : 0 < η)
    (hζ : 0 < ζ) (hφ : 0 < φ) (hprof : 0 < prof) (hρ : 0 < ρ) (hN0 : 0 < N0) (hg : 0 < g) :
    ∃ (Nj0 : ℝ) (Nj C Z r V : ℝ → ℝ),
      TechTransferEquilibrium η ζ φ prof prof ρ 1 Nj0 (techTransfer_world N0 g) Nj C Z r V ∧
      ∀ t, 0 ≤ t → η * (techTransfer_world N0 g t / Nj t) ^ φ * V t = ζ := by
  have hrs : 0 < techTransfer_rstar ρ 1 g := by unfold techTransfer_rstar; linarith
  obtain ⟨C, Z, r, V, hE, -⟩ := (proposition_18_4 (κ := prof) (ρ := ρ) hη hζ hφ hprof one_pos hN0 hg
    (by linarith) (by unfold techTransfer_rstar; nlinarith)).1
  set νs := techTransfer_nu η ζ φ prof (techTransfer_rstar ρ 1 g)
  have hνs : 0 < νs := techTransfer_nu_pos hη hζ hprof hrs
  have hss : ∀ t, 0 ≤ t → νs * N0 * Real.exp (g * t) = νs * techTransfer_world N0 g t :=
    fun t _ => by unfold techTransfer_world; ring
  refine ⟨_, _, C, Z, r, V, hE, fun t ht => ?_⟩
  have h := (techTransfer_steady_core hE hη hζ one_pos hN0 hg hνs hss t ht).1
  have hw := techTransfer_world_pos hN0 (g := g) t
  rw [show techTransfer_world N0 g t / (νs * N0 * Real.exp (g * t)) = 1 / νs by
    unfold techTransfer_world; field_simp]
  exact h

/-- Acemoglu, Proposition 18.4 (second part), MS p. 715: **global saddle-path stability, given
the deferred hypothesis** `techTransfer_GlobalStability` (proved here for `θ = 1`, `κ = π̄`
by `techTransfer_globalStability_instance`; locally for all parameters by
`proposition_18_4_local`): every equilibrium with positive research has `N_j/N → ν*`. -/
theorem proposition_18_4_stability {η ζ φ prof κ ρ θ N0 g Nj0 : ℝ} {Nj C Z r V : ℝ → ℝ}
    (hH : techTransfer_GlobalStability η ζ φ prof κ ρ θ N0 g)
    (hE : TechTransferEquilibrium η ζ φ prof κ ρ θ Nj0 (techTransfer_world N0 g) Nj C Z r V)
    (hbind : ∀ t, 0 ≤ t → η * (techTransfer_world N0 g t / Nj t) ^ φ * V t = ζ) :
    Tendsto (fun t => Nj t / techTransfer_world N0 g t) atTop
      (𝓝 (techTransfer_nu η ζ φ prof (techTransfer_rstar ρ θ g))) :=
  hH Nj0 Nj C Z r V hE hbind

/-- Acemoglu, Exercise 18.11, MS p. 746: **complete the proof of Proposition 18.4**. The
steady state exists and is unique (`proposition_18_4`); it is locally saddle-path stable
(`proposition_18_4_local`); and in the log-utility, no-labour-income case every equilibrium with
positive research converges to it from any initial condition. -/
theorem exercise_18_11 {η ζ φ prof ρ N0 g Nj0 : ℝ} {Nj C Z r V : ℝ → ℝ} (hη : 0 < η)
    (hζ : 0 < ζ) (hφ : 0 < φ) (hprof : 0 < prof) (hρ : 0 < ρ) (hN0 : 0 < N0) (hg : 0 < g)
    (hE : TechTransferEquilibrium η ζ φ prof prof ρ 1 Nj0 (techTransfer_world N0 g) Nj C Z r V)
    (hbind : ∀ t, 0 ≤ t → η * (techTransfer_world N0 g t / Nj t) ^ φ * V t = ζ) :
    Tendsto (fun t => Nj t / techTransfer_world N0 g t) atTop
      (𝓝 (techTransfer_nu η ζ φ prof (techTransfer_rstar ρ 1 g))) :=
  proposition_18_4_stability (techTransfer_globalStability_instance hη hζ hφ hprof hρ hN0 hg)
    hE hbind

end TechTransferDynamics

end Acemoglu.TechnologyDiffusion
