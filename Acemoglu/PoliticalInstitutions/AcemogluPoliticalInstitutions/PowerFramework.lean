/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

/-!
# De jure and de facto power: the abstract framework of Section 23.4.3 (Acemoglu, pp. 1061–1063)

Acemoglu, *Introduction to Modern Economic Growth*, Section 23.4.3, MS pp. 1061–1063. The state
variables are political institutions `P(t) ∈ Pol` and the distribution of resources `W(t) ∈ Res`;
shocks `z(t) ∈ Shk`. Mappings: `ϕ : Pol × Shk → Jur` (de jure power),
`φ : Res × Shk → Fac` (de facto power),
`ι : Jur × Fac → Eco × Pol` (economic institutions today, political institutions tomorrow),
`ρ : Eco → Prf × Res` (performance today, resources tomorrow).

* One period of the diagram on MS p. 1063: `deJure_step`, `deJure_economicInstitutions`,
  `deJure_performance`; the induced path `deJure_path` (`deJure_path_succ`).
* `(P, W)` is a Markov state: the future depends on the past only through the current
  `(P(t), W(t))` and future shocks (`deJure_path_markov`).
* If the political system is self-perpetuating whatever the balance of power, `P(t)` is
  constant (`deJure_persistence`).
* If de facto power is irrelevant for `ι` (only de jure power matters), political institutions
  evolve independently of the distribution of resources (`deJure_politics_autonomous`): the
  framework needs de facto power for resources to feed back into political change.
-/

namespace Acemoglu.PoliticalInstitutions

section Framework

variable {Pol Res Shk Jur Fac Eco Prf : Type*}

/-- Acemoglu, MS p. 1062: economic institutions at `t`,
`R(t) = ι(ϕ(P(t), z(t)), φ(W(t), z(t)))₁`. -/
def deJure_economicInstitutions (ϕ : Pol → Shk → Jur) (φ : Res → Shk → Fac)
    (ι : Jur → Fac → Eco × Pol)
    (s : Pol × Res) (z : Shk) : Eco :=
  (ι (ϕ s.1 z) (φ s.2 z)).1

/-- Acemoglu, MS p. 1063: economic performance at `t`, `Y(t) = ρ(R(t))₁`. -/
def deJure_performance (ϕ : Pol → Shk → Jur) (φ : Res → Shk → Fac) (ι : Jur → Fac → Eco × Pol)
    (ρ : Eco → Prf × Res) (s : Pol × Res) (z : Shk) : Prf :=
  (ρ (deJure_economicInstitutions ϕ φ ι s z)).1

/-- Acemoglu, MS pp. 1062–1063: the state next period,
`(P(t + 1), W(t + 1)) = (ι(J(t), F(t))₂, ρ(R(t))₂)`. -/
def deJure_step (ϕ : Pol → Shk → Jur) (φ : Res → Shk → Fac) (ι : Jur → Fac → Eco × Pol)
    (ρ : Eco → Prf × Res)
    (s : Pol × Res) (z : Shk) : Pol × Res :=
  ((ι (ϕ s.1 z) (φ s.2 z)).2, (ρ (deJure_economicInstitutions ϕ φ ι s z)).2)

/-- The path of the state variables from `s₀` under the shock sequence `z`. -/
def deJure_path (ϕ : Pol → Shk → Jur) (φ : Res → Shk → Fac) (ι : Jur → Fac → Eco × Pol)
    (ρ : Eco → Prf × Res)
    (s₀ : Pol × Res) (z : ℕ → Shk) : ℕ → Pol × Res
  | 0 => s₀
  | n + 1 => deJure_step ϕ φ ι ρ (deJure_path ϕ φ ι ρ s₀ z n) (z n)

theorem deJure_path_succ (ϕ : Pol → Shk → Jur) (φ : Res → Shk → Fac) (ι : Jur → Fac → Eco × Pol)
    (ρ : Eco → Prf × Res) (s₀ : Pol × Res) (z : ℕ → Shk) (n : ℕ) :
    deJure_path ϕ φ ι ρ s₀ z (n + 1) = deJure_step ϕ φ ι ρ (deJure_path ϕ φ ι ρ s₀ z n) (z n) :=
  rfl

/-- `(P(t), W(t))` are the Markov state variables of the framework (MS p. 1062): the path from
date `n` on is the path started at `(P(n), W(n))` with the shifted shocks. -/
theorem deJure_path_markov (ϕ : Pol → Shk → Jur) (φ : Res → Shk → Fac) (ι : Jur → Fac → Eco × Pol)
    (ρ : Eco → Prf × Res) (s₀ : Pol × Res) (z : ℕ → Shk) (n k : ℕ) :
    deJure_path ϕ φ ι ρ s₀ z (n + k) =
      deJure_path ϕ φ ι ρ (deJure_path ϕ φ ι ρ s₀ z n) (fun j => z (n + j)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc, deJure_path_succ, ih, deJure_path_succ]

/-- If whoever holds power always reproduces the current political institutions, they never
change: `P(t) = P(0)` for all `t` (persistence of political institutions). -/
theorem deJure_persistence (ϕ : Pol → Shk → Jur) (φ : Res → Shk → Fac) (ι : Jur → Fac → Eco × Pol)
    (ρ : Eco → Prf × Res) (hself : ∀ p w z, (ι (ϕ p z) (φ w z)).2 = p) (s₀ : Pol × Res)
    (z : ℕ → Shk)
    (n : ℕ) : (deJure_path ϕ φ ι ρ s₀ z n).1 = s₀.1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [deJure_path_succ]; simp only [deJure_step]; rw [hself, ih]

/-- If de facto power plays no role in `ι` (`ι j F = g j`), political institutions follow the
autonomous recursion `P(t + 1) = g(ϕ(P(t), z(t)))₂`, whatever the distribution of resources:
two economies with the same initial institutions and shocks have the same political path. -/
theorem deJure_politics_autonomous (ϕ : Pol → Shk → Jur) (φ : Res → Shk → Fac)
    (ι : Jur → Fac → Eco × Pol)
    (ρ : Eco → Prf × Res) (g : Jur → Eco × Pol) (hg : ∀ j F, ι j F = g j) (s₀ s₀' : Pol × Res)
    (h₀ : s₀.1 = s₀'.1) (z : ℕ → Shk) (n : ℕ) :
    (deJure_path ϕ φ ι ρ s₀ z n).1 = (deJure_path ϕ φ ι ρ s₀' z n).1 := by
  induction n with
  | zero => exact h₀
  | succ n ih => simp only [deJure_path_succ, deJure_step, hg]; rw [ih]

end Framework

end Acemoglu.PoliticalInstitutions
