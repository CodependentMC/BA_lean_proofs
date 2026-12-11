module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Chemical reaction networks with mass-action kinetics

A reaction turns its reactant complex into its product complex. Under mass-action
kinetics, its flux in a configuration `c` is its rate constant times the monomial
`c ^ reactant = ∏ x, c x ^ reactant x`, with the convention `0 ^ 0 = 1` of `Real.rpow`.
The vector field of a network sums, over its reactions, the flux times the net change
`product - reactant`.

Configurations are functions `σ → ℝ`. Non-declining states and equilibria require
nonnegative concentrations explicitly.
-/

@[expose] public section


open scoped NNReal

namespace CoCulture

/-- A reaction with reactant complex `reactant`, product complex `product`, and rate
constant `rate`. Complexes have nonnegative real stoichiometric coefficients. -/
structure Reaction (σ : Type*) where
  reactant : σ → ℝ≥0
  product : σ → ℝ≥0
  rate : ℝ≥0

/-- A chemical reaction network on species `σ`, with reactions indexed by `ι`. -/
structure CRN (σ ι : Type*) where
  reaction : ι → Reaction σ

variable {σ ι : Type*}

/-- The mass-action monomial `c ^ a = ∏ x, c x ^ a x`. -/
noncomputable def monomial [Fintype σ] (c : σ → ℝ) (a : σ → ℝ≥0) : ℝ :=
  ∏ x, c x ^ (a x : ℝ)

namespace Reaction

/-- The mass-action flux `k * c ^ a` of a reaction in configuration `c`. -/
noncomputable def flux [Fintype σ] (r : Reaction σ) (c : σ → ℝ) : ℝ :=
  r.rate * monomial c r.reactant

/-- The net change `b x - a x` of species `x` in one occurrence of the reaction. -/
def change (r : Reaction σ) (x : σ) : ℝ :=
  r.product x - r.reactant x

end Reaction

namespace CRN

variable [Fintype σ] [Fintype ι]

/-- The mass-action vector field `ċ = ∑ r, k_r c ^ (a_r) (b_r - a_r)`. -/
noncomputable def drift (N : CRN σ ι) (c : σ → ℝ) (x : σ) : ℝ :=
  ∑ r, (N.reaction r).flux c * (N.reaction r).change x

/-- A configuration is non-declining if it is nonnegative and no species declines. -/
def IsNonDeclining (N : CRN σ ι) (c : σ → ℝ) : Prop :=
  (∀ x, 0 ≤ c x) ∧ ∀ x, 0 ≤ N.drift c x

/-- A configuration is an equilibrium if it is nonnegative and no species changes. -/
def IsEquilibrium (N : CRN σ ι) (c : σ → ℝ) : Prop :=
  (∀ x, 0 ≤ c x) ∧ ∀ x, N.drift c x = 0

theorem IsEquilibrium.isNonDeclining {N : CRN σ ι} {c : σ → ℝ} (h : N.IsEquilibrium c) :
    N.IsNonDeclining c :=
  ⟨h.1, fun x => (h.2 x).ge⟩

end CRN

/-! ### Absent species -/

theorem monomial_nonneg [Fintype σ] {c : σ → ℝ} (hc : ∀ x, 0 ≤ c x) (a : σ → ℝ≥0) :
    0 ≤ monomial c a :=
  Finset.prod_nonneg fun x _ => Real.rpow_nonneg (hc x) _

namespace Reaction

variable [Fintype σ]

theorem flux_nonneg (r : Reaction σ) {c : σ → ℝ} (hc : ∀ x, 0 ≤ c x) : 0 ≤ r.flux c :=
  mul_nonneg r.rate.coe_nonneg (monomial_nonneg hc _)

/-- A reaction does not decrease an absent species: if it consumes the species, its flux
vanishes. -/
theorem flux_mul_change_nonneg (r : Reaction σ) {c : σ → ℝ} (hc : ∀ x, 0 ≤ c x) {x : σ}
    (hx : c x = 0) : 0 ≤ r.flux c * r.change x := by
  by_cases h : r.reactant x = 0
  · exact mul_nonneg (r.flux_nonneg hc) (by simp [change, h])
  · have zero : monomial c r.reactant = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ x) (by rw [hx, Real.zero_rpow (by exact_mod_cast h)])
    simp [flux, zero]

end Reaction

end CoCulture
