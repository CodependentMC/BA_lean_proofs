module

public import CoCulture.Models.MINPS

/-!
# Linearity in the strains

Brief announcement, Lemma 1.

## Paper statement

In a MIN, the mediator concentrations evolve according to
$\dot z_p=\sum_{s\in S}\bigl(e_s(c)\bigr)_p-\delta_pz_p$ for all $p\in M$. Moreover, for
every strain $s$ and fixed $z$, both $e_s(c)$ and $\dot y_s$ depend only on $y_s$, and
they are linear in $y_s$.

## Reading the Lean statements

A configuration with strain concentrations `y` and mediator concentrations `z` is
`Sum.elim y z`. The concentrations of the species of `s` are `fun i => y i.1`, indexed by
`StrainSpecies s`, the species of strain `s`, which are its phenotypes. The MIN of the
paper is the Lean `MINPS` (see the [model](Model.lean)). A linear map from these
concentrations that represents the quantity for all `y` shows both claims: the quantity
depends only on `y_s`, and linearly. See the
[proof locations](PROOFS.md#linearity-in-the-strains).
-/

@[expose] public section

namespace CoCulture.Paper.Linearity

variable {S : Type*} {H : S → Type*} {M : Type*} [Fintype S] [∀ s, Fintype (H s)]
  [Fintype M] [DecidableEq S] [∀ s, DecidableEq (H s)] [DecidableEq M]

/-- `ż_p = ∑ s, (e_s(c))_p - δ_p z_p`. -/
theorem drift_mediator (N : MINPS S H M) (c : (Σ s, H s) ⊕ M → ℝ) (p : M) :
    N.toConsortium.drift c (.inr p) =
      ∑ s, N.toConsortium.exchange c s p - N.decay (.inr p) * c (.inr p) :=
  N.drift_chemical c p

/-- `e_s(c)` is a linear function of `y_s` for fixed `z`. -/
theorem exchange_linear (N : MINPS S H M) (s : S) (z : M → ℝ) :
    ∃ L : (N.toConsortium.StrainSpecies s → ℝ) →ₗ[ℝ] (M → ℝ),
      ∀ y : (Σ s, H s) → ℝ, (fun p => N.toConsortium.exchange (Sum.elim y z) s p) =
        L (fun i => y i.1) :=
  N.toConsortium.exchange_linear s z

/-- `ẏ_s` is a linear function of `y_s` for fixed `z`. -/
theorem strainDrift_linear (N : MINPS S H M) (s : S) (z : M → ℝ) :
    ∃ L : (N.toConsortium.StrainSpecies s → ℝ) →ₗ[ℝ] (N.toConsortium.StrainSpecies s → ℝ),
      ∀ y : (Σ s, H s) → ℝ,
        (fun j : N.toConsortium.StrainSpecies s => N.toConsortium.drift (Sum.elim y z) (.inl j.1)) =
          L (fun i => y i.1) :=
  N.toConsortium.strainDrift_linear s z

end CoCulture.Paper.Linearity
