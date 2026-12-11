module

public import CoCulture.Library.Bounds

/-!
# The bound with an external supply

Brief announcement, Section 4.

## Paper statement

With supply reactions $\emptyset\to p$, the first part of the proof of Theorem 2 still
shows that every vector in the kernel of the matrix $(e_s(c))_{s\in S}$ is constant,
which gives $m\ge n-1$.

## Reading the Lean statements

A `Consortium` is a mass-action network on strain species `X` and mediators `M` in which
every reaction either belongs to a strain, as in a MIN or a MIN-PS, or involves no strain
species. Reactions of the second kind are free; they include the mediator decays and
supply reactions `∅ → p`. The statements make no assumption on the free reactions. In
particular, they do not require `FreeDepletion`, which fails with a supply. Co-dependence
is `Codependent StateClass.quasiSteady` (see the [model](Model.lean)). See the
[proof locations](PROOFS.md#the-bound-with-an-external-supply).
-/

@[expose] public section

namespace CoCulture.Paper.SupplyBound

variable {S X M ι : Type*} [Fintype S] [DecidableEq S] [Fintype X] [Fintype M] [Fintype ι]

/-- In a co-dependent consortium, every vector orthogonal to the exchange vectors at an
all-alive quasi-steady state is constant. -/
theorem kernel_const (K : Consortium S X M ι) (h : K.Codependent .quasiSteady)
    {c : X ⊕ M → ℝ} (hc : K.InClass .quasiSteady c) (alive : K.AllAlive c) {d : S → ℝ}
    (horth : ∀ p, ∑ s, d s * K.exchange c s p = 0) (a b : S) : d a = d b :=
  K.orthogonal_const h hc alive horth a b

/-- Every co-dependent consortium has `m ≥ n - 1`, whatever its free reactions. -/
theorem card_le_card_add_one (K : Consortium S X M ι) (h : K.Codependent .quasiSteady) : Fintype.card S ≤ Fintype.card M + 1 :=
  K.card_le_card_add_one_of_codependent h

end CoCulture.Paper.SupplyBound
