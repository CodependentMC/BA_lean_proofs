module

public import CoCulture.Library.Relabel
public import CoCulture.Models.MIN
public import CoCulture.Models.MINPS

/-!
# A MIN as a MIN-PS with one phenotype per strain

The brief announcement calls a MIN-PS a MIN and identifies a strain that has a single
phenotype with this phenotype. `MIN.toMINPS` turns a MIN into the MIN-PS with one
phenotype per strain, no poisons, and the same reproduction, production, and decay
reactions; its switching and poisoning reactions have rate constant `0`. Up to the
relabeling `s ↦ ⟨s, ()⟩` of the strain species, both networks have the same vector field
(`drift_toMINPS`), hence the same state classes, all-alive and mixed configurations, and
co-dependence (`codependent_toMINPS_iff`).
-/

@[expose] public section

open scoped NNReal

namespace CoCulture.MIN

/-- A strain `s` as its unique phenotype `⟨s, ()⟩`. -/
def phenotypeEquiv (S : Type*) : S ≃ Σ _ : S, Unit where
  toFun s := ⟨s, ()⟩
  invFun i := i.1
  left_inv _ := rfl
  right_inv := fun ⟨_, ()⟩ => rfl

variable {S M : Type*}

/-- The MIN-PS with one phenotype per strain, no poisons, and the reactions of `N`. -/
def toMINPS (N : MIN S M) : MINPS S (fun _ => Unit) M where
  poisons := ∅
  growthInput i := N.growthInput i.1
  -- growthInput_not_poison _ _ _ := Finset.notMem_empty _ -- field removed from MINPS
  growthRate i := N.growthRate i.1
  growthRate_pos i := N.growthRate_pos i.1
  outputInput i := N.outputInput i.1
  outputRate i := N.outputRate i.1
  switchRate _ _ _ _ := 0
  switchRate_self _ _ _ := rfl
  poisonRate _ _ := 0
  poisonRate_poison _ _ h := absurd rfl h
  decay x := N.decay ((Consortium.speciesEquiv M (phenotypeEquiv S)).symm x)
  decay_pos _ := N.decay_pos _
  phenotypes_nonempty _ := ⟨()⟩

/-- The reaction of `N.toMINPS` that corresponds to a reaction of `N`. -/
def indexToMINPS : Index S M → MINPS.Index S (fun _ => Unit) M
  | .grow s => .grow ⟨s, ()⟩
  | .produce s p => .produce ⟨s, ()⟩ p
  | .decay x => .decay (Consortium.speciesEquiv M (phenotypeEquiv S) x)

theorem indexToMINPS_injective : Function.Injective (indexToMINPS (S := S) (M := M)) := by
  rintro (s | ⟨s, p⟩ | x) (t | ⟨t, q⟩ | y) h <;> simp_all [indexToMINPS]

variable [DecidableEq S] [DecidableEq M] [Fintype S] [Fintype M]

/-- `N` and `N.toMINPS` have the same vector field, up to relabeling. -/
theorem drift_toMINPS (N : MIN S M) (c : S ⊕ M → ℝ) (x : S ⊕ M) :
    N.toMINPS.toConsortium.drift (c ∘ (Consortium.speciesEquiv M (phenotypeEquiv S)).symm)
        (Consortium.speciesEquiv M (phenotypeEquiv S) x) =
      N.toConsortium.drift c x := by
  refine CRN.drift_embed _ _ _ indexToMINPS indexToMINPS_injective ?_ ?_ ?_ ?_ c x
  · rintro (s | ⟨s, p⟩ | y) x
    · cases x <;> simp [indexToMINPS, toMINPS, MINPS.reaction, reaction, MINPS.chemicals,
        chemicals, phenotypeEquiv, Pi.single_apply]
    · cases x <;> simp [indexToMINPS, toMINPS, MINPS.reaction, reaction, MINPS.chemicals,
        chemicals, phenotypeEquiv, Pi.single_apply]
    · simp [indexToMINPS, MINPS.reaction, reaction, Pi.single_apply]
  · rintro (s | ⟨s, p⟩ | y) x
    · cases x <;> simp [indexToMINPS, MINPS.reaction, reaction, phenotypeEquiv, Pi.single_apply]
    · cases x <;> simp [indexToMINPS, MINPS.reaction, reaction, phenotypeEquiv, Pi.single_apply]
    · simp [indexToMINPS, MINPS.reaction, reaction]
  · rintro (s | ⟨s, p⟩ | y) <;> simp [indexToMINPS, toMINPS, MINPS.reaction, reaction]
  · rintro (⟨s, ⟨⟩⟩ | ⟨⟨s, ⟨⟩⟩, p⟩ | ⟨s, i, j, q⟩ | ⟨i, x⟩ | y) hk
    · exact absurd rfl (hk (.grow s))
    · exact absurd rfl (hk (.produce s p))
    · rfl
    · rfl
    · exact absurd (by simp [indexToMINPS]) (hk (.decay ((Consortium.speciesEquiv M
        (phenotypeEquiv S)).symm y)))

/-- `N.toMINPS` is `N` with strains relabeled as phenotypes. -/
theorem relabeling_toMINPS (N : MIN S M) :
    N.toConsortium.Relabeling N.toMINPS.toConsortium (phenotypeEquiv S) :=
  ⟨fun _ => rfl, N.drift_toMINPS⟩

/-- `N` and `N.toMINPS` are `C`-co-dependent for the same state classes `C`. -/
theorem codependent_toMINPS_iff (N : MIN S M) (C : StateClass) :
    N.toMINPS.toConsortium.Codependent C ↔ N.toConsortium.Codependent C :=
  N.relabeling_toMINPS.codependent_iff C

end CoCulture.MIN
