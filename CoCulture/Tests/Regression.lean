module

public import CoCulture.Models.Autonomous

/-!
# Regression checks

A single strain that reproduces without ingredients is nds-co-dependent without any
mediator. The hypothesis `2 ≤ n` of the lower bound is therefore needed.
-/

@[expose] public section

namespace CoCulture.Tests.Regression

/-- One strain, no mediators, `s → 2 s` with rate constant `2`, decay rate constant `1`. -/
abbrev single : MIN Unit Empty := Autonomous.network Unit

theorem single_codependent : single.toConsortium.Codependent .nonDeclining := by
  refine ⟨⟨fun _ => 1, single.toConsortium.inClass_nonDeclining_iff.mpr
    Autonomous.isNonDeclining_one, Autonomous.allAlive_one⟩,
    fun c _ ⟨notAlive, notDead⟩ => notDead fun s hs => notAlive fun t => ?_⟩
  cases s
  cases t
  exact hs

/-- The lower bound fails for a single strain. -/
theorem two_le_card_needed :
    ∃ N : MIN Unit Empty, N.toConsortium.Codependent .nonDeclining ∧
      Fintype.card Empty < Fintype.card Unit :=
  ⟨single, single_codependent, by simp⟩

end CoCulture.Tests.Regression
