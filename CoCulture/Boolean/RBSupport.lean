module

public import CoCulture.Boolean.BINRB
public import CoCulture.Models.MINPS

/-!
# The Boolean support of a MIN-PS

A phenotype *produces* or *consumes* a mediator if some present reaction involving it, as
its source or as the target of a switch, has a positive or negative net change of that
mediator. Its ingredients are the mediators consumed by its reproduction, its poisons are
the mediators with a present poisoning reaction, and its switches are the present
switching reactions. A reaction is present if its rate constant is positive.

The no-dual-role condition (`ing(s_i) ∩ P = ∅`) is not a field of `MINPS` anymore; the
support takes it as the explicit hypothesis `hNoDual` and records it in `BINRB.noDualRole`.
-/

@[expose] public section

namespace CoCulture.MINPS

variable {S : Type*} {H : S → Type*} {M : Type*}
  [Fintype S] [∀ s, Fintype (H s)] [Fintype M]
  [DecidableEq S] [∀ s, DecidableEq (H s)] [DecidableEq M]
variable (N : MINPS S H M)

/-- A reaction involves a phenotype as its source or as the target of a switch. -/
def Involves : Index S H M → (Σ s, H s) → Prop
  | .switch s i j _, k => k = ⟨s, i⟩ ∨ k = ⟨s, j⟩
  | r, k => source r = some k

-- /-- The Boolean support of a MIN-PS. -/
/-- The Boolean support of a MIN-PS, under an explicit no-dual-role hypothesis
`hNoDual`: no mediator consumed by a reproduction reaction is a poison. This condition
is no longer a field of `MINPS`; it lives in the Boolean abstraction as `BINRB.noDualRole`. -/
noncomputable def support (hNoDual : ∀ i x, N.growthInput i x ≠ 0 → x ∉ N.poisons) :
    BINRB S (Σ s, H s) M := by
  classical
  exact {
    phenOf := fun s => Finset.univ.filter fun i => i.1 = s
    poisons := N.poisons
    prod := fun i p => ∃ r, (N.reaction r).rate ≠ 0 ∧ Involves r i ∧
      0 < (N.reaction r).change (.inr p)
    cons := fun i p => ∃ r, (N.reaction r).rate ≠ 0 ∧ Involves r i ∧
      (N.reaction r).change (.inr p) < 0
    ing := fun i p => N.growthInput i p ≠ 0
    poison := fun i x => N.poisonRate i x ≠ 0
    switch := fun i q j => ∃ (h : j.1 = i.1), N.switchRate i.1 i.2 (h ▸ j.2) q ≠ 0
    dec_prod := fun _ _ => inferInstance
    dec_cons := fun _ _ => inferInstance
    dec_ing := fun _ _ => inferInstance
    dec_poison := fun _ _ => inferInstance
    dec_switch := fun _ _ _ => inferInstance
    -- noDualRole := fun i x hx => N.growthInput_not_poison i x hx
    noDualRole := fun i x hx => hNoDual i x hx
    ing_implies_cons := fun i p hp =>
      ⟨.grow i, (N.growthRate_pos i).ne', rfl, by simpa using pos_iff_ne_zero.mpr hp⟩
    switch_intra_strain := fun i q j ⟨h, _⟩ => ⟨i.1, by simp, by simp [h]⟩
    phenOf_partition := fun i => ⟨i.1, by simp, fun s hs => by simpa [eq_comm] using hs⟩
    poison_implies_mem_poisons := fun i x hx => N.poisonRate_poison i x hx
    phenOf_nonempty := fun s =>
      ⟨⟨s, Classical.choice (N.phenotypes_nonempty s)⟩, by simp⟩ }

end CoCulture.MINPS
