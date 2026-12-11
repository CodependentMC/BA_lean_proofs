module

public import Mathlib

open Finset

/-! # Boolean support and interaction graphs of bacterial interaction networks -/

@[expose] public section

namespace CoCulture

/-! ## BIN structure -/

structure BIN (S M : Type*) [Fintype S] [Fintype M] [DecidableEq S] [DecidableEq M] where
  prod : S → M → Prop
  cons : S → M → Prop
  ing : S → M → Prop
  dec_prod : ∀ s x, Decidable (prod s x)
  dec_cons : ∀ s x, Decidable (cons s x)
  dec_ing  : ∀ s x, Decidable (ing s x)
  /-- Ingredients are consumed: if p is an ingredient of s, then s consumes p. -/
  ing_implies_cons : ∀ s p, ing s p → cons s p

variable {S M : Type*} [Fintype S] [Fintype M] [DecidableEq S] [DecidableEq M]

instance (B : BIN S M) (s : S) (x : M) : Decidable (B.prod s x) := B.dec_prod s x
instance (B : BIN S M) (s : S) (x : M) : Decidable (B.cons s x) := B.dec_cons s x
instance (B : BIN S M) (s : S) (x : M) : Decidable (B.ing s x) := B.dec_ing s x

def BIN.prodSet (B : BIN S M) (x : M) : Finset S :=
  Finset.filter (fun s => B.prod s x) Finset.univ

def BIN.ingSet (B : BIN S M) (s : S) : Finset M :=
  Finset.filter (fun x => B.ing s x) Finset.univ

def BIN.consSet (B : BIN S M) (x : M) : Finset S :=
  Finset.filter (fun s => B.cons s x) Finset.univ

/-! ## Boolean abstraction -/

/-- b_x(c) = (c_x > 0) — Boolean presence indicator. -/
noncomputable def bval {α : Type*} (c : α → ℝ) (x : α) : Bool := c x > 0

/-- φ_s for strain s: b_s → (b_s ∧ ⋀_{p∈ing(s)} b_p) -/
def phi_strain (B : BIN S M) (s : S) (c : S ⊕ M → ℝ) : Prop :=
  bval c (Sum.inl s) → (bval c (Sum.inl s) ∧ ∀ p ∈ B.ingSet s, bval c (Sum.inr p))

/-- φ_p for mediator p: b_p → (b_p ∧ ⋁_{s∈prod(p)} b_s) -/
def phi_chem (B : BIN S M) (p : M) (c : S ⊕ M → ℝ) : Prop :=
  bval c (Sum.inr p) → (bval c (Sum.inr p) ∧ ∃ s ∈ B.prodSet p, bval c (Sum.inl s))

/-- ψ = ⋀_s φ_s ∧ ⋀_p φ_p -/
def psi (B : BIN S M) (c : S ⊕ M → ℝ) : Prop :=
  (∀ s : S, phi_strain B s c) ∧ (∀ p : M, phi_chem B p c)

/-- All strains present. -/
def allAlive (c : S ⊕ M → ℝ) : Prop := ∀ s : S, bval c (Sum.inl s)

/-- All strains absent. -/
def allDead (c : S ⊕ M → ℝ) : Prop := ∀ s : S, ¬ bval c (Sum.inl s)

/-- Boolean co-dependence: ψ implies all-alive or all-dead, and an all-alive ψ-state exists. -/
def boolCodep (B : BIN S M) : Prop :=
  (∀ c : S ⊕ M → ℝ, psi B c → (allAlive c ∨ allDead c)) ∧
  (∃ c : S ⊕ M → ℝ, psi B c ∧ allAlive c)

/-! ## Interaction graph and strong connectivity -/

/-- Edge relation of G_B: (s,x) if s produces x; (x,s) if s consumes x without producing it. -/
inductive GraphEdge (B : BIN S M) : (S ⊕ M) → (S ⊕ M) → Prop
  | prodEdge (s : S) (x : M) : B.prod s x → GraphEdge B (Sum.inl s) (Sum.inr x)
  | consEdge (s : S) (x : M) : B.cons s x → ¬ B.prod s x → GraphEdge B (Sum.inr x) (Sum.inl s)

/-- Reflexive-transitive closure of GraphEdge. -/
inductive GraphReach (B : BIN S M) : (S ⊕ M) → (S ⊕ M) → Prop
  | refl (x) : GraphReach B x x
  | step (x y z) : GraphEdge B x y → GraphReach B y z → GraphReach B x z

/-- Path from strain s to strain s' in G_B. -/
def strainReach (B : BIN S M) (s s' : S) : Prop :=
  GraphReach B (Sum.inl s) (Sum.inl s')

/-- S is strongly connected in G_B. -/
def stronglyConnected (B : BIN S M) : Prop :=
  ∀ s s' : S, strainReach B s s'

end CoCulture
