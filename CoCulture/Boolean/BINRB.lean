module

public import Mathlib
public import CoCulture.Boolean.BIN
public import CoCulture.Boolean.BINProofs

open Finset
open CoCulture

/-!
# BIN-RB results from content.tex

The Boolean results for BIN-RB are
- `lemmaGraphSCRB`: Boolean co-dependence → S strongly connected in G_B(c*)
- `mainRB`: Boolean co-dependence → |M| ≥ |S|
-/

@[expose] public section

namespace CoCulture

variable {S Phen M : Type*} [Fintype S] [Fintype Phen] [Fintype M]
  [DecidableEq S] [DecidableEq Phen] [DecidableEq M]

/-! ## BIN-RB structure -/

structure BINRB (S Phen M : Type*) [Fintype S] [Fintype Phen] [Fintype M]
    [DecidableEq S] [DecidableEq Phen] [DecidableEq M] where
  phenOf : S → Finset Phen
  poisons : Finset M
  prod : Phen → M → Prop
  cons : Phen → M → Prop
  ing : Phen → M → Prop
  poison : Phen → M → Prop
  switch : Phen → M → Phen → Prop
  dec_prod : ∀ a x, Decidable (prod a x)
  dec_cons : ∀ a x, Decidable (cons a x)
  dec_ing : ∀ a x, Decidable (ing a x)
  dec_poison : ∀ a x, Decidable (poison a x)
  dec_switch : ∀ a x b, Decidable (switch a x b)
  noDualRole : ∀ s_i x, ing s_i x → x ∉ poisons
  ing_implies_cons : ∀ s_i p, ing s_i p → cons s_i p
  switch_intra_strain : ∀ s_i q s_j, switch s_i q s_j → ∃ s : S, s_i ∈ phenOf s ∧ s_j ∈ phenOf s
  /-- phenOf is a partition: each phenotype belongs to exactly one strain -/
  phenOf_partition : ∀ s_i : Phen, ∃! s : S, s_i ∈ phenOf s
  /-- Poison relation implies membership in poisons set -/
  poison_implies_mem_poisons : ∀ s_i x, poison s_i x → x ∈ poisons
  /-- Each strain has at least one phenotype -/
  phenOf_nonempty : ∀ s : S, (phenOf s).Nonempty

instance (B : BINRB S Phen M) (a : Phen) (x : M) : Decidable (B.prod a x) := B.dec_prod a x
instance (B : BINRB S Phen M) (a : Phen) (x : M) : Decidable (B.cons a x) := B.dec_cons a x
instance (B : BINRB S Phen M) (a : Phen) (x : M) : Decidable (B.ing a x) := B.dec_ing a x
instance (B : BINRB S Phen M) (a : Phen) (x : M) : Decidable (B.poison a x) := B.dec_poison a x
instance (B : BINRB S Phen M) (a : Phen) (x : M) (b : Phen) : Decidable (B.switch a x b) := B.dec_switch a x b

def BINRB.prodSet (B : BINRB S Phen M) (x : M) : Finset Phen :=
  Finset.filter (fun s_i => B.prod s_i x) Finset.univ

def BINRB.ingSet (B : BINRB S Phen M) (s_i : Phen) : Finset M :=
  Finset.filter (fun x => B.ing s_i x) Finset.univ

def BINRB.poisonSet (B : BINRB S Phen M) (s_i : Phen) : Finset M :=
  Finset.filter (fun x => B.poison s_i x) Finset.univ

/-! ## Boolean abstraction -/

noncomputable def rbval {α : Type*} (c : α → ℝ) (x : α) : Bool := c x > 0

def rb_phi_chem (B : BINRB S Phen M) (p : M) (c : Phen ⊕ M → ℝ) : Prop :=
  rbval c (Sum.inr p) → (rbval c (Sum.inr p) ∧ ∃ s_i ∈ B.prodSet p, rbval c (Sum.inl s_i))

def rb_phi_pheno (B : BINRB S Phen M) (s_i : Phen) (c : Phen ⊕ M → ℝ) : Prop :=
  rbval c (Sum.inl s_i) → (rbval c (Sum.inl s_i) ∧
    (∀ p ∈ B.ingSet s_i, rbval c (Sum.inr p)) ∧
    (∀ x ∈ B.poisonSet s_i, ¬ rbval c (Sum.inr x)))

def rb_phi_sw (B : BINRB S Phen M) (c : Phen ⊕ M → ℝ) : Prop :=
  ∀ s_i q s_j, B.switch s_i q s_j → (rbval c (Sum.inl s_i) ∧ rbval c (Sum.inr q)) → rbval c (Sum.inl s_j)

def rb_psi (B : BINRB S Phen M) (c : Phen ⊕ M → ℝ) : Prop :=
  (∀ p : M, rb_phi_chem B p c) ∧
  (∀ s_i : Phen, rb_phi_pheno B s_i c) ∧
  rb_phi_sw B c

def rb_strain_present (B : BINRB S Phen M) (s : S) (c : Phen ⊕ M → ℝ) : Prop :=
  ∃ s_i ∈ B.phenOf s, rbval c (Sum.inl s_i)

def rb_allAlive (B : BINRB S Phen M) (c : Phen ⊕ M → ℝ) : Prop :=
  ∀ s : S, rb_strain_present B s c

def rb_allDead (B : BINRB S Phen M) (c : Phen ⊕ M → ℝ) : Prop :=
  ∀ s : S, ¬ rb_strain_present B s c

def rb_boolCodep (B : BINRB S Phen M) : Prop :=
  (∀ c : Phen ⊕ M → ℝ, rb_psi B c → (rb_allAlive B c ∨ rb_allDead B c)) ∧
  (∃ c : Phen ⊕ M → ℝ, rb_psi B c ∧ rb_allAlive B c)

/-! ## Aggregated exchange vector -/

noncomputable def rb_aggExchange (B : BINRB S Phen M) (s : S) (c : Phen ⊕ M → ℝ) (x : M) : ℤ :=
  if ∃ s_i ∈ B.phenOf s, rbval c (Sum.inl s_i) ∧ B.prod s_i x then 1
  else if (∀ s_i ∈ B.phenOf s, rbval c (Sum.inl s_i) → ¬ B.prod s_i x) ∧
           ∃ s_i ∈ B.phenOf s, rbval c (.inl s_i) ∧ B.cons s_i x then -1
  else 0

lemma rb_aggExchange_eq_one_iff (B : BINRB S Phen M) (s : S) (c : Phen ⊕ M → ℝ) (x : M) :
    rb_aggExchange B s c x = 1 ↔ ∃ s_i ∈ B.phenOf s, rbval c (Sum.inl s_i) ∧ B.prod s_i x := by
  dsimp [rb_aggExchange]
  constructor
  · intro h
    by_cases hcond : ∃ s_i ∈ B.phenOf s, rbval c (Sum.inl s_i) ∧ B.prod s_i x
    · exact hcond
    · simp [hcond] at h
      split at h <;> simp at h
  · intro h; simp [h]

/-! ## Deriving eachStrainProduces for BIN-RB from strong connectivity (n > 1) -/

/-- Reachability in G_B(c) via aggregated exchange vectors.
Edge from Sum.inl s to Sum.inr x if aggExchange(s,x)=1;
edge from Sum.inr x to Sum.inl s if aggExchange(s,x)=-1. -/
def rb_strainReachAt (B : BINRB S Phen M) (c : Phen ⊕ M → ℝ) (s s' : S) : Prop :=
  Relation.ReflTransGen (fun a b =>
    (∃ (t : S) (x : M), a = Sum.inl t ∧ b = Sum.inr x ∧ rb_aggExchange B t c x = 1) ∨
    (∃ (x : M) (t : S), a = Sum.inr x ∧ b = Sum.inl t ∧ rb_aggExchange B t c x = -1))
    (Sum.inl s) (Sum.inl s')

/-! ## Main theorem for BIN-RB -/

/-- **Theorem mainRB**: Any BIN-RB reaching Boolean co-dependence with |S| > 1 satisfies |M| ≥ |S|. -/
theorem mainRB (B : BINRB S Phen M) (hcodep : rb_boolCodep B)
    (hn_gt_1 : 1 < Finset.card (Finset.univ : Finset S)) :
    Finset.card (Finset.univ : Finset M) ≥ Finset.card (Finset.univ : Finset S) := by
  classical
  obtain ⟨h_codep_all, h_exists⟩ := hcodep
  obtain ⟨cstar, hpsi, hall⟩ := h_exists
  -- Aggregated production relation at cstar
  let produces (s : S) (x : M) : Prop := rb_aggExchange B s cstar x = 1
  let n := Finset.card (Finset.univ : Finset S)
  let m := Finset.card (Finset.univ : Finset M)
  by_contra! h_lt
  have h_exists_useless : ∃ s : S, ∀ x : M, produces s x → ∃ s' : S, s' ≠ s ∧ produces s' x := by
    by_contra! h_all_private
    have h_card_le : n ≤ m := by
      let f : S → M := fun s => (h_all_private s).choose
      have hf_prod : ∀ s, produces s (f s) := fun s => (h_all_private s).choose_spec.1
      have hf_private : ∀ s s', s' ≠ s → ¬ produces s' (f s) :=
        fun s s' hne => (h_all_private s).choose_spec.2 s' hne
      have hf_inj : Function.Injective f := by
        intro a b h_eq
        by_contra! h_ne
        have h_contra := hf_private b a h_ne
        rw [← h_eq] at h_contra
        exact h_contra (hf_prod a)
      have h_card := Fintype.card_le_of_injective f hf_inj
      simp [n, m] at h_card ⊢
      exact h_card
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h_lt h_card_le)
  -- Build c' by removing one strain's phenotypes
  obtain ⟨s₀, hs₀_prop⟩ := h_exists_useless
  let c' : Phen ⊕ M → ℝ := fun x =>
    match x with
    | Sum.inl s_i => if s_i ∈ B.phenOf s₀ then 0 else cstar (Sum.inl s_i)
    | Sum.inr p => cstar (Sum.inr p)
  have hpsi' : rb_psi B c' := by
    refine ⟨?_, ?_, ?_⟩
    · -- Mediator formulas: same as BIN case
      intro p hb
      have hpos : c' (Sum.inr p) > 0 := by simpa [rbval] using hb
      have hp_pos_cstar : cstar (Sum.inr p) > 0 := by simpa [c'] using hpos
      have hb_val : rbval c' (Sum.inr p) := by simp [c', rbval, hp_pos_cstar]
      have hphi_p := hpsi.1 p
      have hp_bval_cstar : rbval cstar (Sum.inr p) := by simpa [rbval] using hp_pos_cstar
      obtain ⟨_, ht_ex⟩ := hphi_p hp_bval_cstar
      obtain ⟨t, ht_prod, ht_bval⟩ := ht_ex
      by_cases ht_mem : t ∈ B.phenOf s₀
      · have hprod_s₀ : produces s₀ p := by
          dsimp [produces]
          rw [rb_aggExchange_eq_one_iff]
          exact ⟨t, ht_mem, ht_bval, by simpa [BINRB.prodSet] using ht_prod⟩
        obtain ⟨s', hs'_ne, hs'_prod⟩ := hs₀_prop p hprod_s₀
        have hs'_prod' : ∃ s_i ∈ B.phenOf s', rbval cstar (Sum.inl s_i) ∧ B.prod s_i p :=
          (rb_aggExchange_eq_one_iff B s' cstar p).mp hs'_prod
        obtain ⟨t', ht'_mem, ht'_bval, ht'_prod⟩ := hs'_prod'
        -- t' ∈ phenOf s' and s' ≠ s₀, so by partition, t' ∉ phenOf s₀
        have ht'_not_s₀ : t' ∉ B.phenOf s₀ := by
          intro h
          have h_unique := B.phenOf_partition t'
          obtain ⟨s, hs_mem, hs_unique⟩ := h_unique
          have hs_eq_s' : s = s' := (hs_unique s' ht'_mem).symm
          have hs_eq_s₀ : s = s₀ := (hs_unique s₀ h).symm
          rw [hs_eq_s₀] at hs_eq_s'; exact hs'_ne hs_eq_s'.symm
        have ht'_bval' : rbval c' (Sum.inl t') := by
          dsimp [c', rbval]; simp [ht'_not_s₀]; simpa [rbval] using ht'_bval
        refine ⟨hb_val, t', ?_, ht'_bval'⟩
        simpa [BINRB.prodSet] using ht'_prod
      · have ht_bval' : rbval c' (Sum.inl t) := by
          dsimp [c', rbval]; simp [ht_mem]; simpa [rbval] using ht_bval
        refine ⟨hb_val, t, ht_prod, ht_bval'⟩
    · -- Phenotype formulas
      intro s_i
      by_cases hs_i_mem : s_i ∈ B.phenOf s₀
      · intro hb; simp [c', rbval, hs_i_mem] at hb
      · intro hb
        have hb_true : rbval c' (Sum.inl s_i) := by
          have hpos : c' (Sum.inl s_i) > 0 := by simpa [rbval] using hb
          simp [c', rbval, hs_i_mem] at hpos ⊢; exact hpos
        have hs_i_bval_cstar : rbval cstar (Sum.inl s_i) := by
          have hpos : c' (Sum.inl s_i) > 0 := by simpa [rbval] using hb
          simp [c', hs_i_mem] at hpos; simpa [rbval] using hpos
        have hphi := hpsi.2.1 s_i
        obtain ⟨_, hall_ing, hall_poison⟩ := hphi hs_i_bval_cstar
        refine ⟨hb_true, ?_, ?_⟩
        · intro p hp_ing
          have hp_bval := hall_ing p hp_ing
          have hp_pos : cstar (Sum.inr p) > 0 := by simpa [rbval] using hp_bval
          simp [c', rbval, hp_pos]
        · intro x hp_poison
          have hx_not_bval := hall_poison x hp_poison
          have hx_le : cstar (Sum.inr x) ≤ 0 := by simpa [rbval] using hx_not_bval
          simp [c', rbval, hx_le]
    · -- Switch formulas
      intro s_i q s_j hsw h_and
      rcases h_and with ⟨hbi, hbq⟩
      by_cases hs_i_mem : s_i ∈ B.phenOf s₀
      · simp [c', rbval, hs_i_mem] at hbi
      · obtain ⟨s, hs_i_mem_s, hs_j_mem_s⟩ := B.switch_intra_strain s_i q s_j hsw
        have hs_j_not_s₀ : s_j ∉ B.phenOf s₀ := by
          intro h
          have h_unique := B.phenOf_partition s_j
          obtain ⟨s', hs'_mem, hs'_unique⟩ := h_unique
          have h1 : s = s' := hs'_unique s hs_j_mem_s
          have h2 : s₀ = s' := hs'_unique s₀ h
          have hs_eq_s₀ : s = s₀ := by rw [h1, h2]
          have hs_i_mem_s₀ : s_i ∈ B.phenOf s₀ := by rw [← hs_eq_s₀]; exact hs_i_mem_s
          exact hs_i_mem hs_i_mem_s₀
        have hs_i_bval_cstar : rbval cstar (Sum.inl s_i) := by
          simp [c', rbval, hs_i_mem] at hbi; simpa [rbval] using hbi
        have hq_bval_cstar : rbval cstar (Sum.inr q) := by
          simp [c', rbval] at hbq; simpa [rbval] using hbq
        have hs_j_bval_cstar := hpsi.2.2 s_i q s_j hsw ⟨hs_i_bval_cstar, hq_bval_cstar⟩
        simp [c', rbval, hs_j_not_s₀]
        simpa [rbval] using hs_j_bval_cstar
  -- c' is mixed, contradiction
  have h_mixed : ¬ (rb_allAlive B c' ∨ rb_allDead B c') := by
    intro h_or
    rcases h_or with (h_all | h_dead)
    · have ha := h_all s₀
      rcases ha with ⟨s_i, hs_i_mem, hs_i_bval⟩
      have : c' (Sum.inl s_i) = 0 := by simp [c', hs_i_mem]
      have : rbval c' (Sum.inl s_i) = false := by simp [rbval, this]
      rw [this] at hs_i_bval; simp at hs_i_bval
    · have h_exists_other := Fintype.exists_ne_of_one_lt_card hn_gt_1 s₀
      obtain ⟨s, hs_ne⟩ := h_exists_other
      have hd := h_dead s
      have ha := hall s
      rcases ha with ⟨s_i, hs_i_mem, hs_i_bval⟩
      have hs_i_not_s₀ : s_i ∉ B.phenOf s₀ := by
        intro h
        have h_unique := B.phenOf_partition s_i
        obtain ⟨s', hs'_mem, hs'_unique⟩ := h_unique
        have h1 : s = s' := hs'_unique s hs_i_mem
        have h2 : s₀ = s' := hs'_unique s₀ h
        rw [← h2] at h1; exact hs_ne h1
      have h_present : rb_strain_present B s c' := by
        refine ⟨s_i, hs_i_mem, ?_⟩
        dsimp [c', rbval]; simp [hs_i_not_s₀]; simpa [rbval] using hs_i_bval
      exact hd h_present
  exact h_mixed (h_codep_all c' hpsi')

/-! ## Lemma lemmaGraphSCRB -/

/-- Named edge relation for G_B(c) to avoid lambda definitional-equality issues. -/
def rbGraphEdge (B : BINRB S Phen M) (c : Phen ⊕ M → ℝ) (a b : S ⊕ M) : Prop :=
  (∃ (t : S) (x : M), a = Sum.inl t ∧ b = Sum.inr x ∧ rb_aggExchange B t c x = 1) ∨
  (∃ (x : M) (t : S), a = Sum.inr x ∧ b = Sum.inl t ∧ rb_aggExchange B t c x = -1)

lemma rb_strainReachAt_iff (B : BINRB S Phen M) (c : Phen ⊕ M → ℝ) (s s' : S) :
    rb_strainReachAt B c s s' ↔ Relation.ReflTransGen (rbGraphEdge B c) (Sum.inl s) (Sum.inl s') := by
  dsimp [rb_strainReachAt, rbGraphEdge]; rfl

lemma rbGraphEdge_prod (B : BINRB S Phen M) (c : Phen ⊕ M → ℝ) (s : S) (x : M)
    (h : rb_aggExchange B s c x = 1) : rbGraphEdge B c (Sum.inl s) (Sum.inr x) :=
  Or.inl ⟨s, x, rfl, rfl, h⟩

lemma rbGraphEdge_cons (B : BINRB S Phen M) (c : Phen ⊕ M → ℝ) (s : S) (x : M)
    (h : rb_aggExchange B s c x = -1) : rbGraphEdge B c (Sum.inr x) (Sum.inl s) :=
  Or.inr ⟨x, s, rfl, rfl, h⟩

/-- All strains are mutually reachable at every all-alive Boolean state. -/
theorem lemmaGraphSCRB (B : BINRB S Phen M)
    (hcodep : rb_boolCodep B)
    (cstar : Phen ⊕ M → ℝ) (hpsi : rb_psi B cstar) (hall : rb_allAlive B cstar) :
    ∀ s s' : S, rb_strainReachAt B cstar s s' := by
  classical
  have h_all_reach : ∀ s s' : S, Relation.ReflTransGen (rbGraphEdge B cstar) (Sum.inl s) (Sum.inl s') := by
    by_contra h_not
    rw [not_forall] at h_not
    obtain ⟨s₀, h_not'⟩ := h_not
    rw [not_forall] at h_not'
    obtain ⟨s₁, hno⟩ := h_not'
    -- C = strains reachable from s₀
    let C : Finset S := Finset.filter (fun t => Relation.ReflTransGen (rbGraphEdge B cstar) (Sum.inl s₀) (Sum.inl t)) Finset.univ
    have hs₀_mem : s₀ ∈ C := by
      dsimp [C]; apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have hs₁_not_mem : s₁ ∉ C := by
      dsimp [C]; intro h; obtain ⟨_, hr⟩ := Finset.mem_filter.mp h; exact hno hr
    have hC_nonempty : C.Nonempty := ⟨s₀, hs₀_mem⟩
    have hC_proper : C ≠ Finset.univ := by
      intro h_eq; apply hs₁_not_mem; simp [h_eq]
    -- Sink property: if s ∈ C produces x (agg=1), and s' consumes x (agg=-1), then s' ∈ C
    have hC_sink : ∀ s ∈ C, ∀ x : M, rb_aggExchange B s cstar x = 1 →
        ∀ s' : S, rb_aggExchange B s' cstar x = -1 → s' ∈ C := by
      intro s hs x hagg s' hagg'
      have hreach : Relation.ReflTransGen (rbGraphEdge B cstar) (Sum.inl s₀) (Sum.inl s) := by
        dsimp [C] at hs; obtain ⟨_, hr⟩ := Finset.mem_filter.mp hs; exact hr
      have h1 : Relation.ReflTransGen (rbGraphEdge B cstar) (Sum.inl s₀) (Sum.inr x) :=
        Relation.ReflTransGen.tail hreach (rbGraphEdge_prod B cstar s x hagg)
      have h2 : Relation.ReflTransGen (rbGraphEdge B cstar) (Sum.inl s₀) (Sum.inl s') :=
        Relation.ReflTransGen.tail h1 (rbGraphEdge_cons B cstar s' x hagg')
      dsimp [C]; apply Finset.mem_filter.mpr; exact ⟨Finset.mem_univ _, h2⟩
    -- Mediators all of whose aggregated producers lie in C
    let badChems : Finset M := Finset.filter (fun p =>
      ∀ s : S, rb_aggExchange B s cstar p = 1 → s ∈ C) Finset.univ
    -- Build c': zero phenotypes of strains in C, and bad mediators
    let c' : Phen ⊕ M → ℝ := fun y =>
      match y with
      | Sum.inl s_i => if ∃ s ∈ C, s_i ∈ B.phenOf s then 0 else cstar (Sum.inl s_i)
      | Sum.inr p => if p ∈ badChems then 0 else cstar (Sum.inr p)
    -- Helpers for c' values
    have hc'_inl_C : ∀ s_i : Phen, (∃ s ∈ C, s_i ∈ B.phenOf s) → c' (Sum.inl s_i) = 0 := by
      intro s_i h; simp [c', h]
    have hc'_inl_not_C : ∀ s_i : Phen, (¬ ∃ s ∈ C, s_i ∈ B.phenOf s) → c' (Sum.inl s_i) = cstar (Sum.inl s_i) := by
      intro s_i h; simp [c', h]
    have hc'_inr_bad : ∀ p : M, p ∈ badChems → c' (Sum.inr p) = 0 := by
      intro p h; simp [c', h]
    have hc'_inr_not_bad : ∀ p : M, p ∉ badChems → c' (Sum.inr p) = cstar (Sum.inr p) := by
      intro p h; simp [c', h]
    -- Verify rb_psi(c')
    have hpsi' : rb_psi B c' := by
      refine ⟨?_, ?_, ?_⟩
      · -- φ_p for mediators
        intro p
        by_cases hp_bad : p ∈ badChems
        · intro hb
          have hf : rbval c' (Sum.inr p) = false := by simp [rbval, hc'_inr_bad p hp_bad]
          rw [hf] at hb; simp at hb
        · intro hb
          have hpos : c' (Sum.inr p) > 0 := by simpa [rbval] using hb
          have hp_pos : cstar (Sum.inr p) > 0 := by
            rw [hc'_inr_not_bad p hp_bad] at hpos; exact hpos
          have hb_val : rbval c' (Sum.inr p) := by simp [rbval, hc'_inr_not_bad p hp_bad, hp_pos]
          -- Since p ∉ badChems, there is a producer outside C
          have h_not_all_C : ∃ s : S, rb_aggExchange B s cstar p = 1 ∧ s ∉ C := by
            have : ¬ ∀ s : S, rb_aggExchange B s cstar p = 1 → s ∈ C := by
              intro hall_C
              apply hp_bad
              dsimp [badChems]; apply Finset.mem_filter.mpr
              exact ⟨Finset.mem_univ _, hall_C⟩
            simpa [not_forall, not_imp] using this
          obtain ⟨s_out, hagg_out, hs_out⟩ := h_not_all_C
          obtain ⟨s_i, hs_i_mem, hs_i_bval, hs_i_prod⟩ :=
            (rb_aggExchange_eq_one_iff B s_out cstar p).mp hagg_out
          have hs_i_not_C : ¬ ∃ s' ∈ C, s_i ∈ B.phenOf s' := by
            intro h; obtain ⟨s', hs'C, hs'_mem⟩ := h
            have h_unique := B.phenOf_partition s_i
            obtain ⟨s'', hs''_mem, hs''_unique⟩ := h_unique
            have h1 : s_out = s'' := hs''_unique s_out hs_i_mem
            have h2 : s' = s'' := hs''_unique s' hs'_mem
            have heq : s_out = s' := h1.trans h2.symm
            rw [← heq] at hs'C; exact hs_out hs'C
          have hs_i_bval' : rbval c' (Sum.inl s_i) := by
            simpa [rbval, hc'_inl_not_C s_i hs_i_not_C] using hs_i_bval
          refine ⟨hb_val, s_i, ?_, hs_i_bval'⟩
          simpa [BINRB.prodSet] using hs_i_prod
      · -- φ_s_i for phenotypes
        intro s_i
        by_cases h_zero : ∃ s ∈ C, s_i ∈ B.phenOf s
        · intro hb
          have hf : rbval c' (Sum.inl s_i) = false := by simp [rbval, hc'_inl_C s_i h_zero]
          rw [hf] at hb; simp at hb
        · intro hb
          have hpos : c' (Sum.inl s_i) > 0 := by simpa [rbval] using hb
          have hs_i_pos : cstar (Sum.inl s_i) > 0 := by
            rw [hc'_inl_not_C s_i h_zero] at hpos; exact hpos
          have hs_i_bval : rbval cstar (Sum.inl s_i) := by simpa [rbval] using hs_i_pos
          have hb_true : rbval c' (Sum.inl s_i) := by
            simp [rbval, hc'_inl_not_C s_i h_zero, hs_i_pos]
          have hphi := hpsi.2.1 s_i
          obtain ⟨_, hall_ing, hall_poison⟩ := hphi hs_i_bval
          refine ⟨hb_true, ?_, ?_⟩
          · intro p hp_ing
            have hp_bval := hall_ing p hp_ing
            have hp_pos : cstar (Sum.inr p) > 0 := by simpa [rbval] using hp_bval
            by_cases hp_bad : p ∈ badChems
            · have h_sub : ∀ s' : S, rb_aggExchange B s' cstar p = 1 → s' ∈ C := by
                dsimp [badChems] at hp_bad
                exact (Finset.mem_filter.mp hp_bad).2
              obtain ⟨s, hs_mem, _⟩ := B.phenOf_partition s_i
              have hs_out : s ∉ C := fun hs => h_zero ⟨s, hs, hs_mem⟩
              have h_cons : B.cons s_i p :=
                B.ing_implies_cons s_i p (by simpa [BINRB.ingSet] using hp_ing)
              have no_prod : ¬ ∃ j ∈ B.phenOf s, rbval cstar (.inl j) ∧ B.prod j p :=
                fun h => hs_out (h_sub s ((rb_aggExchange_eq_one_iff ..).2 h))
              have hneg : rb_aggExchange B s cstar p = -1 := by
                have h2 : ∃ j ∈ B.phenOf s, rbval cstar (.inl j) ∧ B.cons j p := ⟨s_i, hs_mem, hs_i_bval, h_cons⟩
                simp [rb_aggExchange, no_prod, h2]
              obtain ⟨j, hj, hj_present⟩ := ((hpsi.1 p) hp_bval).2
              obtain ⟨t, ht, _⟩ := B.phenOf_partition j
              have hprod := (rb_aggExchange_eq_one_iff B t cstar p).2
                ⟨j, ht, hj_present, by simpa [BINRB.prodSet] using hj⟩
              exact (hs_out (hC_sink t (h_sub t hprod) p hprod s hneg)).elim
            · simp [rbval, hc'_inr_not_bad p hp_bad, hp_pos]
          · intro x hp_poison
            have hx_not := hall_poison x hp_poison
            have hx_le : cstar (Sum.inr x) ≤ 0 := by simpa [rbval] using hx_not
            by_cases hx_bad : x ∈ badChems
            · simp [rbval, hc'_inr_bad x hx_bad]
            · simp [rbval, hc'_inr_not_bad x hx_bad, hx_le]
      · -- φ_sw
        intro s_i q s_j hsw h_and
        rcases h_and with ⟨hbi, hbq⟩
        by_cases h_zero : ∃ s ∈ C, s_i ∈ B.phenOf s
        · have hf : rbval c' (Sum.inl s_i) = false := by simp [rbval, hc'_inl_C s_i h_zero]
          rw [hf] at hbi; simp at hbi
        · -- s_i not in C. By switch_intra_strain, s_j is in the same strain, hence also not in C.
          obtain ⟨s_strain, hs_i_mem, hs_j_mem⟩ := B.switch_intra_strain s_i q s_j hsw
          have hs_j_not_C : ¬ ∃ s ∈ C, s_j ∈ B.phenOf s := by
            intro h; obtain ⟨s', hs'C, hs'_mem⟩ := h
            have h_unique := B.phenOf_partition s_j
            obtain ⟨s'', hs''_mem, hs''_unique⟩ := h_unique
            have h1 : s' = s'' := hs''_unique s' hs'_mem
            have h2 : s_strain = s'' := hs''_unique s_strain hs_j_mem
            have heq : s_strain = s' := h2.trans h1.symm
            apply h_zero; refine ⟨s_strain, ?_, hs_i_mem⟩; rw [heq]; exact hs'C
          have hs_i_bval : rbval cstar (Sum.inl s_i) := by
            have hpos : c' (Sum.inl s_i) > 0 := by simpa [rbval] using hbi
            rw [hc'_inl_not_C s_i h_zero] at hpos; simpa [rbval] using hpos
          have hq_pos : cstar (Sum.inr q) > 0 := by
            have hpos : c' (Sum.inr q) > 0 := by simpa [rbval] using hbq
            by_cases hq_bad : q ∈ badChems
            · rw [hc'_inr_bad q hq_bad] at hpos; linarith
            · rw [hc'_inr_not_bad q hq_bad] at hpos; exact hpos
          have hq_bval : rbval cstar (Sum.inr q) := by simpa [rbval] using hq_pos
          have hs_j_bval := hpsi.2.2 s_i q s_j hsw ⟨hs_i_bval, hq_bval⟩
          simp [rbval, hc'_inl_not_C s_j hs_j_not_C]
          simpa [rbval] using hs_j_bval
    -- c' is mixed, contradiction
    have h_mixed : ¬ (rb_allAlive B c' ∨ rb_allDead B c') := by
      intro h_or
      rcases h_or with (h_all | h_dead)
      · obtain ⟨s, hs⟩ := hC_nonempty
        have ha := h_all s; rcases ha with ⟨s_i, hs_i_mem, hs_i_bval⟩
        have hf : rbval c' (Sum.inl s_i) = false := by
          simp [rbval, hc'_inl_C s_i ⟨s, hs, hs_i_mem⟩]
        rw [hf] at hs_i_bval; simp at hs_i_bval
      · have h_exists_out : ∃ s, s ∉ C := by
          by_contra! h_all_in; apply hC_proper; ext s; simp [h_all_in s]
        obtain ⟨s, hs⟩ := h_exists_out
        have hd := h_dead s; have ha := hall s
        rcases ha with ⟨s_i, hs_i_mem, hs_i_bval⟩
        have hs_i_not_C : ¬ ∃ s' ∈ C, s_i ∈ B.phenOf s' := by
          intro h; obtain ⟨s', hs'C, hs'_mem⟩ := h
          have h_unique := B.phenOf_partition s_i
          obtain ⟨s'', hs''_mem, hs''_unique⟩ := h_unique
          have h1 : s = s'' := hs''_unique s hs_i_mem
          have h2 : s' = s'' := hs''_unique s' hs'_mem
          have heq : s = s' := h1.trans h2.symm
          rw [heq] at hs; exact hs hs'C
        have h_present : rb_strain_present B s c' := by
          refine ⟨s_i, hs_i_mem, ?_⟩
          simpa [rbval, hc'_inl_not_C s_i hs_i_not_C] using hs_i_bval
        exact hd h_present
    exact h_mixed (hcodep.1 c' hpsi')
  intro s s'; rw [rb_strainReachAt_iff]; exact h_all_reach s s'

end CoCulture
