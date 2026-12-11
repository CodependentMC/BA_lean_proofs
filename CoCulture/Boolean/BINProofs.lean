module

public import Mathlib
public import CoCulture.Boolean.BIN

open Finset
open CoCulture

/-!
# Proofs of BIN results from content.tex

* `lemmaGraphSC` — Lemma: Boolean co-dependence → S strongly connected in G_B
* `main` — Theorem: Boolean co-dependence → |M| ≥ |S|
-/

@[expose] public section

namespace CoCulture

variable {S M : Type*} [Fintype S] [Fintype M] [DecidableEq S] [DecidableEq M]

/-! ### Helper: transitivity of graph reachability -/

lemma GraphReach.snoc {B : BIN S M} {x y z : S ⊕ M}
    (h : GraphReach B x y) (he : GraphEdge B y z) : GraphReach B x z := by
  induction h with
  | refl _ => exact GraphReach.step _ _ _ he (GraphReach.refl _)
  | step a b c hedr hrest ih => exact GraphReach.step a b z hedr (ih he)

lemma GraphReach.trans {B : BIN S M} {x y z : S ⊕ M}
    (h1 : GraphReach B x y) (h2 : GraphReach B y z) : GraphReach B x z := by
  revert h1
  induction h2 with
  | refl _ => intro h1; exact h1
  | step a b c hedr hrest ih =>
    intro h1
    have hxb : GraphReach B x b := snoc h1 hedr
    exact ih hxb

/-! ### Deriving eachStrainProduces from strong connectivity (n > 1) -/

/-- In the bipartite graph G_B, edges from a strain node can only be production edges
(to mediator nodes). So any path from s to a different node must start with a prodEdge. -/
lemma strain_has_outedge (B : BIN S M) (s s' : S) (h : strainReach B s s') (hne : s ≠ s') :
    ∃ x : M, B.prod s x := by
  -- Unfold the reachability: a path from Sum.inl s to Sum.inl s'
  -- The first step must be from Sum.inl s to some Sum.inr x via prodEdge
  cases h with
  | refl _ => exact absurd rfl hne
  | step _ y _ hedr _ =>
    -- hedr : GraphEdge B (Sum.inl s) y
    -- The only constructor that starts from Sum.inl is prodEdge
    cases hedr with
    | prodEdge _ x hprod => exact ⟨x, hprod⟩

/-- If S is strongly connected and |S| > 1, then every strain produces at least one mediator.
This replaces the `eachStrainProduces` axiom when n > 1. -/
lemma eachStrainProduces_of_stronglyConnected (B : BIN S M) (hsc : stronglyConnected B)
    (hcard : 1 < Finset.card (Finset.univ : Finset S)) (s : S) : ∃ x : M, B.prod s x := by
  -- Since |S| > 1, there exists s' ≠ s
  have h_exists_other : ∃ s' : S, s' ≠ s := by
    by_contra! h_all_eq
    have h_card_one : Finset.card (Finset.univ : Finset S) = 1 := by
      have huniv : (Finset.univ : Finset S) = {s} := by
        ext t; simp [h_all_eq t]
      simp [huniv]
    omega
  obtain ⟨s', hs'_ne⟩ := h_exists_other
  have hreach := hsc s s'
  exact strain_has_outedge B s s' hreach hs'_ne.symm

/-! ## 2. Lemma lemmaGraphSC -/

/-- **Lemma lemmaGraphSC**: If a BIN respects Boolean co-dependence,
then S is strongly connected in G_B. -/
theorem lemmaGraphSC (B : BIN S M) (hcodep : boolCodep B) : stronglyConnected B := by
  classical
  by_contra h_not_sc
  simp only [stronglyConnected, not_forall] at h_not_sc
  obtain ⟨s₀, s₁, hno⟩ := h_not_sc
  -- C = strains reachable from s₀
  let C : Finset S := Finset.filter (fun t => strainReach B s₀ t) Finset.univ
  have hs₀_mem : s₀ ∈ C := by
    dsimp [C]
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, GraphReach.refl _⟩
  have hs₁_not_mem : s₁ ∉ C := by
    dsimp [C]
    intro h
    obtain ⟨_, hr⟩ := Finset.mem_filter.mp h
    exact hno hr
  have hC_nonempty : C.Nonempty := ⟨s₀, hs₀_mem⟩
  have hC_proper : C ≠ Finset.univ := by
    intro h_eq
    have hmem : s₁ ∈ C := by simp [h_eq]
    exact hs₁_not_mem hmem
  -- Sink property: if s ∈ C produces x, and s' consumes x without producing it, then s' ∈ C
  have hC_sink : ∀ s ∈ C, ∀ x : M, B.prod s x → ∀ s' : S, B.cons s' x → ¬ B.prod s' x → s' ∈ C := by
    intro s hs x hprod s' hcons hnotprod
    have hreach : strainReach B s₀ s := by
      dsimp [C] at hs; obtain ⟨_, hr⟩ := Finset.mem_filter.mp hs; exact hr
    have h_edge_sx : GraphEdge B (Sum.inl s) (Sum.inr x) := GraphEdge.prodEdge s x hprod
    have h_edge_xs' : GraphEdge B (Sum.inr x) (Sum.inl s') := GraphEdge.consEdge s' x hcons hnotprod
    have h_path_sx : GraphReach B (Sum.inl s) (Sum.inr x) :=
      GraphReach.step (Sum.inl s) (Sum.inr x) (Sum.inr x) h_edge_sx (GraphReach.refl _)
    have h_path_xs' : GraphReach B (Sum.inr x) (Sum.inl s') :=
      GraphReach.step (Sum.inr x) (Sum.inl s') (Sum.inl s') h_edge_xs' (GraphReach.refl _)
    have h_total : GraphReach B (Sum.inl s₀) (Sum.inl s') :=
      (hreach.trans h_path_sx).trans h_path_xs'
    dsimp [C]
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, h_total⟩
  -- Get all-alive ψ-state
  obtain ⟨h_codep_all, h_exists⟩ := hcodep
  obtain ⟨cstar, hpsi, hall⟩ := h_exists
  -- Mediators all of whose producers are in C
  let badChems : Finset M := Finset.filter (fun p => B.prodSet p ⊆ C) Finset.univ
  -- Build c'
  let c' : S ⊕ M → ℝ := fun x =>
    match x with
    | Sum.inl s => if s ∈ C then 0 else cstar (Sum.inl s)
    | Sum.inr p => if p ∈ badChems then 0 else cstar (Sum.inr p)
  -- Boolean values in c'
  have hb_inl : ∀ s : S, bval c' (Sum.inl s) = decide (s ∉ C) := by
    intro s
    dsimp [c', bval]
    by_cases h : s ∈ C
    · simp [h]
    · have ha := hall s
      have ha_pos : cstar (Sum.inl s) > 0 := by simpa [bval] using ha
      simp [h, ha_pos]
  -- For s ∉ C, all its ingredients are present in cstar and not in badChems
  have h_ing_ok : ∀ s : S, s ∉ C → ∀ p ∈ B.ingSet s, p ∉ badChems ∧ cstar (Sum.inr p) > 0 := by
    intro s hs_not_C p hp_ing
    have hp_pos : cstar (Sum.inr p) > 0 := by
      have hphi := hpsi.1 s
      have ha := hall s
      have hall_ing := hphi ha
      have hp_bval := hall_ing.2 p hp_ing
      simpa [bval] using hp_bval
    by_cases hprod_s_p : B.prod s p
    · -- s produces p, so s ∈ prodSet p, but s ∉ C, hence prodSet p ⊈ C
      have hs_prodSet : s ∈ B.prodSet p := by
        simp [BIN.prodSet, hprod_s_p]
      have h_not_sub : ¬ B.prodSet p ⊆ C := fun hsub => hs_not_C (hsub hs_prodSet)
      have hp_not_bad : p ∉ badChems := by
        dsimp [badChems]
        simp [h_not_sub]
      exact ⟨hp_not_bad, hp_pos⟩
    · -- s does not produce p; ing implies cons
      have hcons_s_p : B.cons s p := B.ing_implies_cons s p (by simpa [BIN.ingSet] using hp_ing)
      by_cases hp_bad : p ∈ badChems
      · -- The ingredient is present, so its mediator clause supplies a producer.
        have h_sub : B.prodSet p ⊆ C := by
          dsimp [badChems] at hp_bad
          obtain ⟨_, hsub⟩ := Finset.mem_filter.mp hp_bad
          exact hsub
        obtain ⟨c, hc_mem, _⟩ := ((hpsi.2 p) (by simpa [bval] using hp_pos)).2
        have hc_prod : B.prod c p := (Finset.mem_filter.mp hc_mem).2
        have hc_C : c ∈ C := h_sub hc_mem
        have hs_C : s ∈ C := hC_sink c hc_C p hc_prod s hcons_s_p hprod_s_p
        exact absurd hs_C hs_not_C
      · exact ⟨hp_bad, hp_pos⟩
  -- Verify ψ(c')
  have hpsi' : psi B c' := by
    refine ⟨?_, ?_⟩
    · intro s
      by_cases hsC : s ∈ C
      · intro hb
        rw [hb_inl s] at hb
        simp [hsC] at hb
      · intro hb
        have hb_true : bval c' (Sum.inl s) := by simp [hb_inl s, hsC]
        refine ⟨hb_true, ?_⟩
        intro p hp
        have ⟨hp_not_bad, hp_pos⟩ := h_ing_ok s hsC p hp
        simp [c', bval, hp_not_bad, hp_pos]
    · intro p
      by_cases hp_bad : p ∈ badChems
      · intro hb
        have hfalse : bval c' (Sum.inr p) = false := by
          simp [c', bval, hp_bad]
        rw [hfalse] at hb
        simp at hb
      · intro hb
        have hpos : c' (Sum.inr p) > 0 := by simpa [bval] using hb
        have hp_pos_cstar : cstar (Sum.inr p) > 0 := by
          dsimp [c'] at hpos; simp [hp_bad] at hpos; exact hpos
        have hb_val : bval c' (Sum.inr p) := by
          simp [c', bval, hp_bad, hp_pos_cstar]
        have h_not_all_C : ¬ B.prodSet p ⊆ C := by
          dsimp [badChems] at hp_bad
          intro hsub
          apply hp_bad
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _, hsub⟩
        obtain ⟨s, hs_prod, hs_not_C⟩ : ∃ s ∈ B.prodSet p, s ∉ C := by
          simpa [Finset.not_subset] using h_not_all_C
        have hs_pos_cstar : cstar (Sum.inl s) > 0 := by
          have ha := hall s; simpa [bval] using ha
        refine ⟨hb_val, s, hs_prod, ?_⟩
        simp [c', bval, hs_not_C, hs_pos_cstar]
  -- c' is mixed, contradicting co-dependence
  have h_mixed : ¬ (allAlive c' ∨ allDead c') := by
    intro h_or
    rcases h_or with (h_all | h_dead)
    · obtain ⟨s, hs⟩ := hC_nonempty
      have ha := h_all s
      simp [hb_inl s, hs] at ha
    · have h_exists_out : ∃ s, s ∉ C := by
        by_contra! h_all_in
        apply hC_proper
        ext s; simp [h_all_in s]
      obtain ⟨s, hs⟩ := h_exists_out
      have hd := h_dead s
      simp [hb_inl s, hs] at hd
  exact h_mixed (h_codep_all c' hpsi')

/-! ## 3. Theorem main — m ≥ n -/

/-- **Theorem main**: Any BIN reaching Boolean co-dependence with |S| > 1 satisfies |M| ≥ |S|. -/
theorem main (B : BIN S M) (hcodep : boolCodep B)
    (hn_gt_1 : 1 < Finset.card (Finset.univ : Finset S)) :
    Finset.card (Finset.univ : Finset M) ≥ Finset.card (Finset.univ : Finset S) := by
  classical
  let n := Finset.card (Finset.univ : Finset S)
  let m := Finset.card (Finset.univ : Finset M)
  have hn_gt_1' : 1 < n := hn_gt_1
  by_contra! h_lt
  -- h_lt : m < n
  have h_sc : stronglyConnected B := lemmaGraphSC B hcodep
  -- Every strain produces something (derived from strong connectivity + n > 1)
  have h_each_prod : ∀ s : S, ∃ x : M, B.prod s x :=
    fun s => eachStrainProduces_of_stronglyConnected B h_sc hn_gt_1 s
  -- Pigeonhole: since m < n and every strain produces something,
  -- there exists a strain s such that every mediator it produces is also produced by another strain.
  have h_exists_useless : ∃ s : S, ∀ x : M, B.prod s x → ∃ s' : S, s' ≠ s ∧ B.prod s' x := by
    by_contra! h_all_private
    -- h_all_private: ∀ s, ∃ x, B.prod s x ∧ ∀ s' ≠ s, ¬ B.prod s' x
    have h_card_le : n ≤ m := by
      let f : S → M := fun s => (h_all_private s).choose
      have hf_prod : ∀ s, B.prod s (f s) := fun s => (h_all_private s).choose_spec.1
      have hf_private : ∀ s s', s' ≠ s → ¬ B.prod s' (f s) :=
        fun s s' hne => (h_all_private s).choose_spec.2 s' hne
      have hf_inj : Function.Injective f := by
        intro a b h_eq
        by_contra! h_ne
        -- h_ne : a ≠ b
        -- hf_private b a h_ne : ¬ B.prod a (f b)
        -- h_eq : f a = f b, so h_eq ▸ hf_prod a : B.prod a (f b)
        have h_contra := hf_private b a h_ne
        rw [← h_eq] at h_contra
        exact h_contra (hf_prod a)
      have h_card := Fintype.card_le_of_injective f hf_inj
      simp [n, m] at h_card ⊢
      exact h_card
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h_lt h_card_le)
  -- Get all-alive ψ-state
  obtain ⟨h_codep_all, h_exists⟩ := hcodep
  obtain ⟨cstar, hpsi, hall⟩ := h_exists
  obtain ⟨s₀, hs₀_prop⟩ := h_exists_useless
  -- Build c': set strain s₀ to 0, keep everything else
  let c' : S ⊕ M → ℝ := fun x =>
    match x with
    | Sum.inl s => if s = s₀ then 0 else cstar (Sum.inl s)
    | Sum.inr p => cstar (Sum.inr p)
  -- Verify ψ(c')
  have hpsi' : psi B c' := by
    refine ⟨?_, ?_⟩
    · intro s
      by_cases hs_eq : s = s₀
      · subst hs_eq
        intro hb
        simp [c', bval] at hb
      · intro hb
        have hb_true : bval c' (Sum.inl s) := by
          simp [c', bval, hs_eq]
          have ha := hall s
          simpa [bval] using ha
        refine ⟨hb_true, ?_⟩
        intro p hp
        have hphi := hpsi.1 s
        have ha := hall s
        have hall_ing := hphi ha
        have hp_bval := hall_ing.2 p hp
        have hp_pos : cstar (Sum.inr p) > 0 := by simpa [bval] using hp_bval
        simp [c', bval, hp_pos]
    · intro p hb
      have hpos : c' (Sum.inr p) > 0 := by simpa [bval] using hb
      have hp_pos_cstar : cstar (Sum.inr p) > 0 := by
        dsimp [c'] at hpos; simpa using hpos
      have hb_val : bval c' (Sum.inr p) := by
        simp [c', bval, hp_pos_cstar]
      -- Need a producer with bval c' (inl s) = true (i.e., s ≠ s₀)
      have hphi_p := hpsi.2 p
      have hp_bval_cstar : bval cstar (Sum.inr p) := by simpa [bval] using hp_pos_cstar
      obtain ⟨_, ht_ex⟩ := hphi_p hp_bval_cstar
      obtain ⟨t, ht_prod, ht_bval⟩ := ht_ex
      have ht_pos_cstar : cstar (Sum.inl t) > 0 := by simpa [bval] using ht_bval
      by_cases ht_eq : t = s₀
      · -- t = s₀ produces p, but by pigeonhole property, there's another producer
        have hprod_s₀ : B.prod s₀ p := by
          rw [ht_eq] at ht_prod
          simpa [BIN.prodSet] using ht_prod
        have h_other := hs₀_prop p hprod_s₀
        obtain ⟨t', ht'_ne, ht'_prod⟩ := h_other
        have ht'_bval : bval c' (Sum.inl t') := by
          simp [c', bval, ht'_ne]
          have ha := hall t'
          simpa [bval] using ha
        refine ⟨hb_val, t', ?_, ht'_bval⟩
        simp [BIN.prodSet, ht'_prod]
      · have ht_bval' : bval c' (Sum.inl t) := by
          simp [c', bval, ht_eq, ht_pos_cstar]
        refine ⟨hb_val, t, ht_prod, ht_bval'⟩
  -- c' is mixed: s₀ absent, others present
  have h_mixed : ¬ (allAlive c' ∨ allDead c') := by
    intro h_or
    rcases h_or with (h_all | h_dead)
    · have ha := h_all s₀
      simp [c', bval] at ha
    · -- all dead: need some s ≠ s₀. Since m < n and m ≥ 1, n ≥ 2.
      have hm_pos : m ≥ 1 := by
        have h_nonempty_S : Nonempty S := by
          by_contra! h_empty
          have hcard0 : n = 0 := by
            simp [n]
          omega
        obtain ⟨s⟩ := h_nonempty_S
        obtain ⟨x, _hx⟩ := h_each_prod s
        simp [m]
        exact Finset.one_le_card.mpr ⟨x, Finset.mem_univ _⟩
      have hn_ge_2 : n ≥ 2 := by omega
      have h_exists_other : ∃ s : S, s ≠ s₀ := by
        by_contra! h_all_eq
        have h_card_one : n = 1 := by
          have huniv_eq : (Finset.univ : Finset S) = {s₀} := by
            ext s; simp [h_all_eq s]
          have : Finset.card (Finset.univ : Finset S) = 1 := by
            rw [huniv_eq]; simp
          simpa [n] using this
        omega
      obtain ⟨s, hs_ne⟩ := h_exists_other
      have hd := h_dead s
      have ha := hall s
      have ha_pos : cstar (Sum.inl s) > 0 := by simpa [bval] using ha
      simp [c', bval, hs_ne, ha_pos] at hd
  exact h_mixed (h_codep_all c' hpsi')

end CoCulture
