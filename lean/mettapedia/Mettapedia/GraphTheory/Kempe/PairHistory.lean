import Mettapedia.GraphTheory.Kempe.PairDecomposition

/-!
# Normal form of a fixed-pair Kempe history

Every finite history using one fixed colour pair is a proper partial
transposition of the original colouring. Its changed set is a union of
original bichromatic components. Thus the possible boundary endpoints of
an arbitrarily long phase are determined by choices on the original
components meeting the boundary. Switching other colour pairs can change
those components, so this normal form does not extend to mixed-pair histories.
-/

namespace SimpleGraph.KempePairHistory

variable {V α : Type*} {G : SimpleGraph V} [DecidableEq α]

def Step (a b : α) (C D : G.Coloring α) : Prop :=
  ∃ K : (C.bicoloredSubgraph a b).ConnectedComponent, D = C.swapOnKempeComponent a b K

/-- Arbitrarily many fixed-pair switches have just a partial transposition
as their net effect. No finiteness or planarity hypothesis is needed. -/
theorem pointwise {a b : α} {C D : G.Coloring α}
    (history : Relation.ReflTransGen (Step a b) C D) :
    ∀ v, D v = C v ∨ D v = Equiv.swap a b (C v) := by
  induction history with
  | refl => exact fun _ => Or.inl rfl
  | @tail D E history step ih =>
      obtain ⟨K, rfl⟩ := step
      intro v
      by_cases hv : v ∈ D.kempeComponentSet a b K
      · rw [D.swapOnKempeComponent_apply_of_mem hv]
        rcases ih v with he | he
        · exact Or.inr (congrArg (Equiv.swap a b) he)
        · exact Or.inl (by rw [he, Equiv.swap_apply_self])
      · rw [D.swapOnKempeComponent_apply_of_not_mem hv]
        exact ih v

/-- The converse normal form: a proper pointwise partial transposition is
an actual finite history using that same fixed pair throughout. -/
theorem of_pointwise [Fintype V] (C D : G.Coloring α) (a b : α)
    (hpair : ∀ v, D v = C v ∨ D v = Equiv.swap a b (C v)) :
    Relation.ReflTransGen (Step a b) C D := by
  classical
  suffices ∀ n : ℕ, ∀ C : G.Coloring α,
      (Finset.univ.filter fun v => C v ≠ D v).card = n →
      (∀ v, D v = C v ∨ D v = Equiv.swap a b (C v)) →
      Relation.ReflTransGen (Step a b) C D from this _ C rfl hpair
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro C hcard hpair
    by_cases heq : C = D
    · subst C
      exact .refl
    · obtain ⟨u, hu⟩ : ∃ u, D u ≠ C u := by
        by_contra! h
        exact heq (DFunLike.ext _ _ fun v => (h v).symm)
      have hus : D u = Equiv.swap a b (C u) := (hpair u).resolve_left hu
      have hua : u ∈ C.bicoloredSet a b :=
        Equiv.eq_or_eq_of_swap_apply_ne_self (fun h => hu (hus.trans h))
      let K := (C.bicoloredSubgraph a b).connectedComponentMk ⟨u, hua⟩
      let next := C.swapOnKempeComponent a b K
      have hchanged := C.component_changed_of_pointwise_swap D a b hpair hu hua
      have hfix (v : V) (hv : v ∈ C.kempeComponentSet a b K) : next v = D v :=
        (C.swapOnKempeComponent_apply_of_mem hv).trans
          ((hpair v).resolve_left (hchanged hv)).symm
      have hnext : ∀ v, D v = next v ∨ D v = Equiv.swap a b (next v) := by
        intro v
        by_cases hv : v ∈ C.kempeComponentSet a b K
        · exact Or.inl (hfix v hv).symm
        · simpa only [next, C.swapOnKempeComponent_apply_of_not_mem hv] using hpair v
      let bad := Finset.univ.filter fun v => C v ≠ D v
      let smaller := Finset.univ.filter fun v => next v ≠ D v
      have hsub : smaller ⊆ bad := by
        intro v hv
        have hn := (Finset.mem_filter.mp hv).2
        have hout : v ∉ C.kempeComponentSet a b K := fun h => hn (hfix v h)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => hn ((C.swapOnKempeComponent_apply_of_not_mem hout).trans h)⟩
      have hub : u ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.symm⟩
      have hun : u ∉ smaller := by
        intro h
        exact (Finset.mem_filter.mp h).2 (hfix u (C.mem_kempeComponentSet_self hua))
      have hlt : smaller.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun h => hun (h.symm ▸ hub)⟩)
      exact (Relation.ReflTransGen.single
        (show Step a b C next from ⟨K,rfl⟩)).trans
        (ih smaller.card hlt next rfl hnext)
/-- A changed vertex forces its entire *original* component to change.
This is the normal form used to exhaust fixed-pair boundary endpoints. -/
theorem component_changed {a b : α} {C D : G.Coloring α}
    (history : Relation.ReflTransGen (Step a b) C D)
    {u : V} (changed : D u ≠ C u) (active : u ∈ C.bicoloredSet a b) :
    C.kempeComponentSet a b
      ((C.bicoloredSubgraph a b).connectedComponentMk ⟨u, active⟩) ⊆
        {v | D v ≠ C v} :=
  C.component_changed_of_pointwise_swap D a b (pointwise history) changed active

theorem physical {a b : α} {C D : G.Coloring α}
    (history : Relation.ReflTransGen (Step a b) C D) : D ∈ G.KempeClosure C :=
  Relation.ReflTransGen.mono (fun _ _ h => by
    obtain ⟨K, rfl⟩ := h
    exact ⟨a, b, K, rfl⟩) _ _ history

end SimpleGraph.KempePairHistory
