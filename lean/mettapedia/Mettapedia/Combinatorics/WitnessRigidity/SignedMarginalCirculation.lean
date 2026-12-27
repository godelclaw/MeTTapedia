import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalScope

/-!
# A common local extension rules out strict gains on every ordered sample
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
open Finset LocalDistribution
open scoped Classical

variable {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [AddCommGroup M]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → M}

noncomputable section

variable {F : Visible V} {p q : Data V A M}
variable {H : Visible V} {u v : (V → A) → M} {e : V → A}

open Sample
variable {G : SimpleGraph V} {k : ℕ} {z : (V → A) → ℤ}

/-- The retained positions may be any subset. Hits test all sampled
vertices for membership, including the ones whose colour is forgotten. -/
theorem Legal.no_circulation (hz : Legal G k z) (hk : k ≤ Fintype.card V)
    (P : Fin k → Prop) (matchRow : Row V A k → Row V A k → Bool)
    (hm : ∀ u t, matchRow u t = true ↔ Hit P u t)
    (l : List (Row V A k × Row V A k))
    (he : ∀ e ∈ l, Function.Injective e.1.1 ∧ Function.Injective e.2.1 ∧
      ∀ j, P j → e.1.1 j = e.2.1 j ∧ e.1.2 j = e.2.2 j) :
    ¬ ∀ t : Row V A k, (Function.Injective t.1 ∧
        ∀ x y, G.Adj (t.1 x) (t.1 y) → t.2 x ≠ t.2 y) →
        (l.filter (fun e => matchRow e.2 t)).length <
          (l.filter (fun e => matchRow e.1 t)).length := by
  intro hh
  obtain ⟨s₀,_,h₀⟩ := exists_subset_card_eq ((card_univ (α := V)).symm ▸ hk :
    k ≤ (univ : Finset V).card)
  let i : Scope V k := ⟨s₀,h₀⟩
  let _ : Nonempty (Scope V k) := ⟨i⟩
  have hc : ∀ e ∈ l, ∀ a, check P e.1 a ↔ check P e.2 a := by
    intro e h a
    obtain ⟨ha,hb,hp⟩ := he e h
    refine ⟨fun h => ⟨hb,?_⟩,fun h => ⟨ha,?_⟩⟩
    · intro j hj
      rw [← (hp j hj).1,← (hp j hj).2]
      exact h.2 j hj
    · intro j hj
      rw [(hp j hj).1,(hp j hj).2]
      exact h.2 j hj
  apply hz.moves Subtype.val (fun s : Scope V k => s.property.le)
    (index i) (check P) (check_local P i) l hc
  intro s a hp
  obtain ⟨r,hr,hs⟩ := enumerate_scope s
  have hr' (j) : r j ∈ s.val := hs ▸ mem_image_of_mem r (mem_univ j)
  let t : Row V A k := (r,fun j => a (r j))
  have h := hh t ⟨hr,fun x y => hp _ (hr' x) _ (hr' y)⟩
  have filter_eq (g : Row V A k × Row V A k → Row V A k)
      (hg : ∀ e ∈ l, Function.Injective (g e).1) :
      l.filter (fun e => decide (hits (index i) (check P) (g e) s a)) =
        l.filter (fun e => matchRow (g e) t) := by
    apply List.filter_congr
    intro e he
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,hm]
    exact hits_iff i s a hs (hg e he)
  rw [gain,filter_eq Prod.fst (fun e h => (he e h).1),
    filter_eq Prod.snd (fun e h => (he e h).2.1),sub_pos]
  exact_mod_cast h

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
