import Mettapedia.Combinatorics.WitnessRigidity.PairGroundTrade

/-!
# Edge deletion and minimum transversals
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : Finset I → Finset I}

def Cover (H : Finset (Finset I)) (S : Finset I) : Prop :=
  ∀ E ∈ H, ∃ i ∈ S, i ∈ E

/-- Deletion-critical for transversal number t+1, with rank at most d. -/
structure Critical (H : Finset (Finset I)) (t d : ℕ) : Prop where
  edges : ∀ E ∈ H, E.Nonempty
  rank : ∀ E ∈ H, E.card ≤ d
  noSmall : ∀ S : Finset I, S.card ≤ t → ¬ Cover H S
  deletion : ∀ E ∈ H, ∃ A : Finset I, A.card ≤ t ∧ Cover (H.erase E) A

theorem Cover.add (h : Cover (H.erase E) A) (hi : i ∈ E) :
    Cover H (insert i A) := by
  intro T ht
  by_cases hn : T = E
  · exact ⟨i,mem_insert_self ..,hn.symm ▸ hi⟩
  obtain ⟨j,hj,hj'⟩ := h _ (mem_erase.mpr ⟨hn,ht⟩)
  exact ⟨j,mem_insert_of_mem hj,hj'⟩

theorem Critical.present (h : Critical H t d) : H.Nonempty := by
  by_contra hn
  exact h.noSmall ∅ (by simp) fun _ he => (hn ⟨_,he⟩).elim

theorem Critical.witness (h : Critical H t d) (he : E ∈ H) :
    ∃ A : Finset I, A.card = t ∧ Disjoint A E ∧ Cover (H.erase E) A := by
  obtain ⟨A,hc,ha⟩ := h.deletion E he
  obtain ⟨i,hi⟩ := h.edges E he
  have hh : t < (insert i A).card := lt_of_not_ge fun h' => h.noSmall _ h' (ha.add hi)
  refine ⟨A,by have := card_insert_le i A; omega,disjoint_left.mpr ?_,ha⟩
  intro j hj hj'
  have := ha.add hj'
  rw [insert_eq_of_mem hj] at this
  exact h.noSmall _ hc this

theorem Critical.minimum (h : Critical H t d) :
    IsLeast {k | ∃ S : Finset I, Cover H S ∧ S.card = k} (t+1) := by
  obtain ⟨E,he⟩ := h.present
  obtain ⟨A,hc,hd,ha⟩ := h.witness he
  obtain ⟨i,hi⟩ := h.edges E he
  refine ⟨⟨_,ha.add hi,by rw [card_insert_of_notMem (disjoint_right.mp hd hi),hc]⟩,?_⟩
  rintro _ ⟨S,hs,rfl⟩
  exact lt_of_not_ge fun hx => h.noSmall S hx hs

theorem Critical.pairs (h : Critical H t d) :
    ∃ F : Finset I → Finset I, Pairs H F id ∧ ∀ E ∈ H, (F E).card = t := by
  choose! F hf hd hh using (fun E he => h.witness (E := E) he)
  exact ⟨F,⟨hd,fun E he Z hz hn => hh E he Z (mem_erase.mpr ⟨hn.symm,hz⟩)⟩,hf⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
