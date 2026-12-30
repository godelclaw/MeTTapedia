import Mettapedia.Combinatorics.WitnessRigidity.PairGroundLinear

/-!
# The finite linear remainder in the set-pair ground-set bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}

def internal (G : Finset (Finset I)) (C : Finset I → Finset I) (A : Finset I) :=
  C A ∩ core G

def external (G : Finset (Finset I)) (C : Finset I → Finset I) (A : Finset I) :=
  C A \ core G

theorem Rows.internal (h : Rows G C t D) :
    Rows G (PairGround.internal G C) t D := by
  refine ⟨⟨fun _ ha => (h.disj _ ha).mono_right inter_subset_left,?_⟩,h.size,?_⟩
  · intro A ha B hb hne
    obtain ⟨i,hi,hu⟩ := h.meets _ ha _ hb hne
    exact ⟨i,hi,mem_inter.mpr ⟨hu,in_core ha hi⟩⟩
  intro A ha
  exact (Nat.add_le_add_left (card_le_card inter_subset_left) t).trans (h.budget A ha)

theorem Rows.external_le (h : Rows G C t D) (ha : A ∈ G) :
    (external G C A).card ≤ paid t D (PairGround.internal G C A) := by
  have := h.budget A ha
  have := card_inter_add_card_sdiff (C A) (core G)
  unfold paid external PairGround.internal
  omega

theorem split_span (G : Finset (Finset I)) (C : Finset I → Finset I) :
    span G C = core G ∪ G.biUnion (external G C) := by
  ext i
  simp only [span,mem_biUnion,mem_union,mem_core,external,mem_sdiff]
  grind

theorem Rows.ambient (h : Rows G C t D) :
    (span G C).card ≤ (core G).card + total G (PairGround.internal G C) t D := by
  rw [split_span]
  exact (card_union_le _ _).trans (Nat.add_le_add_left
    (card_biUnion_le.trans (sum_le_sum fun _ ha => h.external_le ha)) _)

theorem Rows.remainder (h : Rows G C t D) (hs : Scale t b D) :
    (span G C).card ≤ peak t D + 2 * width t * b := by
  by_cases hh : loss G (PairGround.internal G C) t D ≤ (core G).card
  · have := (h.internal.linear hs hh).1
    have := h.internal.total_le
    exact h.ambient.trans (by omega)
  unfold loss at hh
  exact h.ambient.trans (by omega)

theorem linear_remainder (ht : 1 ≤ t) :
    ∃ n, ∀ D ≥ n, ∀ {I : Type} {G : Finset (Finset I)} {C : Finset I → Finset I},
    Rows G C t D → (span G C).card ≤ peak t D + 2 * width t * D := by
  obtain ⟨n,hn⟩ := scale_exists ht 0
  refine ⟨n,fun D hd I G C h => ?_⟩
  obtain ⟨b,_,hs⟩ := hn D hd
  have hl := norm_pos t
  have hb : b ≤ D := (Nat.le_mul_of_pos_left b (by positivity : 0 < 8 * norm t)).trans hs.low
  exact (h.remainder hs).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _)

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
