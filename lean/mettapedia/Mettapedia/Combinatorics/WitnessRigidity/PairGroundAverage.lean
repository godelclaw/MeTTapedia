import Mettapedia.Combinatorics.WitnessRigidity.PairGroundEncode

/-!
# The mean number of absent members of a region
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}

def record (G : Finset (Finset I)) (C : Finset I → Finset I) (t : ℕ) (A : Finset I) :=
  ({A} : Finset (Finset I)) ×ˢ absent G C t (region C A)

def sound (G : Finset (Finset I)) (C : Finset I → Finset I) (b : ℕ) :=
  G.filter fun A => defect G C A = 0 ∧ 2*b ≤ (C A).card

theorem mem_sound :
    A ∈ sound G C b ↔ A ∈ G ∧ defect G C A = 0 ∧ 2*b ≤ (C A).card := mem_filter

theorem sound_cluster (ha : A ∈ sound G C b) : A ∈ cluster G C (region C A) :=
  mem_cluster.mpr ⟨(mem_sound.mp ha).1,(mem_sound.mp ha).2.1,rfl⟩

theorem gap_card (G : Finset (Finset I)) (C : Finset I → Finset I) (b t : ℕ) :
    ((sound G C b).biUnion (record G C t)).card =
    ∑ A ∈ sound G C b, (absent G C t (region C A)).card := by
  rw [card_biUnion]
  · simp [record]
  intro A _ B _ h
  refine disjoint_left.mpr fun p hp hq => h ?_
  exact (mem_singleton.mp (mem_product.mp hp).1).symm.trans
    (mem_singleton.mp (mem_product.mp hq).1)

theorem Rows.gaps (h : Rows G C t D) (b : ℕ) :
    (∑ A ∈ sound G C b, (absent G C t (region C A)).card) ≤
      (costly G C 1).card * (D^t * factor t) := by
  rw [← gap_card]
  have hs : (sound G C b).biUnion (record G C t) ⊆ (costly G C 1).biUnion (box C t) := by
    rintro ⟨A,T⟩ hi
    obtain ⟨B,hb,hr⟩ := mem_biUnion.mp hi
    obtain ⟨ha,ht⟩ := mem_product.mp hr
    change A ∈ ({B} : Finset (Finset I)) at ha
    obtain rfl := mem_singleton.mp ha
    exact h.encode (sound_cluster hb) ht
  apply (card_le_card hs).trans
  refine card_biUnion_le.trans ?_
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ hb => h.box_size (mem_filter.mp hb).1

theorem Rows.select (h : Rows G C t D) (hd : 0 < D)
    (hs : D^t ≤ n * (sound G C b).card) :
    ∃ R, t+2*b ≤ R.card ∧ R.card ≤ D ∧ (absent G C t R).card ≤
      n * (costly G C 1).card * factor t := by
  have hh := pow_pos hd t
  have hp : (sound G C b).Nonempty := card_pos.mp
    (Nat.pos_of_mul_pos_left (hh.trans_le hs))
  obtain ⟨A,ha,hmin⟩ := exists_min_image _ (fun A => (absent G C t (region C A)).card) hp
  obtain ⟨hg,_,hc⟩ := mem_sound.mp ha
  refine ⟨_,(Nat.add_le_add_left hc t).trans (h.region_size hg).ge,h.region_le hg,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hp)
  have he := (sum_le_sum hmin).trans (h.gaps b)
  rw [sum_const,smul_eq_mul] at he
  refine he.trans (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs)) ?_)
  exact le_of_eq (by ring)

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
