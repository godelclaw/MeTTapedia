import Mettapedia.Combinatorics.WitnessRigidity.PairGroundAmbient

/-!
# Full substitution links propagate the union of a pair
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}

def region (C : Finset I → Finset I) (A : Finset I) := A ∪ C A

def cluster (G : Finset (Finset I)) (C : Finset I → Finset I) (R : Finset I) :=
  G.filter fun A => defect G C A = 0 ∧ region C A = R

def absent (G : Finset (Finset I)) (C : Finset I → Finset I) (t : ℕ) (R : Finset I) :=
  R.powersetCard t \ cluster G C R

theorem mem_cluster : A ∈ cluster G C R ↔ A ∈ G ∧ defect G C A = 0 ∧ region C A = R :=
  mem_filter

theorem Rows.region_size (h : Rows G C t D) (ha : A ∈ G) :
    (region C A).card = t+(C A).card := by
  rw [region,card_union_of_disjoint (show Disjoint A (C A) from h.disj _ ha),h.size _ ha]

theorem Rows.region_le (h : Rows G C t D) (ha : A ∈ G) : (region C A).card ≤ D :=
  (h.region_size ha).le.trans (h.budget _ ha)

theorem Rows.cluster_sub (h : Rows G C t D) (R : Finset I) :
    cluster G C R ⊆ R.powersetCard t := by
  intro A ha
  obtain ⟨ha',_,rfl⟩ := mem_cluster.mp ha
  exact mem_powersetCard.mpr ⟨subset_union_left,h.size _ ha'⟩

theorem full_link (h : defect G C A = 0) (hx : x ∈ A) (hy : y ∈ C A) :
    replace A x y ∈ G := by
  have hh : (holes G C A x).card ≤ defect G C A :=
    single_le_sum (f := fun z => (holes G C A z).card) (fun _ _ => Nat.zero_le _) hx
  by_contra hn
  have hs : (holes G C A x).Nonempty := ⟨y,mem_holes.mpr ⟨hy,hn⟩⟩
  have := card_pos.mpr hs
  omega

theorem Rows.inclusion (h : Rows G C t D) (ha : A ∈ G) (hf : defect G C A = 0)
    (hx : x ∈ A) (hb : B ∈ G) (hs : A.erase x ⊆ B) :
    region C A ⊆ region C B := by
  intro i hi
  by_cases hh : i ∈ B
  · exact mem_union_left _ hh
  have hj : replace A x i ∈ G := by
    rcases mem_union.mp hi with hi|hi
    · have he : i = x := Classical.byContradiction fun hn => hh (hs (mem_erase.mpr ⟨hn,hi⟩))
      rw [replace,he,insert_erase hx]
      exact ha
    exact full_link hf hx hi
  have hn : replace A x i ≠ B := fun he => hh (he ▸ mem_insert_self _ _)
  obtain ⟨j,hj,hj'⟩ := h.meets _ hj _ hb hn
  rcases mem_insert.mp hj with he|hj
  · exact mem_union_right _ (he ▸ hj')
  exact (disjoint_left.mp (h.disj _ hb) (hs hj) hj').elim

theorem Rows.same (h : Rows G C t D) (ha : A ∈ G) (hf : defect G C A = 0)
    (hx : x ∈ A) (hy : y ∈ C A) (hb : defect G C (replace A x y) = 0) :
    region C A = region C (replace A x y) := by
  have hn : y ∉ A := disjoint_right.mp (h.disj _ ha) hy
  have hs := full_link hf hx hy
  apply Subset.antisymm (h.inclusion ha hf hx hs (subset_insert _ _))
  apply h.inclusion hs hb (show y ∈ replace A x y from mem_insert_self _ _) ha
  simp [replace,hn]
  exact erase_subset _ _

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
