import Mettapedia.Combinatorics.WitnessRigidity.TriggerRelative

/-!
# Distance to a cube after completing all fibers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I} {P Q D : Finset I}


def distance (F G : Finset (Finset I)) := (F \ G).card + (G \ F).card

variable {K : Finset (Finset I)}

theorem one_way (F G K : Finset (Finset I)) :
    (F \ K).card ≤ (F \ G).card + (G \ K).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro D hd
  rw [mem_union]
  rw [mem_sdiff] at hd
  by_cases hg : D ∈ G
  · exact .inr (mem_sdiff.mpr ⟨hg,hd.2⟩)
  exact .inl (mem_sdiff.mpr ⟨hd.1,hg⟩)

theorem distance_triangle (F G K : Finset (Finset I)) :
    distance F K ≤ distance F G + distance G K := by
  have := one_way F G K
  have := one_way K G F
  unfold distance
  omega

theorem cylinder_diff (S P : Finset I) (F G : Finset (Finset I)) :
    cylinder S P F \ cylinder S P G = cylinder S P (F \ G) := by
  ext D
  simp only [mem_sdiff,mem_cylinder]
  tauto

theorem cylinder_distance (hp : P ⊆ S) (hf : F ⊆ P.powerset) (hg : G ⊆ P.powerset) :
    distance (cylinder S P F) (cylinder S P G) = 2^(S \ P).card * distance F G := by
  rw [distance,cylinder_diff,cylinder_diff,cylinder_size hp (sdiff_subset.trans hf),
    cylinder_size hp (sdiff_subset.trans hg),distance,Nat.mul_add]

theorem cylinder_cube (hr : R ⊆ P) (hp : P ⊆ S) :
    cylinder S P R.powerset = (R ∪ (S \ P)).powerset := by
  ext D
  rw [mem_cylinder,mem_powerset,mem_powerset]
  constructor
  · intro h i hi
    by_cases hj : i ∈ P
    · exact mem_union_left _ (h.2 (mem_inter.mpr ⟨hi,hj⟩))
    exact mem_union_right _ (mem_sdiff.mpr ⟨h.1 hi,hj⟩)
  intro h
  refine ⟨h.trans (union_subset (hr.trans hp) sdiff_subset),fun i hi => ?_⟩
  obtain ⟨hi,hj⟩ := mem_inter.mp hi
  exact (mem_union.mp (h hi)).resolve_right fun hu => (mem_sdiff.mp hu).2 hj

theorem lift_cube (hf : F ⊆ S.powerset) (hp : P ⊆ S) (hr : R ⊆ P) :
    distance F (R ∪ (S \ P)).powerset ≤ (holes S P F).card +
      2^(S \ P).card * distance (restrictTo P F) R.powerset := by
  rw [← cylinder_cube hr hp]
  refine le_trans (distance_triangle _ (cylinder S P (restrictTo P F)) _) ?_
  have hs : R.powerset ⊆ P.powerset :=
    fun _ hw => mem_powerset.mpr ((mem_powerset.mp hw).trans hr)
  rw [cylinder_distance hp (restricted_in P F) hs,distance,
    sdiff_eq_empty_iff_subset.mpr (cylinder_covers hf _),card_empty,zero_add]
  exact le_rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
