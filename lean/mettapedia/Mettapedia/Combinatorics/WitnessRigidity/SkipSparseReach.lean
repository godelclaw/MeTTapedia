import Mettapedia.Combinatorics.WitnessRigidity.SkipSparseIncidence

/-!
# The first and second neighborhoods of a small set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipSparse
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {A K T V W : Finset I} {p : I × I} {i j : I} {k : ℕ}
variable [Fintype I]

def targets (G : I → I → Prop) (A T : Finset I) := (between G A T).image Prod.snd

theorem mem_targets : i ∈ targets G A T ↔ i ∈ T ∧ ∃ j ∈ A, G j i := by
  constructor
  · intro hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨hg,hj,hk⟩ := mem_between.mp hp
    exact ⟨hk,_,hj,hg⟩
  · rintro ⟨hi,j,hj,hg⟩
    exact mem_image.mpr ⟨(j,i),mem_between.mpr ⟨hg,hj,hi⟩,rfl⟩

theorem targets_sub : targets G A T ⊆ T := fun _ h => (mem_targets.mp h).1

theorem targets_le (G : I → I → Prop) (A T : Finset I) :
    (targets G A T).card ≤ countTo G A T := card_image_le

theorem trim (G : I → I → Prop) (A T : Finset I) :
    countTo G A (targets G A T) = countTo G A T := by
  apply le_antisymm (more G (Subset.refl _) targets_sub)
  apply card_le_card
  intro p hp
  obtain ⟨hg,hi,_⟩ := mem_between.mp hp
  exact mem_between.mpr ⟨hg,hi,mem_image.mpr ⟨p,hp,rfl⟩⟩

theorem from_vertex (G : I → I → Prop) (A T : Finset I) :
    countTo G A T = ∑ i ∈ A, (T.filter (G i)).card := by
  rw [countTo,card_eq_sum_card_fiberwise
    (f := Prod.fst) (t := A) (fun _ hp => (mem_between.mp hp).2.1)]
  refine sum_congr rfl fun i hi => ?_
  apply card_bij (fun p _ => p.2)
  · intro p hp
    obtain ⟨hu,rfl⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_between.mp hu).2.2,(mem_between.mp hu).1⟩
  · intro p hp q hq he
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
  · intro j hj
    obtain ⟨hj,hg⟩ := mem_filter.mp hj
    exact ⟨(i,j),mem_filter.mpr ⟨mem_between.mpr ⟨hg,hi,hj⟩,rfl⟩,rfl⟩

theorem cap (hd : ∀ i, (nb G i).card ≤ 100) (A T : Finset I) :
    countTo G A T ≤ 100 * A.card := by
  refine le_trans (more G (Subset.refl A) (subset_univ T)) ?_
  rw [from_vertex]
  exact (sum_le_sum (s := A) (fun i _ => hd i)).trans_eq (by simp [mul_comm])

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipSparse
