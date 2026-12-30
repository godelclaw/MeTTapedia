import Mettapedia.Combinatorics.WitnessRigidity.EluderRank
import Mettapedia.Combinatorics.WitnessRigidity.TriggerSupportScale

/-!
# Which sets of coordinates can all require distinct representatives?
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I} {P Q D : Finset I} {A B C J X Y : Finset I}


open Priced Eluder

def patternOf (D : Finset I) : I → Bool := fun i => decide (i ∈ D)

def oracles (F : Finset (Finset I)) (z : I → Bool) := ∃ D ∈ F, patternOf D = z

def distinguishes (F : Finset (Finset I)) :=
  different (oracles F) (fun _ => false)

theorem private_peels {p : I → ℕ} (hy : Y ⊆ S)
    (hp : Private (distinguishes F) (Priced.fixed p) Y) : Y ∈ peelable S F := by
  refine mem_inside.mpr ⟨hy,fun E he ht => ?_⟩
  obtain ⟨hn,_,hh⟩ := mem_stopped.mp he
  obtain ⟨i,hi,hu⟩ := exists_max_image _ p (nonempty_iff_ne_empty.mpr hn)
  obtain ⟨z,⟨⟨D,hd,rfl⟩,h⟩,hpriv⟩ := hp i (ht hi)
  have heq : i ∈ D := by simpa [patternOf] using h
  have ha : E ∩ D = {i} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_inter.mpr ⟨hi,heq⟩))
    intro j hj
    obtain ⟨ha,hb⟩ := mem_inter.mp hj
    exact mem_singleton.mpr (hpriv j (ht ha) ⟨⟨_,hd,rfl⟩,by simp [patternOf,hb]⟩ (hu j ha))
  exact notMem_empty i (hh ▸ hit.mpr ⟨D,hd,ha⟩)

theorem full_sequence (hy : Y ∈ peelable S F) :
    Sequence (oracles F) (fun _ => false) Y Y.card := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases hn : Y = ∅
    · rw [hn,card_empty]
      exact True.intro
    obtain ⟨hs,hu⟩ := mem_inside.mp hy
    have hh : hits F Y ≠ ∅ :=
      fun h => hu Y (mem_stopped.mpr ⟨hn,hs,h⟩) (Subset.refl _)
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hh
    obtain ⟨D,hd,he⟩ := hit.mp hi
    have ht := mem_inter.mp (he.symm ▸ mem_singleton_self _ : i ∈ Y ∩ D)
    have ha := ih _ (erase_ssubset ht.1) (inside_down hy (erase_subset _ _))
    have hz : ZeroOn (patternOf D) (Y.erase i) := by
      intro j hj
      obtain ⟨hn,hh⟩ := mem_erase.mp hj
      have hd' : j ∉ D := fun h => hn (mem_singleton.mp (he ▸ mem_inter.mpr ⟨hh,h⟩))
      simp [patternOf,hd']
    have hh : ¬ZeroOn (patternOf D) Y := fun h => by simpa [patternOf,ht.2] using h i ht.1
    rw [← card_erase_add_one ht.1]
    exact ha.extra (erase_subset _ _) ⟨D,hd,rfl⟩ hz hh

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
