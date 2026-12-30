import Mettapedia.Combinatorics.WitnessRigidity.TriggerSpanning

/-!
# Fixed sets and the inner vertex boundary of the independence complex
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I} {P Q D : Finset I} {A B C J X Y : Finset I}


def inside (S : Finset I) (F : Finset (Finset I)) := S.powerset.filter (Independent F)

def stableSets (S : Finset I) (F : Finset (Finset I)) := S.powerset.filter (Fixed F)

def rim (S : Finset I) (G : Finset (Finset I)) :=
  G.filter fun Y => ∃ i ∈ S, insert i Y ∉ G ∨ Y.erase i ∉ G

theorem mem_inside : Y ∈ inside S F ↔ Y ⊆ S ∧ Independent F Y := by
  rw [inside,mem_filter,mem_powerset]

theorem mem_stable : J ∈ stableSets S F ↔ J ⊆ S ∧ Fixed F J := by
  rw [stableSets,mem_filter,mem_powerset]

theorem mem_rim : Y ∈ rim S G ↔ Y ∈ G ∧ ∃ i ∈ S, insert i Y ∉ G ∨ Y.erase i ∉ G :=
  mem_filter

theorem inside_in (S : Finset I) (F : Finset (Finset I)) :
    inside S F ⊆ S.powerset := filter_subset _ _

theorem rim_in (S : Finset I) (G : Finset (Finset I)) : rim S G ⊆ G := filter_subset _ _

theorem Independent.shrink (h : Independent F Y) (hx : X ⊆ Y) : Independent F X :=
  fun _ he hu => h _ he (hu.trans hx)

theorem inside_down (hy : Y ∈ inside S F) (hx : X ⊆ Y) : X ∈ inside S F :=
  mem_inside.mpr ⟨hx.trans (mem_inside.mp hy).1,(mem_inside.mp hy).2.shrink hx⟩

theorem independent_insert (h : Fixed F Y) (hy : Independent F Y) (i : I) :
    Independent F (insert i Y) := by
  intro E he hu
  by_cases hi : i ∈ E
  · have hh : E.erase i ⊆ Y := fun j hj =>
      (mem_insert.mp (hu (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
    rw [insert_eq_of_mem (h E he i hi hh)] at hu
    exact hy _ he hu
  exact hy E he (fun j hj => (mem_insert.mp (hu hj)).resolve_left fun h => hi (h ▸ hj))

theorem off_rim (hy : Y ∈ inside S F) (h : Fixed F Y) :
    Y ∉ rim S (inside S F) := by
  intro hu
  obtain ⟨_,i,hi,hh⟩ := mem_rim.mp hu
  rcases hh with hh|hh
  · exact hh (mem_inside.mpr ⟨insert_subset hi (mem_inside.mp hy).1,
      independent_insert h (mem_inside.mp hy).2 i⟩)
  exact hh (inside_down hy (erase_subset _ _))

theorem on_rim (hy : Y ∈ inside S F) (he : E ∈ F) (hi : i ∈ S)
    (hu : E.erase i ⊆ Y) : Y ∈ rim S (inside S F) := by
  refine mem_rim.mpr ⟨hy,i,hi,.inl fun h => (mem_inside.mp h).2 E he ?_⟩
  intro j hj
  by_cases hh : j = i
  · exact mem_insert.mpr (.inl hh)
  exact mem_insert_of_mem (hu (mem_erase.mpr ⟨hh,hj⟩))

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
