import Mathlib.Combinatorics.Pigeonhole
import Mettapedia.Combinatorics.WitnessRigidity.LabelOrdered

/-!
# A Ramsey obstruction for three or more labels
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {B Y L : Type*}

def Avoid (d : B → Y) (g : B → Y → L) (S : Finset B) (a : L) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → g i (d j) ≠ a

variable {d : B → Y} {g : B → Y → L} {a : L} {S T : Finset B}

theorem Avoid.mono (h : Avoid d g S a) (ht : T ⊆ S) : Avoid d g T a :=
  fun i hi j hj => h i (ht hi) j (ht hj)

theorem Avoid.insert {i : B} (h : Avoid d g S a)
    (hi : ∀ j ∈ S, g i (d j) ≠ a ∧ g j (d i) ≠ a) : Avoid d g (insert i S) a := by
  intro u hu v hv hne
  rcases mem_insert.mp hu with rfl|hu'
  · rcases mem_insert.mp hv with rfl|hv
    · exact (hne rfl).elim
    · exact (hi v hv).1
  · rcases mem_insert.mp hv with rfl|hv
    · exact (hi u hu').2
    · exact h u hu' v hv hne

theorem Avoid.blocks (h : Avoid d g S a) {i : B} (hi : i ∈ S)
    {K : Type*} {F : K → Finset Y} {k : K} (hk : F k = S.image d) :
    ¬ Complete (g i) F (d i) := by
  intro hc
  obtain ⟨y,hy,hne,he⟩ := hc k (by rw [hk]; exact mem_image_of_mem d hi) a
  rw [hk] at hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact h i hi j hj (fun h => hne (congrArg d h.symm)) he

/-- Among three distinct labels, any two directed values omit a common label. -/
theorem spare (e : Fin 3 ↪ L) (a b : L) :
    ∃ c, a ≠ e c ∧ b ≠ e c := by
  by_contra! h
  have he : univ.image e ⊆ ({a,b} : Finset L) := by
    intro x hx
    obtain ⟨c,_,rfl⟩ := mem_image.mp hx
    by_cases ha : a = e c
    · exact mem_insert.mpr (.inl ha.symm)
    · exact mem_insert.mpr (.inr (mem_singleton.mpr (h c ha).symm))
  have hl := (card_le_card he).trans (card_insert_le _ _)
  rw [card_image_of_injective _ e.injective,card_univ,Fintype.card_fin,card_singleton] at hl
  omega

theorem pivot (e : Fin 3 ↪ L) (d : B → Y) (g : B → Y → L)
    {m : ℕ} (hs : 4*m ≤ S.card) (hm : 0 < m) :
    ∃ i ∈ S, ∃ c, ∃ U ⊆ S.erase i, m ≤ U.card ∧
      ∀ j ∈ U, g i (d j) ≠ e c ∧ g j (d i) ≠ e c := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  choose color hc using fun j => spare e (g i (d j)) (g j (d i))
  have hb : (univ : Finset (Fin 3)).card * m ≤ (S.erase i).card := by
    rw [card_univ,Fintype.card_fin,card_erase_of_mem hi]
    omega
  obtain ⟨c,_,h⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (fun j (_ : j ∈ S.erase i) => mem_univ (color j)) univ_nonempty hb
  refine ⟨i,hi,c,_,filter_subset _ _,h,?_⟩
  intro j hj
  rw [← (mem_filter.mp hj).2]
  exact hc j

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
