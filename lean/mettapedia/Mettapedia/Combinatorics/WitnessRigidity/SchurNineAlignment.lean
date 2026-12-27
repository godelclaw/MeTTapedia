import Mettapedia.Combinatorics.WitnessRigidity.SchurNineSaturation

/-!
# A shared partition into repeated directions also shares saturated lines
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

def Aligned (A B : Code I) : Prop := ∀ i j, Twin A i j ↔ Twin B i j

omit [Fintype I] in
theorem Aligned.symm (h : Aligned A B) : Aligned B A := fun i j => (h i j).symm

theorem Aligned.cells (h : Aligned A B) (i : I) : Cell A i = Cell B i := by
  ext j
  rw [mem_cell,mem_cell,h i j]

omit [Fintype I] in
theorem Aligned.inj (h : Aligned A B) (hs : Set.InjOn (column A) s) :
    Set.InjOn (column B) s := fun i hi j hj eq =>
  hs hi hj (twin_iff.mp ((h i j).mpr (twin_iff.mpr eq)))

omit [Fintype I] in
theorem Aligned.count (h : Aligned A B) (s : Finset I) : directions A s = directions B s := by
  have cmp (X Y : Code I) (e : Aligned X Y) : directions X s ≤ directions Y s := by
    obtain ⟨t,ts,inj,eq⟩ := transversal s X
    unfold SchurCode.directions
    rw [← eq,card_image_of_injOn inj,← card_image_of_injOn (e.inj inj)]
    exact card_le_card (image_mono (column Y) ts)
  exact le_antisymm (cmp _ _ h) (cmp _ _ h.symm)

theorem Nine.transfer (n : Nine A o s) (h : Aligned A B) (b : Shape B o) : Nine B o s := by
  obtain ⟨v,a⟩ := b.chart
  refine ⟨b,n.sub,n.big,a.flat n.sub ?_⟩
  intro i hi j hj
  by_contra ne
  have eq := b.joint a (n.sub hi) (n.sub hj) ne
  rw [← h.cells,← h.cells,n.triple hi,n.triple hj,n.total] at eq
  omega

theorem Nine.cross (n : Nine A o s) (hi : i ∈ s) (hj : j ∈ Ordinary o \ s) :
    Detect A (insert j (Cell A i)) o := by
  obtain ⟨v,a⟩ := n.chart
  obtain ⟨m,r⟩ := mem_sdiff.mp hj
  have ne : tag A o v i ≠ tag A o v j := by
    intro eq
    apply r
    rw [← n.whole a hi]
    exact mem_filter.mpr ⟨m,eq⟩
  have d := a.cross (ordinary_iff.mp (n.sub hi)) (ordinary_iff.mp m) ne
  exact (detect_cells d).shrink (insert_subset (mem_union_right _ (cell_self A j)) subset_union_left)

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
