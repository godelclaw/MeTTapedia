import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionCyclic

/-!
# All tests through a point are translates of the twelve centered tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies
variable {V : Panel} {i j x y : Point} {b : Bool} {T : Test}


theorem in_shift : j ∈ shift i T ↔ j-i ∈ T := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rwa [add_sub_cancel_left]
  intro h
  exact mem_image.mpr ⟨_,h,add_sub_cancel ..⟩

theorem shift_inj (i : Point) : Function.Injective (shift i) := by
  intro S T hh
  ext j
  have he : i+j ∈ shift i S ↔ i+j ∈ shift i T := by rw [hh]
  simpa only [in_shift,add_sub_cancel_left] using he

theorem translate (x y : Point) (T : Test) : shift x (shift y T) = shift (x+y) T := by
  ext z
  rw [in_shift,in_shift,in_shift,sub_sub]

theorem uniform (b : Bool) (T : Test) (ht : T ∈ cyclic b) : T.card = 4 := by
  obtain ⟨i,_,h⟩ := mem_biUnion.mp ht
  obtain ⟨S,hs,rfl⟩ := mem_image.mp h
  unfold shift
  rw [card_image_of_injective _ (add_right_injective i),prototype_size b S hs]

theorem focus (b : Bool) (i : Point) :
    ((cyclic b).filter fun T => i ∈ T) = (centered b).image (shift i) := by
  ext T
  constructor
  · intro ht
    obtain ⟨ht,hi⟩ := mem_filter.mp ht
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp ht
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hj
    have hh := in_shift.mp hi
    refine mem_image.mpr ⟨_,mem_biUnion.mpr
      ⟨S,hs,mem_image_of_mem (fun p => shift (-p) S) hh⟩,?_⟩
    rw [translate,← sub_eq_add_neg,sub_sub_cancel]
  intro ht
  obtain ⟨T,hc,rfl⟩ := mem_image.mp ht
  obtain ⟨S,hs,h⟩ := mem_biUnion.mp hc
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  rw [translate]
  refine mem_filter.mpr ⟨mem_biUnion.mpr
    ⟨i+ -p,mem_univ _,mem_image_of_mem _ hs⟩,in_shift.mpr ?_⟩
  rwa [← sub_eq_add_neg,sub_sub_cancel]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
