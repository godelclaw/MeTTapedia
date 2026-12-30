import Mettapedia.Combinatorics.WitnessRigidity.FiberReserveChain

/-!
# Updating the set of attainable sums and detecting informative insertions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
open Finset CrossRead SkipProgram ResidualMemory FiberMonitor
open scoped Classical

noncomputable section


variable {I Q B : Type} {M : Machine I Q} {q : Q} {x y : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {U V : Finset I}

variable [Fintype I] [AddCancelCommMonoid B] {v : I → B} {a s : B} {S T : Finset I}

theorem new_forms (v : I → B) (hi : i ∉ S) :
    forms v (insert i S) = forms v S ∪ (forms v S).image (fun b => v i+b) := by
  have he (x : Bits I) : tally v (insert i S) x =
      (if x i then v i else 0) + tally v S x := sum_insert hi
  have hh (x : Bits I) (d : Bool) : tally v S (Function.update x i d) = tally v S x := by
    refine tally_congr v fun j hj => Function.update_of_ne ?_ _ _
    exact fun h => hi (h ▸ hj)
  ext b
  rw [mem_union,mem_image,mem_forms]
  constructor
  · rintro ⟨x,rfl⟩
    rw [he]
    cases h : x i
    · simp [mem_forms]
    exact .inr ⟨_,mem_forms.mpr ⟨x,rfl⟩,rfl⟩
  rintro (hb|⟨c,hc,rfl⟩)
  · obtain ⟨x,rfl⟩ := mem_forms.mp hb
    exact ⟨Function.update x i false,by rw [he,hh];simp⟩
  obtain ⟨x,rfl⟩ := mem_forms.mp hc
  exact ⟨Function.update x i true,by rw [he,hh];simp⟩

theorem update_forms (v : I → B) (h : forms v S = forms v T) (hi : i ∉ S) (hj : i ∉ T) :
    forms v (insert i S) = forms v (insert i T) := by
  rw [new_forms v hi,new_forms v hj,h]

theorem ranked (v : I → B) : Ranked (forms v) (fun U => (forms v U).card - 1) := by
  refine ⟨fun h hi hj => update_forms v h hi hj,?_⟩
  intro U i hi he
  have hs : forms v U ⊆ forms v (insert i U) := by
    rw [new_forms v hi]
    exact subset_union_left
  have hp := card_pos.mpr (show (forms v U).Nonempty from ⟨_,zero_mem _ _⟩)
  have hc := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,Ne.symm he⟩)
  omega
end

end Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
