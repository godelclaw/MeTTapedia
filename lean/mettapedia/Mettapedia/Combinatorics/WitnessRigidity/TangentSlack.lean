import Mettapedia.Combinatorics.WitnessRigidity.TangentReflect

/-!
# The slack forced by reflected increments
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Tangent

open Lift

open Twin
variable {X Y Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] {Q : X × X × Z → Y}
  {A : Type*} {c : X × X × Z} {u : X} {w : A → X × Z}

theorem reflection {U V B : Type*} [AddCommGroup U] [Fintype U] [Fintype B] [Fintype V]
    (f : B → U) (s : Function.Injective f) (g : B → V)
    (inj : ∀ i j, (∃ k, f i = -f k) → (∃ k, f j = -f k) → g i = g j → i = j) :
    2 * Fintype.card B ≤ Fintype.card U + Fintype.card V := by
  classical
  let L := univ.image f
  let R := univ.image (fun i => -f i)
  have size := card_union_add_card_inter L R
  have b : L.card = Fintype.card B := by unfold L; rw [card_image_of_injective _ s,card_univ]
  have d : R.card = Fintype.card B :=
    (card_image_of_injective _ (fun _ _ h => s (neg_inj.mp h))).trans card_univ
  rw [b,d] at size
  have cap : (L ∩ R).card ≤ Fintype.card V := by
    have e (x : ↥(L ∩ R)) : ∃ i j, f i = x.val ∧ -f j = x.val := by
      obtain ⟨l,r⟩ := mem_inter.mp x.property
      obtain ⟨i,_,a⟩ := mem_image.mp l
      obtain ⟨j,_,b⟩ := mem_image.mp r
      exact ⟨i,j,a,b⟩
    choose i j h k using e
    rw [← Fintype.card_coe]
    apply Fintype.card_le_of_injective (fun x => g (i x))
    intro x y he
    have t := inj (i x) (i y) ⟨j x,(h x).trans (k x).symm⟩ ⟨j y,(h y).trans (k y).symm⟩ he
    exact Subtype.ext ((h x).symm.trans ((congrArg f t).trans (h y)))
  have tot := card_le_univ (L ∪ R)
  omega

end Tangent
end Mettapedia.Combinatorics.WitnessRigidity
