import Mettapedia.Combinatorics.WitnessRigidity.ClashPencil

/-!
# The central row and an arbitrary homogeneous quadratic term
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Palette
variable {Y Z I : Type*} [AddCommGroup Y] [Module F Y] {P : Input I → Y}
  {T : Vec I × Z → Y}

variable [Fintype I] [Nonempty I] [Fintype Z] [AddCommGroup Z] [Module F Z]

theorem central (p : Quadratic P) (t : Quadratic T)
    (s : ∀ x y, (∃ z, P (x,y) = T (x,z)) ↔ Valid x y)
    (b : Vec I) (inj : Function.Injective (fun y => P (0,b+y) - P (0,b-y))) :
    Fintype.card I < 2 * finrank F Z := by
  apply Regular.excludes (x := 0) (b := b) inj p t s
  have v : supportSize (0 : Vec I) = 0 := by
    unfold supportSize active
    simp
  simpa [v] using Fintype.card_pos (α := I)

theorem affine_strict (p : Quadratic P) (t : Quadratic T)
    (s : ∀ x y, (∃ z, P (x,y) = T (x,z)) ↔ Valid x y)
    (lin : ∀ d e, polar P (rise d) (rise e) = 0) :
    Fintype.card I < 2 * finrank F Z := by
  apply central p t s 0 (affine_regular p _ lin)
  rintro ⟨x,y⟩ ⟨b,v⟩ g eq hv
  change x = b at g
  subst b
  obtain ⟨z,k⟩ := (s x y).mpr hv
  exact (s x v).mp ⟨z,eq.symm.trans k⟩

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
