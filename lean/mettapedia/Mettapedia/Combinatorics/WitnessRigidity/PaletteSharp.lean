import Mettapedia.Combinatorics.WitnessRigidity.PaletteProjection
import Mettapedia.Combinatorics.WitnessRigidity.RoutingSystem

/-!
# A sharp example at one, two and three sites
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

def marks {I : Type} (p : Input I) : Vec I := fun i => Routing.mark (p.1 i) (p.2 i)

theorem marks_example (I : Type) [Fintype I] :
    Quadratic (marks (I := I)) ∧ Separating (marks (I := I)) ∧
      (marks '' legal I).ncard = 2^Fintype.card I := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro x y z
    ext i
    simp [polar,marks,Routing.mark]
    ring
  · intro x y e g i
    apply (Routing.legal ..).mp
    change Routing.Bit (marks y i)
    rw [← e]
    exact (Routing.legal ..).mpr (g i)
  let t (b : I → Bool) : Vec I := fun i => if b i then 1 else 0
  have a : Function.Injective t := by
    intro b c e
    ext i
    have d := congrFun e i
    cases u : b i <;> cases v : c i <;> simp_all [t]
  have u : marks '' legal I = Set.range t := by
    ext x
    constructor
    · rintro ⟨p,h,rfl⟩
      refine ⟨fun i => decide (marks p i = 1),?_⟩
      ext i
      have g : Routing.Bit (marks p i) := (Routing.legal ..).mpr (h i)
      rcases g with g|g <;> simp [t,g]
    rintro ⟨b,rfl⟩
    refine ⟨(1,t b),fun _ h => False.elim (one_ne_zero h),?_⟩
    ext i
    cases e : b i <;> simp [marks,t,e,Routing.mark]
  rw [u,Set.ncard_range_of_injective a]
  simp [Nat.card_eq_fintype_card]

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
