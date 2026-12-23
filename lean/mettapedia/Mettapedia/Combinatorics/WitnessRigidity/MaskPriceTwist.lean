import Mettapedia.Combinatorics.WitnessRigidity.MaskPriceFrequency

/-!
# A change of colors attaining the bound

Over a binary group, both (x,y) ↦ (y,x+y) and its difference
from the identity are invertible.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
namespace TwoHalves
namespace Twist
variable {W : Type*} [AddCommGroup W]

abbrev Mix (W : Type*) [AddCommGroup W] := ZMod 2 × W × W

def axis (W : Type*) [AddCommGroup W] : NZ (Mix W) :=
  ⟨(1,0,0),by simp⟩

theorem binary (h : Binary W) : Binary (Mix W) := by
  rintro ⟨a,x,y⟩
  exact Prod.ext ((by decide : ∀ b : ZMod 2, b+b = 0) a) (Prod.ext (h x) (h y))

def twist (W : Type*) [AddCommGroup W] : Equiv.Perm (Mix W) where
  toFun g := if g.1 = 0 then g else (g.1,g.2.2,g.2.1 + g.2.2)
  invFun g := if g.1 = 0 then g else (g.1,g.2.2 - g.2.1,g.2.1)
  left_inv := by
    rintro ⟨a,x,y⟩
    by_cases ha : a = 0 <;> simp [ha]
  right_inv := by
    rintro ⟨a,x,y⟩
    by_cases ha : a = 0 <;> simp [ha]

theorem formula (h : Binary W) (u : ZMod 2) (x y : W) :
    (mate (twist W) (axis W) (u,x,y)).val = (1,x+y,x) := by
  have hn (z : W) : -z = z := neg_eq_of_add_eq_zero_right (h z)
  have he (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide
  have ha : (1 : ZMod 2) + 1 = 0 := by decide
  rcases he u with rfl|rfl <;>
    simp [mate,twist,axis,Prod.mk_add_mk,ha,sub_eq_add_neg,hn,
      add_assoc,h _,show -(1 : ZMod 2) = 1 by decide,add_comm y x]
  rw [add_left_comm,h _,add_zero]

theorem determine (h : Binary W) {g u : Mix W}
    (he : mate (twist W) (axis W) g = mate (twist W) (axis W) u) : g.2 = u.2 := by
  obtain ⟨a,x,y⟩ := g
  obtain ⟨b,z,w⟩ := u
  have he' := congrArg Subtype.val he
  rw [formula h,formula h] at he'
  have h₁ : x = z := congrArg (fun r => r.2.2) he'
  have h₂ : x + y = z + w := congrArg (fun r => r.2.1) he'
  rw [h₁] at h₂
  exact Prod.ext h₁ (add_left_cancel h₂)

end Twist
end TwoHalves

end Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
