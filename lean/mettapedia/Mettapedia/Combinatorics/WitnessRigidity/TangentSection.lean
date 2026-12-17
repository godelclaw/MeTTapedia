import Mettapedia.Combinatorics.WitnessRigidity.TwinPrice

/-!
# A symmetric derivative on second inputs and witnesses
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Tangent

open Lift

open Twin
variable {X Y Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] {Q : X × X × Z → Y}

def slope (q : Quadratic Q) (c : X × X × Z) : (X × X × Z) →ₗ[F] Y :=
  ⟨⟨oddAt Q c,odd_add q c⟩,trit_scale (odd_add q c)⟩

def vertical (q : Quadratic Q) (c : X × X × Z) : (X × Z) →ₗ[F] Y :=
  slope q c ∘ₗ LinearMap.inr F X (X × Z)

noncomputable def rank (q : Quadratic Q) (c : X × X × Z) :=
  finrank F (vertical q c).range

noncomputable def defect (q : Quadratic Q) (c : X × X × Z) :=
  finrank F (vertical q c).ker

variable {A : Type*} {c : X × X × Z} {u : X} {w : A → X × Z}

structure Section (Q : X × X × Z → Y) (c : X × X × Z) (u : X) (w : A → X × Z) : Prop where
  inj : Function.Injective (fun i => (w i).1)
  pos : ∀ i, Q (c+(u,w i)) = 0
  neg : ∀ i, Q (c-(u,w i)) = 0

theorem Section.sub (h : Section Q c u w) (q : Quadratic Q) (a i : A) :
    w i - w a ∈ (vertical q c).ker := by
  have t (r) : slope q c (u,w r) = 0 := sub_eq_zero.mpr ((h.pos r).trans (h.neg r).symm)
  rw [LinearMap.mem_ker,vertical,LinearMap.comp_apply,LinearMap.inr_apply]
  rw [show ((0,w i - w a) : X × X × Z) = (u,w i) - (u,w a) by simp,map_sub,t,t,sub_zero]

end Tangent
end Mettapedia.Combinatorics.WitnessRigidity
