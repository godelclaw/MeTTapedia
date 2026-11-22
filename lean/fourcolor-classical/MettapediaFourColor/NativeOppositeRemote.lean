import MettapediaFourColor.NativeAbsorbedFourContinuation

/-!
# A remote neighbour occupies the opposite position of a four-star

Both neighbours consecutive to the marked first neighbour are joined to
it by actual facial edges. A neighbour not joined to that mark must
therefore be the opposite one. The resulting fold is supplied by the
native rotation, without an assumed successful identification.
-/
namespace FourColor.NativeOppositeRemote

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianFourStar

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4)

include geometry four in
theorem supplied (y : V) (edge : (rotationPrimalGraph R).Adj (R.vertOf d) y)
    (away : y ≠ neighbour R d 0)
    (remote : ¬ (rotationPrimalGraph R).Adj (neighbour R d 0) y) :
    neighbour R d 2 = y ∧ LegalPair R d := by
  have first : (rotationPrimalGraph R).Adj (neighbour R d 0) (neighbour R d 1) :=
    (show (rotationPrimalGraph R).Adj (neighbour R d 1) (neighbour R d 0) from
      ⟨rim R d 1,R.vert_rho _,back_source R d geometry four 1⟩).symm
  have last : (rotationPrimalGraph R).Adj (neighbour R d 0) (neighbour R d 3) :=
    ⟨rim R d 0,R.vert_rho _,back_source R d geometry four 0⟩
  obtain ⟨x,source,target⟩ := edge
  obtain ⟨i,same⟩ := hub_dart R d geometry four x source
  have value : neighbour R d i = y :=
    (congrArg (fun a => R.vertOf (R.alpha a)) same).trans target
  have opposite : neighbour R d 2 = y := by
    fin_cases i
    · exact (away value.symm).elim
    · exact (remote (value ▸ first)).elim
    · exact value
    · exact (remote (value ▸ last)).elim
  exact ⟨opposite,⟨fun same => away (opposite.symm.trans same.symm),
    fun adjacent => remote (opposite ▸ adjacent)⟩⟩

end
end FourColor.NativeOppositeRemote
