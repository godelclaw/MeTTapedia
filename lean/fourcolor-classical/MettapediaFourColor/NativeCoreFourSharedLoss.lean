import MettapediaFourColor.NativeCoreParity

/-!
# A retained common neighbour loses two incidences in a legal core fold

A vertex adjacent both to the four-star centre and to the marked core
cannot be the identified opposite vertex, by the actual nonedge guard.
It is one of the two surviving side neighbours and loses two incidences.
-/
namespace FourColor.NativeCoreFourSharedLoss

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianFourStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4)
  (minimum : ∀ v, 3 ≤ degree R v) (legal : LegalPair R d)

local notation "S" => reduced R d geometry four minimum legal
local notation "Q" => vertexLabel R d legal
local notation "c" => neighbour R d 0

include geometry four minimum legal in
theorem loss (v : FoldVertex R d) (away : v ≠ Q c)
    (atStar : (rotationPrimalGraph R).Adj (R.vertOf d) v.val)
    (atCore : (rotationPrimalGraph R).Adj c v.val) :
    degree S v + 2 ≤ degree R v.val := by
  obtain ⟨e,source,target⟩ := atStar
  obtain ⟨i,same⟩ := hub_dart R d geometry four e source
  have value : neighbour R d i = v.val :=
    (congrArg (fun x => R.vertOf (R.alpha x)) same).trans target
  have balance := NativeCoreFourUpper.degree_balance R d geometry four minimum legal v away
  have retained : label R d v.val = v.val := label_retained R d v
  fin_cases i
  · exact (atCore.ne value).elim
  · change neighbour R d 1 = v.val at value
    have hit : label R d (neighbour R d 1) = v.val := by rwa [value]
    rw [ite_eq_left hit] at balance
    omega
  · exact (legal.nonadjacent (value ▸ atCore)).elim
  · change neighbour R d 3 = v.val at value
    have hit : label R d (neighbour R d 3) = v.val := by rwa [value]
    rw [ite_eq_left hit] at balance
    omega

end
end FourColor.NativeCoreFourSharedLoss
