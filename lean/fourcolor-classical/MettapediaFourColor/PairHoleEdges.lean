import MettapediaFourColor.PairHoleStar

/-!
# Edges between the surviving representatives of a pentagonal fold
-/
namespace FourColor.PairHoleStar

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere TriangularFlip

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (geometry : Geometry R)
  (five : degree R (R.vertOf d) = 5) (simple : SimpleAt R (R.vertOf d))

variable (minimum : ∀ v, 4 ≤ degree R v)
  (nonadjacent : ¬ (rotationPrimalGraph R).Adj (neighbour R d 1) (neighbour R d 3))

local notation "F" => flipped R d geometry five simple
local notation "a" => nextDart R d geometry five simple
local notation "J" => EulerianFourStar.FoldVertex (F) (a)

theorem avoids (x : J) : x.val ≠ R.vertOf d :=
  fun eq => x.property.1 (eq.trans (next_at R d geometry five simple).symm)

theorem fixed (x : J) : label R d geometry five simple nonadjacent x.val = x :=
  Subtype.ext (EulerianFourStar.label_retained (F) (a) x)

theorem representatives {x y : J} (h : (rotationPrimalGraph R).Adj x.val y.val) :
    (rotationPrimalGraph (map R d geometry five simple minimum nonadjacent)).Adj x y := by
  have after := preserved R d geometry five simple minimum nonadjacent
    (avoids R d geometry five simple x) (avoids R d geometry five simple y) h
  rwa [fixed R d geometry five simple nonadjacent x,
    fixed R d geometry five simple nonadjacent y] at after

end
end FourColor.PairHoleStar
