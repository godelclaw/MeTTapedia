import MettapediaFourColor.AntiprismDegrees
import MettapediaFourColor.FanHoleBatchOutput

/-!
# Explicit fan sites on capped antiprisms

Each site is an actual root dart. The formulas give its three parity
contributions, including the shared vertices of neighbouring holes.
-/

namespace FourColor.AntiprismDarts

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere FanHoleSite FanHoleStar
open GoertzelV24RotationSpliceConstructor

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] [DecidableEq I] (c : Equiv.Perm I)
  (root : I) (noFixed : ∀ i, c i ≠ i) (rim : ∀ i j, c.SameCycle i j)
  (noTwo : ∀ i, c (c i) ≠ i)

def siteAt (d : Dart I) (five : degree (system c root noFixed) (source c d) = 5) :
    Site (system c root noFixed) where
  hexagon := false
  dart := d
  arity := five
  boundary := by
    intro i j equal
    apply spoke_injective (system c root noFixed) d (geometry c root noFixed rim) five (Or.inl rfl)
    apply source_pair_injective c noFixed noTwo
    exact Prod.ext
      ((spoke_source (system c root noFixed) d i).trans
        (spoke_source (system c root noFixed) d j).symm) equal

def topBackward (i : I) : Site (system c root noFixed) :=
  siteAt c root noFixed rim noTwo (10,c.symm i) (by
    change degree (system c root noFixed) (.inl (false,c (c.symm i))) = 5
    rw [c.apply_symm_apply]
    exact degree_top c root noFixed i)

def topForward (i : I) : Site (system c root noFixed) :=
  siteAt c root noFixed rim noTwo (4,i) (degree_top c root noFixed i)

def bottomForward (i : I) : Site (system c root noFixed) :=
  siteAt c root noFixed rim noTwo (6,i) (degree_bottom c root noFixed i)

def bottomDiagonal (i : I) : Site (system c root noFixed) :=
  siteAt c root noFixed rim noTwo (11,i) (degree_bottom c root noFixed i)

theorem topBackward_hub (i : I) :
    (topBackward c root noFixed rim noTwo i).hub = .inl (false,i) := by
  change Sum.inl (false,c (c.symm i)) = _
  rw [c.apply_symm_apply]

theorem topBackward_contribution (i : I) (v : Vertex I) :
    (topBackward c root noFixed rim noTwo i).contribution v =
      (if Sum.inl (false,c.symm i) = v then 1 else 0) +
      (if Sum.inl (true,i) = v then 1 else 0) +
      (if Sum.inl (true,c.symm i) = v then 1 else 0) := by
  simp [Site.contribution,topBackward,siteAt,parityContribution,neighbour,reverse,
    spoke,FanHoleStencil.size,system,raw,RewiredDartSystem.toRotationSystem,
    rho,alpha,turn,flip,source,pow_succ,Perm.mul_apply]

theorem topForward_contribution (i : I) (v : Vertex I) :
    (topForward c root noFixed rim noTwo i).contribution v =
      (if Sum.inl (true,i) = v then 1 else 0) +
      (if Sum.inr false = v then 1 else 0) +
      (if Sum.inl (false,c i) = v then 1 else 0) := by
  simp [Site.contribution,topForward,siteAt,parityContribution,neighbour,reverse,
    spoke,FanHoleStencil.size,system,raw,RewiredDartSystem.toRotationSystem,
    rho,alpha,turn,flip,source,pow_succ,Perm.mul_apply]

theorem bottomForward_contribution (i : I) (v : Vertex I) :
    (bottomForward c root noFixed rim noTwo i).contribution v =
      (if Sum.inr true = v then 1 else 0) +
      (if Sum.inl (false,c i) = v then 1 else 0) +
      (if Sum.inl (true,c i) = v then 1 else 0) := by
  simp [Site.contribution,bottomForward,siteAt,parityContribution,neighbour,reverse,
    spoke,FanHoleStencil.size,system,raw,RewiredDartSystem.toRotationSystem,
    rho,alpha,turn,flip,source,pow_succ,Perm.mul_apply]

theorem bottomDiagonal_contribution (i : I) (v : Vertex I) :
    (bottomDiagonal c root noFixed rim noTwo i).contribution v =
      (if Sum.inl (true,c i) = v then 1 else 0) +
      (if Sum.inl (false,i) = v then 1 else 0) +
      (if Sum.inl (false,c i) = v then 1 else 0) := by
  simp [Site.contribution,bottomDiagonal,siteAt,parityContribution,neighbour,reverse,
    spoke,FanHoleStencil.size,system,raw,RewiredDartSystem.toRotationSystem,
    rho,alpha,turn,flip,source,pow_succ,Perm.mul_apply]

end
end FourColor.AntiprismDarts
