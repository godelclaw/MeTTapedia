import MettapediaFourColor.CylinderSimplicity
import MettapediaFourColor.FanHoleBatchOutput

/-!
# Pole-rooted fan fillings at the two cylinder ends

An end filling changes parity at its pole and its two ring neighbours.
It does not change parity in any interior row, however long the cylinder.
-/

namespace FourColor.CylinderDarts
open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere FanHoleSite FanHoleStar
open GoertzelV24RotationSpliceConstructor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ) (c : Perm I)
  (root : I) (noFixed : ∀ i, c i ≠ i) (rim : ∀ i j, c.SameCycle i j)
  (noTwo : ∀ i, c (c i) ≠ i)

def siteAt (d : Dart k I) (five : degree (system k c root noFixed) (source k c d) = 5) :
    Site (system k c root noFixed) where
  hexagon := false
  dart := d
  arity := five
  boundary := by
    intro i j equal
    apply spoke_injective (system k c root noFixed) d
      (geometry k c root noFixed rim) five (Or.inl rfl)
    apply source_pair_injective k c noFixed noTwo
    exact Prod.ext
      ((spoke_source (system k c root noFixed) d i).trans
        (spoke_source (system k c root noFixed) d j).symm) equal

def topSite (i : I) : Site (system k c root noFixed) :=
  siteAt k c root noFixed rim noTwo (topStar k c i 0) (by
    change degree (system k c root noFixed) (.inl (0,c (c.symm i))) = 5
    rw [c.apply_symm_apply]
    exact degree_top k c root noFixed i)

def bottomSite (i : I) : Site (system k c root noFixed) :=
  siteAt k c root noFixed rim noTwo (bottomStar k c i 0) (degree_bottom k c root noFixed i)

theorem topSite_hub (i : I) :
    (topSite k c root noFixed rim noTwo i).hub = .inl (0,i) := by
  change Sum.inl (0,c (c.symm i)) = _
  rw [c.apply_symm_apply]

theorem bottomSite_hub (i : I) :
    (bottomSite k c root noFixed rim noTwo i).hub = .inl (Fin.last (k+1),i) := rfl

theorem topSite_contribution (i : I) (v : Vertex k I) :
    (topSite k c root noFixed rim noTwo i).contribution v =
      (if Sum.inl (0,c i) = v then 1 else 0) +
      (if Sum.inl (0,c.symm i) = v then 1 else 0) +
      (if Sum.inr false = v then 1 else 0) := by
  simp [Site.contribution,topSite,siteAt,topStar,parityContribution,neighbour,reverse,
    spoke,FanHoleStencil.size,system,raw,RewiredDartSystem.toRotationSystem,
    rho,phi,alpha,face,flip,source,pow_succ,Perm.mul_apply,lower]

theorem bottomSite_contribution (i : I) (v : Vertex k I) :
    (bottomSite k c root noFixed rim noTwo i).contribution v =
      (if Sum.inl (Fin.last (k+1),c.symm i) = v then 1 else 0) +
      (if Sum.inl (Fin.last (k+1),c i) = v then 1 else 0) +
      (if Sum.inr true = v then 1 else 0) := by
  simp [Site.contribution,bottomSite,siteAt,bottomStar,parityContribution,neighbour,reverse,
    spoke,FanHoleStencil.size,system,raw,RewiredDartSystem.toRotationSystem,
    rho,phi,alpha,face,flip,source,pow_succ,Perm.mul_apply,upper]

end
end FourColor.CylinderDarts
