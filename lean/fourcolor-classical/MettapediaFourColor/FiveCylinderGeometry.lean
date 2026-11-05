import MettapediaFourColor.CylinderTransportSites
import MettapediaFourColor.FiniteAntiprism

/-!
# Five-column capped cylinders and their cap fillings

These are original simple spherical triangulations with degrees five and
six. The end caps expose a pair of parity defects to the intervening strip.
-/
namespace FourColor.FiveCylinder
open Equiv Equiv.Perm CylinderDarts EulerianSphere FanHoleSite FanHoleStar
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness
open GoertzelV24RotationSpliceConstructor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

abbrev Column := Fin 5
def cycle : Perm Column := FiniteAntiprism.cycle 0
theorem no_fixed (i : Column) : cycle i ≠ i := FiniteAntiprism.no_fixed 0 i
theorem no_two (i : Column) : cycle (cycle i) ≠ i := FiniteAntiprism.no_two 0 i
theorem cyclic (i j : Column) : cycle.SameCycle i j := FiniteAntiprism.cyclic 0 i j

theorem cycle_apply (i : Column) : cycle i = i+1 := by
  simp [cycle,FiniteAntiprism.cycle,finRotate_apply]
theorem cycle_previous (i : Column) : cycle.symm i = i-1 := by
  apply cycle.injective
  rw [cycle.apply_symm_apply,cycle_apply]
  exact (sub_add_cancel i 1).symm

abbrev R (k : ℕ) := CylinderDarts.system k cycle 0 no_fixed
theorem geometry (k : ℕ) : Geometry (R k) := CylinderDarts.geometry k cycle 0 no_fixed cyclic

theorem degrees (k : ℕ) (v : Vertex k Column) : degree (R k) v = 5 ∨ degree (R k) v = 6 := by
  rcases v with ⟨r,i⟩ | pole
  · rw [row_degree]; split_ifs <;> simp
  · rw [degree_pole]; exact Or.inl rfl

theorem vertices (k : ℕ) : Fintype.card (Vertex k Column) = 5*k+12 := by
  simp [Vertex,Row,Column]; omega

def topPole (k : ℕ) (i : Column) : Site (R k) :=
  siteAt k cycle 0 no_fixed cyclic no_two ((.inl false,0),i) (degree_pole k cycle 0 no_fixed false)

theorem topPole_hub (k : ℕ) (i : Column) : (topPole k i).hub = .inr false := rfl

theorem topPole_contribution (k : ℕ) (i : Column) (v : Vertex k Column) :
    (topPole k i).contribution v =
      (if Sum.inl (0,i-1) = v then 1 else 0) +
      (if Sum.inl (0,i+1) = v then 1 else 0) +
      (if Sum.inl (0,i) = v then 1 else 0) := by
  fin_cases i <;> simp [Site.contribution,topPole,siteAt,parityContribution,neighbour,reverse,
    spoke,FanHoleStencil.size,R,cycle,FiniteAntiprism.cycle,system,raw,RewiredDartSystem.toRotationSystem,
    CylinderDarts.rho,CylinderDarts.phi,CylinderDarts.alpha,CylinderDarts.face,CylinderDarts.flip,CylinderDarts.source,pow_succ,Perm.mul_apply,cycle_apply,cycle_previous]
  all_goals simp only [show (-1-1-1-1 : Column) = 1 by decide +kernel,
    show (-1-1-1 : Column) = 2 by decide +kernel,
    show (-1-1 : Column) = 3 by decide +kernel,
    show (-1 : Column) = 4 by decide +kernel,
    show (4-1 : Column) = 3 by decide +kernel,
    show (3-1 : Column) = 2 by decide +kernel,
    show (2-1 : Column) = 1 by decide +kernel]

theorem pole_row (k : ℕ) (r : Row k) (i : Column)
    (edge : (rotationPrimalGraph (R k)).Adj (.inr false) (.inl (r,i))) : r = 0 := by
  obtain ⟨d,src,dst⟩ := edge
  change source k cycle d = .inr false at src
  change source k cycle (flip k cycle d) = .inl (r,i) at dst
  rw [reverse_source_target] at dst
  rcases d with ⟨⟨kind,p⟩,j⟩
  rcases kind with cap | ⟨side,s⟩
  · cases cap <;> fin_cases p <;> simp [source] at src
    change Sum.inl (0,j) = Sum.inl (r,i) at dst
    exact (congrArg Prod.fst (Sum.inl.inj dst)).symm
  · cases side <;> fin_cases p <;> simp [source] at src

end
end FourColor.FiveCylinder
