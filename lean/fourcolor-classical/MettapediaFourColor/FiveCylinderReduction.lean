import MettapediaFourColor.FiveCylinderCancellation
import MettapediaFourColor.FiniteCylinder

/-!
# Supplied reductions on unbounded original five-column cylinders

Every cylinder with an odd number of rows at least three has an explicit
independent collection of pentagonal and hexagonal holes. Their joint
filling is Eulerian; one whole three-colouring reconstructs a four-colouring
of the original sphere. The number of holes grows with the cylinder length.
-/
namespace FourColor.FiveCylinder
open CylinderDarts EulerianSphere FanHoleSite FanHoleBatch
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

theorem supplied_output (n : ℕ) : Nonempty (Output (R (2*n+1)) (sites n)) :=
  output_exists _ _ (geometry _) (independent n) (cancel n)

theorem four_colourable (n : ℕ) : (rotationPrimalGraph (R (2*n+1))).Colorable 4 :=
  FanHoleBatch.four_colourable _ (geometry _) _ (independent n) (cancel n)

theorem exact_reduction (n : ℕ) :
    ∃ out : Output (R (2*n+1)) (sites n),
      Fintype.card out.rotation.D + 12*n+24 = Fintype.card (R (2*n+1)).D ∧
      (rotationPrimalGraph (R (2*n+1))).Colorable 4 := by
  obtain ⟨out⟩ := supplied_output n
  have drop := out.darts
  simp only [Fintype.card_sum,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin] at drop
  exact ⟨out,by omega,four_colourable n⟩

theorem unbounded_original_supply (bound : ℕ) :
    ∃ n, bound < Fintype.card (Vertex (2*n+1) Column) ∧
      (∀ v, degree (R (2*n+1)) v = 5 ∨ degree (R (2*n+1)) v = 6) ∧
      ∃ out : Output (R (2*n+1)) (sites n),
        Fintype.card out.rotation.D < Fintype.card (R (2*n+1)).D := by
  obtain ⟨out,drop,_⟩ := exact_reduction bound
  refine ⟨bound,?_,degrees _,out,by omega⟩
  rw [vertices]
  omega

/-- The new odd-order family is not an antiprism of any rim length. -/
theorem not_antiprism (n m : ℕ) :
    IsEmpty ((rotationPrimalGraph (R (2*n+1))) ≃g FiniteAntiprism.graph m) := by
  refine ⟨fun iso => ?_⟩
  have count := Fintype.card_congr iso.toEquiv
  rw [vertices,FiniteAntiprism.vertices] at count
  omega

/-- Nor is it a six-column cylinder, whose order is always even. -/
theorem not_six_column (n m : ℕ) :
    IsEmpty ((rotationPrimalGraph (R (2*n+1))) ≃g FiniteCylinder.graph m) := by
  refine ⟨fun iso => ?_⟩
  have count := Fintype.card_congr iso.toEquiv
  rw [vertices,FiniteCylinder.vertices] at count
  omega

theorem colourable_of_isomorphic {V : Type*} (G : SimpleGraph V) (n : ℕ)
    (iso : G ≃g rotationPrimalGraph (R (2*n+1))) : G.Colorable 4 := by
  obtain ⟨C⟩ := four_colourable n
  exact ⟨.mk (fun v => C (iso v)) (fun edge => C.valid (iso.map_adj_iff.mpr edge))⟩

end
end FourColor.FiveCylinder
