import MettapediaFourColor.BipyramidIntrinsic

/-!
# Explicit bipyramids of every rim length

The finite cyclic shift supplies all geometric guards. Even cycles give
intrinsically recognized Eulerian pieces with arbitrarily many vertices.
The smallest even member is the octahedron.
-/

namespace FourColor.FiniteBipyramid

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24RotationSystemPrimalGraphBacking

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

def cycle (n : ℕ) : Equiv.Perm (Fin (n+3)) := finRotate (n+3)

theorem no_fixed (n : ℕ) (i : Fin (n+3)) : cycle n i ≠ i := by
  have member : i ∈ (finRotate (n+3)).support := by
    rw [support_finRotate_of_le (by omega)]
    exact Finset.mem_univ i
  exact mem_support.mp member

theorem no_two (n : ℕ) (i : Fin (n+3)) : cycle n (cycle n i) ≠ i := by
  intro same
  have steps : (i+1)+1 = i := by simpa only [cycle,finRotate_apply] using same
  have zero : (1 : Fin (n+3)) + 1 = 0 := by
    apply add_left_cancel (a := i)
    simpa only [← add_assoc,add_zero] using steps
  have count := congrArg Fin.val zero
  norm_num [Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt (show 2 < n+3 by omega)] at count

theorem cyclic (n : ℕ) (i j : Fin (n+3)) : (cycle n).SameCycle i j :=
  (isCycle_finRotate_of_le (by omega : 2 ≤ n+3)).sameCycle (no_fixed n i) (no_fixed n j)

def system (n : ℕ) := BipyramidDarts.system (cycle n) 0 (no_fixed n)

def graph (n : ℕ) : SimpleGraph (BipyramidDarts.Vertex (Fin (n+3))) :=
  rotationPrimalGraph (system n)

def rotation (n : ℕ) : SimpleGraphDartRotation.Data (graph n) :=
  graphData (system n) (BipyramidDarts.simple (cycle n) 0 (no_fixed n) (no_two n))

theorem sphere (n : ℕ) : SphericalSixStarSupply.Sphere (graph n) (rotation n) :=
  BipyramidDarts.simple_sphere (cycle n) 0 (no_fixed n) (cyclic n) (no_two n)

theorem vertices (n : ℕ) : Fintype.card (BipyramidDarts.Vertex (Fin (n+3))) = n+5 := by
  simp [BipyramidDarts.Vertex]

theorem even_recognized (k : ℕ) :
    IntrinsicEulerianPieces.RecognizedPieces (graph (2*k+1)) Finset.univ := by
  apply BipyramidDarts.recognized (cycle (2*k+1)) 0 (no_fixed (2*k+1))
    (cyclic (2*k+1)) (no_two (2*k+1))
  · simp only [Fintype.card_fin]
    omega
  · simp only [Fintype.card_fin]
    exact ⟨k+2,by omega⟩

theorem even_three_colourable (k : ℕ) : (graph (2*k+1)).Colorable 3 := by
  apply BipyramidDarts.three_colourable (cycle (2*k+1)) 0 (no_fixed (2*k+1)) (cyclic (2*k+1))
  simp only [Fintype.card_fin]
  exact ⟨k+2,by omega⟩

theorem unbounded_recognized (bound : ℕ) :
    ∃ k, bound < Fintype.card (BipyramidDarts.Vertex (Fin ((2*k+1)+3))) ∧
      IntrinsicEulerianPieces.RecognizedPieces (graph (2*k+1)) Finset.univ := by
  refine ⟨bound,?_,even_recognized bound⟩
  rw [vertices]
  omega

end
end FourColor.FiniteBipyramid
