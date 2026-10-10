import Mettapedia.GraphTheory.FourColor.TriangularRefinementConnectivity
import Mettapedia.GraphTheory.FourColor.RefinedIcosahedralFaceSupply

/-!
# Independently supplied connectivity of the refined source

The original cap cycle and layer edges give paths through the twenty
coarse cells. Uniform cell path lifting supplies connectedness at every
positive frequency. Cubicity and cyclic vertex rotations follow from the
same literal constructor. Euler and bridge-freedom remain separate.
-/

namespace Mettapedia.GraphTheory.FourColor.RefinedIcosahedralConnectivity

open RefinedIcosahedralBelt TriangularRefinementConnectivity
open GoertzelV24FaceDualConnectedness

noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem cap_step (i : Fin 5) :
    (coarseGraph coarse).Adj (i,0) (i+1,0) := by
  exact ⟨2,rfl⟩

theorem cap_to_zero (i : Fin 5) :
    (coarseGraph coarse).Reachable (i,0) (0,0) := by
  fin_cases i
  · exact .rfl
  · exact (cap_step 1).reachable.trans ((cap_step 2).reachable.trans
      ((cap_step 3).reachable.trans (cap_step 4).reachable))
  · exact (cap_step 2).reachable.trans
      ((cap_step 3).reachable.trans (cap_step 4).reachable)
  · exact (cap_step 3).reachable.trans (cap_step 4).reachable
  · exact (cap_step 4).reachable

theorem cell_to_zero (c : CoarseVertex) :
    (coarseGraph coarse).Reachable c (0,0) := by
  rcases c with ⟨i,l⟩
  have first : (coarseGraph coarse).Adj (i,1) (i,0) := ⟨2,rfl⟩
  have second : (coarseGraph coarse).Adj (i,2) (i,1) := ⟨0,rfl⟩
  have south : (coarseGraph coarse).Adj (i,3) (i,2) := ⟨1,rfl⟩
  fin_cases l
  · exact cap_to_zero i
  · exact first.reachable.trans (cap_to_zero i)
  · exact second.reachable.trans (first.reachable.trans (cap_to_zero i))
  · exact south.reachable.trans
      (second.reachable.trans (first.reachable.trans (cap_to_zero i)))

theorem coarse_connected : (coarseGraph coarse).Connected where
  nonempty := ⟨(0,0)⟩
  preconnected := fun c c' => (cell_to_zero c).trans (cell_to_zero c').symm

variable {k : ℕ} [NeZero k]

theorem primal_connected : (rotationPrimalGraph (map k)).Connected :=
  TriangularRefinementConnectivity.connected coarse coarse_connected

theorem vertex_rotation_cyclic : VertexRotationCyclic (map k) :=
  TriangularRefinementConnectivity.vertexRotationCyclic coarse

theorem cubic : (map k).IsCubic :=
  TriangularRefinementConnectivity.isCubic coarse

end
end Mettapedia.GraphTheory.FourColor.RefinedIcosahedralConnectivity
