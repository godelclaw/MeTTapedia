import MettapediaFourColor.AffineRefinementColouring

/-!
# Affine interpolation of an actual native colouring

A native coarse colouring supplies the affine palette; all refined edges
are checked against its actual facial charts. The theorem supports every
positive frequency and reads the colours on the unaltered input refinement.
-/
namespace FourColor.NativeTriangularCharts
open Mettapedia.GraphTheory.FourColor EulerianSphere
open AffineRefinementColouring GoertzelV24FaceDualConnectedness
open GoertzelV24FaceOrbitIncidence
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R)
  (root : OrbitFace R → R.D) (root_face : ∀ f, dartOrbitFace R (root f) = f)
  (short : ∀ v, degree R v = 5 ∨ degree R v = 6)
  {k : ℕ} [NeZero k]

def affineColouring (C : (rotationPrimalGraph R).Coloring (Fin 4)) :
    (rotationPrimalGraph (refinement (k := k) R geometry root root_face short)).Coloring (Fin 4) := by
  let col : V → Palette := fun v => paletteEquiv.symm (C v)
  have proper : ∀ c i, col ((labels R geometry root root_face).vertex (c, i)) ≠
      col ((labels R geometry root root_face).vertex (c, i+1)) := by
    intro c i same
    apply C.valid (show (rotationPrimalGraph R).Adj
      ((labels R geometry root root_face).vertex (c, i))
      ((labels R geometry root root_face).vertex (c, i+1)) from
      ⟨chart R geometry root root_face (c, i), rfl, by
        change R.vertOf (R.alpha (chart R geometry root root_face (c, i))) = _
        exact side_target R geometry root root_face c i⟩)
    exact paletteEquiv.symm.injective same
  let fine := colouring (labels R geometry root root_face) col proper
    (refined_two (k := k) R geometry root root_face short)
  exact .mk (fun v => paletteEquiv (fine v))
    (fun edge same => fine.valid edge (paletteEquiv.injective same))

theorem affine_colourable (coloured : (rotationPrimalGraph R).Colorable 4) :
    (rotationPrimalGraph (refinement (k := k) R geometry root root_face short)).Colorable 4 := by
  obtain ⟨C⟩ := coloured
  exact ⟨affineColouring R geometry root root_face short C⟩

end
end FourColor.NativeTriangularCharts
