import Mettapedia.GraphTheory.FourColor.L0MinimumPathAlignment
import Mettapedia.GraphTheory.FourColor.L0WiredCapPath
import Mettapedia.GraphTheory.FourColor.L0RedClosingPath
import Mettapedia.GraphTheory.FourColor.L0FarPairPath

/-! # The three repair traces retain the original path

Each repair trace reads the same twelve-dart rotation word from its blue
path port. The middle placement uses the reversed shared dart. These are
literal identities in the source graph, before any colouring or successful
exchange is chosen.
-/
namespace Mettapedia.GraphTheory.FourColor.L0PairTracePathAlignment

open _root_.SimpleGraph SimpleGraphDartRotation
open FullereneL0ColourContract L0MinimumPathAlignment
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)

include cubic

private theorem rotation_cube (d : G.Dart) :
    data.vertexRotation (data.vertexRotation (data.vertexRotation d))=d := cubic.cube d

/-- The last-corner trace fixes all original ports and edge orientations. -/
theorem last_corner_path (d : OldD) :
    L0WiredCapTrace.dart data root (L0WiredCapPath.pathSlot d)=
      pathAtBlue data.toRotationSystem
        (cornerPort data.toRotationSystem root 3) d := by
  rcases d with ⟨e,b⟩|p
  · cases b <;> fin_cases e <;>
      simp [L0WiredCapTrace.dart,L0WiredCapTrace.bases,L0WiredCapTrace.next,
        L0WiredCapPath.pathSlot,pathAtBlue,cornerPort,
        SimpleGraphDartRotation.Data.toRotationSystem_rho,
        SimpleGraphDartRotation.Data.toRotationSystem_alpha,
        Equiv.Perm.mul_apply,pow_succ,rotation_cube data cubic]
  · fin_cases p <;>
      simp [L0WiredCapTrace.dart,L0WiredCapTrace.bases,L0WiredCapTrace.next,
        L0WiredCapPath.pathSlot,pathAtBlue,cornerPort,
        SimpleGraphDartRotation.Data.toRotationSystem_rho,
        SimpleGraphDartRotation.Data.toRotationSystem_alpha,
        Equiv.Perm.mul_apply,pow_succ,rotation_cube data cubic]

/-- The first-corner trace retains the identical original path word. -/
theorem first_corner_path (d : OldD) :
    L0RedClosingTrace.dart data root (L0RedClosingPath.pathSlot d)=
      pathAtBlue data.toRotationSystem
        (cornerPort data.toRotationSystem root 1) d := by
  rcases d with ⟨e,b⟩|p
  · cases b <;> fin_cases e <;>
      simp [L0RedClosingTrace.dart,L0RedClosingTrace.bases,
        L0WiredCapTrace.bases,L0WiredCapTrace.next,
        L0RedClosingPath.pathSlot,pathAtBlue,cornerPort,
        SimpleGraphDartRotation.Data.toRotationSystem_rho,
        SimpleGraphDartRotation.Data.toRotationSystem_alpha,
        Equiv.Perm.mul_apply,pow_succ,rotation_cube data cubic]
  · fin_cases p <;>
      simp [L0RedClosingTrace.dart,L0RedClosingTrace.bases,
        L0WiredCapTrace.bases,L0WiredCapTrace.next,
        L0RedClosingPath.pathSlot,pathAtBlue,cornerPort,
        SimpleGraphDartRotation.Data.toRotationSystem_rho,
        SimpleGraphDartRotation.Data.toRotationSystem_alpha,
        Equiv.Perm.mul_apply,pow_succ,rotation_cube data cubic]

/-- Reversing the shared dart puts the middle original corner at the
existing far trace's second-face middle position. -/
theorem middle_corner_path (d : OldD) :
    L0FarPairTrace.dart data root.symm (L0FarPairPath.pathSlot d)=
      pathAtBlue data.toRotationSystem
        (cornerPort data.toRotationSystem root 2) d := by
  rcases d with ⟨e,b⟩|p
  · cases b <;> fin_cases e <;>
      simp [L0FarPairTrace.dart,L0FarPairTrace.orbit,L0FarPairTrace.bases,
        L0WiredCapTrace.bases,L0WiredCapTrace.next,
        L0FarPairPath.pathSlot,pathAtBlue,cornerPort,
        SimpleGraphDartRotation.Data.toRotationSystem_rho,
        SimpleGraphDartRotation.Data.toRotationSystem_alpha,
        Equiv.Perm.mul_apply,pow_succ,rotation_cube data cubic]
  · fin_cases p <;>
      simp [L0FarPairTrace.dart,L0FarPairTrace.orbit,L0FarPairTrace.bases,
        L0WiredCapTrace.bases,L0WiredCapTrace.next,
        L0FarPairPath.pathSlot,pathAtBlue,cornerPort,
        SimpleGraphDartRotation.Data.toRotationSystem_rho,
        SimpleGraphDartRotation.Data.toRotationSystem_alpha,
        Equiv.Perm.mul_apply,pow_succ,rotation_cube data cubic]

end
end Mettapedia.GraphTheory.FourColor.L0PairTracePathAlignment
