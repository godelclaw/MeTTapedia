import MettapediaFourColor.LocalPortPlateRestore
import MettapediaFourColor.LocalPortReverse

/-!
# Reading a patch from the other side of the sphere
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Plate
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord PlanarCuts
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}

def reflect (R : Data G) : Data G :=
  ⟨R.vertexRotation.symm,previous_fst R,R.outer⟩

theorem reflect_corner {v x y : W} :
    Corner (reflect R) v x y ↔ Corner R v y x := by
  constructor
  · rintro ⟨a,b,t⟩
    exact ⟨b,a,(R.vertexRotation.symm_apply_eq.mp t).symm⟩
  rintro ⟨a,b,t⟩
  exact ⟨b,a,R.vertexRotation.symm_apply_eq.mpr t.symm⟩

theorem reflect_geo (geo : WheelGeometricDomain.Data R) :
    WheelGeometricDomain.Data (reflect R) := by
  refine ⟨fun v => (geo.cyclic v).inv,?_,?_,geo.four_cycle_chord,geo.five_filling,geo.minimum_degree⟩
  · intro d
    have h := geo.triangular
      (R.vertexRotation.symm (R.vertexRotation.symm (R.vertexRotation.symm d.symm).symm).symm).symm
    simp only [SimpleGraph.Dart.symm_symm,Equiv.apply_symm_apply] at h
    exact (congrArg (fun u : G.Dart => u.symm) h).symm
  intro a b c e f g
  rw [reflect_corner,reflect_corner]
  exact (geo.triangle_facial a b c e f g).symm

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Plate
