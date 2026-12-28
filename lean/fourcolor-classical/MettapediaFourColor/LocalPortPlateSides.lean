import MettapediaFourColor.LocalPortFloodDivide
import MettapediaFourColor.LocalPortPlateBoundary

/-!
# Order and orientation replace a vertex-injectivity requirement
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
namespace Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
variable {P : Plate}

variable [Finite W] {z : P.Label → W} (geo : WheelGeometricDomain.Data R)
  (h : Chart P R z) (room : P.Boundary)
include geo h room

theorem Chart.same (i j : P.Site) (e : z (P.rim i) = z (P.rim j))
    (f : z (P.rim (i+1)) = z (P.rim (j+1))) : i = j := by
  obtain ⟨a,u⟩ := room.order i
  obtain ⟨b,v⟩ := room.order j
  have t := h.corner u
  rw [e,f] at t
  have eq : a = b := h.centres geo room (distinct_next R
    (Corner.rotate R geo.triangular t) (Corner.rotate R geo.triangular (h.corner v)))
  subst b
  apply rim_inj (P := P)
  by_contra ne
  obtain ⟨r,_,rfl'⟩ := u
  obtain ⟨s,_,sfl⟩ := v
  exact h.different geo ⟨_,rfl'⟩ ⟨_,sfl⟩ ne e

theorem Chart.sides (j : P.Site) :
    (P.chartGraph G z).Adj (z (P.rim j)) (z (P.rim (j+1))) := by
  obtain ⟨c,t⟩ := room.order j
  exact ⟨h.outside geo room _,h.outside geo room _,
    (Corner.rotate R geo.triangular (h.corner t)).1.symm⟩

theorem Chart.perimeter {v a b : W} (s : P.support z v) (t : Corner R v a b)
    (fa : ¬P.support z a) (fb : ¬P.support z b) :
    ∃ j, b = z (P.rim j) ∧ a = z (P.rim (j+1)) := by
  obtain ⟨c,rfl⟩ := s
  obtain ⟨i,rfl,rfl⟩ := h.read geo t
  rcases room.complete c i with ⟨d,e⟩|⟨d,e⟩|⟨j,u,w⟩
  · exact (fa ⟨d,congrArg z e.symm⟩).elim
  · exact (fb ⟨d,congrArg z e.symm⟩).elim
  · exact ⟨j,congrArg z u,congrArg z w⟩

end Plate
end
end FourColor.Augment.Local.Port.Wheel.Parallel
