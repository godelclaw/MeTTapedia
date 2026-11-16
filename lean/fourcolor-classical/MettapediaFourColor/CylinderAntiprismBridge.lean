import MettapediaFourColor.CyclicBandNativeFold
import MettapediaFourColor.AntiprismColouring

/-!
# The two-row cylinder is the existing capped antiprism

The map reads all twelve oriented dart types. Colourings are transported
from the independently constructed antiprism base, without a new base
certificate or an assumed colouring of the source cylinder.
-/
namespace FourColor.CylinderAntiprismBridge
open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor EulerianSphere
open GoertzelV24FaceDualConnectedness

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I]
  (c : Perm I) (root : I) (noFixed : ∀ i, c i ≠ i)

def vertex : CylinderDarts.Vertex 0 I → AntiprismDarts.Vertex I
  | .inl (r,i) => .inl (decide (r.val=1),i)
  | .inr pole => .inr pole

def dart : CylinderDarts.Dart 0 I → AntiprismDarts.Dart I
  | ((.inl false,0),i) => (0,i)
  | ((.inl false,1),i) => (4,i)
  | ((.inl false,2),i) => (1,c i)
  | ((.inl true,0),i) => (2,c i)
  | ((.inl true,1),i) => (7,i)
  | ((.inl true,2),i) => (3,i)
  | ((.inr (false,_),0),i) => (5,i)
  | ((.inr (false,_),1),i) => (8,i)
  | ((.inr (false,_),2),i) => (11,i)
  | ((.inr (true,_),0),i) => (10,i)
  | ((.inr (true,_),1),i) => (6,i)
  | ((.inr (true,_),2),i) => (9,c i)

theorem source_read (d : CylinderDarts.Dart 0 I) :
    AntiprismDarts.source c (dart c d) = vertex (CylinderDarts.source 0 c d) := by
  rcases d with ⟨⟨kind,q⟩,i⟩
  rcases kind with cap | ⟨side,r⟩
  · cases cap <;> fin_cases q <;> simp [dart,vertex,CylinderDarts.source,AntiprismDarts.source]
  · cases side <;> fin_cases r <;> fin_cases q <;>
      simp [dart,vertex,CylinderDarts.source,AntiprismDarts.source,
        CylinderDarts.lower,CylinderDarts.upper]

theorem target_read (d : CylinderDarts.Dart 0 I) :
    AntiprismDarts.source c (AntiprismDarts.flip (dart c d)) =
      vertex (CylinderDarts.source 0 c (CylinderDarts.flip 0 c d)) := by
  rw [CylinderDarts.reverse_source_target]
  rcases d with ⟨⟨kind,q⟩,i⟩
  rcases kind with cap | ⟨side,r⟩
  · cases cap <;> fin_cases q <;>
      simp [dart,vertex,CylinderDarts.source,CylinderDarts.face,
        AntiprismDarts.source,AntiprismDarts.flip]
  · cases side <;> fin_cases r <;> fin_cases q <;>
      simp [dart,vertex,CylinderDarts.source,CylinderDarts.face,AntiprismDarts.source,
        AntiprismDarts.flip,CylinderDarts.lower,CylinderDarts.upper]

def hom : CyclicBandNativeFold.primal c root noFixed 0 →g
    rotationPrimalGraph (AntiprismDarts.system c root noFixed) where
  toFun := vertex
  map_rel' := by
    rintro v w ⟨d,rfl,rfl⟩
    refine ⟨dart c d,?_,?_⟩
    · exact source_read c d
    · exact target_read c d

theorem even_rows_four_colourable (n p : ℕ) :
    (CyclicBandNativeFold.primal (FiniteAntiprism.cycle n) 0
      (FiniteAntiprism.no_fixed n) (2*p)).Colorable 4 := by
  let C := (FiniteAntiprism.all_four_colourable n).some
  let base : (CyclicBandNativeFold.primal (FiniteAntiprism.cycle n) 0
      (FiniteAntiprism.no_fixed n) 0).Coloring (Fin 4) :=
    .mk (fun v => C (vertex v)) (fun e => C.valid ((hom _ _ _).map_adj e))
  have full := CyclicBandNativeFold.colouring _ _ _ 0 p base
  have transport := congrArg (fun k : ℕ =>
    (CyclicBandNativeFold.primal (FiniteAntiprism.cycle n) 0
      (FiniteAntiprism.no_fixed n) k).Coloring (Fin 4)) (Nat.zero_add (2*p))
  exact ⟨transport.mp full⟩

end
end FourColor.CylinderAntiprismBridge
