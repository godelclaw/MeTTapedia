import MettapediaFourColor.LocalPortFloodFlipTests

/-!
# A double gap cannot clasp a single seven
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


open Rim56566 PhysicalKempeBoundary

variable [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) (d : H.Dart)
  (deg : H.degree d.fst = 5)
  (s : ∀ i : Index 0, H.degree (petal R d (-i)) = shell.width i + 4)

local notation "ring" => shell.z geo d deg s order

theorem solo_gap {v : W} (surf : Surface H) (fields : WheelFields H)
    (small : SmallBall H 2 d.fst) (solo : Solo H ring v)
    (divide : Divides (Wheel.puncture H d.fst) ring) :
    ∃ full : H.Coloring Color, ∃ p q,
      Vertex.Proper (Wheel.puncture H d.fst) p ∧ (∃ c, shell.Entry pick (p ∘ ring) c) ∧
      Vertex.Route (Wheel.puncture H d.fst) p q ∧
      ∀ v ∉ Wheel.core H d.fst, palette (full v) = q v := by
  classical
  let _ := Fintype.ofFinite W
  have gap : Layout.Spaced {i | twoApart i} := by
    unfold Layout.Spaced
    simp only [Set.mem_ofPred_eq,twoApart]
    decide +kernel
  have pins : ∀ i, twoApart i → Twin shell i := by
    unfold twoApart Twin Layout.Joined
    decide +kernel
  have sides : Flanks twoApart := by
    unfold Flanks twoApart Near
    decide +kernel
  have low (i) := low_two geo d deg s order small i
  obtain ⟨_,f⟩ := twoApart_pattern.order
  have unblocked : ¬ Clasp H ring twoApart v := by
    rintro ⟨a,b,i,j,u,w,l,r,_,_,e,f,_,_,n,_⟩
    have impossible : ∀ a b i j : Fin 8, twoApart a → twoApart b →
        ¬twoApart i → ¬twoApart j → Near a i → Near b j → Near i j → False := by
      unfold twoApart Near
      decide +kernel
    exact impossible a b i j u w l r e f n
  obtain ⟨p,old⟩ := start_solo geo d deg s order surf low fields solo unblocked
    gap twoApart_pattern.early pins sides f
  exact finish_gap geo d deg s order surf low twoApart_pattern old solve divide

end Flood

end
end FourColor.Augment.Local.Port.Height
