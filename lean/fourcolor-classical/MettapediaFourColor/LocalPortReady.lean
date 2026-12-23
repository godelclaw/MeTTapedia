import MettapediaFourColor.LocalPortEndCount
import MettapediaFourColor.LocalPortOctagon
import MettapediaFourColor.LocalPortNonagon

/-!
# Counting exterior colourings admitting actual four-port fields

The exterior readings of the witness are kept in each reconstruction.
The count concerns the exterior colourings. Different witnesses for
the same relay do not multiply its contribution.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}

open RimWord

variable {k : ℕ} [NeZero k] {d : Fin k → G.Dart} {a : Ink} {i j : Fin k}

open PlanarCuts PlanarCuts.Windows

namespace Cycle

def ready (D : Data G) (u : Face D) (m : G.Dart) (f : Sym2 V → Ink)
    (n : G.Dart) (q : Face D → Ink) :=
  ∃ h, Model D u q n h ∧ Relay D u m f n h

include sphere in
theorem ready_iff (g : Geometry G) (c : Cycle D u d) (start : Model D u p m f)
    (path : Vertex.Route (disk D u) p q) :
    ready D u m f (d i) q ↔ freeAt (q ∘ (outer D ∘ d)) i := by
  constructor
  · rintro ⟨_,y,_⟩
    exact available sphere c y
  rintro ⟨a,free⟩
  have ok := centre_ok (m := d i) (b := a) (Vertex.route_proper start.proper path) (by
    intro l mem ne
    obtain ⟨j,rfl⟩ := c.onto l mem
    exact free j fun e => ne (congrArg d e))
  obtain ⟨o,b⟩ := project D sphere g (d i).adj ok
  have y : Model D u q (d i) _ := ⟨c.mem i,o,_,b,centre_off _ _ _⟩
  exact ⟨_,y,p,q,start,y,path⟩

def eightWindows (i : Bool) : Ten.Site → Fin 8 := if i then lastFive else firstFive
def nineWindows (i : Bool) : Ten.Site → Fin 9 := if i then Nine.otherFive else Nine.five

include sphere in
theorem eight_pair {v : Fin 8 → G.Dart} (g : Geometry G) (c : Cycle D u v)
    (start : Model D u p m f) (small : ∀ i, Access D u m f (v i) → i = 0 ∨ i = 4) :
    Windows (disk D u) p (outer D ∘ v) eightWindows := by
  obtain ⟨a,b⟩ := (eight_iff sphere g c start).mp small
  constructor
  · rintro (_|_)
    · exact a
    exact b
  unfold Pentagon.protectedSite Ordered
  decide +kernel

include sphere in
theorem nine_pair {v : Fin 9 → G.Dart} (g : Geometry G) (c : Cycle D u v)
    (start : Model D u p m f) (small : ∀ i, Access D u m f (v i) → i = 0) :
    Windows (disk D u) p (outer D ∘ v) nineWindows := by
  obtain ⟨a,b⟩ := (nine_iff sphere g c start).mp small
  constructor
  · rintro (_|_)
    · exact a
    exact b
  unfold Pentagon.protectedSite Ordered
  decide +kernel

end Cycle

end
end FourColor.Augment.Local.Port.Dual
