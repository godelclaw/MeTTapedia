import MettapediaFourColor.LocalPortSeamLocalize
import MettapediaFourColor.LocalPortFaceDiagram

/-!
# The two disks in the localization argument

One disk is the exterior of the two pentagons. Its terminals
supply the three approaches in each layer. The other disk is
defined by deleting the crossing face alone. It prohibits the
four contacts with two distant vertices.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Seam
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
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Bend
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {u' : Fin 6 ↪ V} {x y k : Face D} {a : Bool} {c c' : Face D → F2}

variable {r : V → F2} {W : Finset V}


include sphere g in
theorem on_sphere (five : CyclicallyFiveEdgeConnected G)
    (f : Figure G v index8 u' net8) (l : Tight (outsideGraph D v) (row b) c c')
    (off : x ∉ Set.range (row b)) (bx : c x = 0) (cx : c' x = 1)
    (path : (graph (outsideGraph D v) c).Reachable (row b 0) x)
    (sole : ¬∃ i, i ≠ x ∧ c i = 0 ∧ c' i = 1)
    (cap : ShortFaces.size D.toRotationSystem x ≤ 9) :
    Localized (outsideGraph D v) c c' x (ShortFaces.size D.toRotationSystem x) := by
  have h : Pivot (outsideGraph D v) (row b) false c c' x := by
    refine ⟨l.left,l.right,bx,cx,fun i ne low => ?_⟩
    exact (bits false _).resolve_right (fun k => sole ⟨i,ne,low,k⟩)
  have link : ∃ t, (outsideGraph D v).Adj x t := by
    have ne : x ≠ row b 0 := fun e => off ⟨0,e.symm⟩
    obtain ⟨t⟩ := path.symm
    cases t with
    | nil => exact (ne rfl).elim
    | cons e _ => exact ⟨_,e.1⟩
  obtain ⟨_,_,m,keep,src,_⟩ := link
  let k := ShortFaces.size D.toRotationSystem x
  have ge : 5 ≤ k := Contact.girth D sphere g x
  let : NeZero k := ⟨by omega⟩
  obtain ⟨t,T,_⟩ := index src (show (Dual.rim D x).card = k from rfl)
  have ring := ordered sphere g b f
  have wheel := extract sphere g ring five off src keep T
  have cover : Around (outsideGraph D v) (Dual.disk D x) x := by
    rintro i j ⟨ne,e,_,rfl,rfl⟩ ix jx
    exact ⟨ix,jx,ne,e,rfl,rfl⟩
  exact Seam.localize h l (PortRing.planar sphere g ring).divides wheel
    (Dual.Cycle.divide sphere T g) cover cap


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Seam
