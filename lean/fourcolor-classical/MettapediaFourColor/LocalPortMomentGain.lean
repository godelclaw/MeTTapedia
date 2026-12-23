import MettapediaFourColor.LocalPortMomentOpposite
import MettapediaFourColor.LocalPortCrownGain

/-!
# An opposite defect gives a strict improvement

Specify the dual by its edge relation. Integrate the supplied one-zero
flow and retain its full colouring through the common exterior. The
conclusion uses no smaller-map or noncolourability hypothesis.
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

namespace Moment

variable {H : SimpleGraph (Face D)}

def ReadsGraph (D : Data G) (H : SimpleGraph (Face D)) :=
  ∀ i j, H.Adj i j ↔ ∃ e : G.Dart, left D e = i ∧ outer D e = j

include sphere in
theorem ReadsGraph.defect (a : ReadsGraph D H) (g : Geometry G)
    (s : Single G m.fst m.snd f) (b : Reads D m.fst m.snd p f) :
    Defect H (left D m) (outer D m) p := by
  refine ⟨(b.stalled (entry s) g).mpr s,?_⟩
  intro i j e eq
  obtain ⟨d,rfl,rfl⟩ := (a _ _).mp e
  have edge : d.edge = m.edge := by
    by_contra ne
    exact (b.proper (entry s)) (Dual.link D sphere ne) eq
  rcases (dart_edge_eq_iff _ _).mp edge with rfl|rfl
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨rfl,rfl⟩

include sphere in
theorem ReadsGraph.colour (a : ReadsGraph D H) (g : Geometry G)
    (ok : Vertex.Proper H q) : TaitColorable G := by
  apply (exists_taitEdgeColoring_iff_exists_nowhereZeroFlow_of_degree_eq_three
    (fun i => (degree_instance_independent i _ _).trans (g.cubic i))).mpr
  refine ⟨_,graph_boundary g (conservation D sphere g q),?_⟩
  rintro ⟨⟨i,j⟩,e⟩
  let d : G.Dart := ⟨(i,j),e⟩
  exact fun eq => ok ((a _ _).mpr ⟨d,rfl,rfl⟩)
    ((ink_zero _ _).mp ((diff_at D q d).symm.trans eq))

open Triangle

include sphere in
theorem gain [H.LocallyFinite] {R : Data H} (a : ReadsGraph D H)
    (g : Geometry G) (geo : WheelGeometricDomain.Data R)
    {x y t : Face D} {z : Fin 7 → Face D}
    (rows : Rows R x y t z) (disks : Disks H x y t z)
    (corner : Divides (erase H (· = y)) (fun i => second t x z (i + 4)))
    {w : Fin 5 → Face D} (last : RimAt R (z 4) w) (l : w 0 = t) (r : w 1 = y)
    (disk : Divides (erase H (· = z 4)) w)
    (singles : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {s : V → F2} {U : Finset V} (state : Narrow G s U) : ∃ v, Better G s v := by
  obtain ⟨d,hd,rd⟩ := (a t (z 6)).mp (rows.c.spoke 4)
  obtain ⟨f,single⟩ := singles d.fst d.snd d.adj
  obtain ⟨p,b⟩ := integrate D sphere g (entry single)
  have e := a.defect (m := d) sphere g single b
  rw [hd,rd] at e
  obtain ⟨q,_,ok⟩ := opposite geo rows disks corner last l r disk e
  exact gain_of_tait g state (a.colour sphere g ok)

end Moment

end
end FourColor.Augment.Local.Port.Dual
