import MettapediaFourColor.LocalPortCommonOpening

/-!
# Exact disk criterion for a tour of an arbitrary face

In each stage keep one colour difference fixed on the disk edges.
The changed rim positions use one of the two colour pairs. Require
a common possible opening at the two ends of the stage. Between
stages the opening can change, with no change to the disk colouring.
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

namespace Cycle

def Stage (D : Data G) (u : Face D) (d : Fin k → G.Dart) (p q : Face D → Ink) :=
  Vertex.Proper (disk D u) q ∧ ∃ a : Ink, a ≠ 0 ∧
    (∀ ⦃x y⦄, (disk D u).Adj x y → (p x + p y = a ↔ q x + q y = a)) ∧
    (∃ t, OneLayer (word D d p) (word D d q) a t) ∧
    ∃ i, freeAt (word D d p) i ∧ freeAt (word D d q) i

abbrev Stages (D : Data G) (u : Face D) (d : Fin k → G.Dart) :=
  Relation.ReflTransGen (Stage D u d)

def Here (D : Data G) (u : Face D) (m : G.Dart) (f : Sym2 V → Ink) (p : Face D → Ink) :=
  ∃ n h, Model D u p n h ∧ Tour D u (m,f) (n,h)

theorem Here.proper (r : Here D u m f p) : Vertex.Proper (disk D u) p := by
  obtain ⟨_,_,s,_⟩ := r
  exact s.proper

include sphere in
theorem Here.arrive (r : Here D u m f p) (s : Model D u p n h) :
    Tour D u (m,f) (n,h) := by
  obtain ⟨_,_,t,w⟩ := r
  exact w.tail (.across (slide sphere t s))

include sphere in
theorem Here.following (g : Geometry G) (c : Cycle D u d)
    (r : Here D u m f p) (walk : Stages D u d p q) : Here D u m f q := by
  induction walk with
  | refl => exact r
  | tail _ step ih =>
    obtain ⟨ok,a,nz,same,⟨t,layer⟩,i,b,e⟩ := step
    obtain ⟨_,_,x,y,w⟩ := lift_pair sphere g c ih.proper ok nz layer same b e
    exact ⟨_,_,y,(Here.arrive sphere ih x).trans (along w.walk)⟩

include sphere in
theorem Here.visit (g : Geometry G) (c : Cycle D u d) (r : Here D u m f p)
    (b : freeAt (word D d p) i) : Visit D u m f (d i) := by
  obtain ⟨a,z⟩ := b
  have v := centre_ok (m := d i) (b := a) r.proper (by
    intro l mem ne
    obtain ⟨j,rfl⟩ := c.onto l mem
    exact z j fun eq => ne (congrArg d eq))
  obtain ⟨o,t⟩ := project D sphere g (d i).adj v
  exact ⟨_,o,Here.arrive sphere r ⟨c.mem i,o,_,t,centre_off _ _ _⟩⟩

include sphere in
theorem Here.swap (g : Geometry G) (r : Here D u m f p) (x y : Ink) :
    Here D u m f (Equiv.swap x y ∘ p) := by
  obtain ⟨n,k,t,w⟩ := r
  obtain ⟨v,b,off⟩ := t.read
  have path := swap_route (b.proper t.opened) x y
  obtain ⟨o,h⟩ := project D sphere g n.adj (Vertex.route_proper (b.proper t.opened) path)
  exact ⟨_,_,⟨t.site,o,_,h,fun j ne => congrArg (Equiv.swap x y) (off j ne)⟩,
    w.trans (along (to_edges sphere g t.opened o b h path))⟩

end Cycle

end
end FourColor.Augment.Local.Port.Dual
