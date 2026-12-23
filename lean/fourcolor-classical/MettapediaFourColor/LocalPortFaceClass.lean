import MettapediaFourColor.LocalPortFaceDiagram
import MettapediaFourColor.LocalPortRelay
import MettapediaFourColor.LocalPortMeasure

/-!
# Reading actual escape and access from the class of a marked face

The weight of a word is the number of named exterior colourings in
one Kempe class giving that word. Reinsertion is possible at a chosen
opening exactly when some word of positive weight has a colour absent
off that opening. If the colour is absent everywhere, the tour can
finish back at the original opening.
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


open PlanarCuts.Measure
variable (c : Cycle D u d) (g : Geometry G)

def freeAt (w : Word k) (i : Fin k) := ∃ a : Ink, ∀ j, j ≠ i → a ≠ w j

include sphere c in
theorem available (s : Model D u p (d i) f) : freeAt (word D d p) i := by
  obtain ⟨r,y,h⟩ := s.read
  refine ⟨r u,fun l ne => ?_⟩
  have diff : (d l).edge ≠ (d i).edge := by
    intro eq
    rcases (dart_edge_eq_iff _ _).mp eq with z|z
    · exact ne (c.inj z)
    have t := c.mem l
    rw [z] at t
    exact outside sphere (c.mem i) t
  have z := y.proper s.opened (link D sphere diff)
  change r (left D (d l)) ≠ r (outer D (d l)) at z
  rw [c.mem l] at z
  unfold word
  rwa [h _ (outside sphere (c.mem l))]

include c in
theorem absent : Missing D u p ↔ ∃ a : Ink, ∀ i, a ≠ word D d p i := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,fun i => h _ ((on_rim _).mpr (c.mem i))⟩
  rintro ⟨a,h⟩
  refine ⟨a,fun l mem => ?_⟩
  obtain ⟨i,rfl⟩ := c.onto l mem
  exact h i

theorem access_iff (s : Model D u p m f) (i : Fin k) :
    Access D u m f (d i) ↔
      ∃ w, 0 < (ofClass (planar sphere c g) p).mass w ∧ freeAt w i := by
  constructor
  · rintro ⟨h,r,q,x,y,z⟩
    have common := Model.common sphere s x (a := (0,1)) (by decide) rfl
    exact ⟨_,(positive _ s.proper).mpr ⟨_,common.trans z,rfl⟩,available sphere c y⟩
  rintro ⟨w,weight,a,h⟩
  obtain ⟨q,path,rfl⟩ := (positive _ s.proper).mp weight
  refine insert sphere g s path (c.mem i) a ?_
  intro l mem ne
  obtain ⟨j,rfl⟩ := c.onto l mem
  exact h j (fun e => ne (congrArg d e))

theorem finish_iff (s : Model D u p m f) :
    (∃ h, Relay D u m f m h ∧ ¬ Single G m.fst m.snd h) ↔
      ∃ w, 0 < (ofClass (planar sphere c g) p).mass w ∧ ¬ Function.Surjective w := by
  constructor
  · rintro ⟨h,⟨r,q,x,y,z⟩,win⟩
    have common := Model.common sphere s x (a := (0,1)) (by decide) rfl
    obtain ⟨a,free⟩ := (absent c).mp (Model.missing sphere g y win)
    refine ⟨_,(positive _ s.proper).mpr ⟨_,common.trans z,rfl⟩,fun covers => ?_⟩
    obtain ⟨j,e⟩ := covers a
    exact free j e.symm
  rintro ⟨w,weight,free⟩
  obtain ⟨q,path,rfl⟩ := (positive _ s.proper).mp weight
  obtain ⟨b,no⟩ := not_forall.mp free
  have miss := (absent c (p := q)).mpr ⟨b,fun i e => no ⟨i,e.symm⟩⟩
  obtain ⟨h,y,win⟩ := Missing.finish sphere g s.site (Vertex.route_proper s.proper path) miss
  exact ⟨h,⟨_,_,s,y,path⟩,win⟩

theorem tour_iff (s : Model D u p m f) (short : (rim D u).card ≤ 6) :
    Escape D u m f ↔
      ∃ w, 0 < (ofClass (planar sphere c g) p).mass w ∧ ¬ Function.Surjective w := by
  rw [← finish_iff sphere c g s]
  constructor
  · intro e
    obtain ⟨q,path,miss⟩ := (escape_iff sphere g short s).mp e
    obtain ⟨h,y,win⟩ := Missing.finish sphere g s.site (Vertex.route_proper s.proper path) miss
    exact ⟨h,⟨_,_,s,y,path⟩,win⟩
  rintro ⟨h,r,t⟩
  exact ⟨m,h,(relay_iff sphere g s short).mp r,t⟩

theorem gain (s : Model D u p m f) {v : V → F2} {T : Finset V} (small : Narrow G v T)
    (win : ∃ w, 0 < (ofClass (planar sphere c g) p).mass w ∧ ¬ Function.Surjective w) :
    ∃ q, Better G v q := by
  obtain ⟨h,r,good⟩ := (finish_iff sphere c g s).mpr win
  have o := r.last.2
  exact gain_of_tait g small (o.colour g (mt (o.stalled g).mp good))

end Cycle

end
end FourColor.Augment.Local.Port.Dual
