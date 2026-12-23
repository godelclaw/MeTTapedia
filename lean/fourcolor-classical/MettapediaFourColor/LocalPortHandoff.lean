import MettapediaFourColor.LocalPortSevenExits

/-!
# One change of mark out of a confined class

The fixed-mark exchanges up to the change, and the tour afterwards,
are ordinary operations. In between, delete both marks and switch the
component containing the centre. The target field can then be reached
using exchanges at fixed support at the new mark.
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

open RimWord Seven
variable {d : I → G.Dart} {w : W}
namespace Cycle

def Handoff (D : Data G) (m : G.Dart) (f : Sym2 V → Ink)
    (n : G.Dart) (h : Sym2 V → Ink) :=
  ∃ e p a, Walk G m.fst m.snd f e ∧ Single G m.fst m.snd e ∧
    Reads D m.fst m.snd p e ∧ a ≠ 0 ∧ Breaks D m n p a ∧
    inkPair G e a = inkPair G h a ∧
    ∃ r, Opened G n.fst n.snd r ∧ Reads D n.fst n.snd (cross D m n p a) r ∧
      inkPair G e a = inkPair G r a ∧ FixedWalk G n.fst n.snd a r h

variable (g : Geometry G)
include sphere g

theorem Few.retain (c : Cycle D u d) (few : Few D u (d 0) f)
    (o : Opened G (d 0).fst (d 0).snd f) {j : I} (ne : j ≠ 0)
    (x : Here D u (d 0) f p) {e} (y : Model D u p (d 0) e)
    (z : Model D u q (d j) h) {a} (nz : a ≠ 0) (eq : inkPair G e a = inkPair G h a) :
    Handoff D (d 0) f (d j) h := by
  obtain ⟨_,b⟩ := integrate D sphere g o
  obtain ⟨lock,links⟩ := Few.conditions sphere g c few o b
  obtain ⟨_,eqn,w⟩ := Chords.still sphere g c o b lock links (Here.arrive sphere x y)
  obtain ⟨_,rfl⟩ := Prod.mk.inj eqn
  obtain ⟨t,read,_⟩ := y.read
  have diff : (d 0).edge ≠ (d j).edge := by
    intro same
    rcases (dart_edge_eq_iff _ _).mp same with l|l
    · exact ne (c.inj l.symm)
    exact outside sphere (c.mem j) ((congrArg (left D) l.symm).trans (c.mem 0))
  obtain ⟨k,s⟩ := carry sphere g diff (lock _ w) read nz z.opened eq
  exact ⟨_,_,a,w,lock _ w,read,nz,k,eq,s⟩

theorem Few.isolate (c : Cycle D u d) (few : Few D u (d 0) f)
    (x : Here D u (d 0) f p) {a b : Ink} {i r j l t y s : I}
    (test : trapExit (word D d p) a i r j l t y b s) :
    word D d (Vertex.flip (disk D u) p a (outer D (d r))) = spot (word D d p) a r := by
  obtain ⟨nz,zero,off,turn,cases,_⟩ := test
  have disk := Cycle.planar sphere c g
  obtain ⟨k,h,_⟩ := disk.paired (p := p) (a := a) (i := i) turn
  rcases cases k (disk.turns h.symm) (disk.direction h) with iso|⟨z,m,ne,v⟩
  · exact spot_step h.2 iso
  obtain ⟨q,y,read⟩ := Here.half_step sphere g c x nz h.2 (t := 1) ⟨0,⟨0,off⟩,z⟩
  exact (ne (Few.unique sphere g few c ⟨q,y,read⟩ v z)).elim

end Cycle


end
end FourColor.Augment.Local.Port.Dual
