import MettapediaFourColor.LocalPortHandoff

/-!
# Restoring four destinations at either adjacent position

The starting field is prescribed. If its tour is confined to the
initial position, either neighbour can be chosen in advance. After
one handoff, ordinary tours reach at least four positions, including
an exit into the indicated pair on the far side.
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

def Exit (D : Data G) (u : Face D) (m : G.Dart) (f : Sym2 V → Ink)
    (n l t y : G.Dart) :=
  ∃ h, Handoff D m f n h ∧ Opened G n.fst n.snd h ∧ Relay D u m f n h ∧
    4 ≤ ((rim D u).filter (Visit D u n h)).card ∧
    (Visit D u n h l ∨ Visit D u n h t) ∧
    (Visit D u n h l ∨ Visit D u n h y)

variable (g : Geometry G)
include sphere g

theorem Few.leave (c : Cycle D u d) (few : Few D u (d 0) f)
    (start : Model D u p (d 0) f) (x : Offered D u (d 0) f d w)
    {a b : Ink} {i r j l t u' s : I} (test : trapExit w a i r j l t u' b s)
    (ne : j ≠ 0) (jl : j ≠ l) (jt : j ≠ t) :
    Exit D u (d 0) f (d j) (d l) (d t) (d u') := by
  obtain ⟨v,h,rfl⟩ := x
  have eq := Few.isolate sphere g c few h test
  obtain ⟨nz,z,old,_,_,atJ,off,second⟩ := test
  rw [← eq] at atJ off second
  obtain ⟨e,k,first,last,same⟩ := shift_marks sphere g c h.proper
    (Vertex.flip_proper h.proper) nz (fun x => flip_bits x) z old atJ off
  have hand := Few.retain sphere g c few start.opened ne h first last nz same
  obtain ⟨_,m,path⟩ := decode sphere g start (Here.arrive sphere h first)
  have link := Model.common sphere m first (a := a) nz rfl
  have go : Relay D u (d 0) f (d j) k :=
    ⟨_,_,start,last,(path.trans link).tail ⟨a,nz,_,rfl⟩⟩
  have y : Here D u (d j) k _ := ⟨_,_,last,.refl⟩
  obtain ⟨q,v,qh,⟨x,cases⟩,vh,more⟩ := Here.twiceAt sphere g c y second
  have out : Offered D u (d j) k d (word D d q) := ⟨q,qh,rfl⟩
  have step : Visit D u (d j) k (d l) ∨ Visit D u (d j) k (d u') :=
    more.imp (Here.visit sphere g c vh) (Here.visit sphere g c vh)
  refine ⟨k,hand,last.opened,go,?_⟩
  rcases cases with a|b
  · exact ⟨four_of_pair sphere g c out jl x a,.inl (Here.visit sphere g c qh a),step⟩
  exact ⟨four_of_pair sphere g c out jt x b,.inr (Here.visit sphere g c qh b),step⟩

theorem Few.exits (c : Cycle D u d) (few : Few D u (d 0) f)
    (o : Opened G (d 0).fst (d 0).snd f) :
    Exit D u (d 0) f (d 6) (d 2) (d 3) (d 4) ∧
    Exit D u (d 0) f (d 1) (d 5) (d 4) (d 3) := by
  obtain ⟨p,h⟩ := integrate D sphere g o
  have start : Model D u p (d 0) f := ⟨c.mem _,o,p,h,fun _ _ => rfl⟩
  obtain ⟨x,y,_⟩ := Few.three sphere g c few start rfl
  exact ⟨Few.leave sphere g c few start x backwards (by decide) (by decide) (by decide),
    Few.leave sphere g c few start y forwards (by decide) (by decide) (by decide)⟩

end Cycle


end
end FourColor.Augment.Local.Port.Dual
