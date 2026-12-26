import MettapediaFourColor.LocalPortSixClass

/-!
# Four reachable fields on the same hexagon

Each of the four witnesses has a full colouring away from its own
marked edge. A tour transports the original field there. The exceptional
two spokes and the other four have different uniform colours.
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
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)
open Moment.Six (PairAt)

def TwoSpokes (D : Data G) (d : Fin 6 → G.Dart) (f : Sym2 V → Ink) (i j : Fin 6) :=
  ∃ a b : Ink, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
    ∀ k, f (spoke D (d k)).edge = if k = i ∨ k = j then b else a

namespace Cycle

variable (c : Cycle D u d)
include sphere g c

theorem spokes (m : Model D u p (d i) f) (k : Fin 6) :
    f (spoke D (d k)).edge = Moment.Six.change (word D d p) k := by
  obtain ⟨r,h,e⟩ := m.read
  have off : (spoke D (d k)).edge ≠ (d i).edge :=
    fun t => spoke_off sphere g (c.mem k) ⟨d i,t.symm,c.mem i⟩
  rw [← h.edge off]
  change r (left D (spoke D (d k))) + r (outer D (spoke D (d k))) = _
  rw [beside,behind sphere g,c.next,← e _ (outside sphere (c.mem k)),
    ← e _ (outside sphere (c.mem (k+1))),add_comm]
  rfl

theorem pair_field (s : Model D u p (d i) f) {a b : Fin 6}
    (pat : PairAt (word D d p) a b) : TwoSpokes D d f a b := by
  obtain ⟨t,off⟩ := (show ∀ x y : Fin 6, ∃ t, ¬ (t = x ∨ t = y) by decide) a b
  have nz (l : Fin 6) : f (spoke D (d l)).edge ≠ 0 := by
    intro z
    have e := (s.opened.zero _ _ (spoke D (d l)).adj).mp z
    exact spoke_off sphere g (c.mem l) ⟨d i,e.symm,c.mem i⟩
  have eq (x y) : f (spoke D (d x)).edge = f (spoke D (d y)).edge ↔
      ((x = a ∨ x = b) ↔ (y = a ∨ y = b)) := by
    rw [spokes sphere g c s,spokes sphere g c s,pat]
  refine ⟨_,_,nz t,nz a,fun h => off ((eq _ _).mp h |>.mpr (.inl rfl)),fun k => ?_⟩
  split
  · exact (eq k a).mpr (iff_of_true (by assumption) (.inl rfl))
  · exact (eq k t).mpr (iff_of_false (by assumption) off)

theorem fields (short : (rim D u).card ≤ 6) (s : Model D u p m f) :
    Escape D u m f ∨
    ∃ k, ∀ i j, ∃ t h, Tour D u (m,f) (d t,h) ∧ Single G (d t).fst (d t).snd h ∧
      TwoSpokes D d h (Moment.Six.left k i) (Moment.Six.right k j) := by
  have side := side sphere c g
  rcases Moment.Six.routes (divide sphere c g) s.proper side with ⟨q,path,win⟩ | ⟨k,pick⟩
  · obtain ⟨a,no⟩ := not_forall.mp win
    exact .inl ((escape_iff sphere g short s).mpr
      ⟨q,path,(absent c).mpr ⟨a,fun i e => no ⟨i,e.symm⟩⟩⟩)
  refine .inr ⟨k,fun i j => ?_⟩
  obtain ⟨q,path,all,pat⟩ := pick i j
  have ok := Vertex.route_proper s.proper path
  obtain ⟨l,h⟩ := Moment.Six.lone (fun i => ok (side i)) all
  obtain ⟨r,single,last,_⟩ := mark_at sphere g c ok (i := l) rfl h
  exact ⟨l,r,follow sphere g short s last path,single,pair_field sphere g c last pat⟩

end Cycle

end
end FourColor.Augment.Local.Port.Dual
