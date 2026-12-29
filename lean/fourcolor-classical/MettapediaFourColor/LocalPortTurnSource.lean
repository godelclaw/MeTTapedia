import MettapediaFourColor.LocalPortTurnBasin
import MettapediaFourColor.LocalPortTriplePathways

/-!
# Supplying a single opening from geometry

A vertex qualifies when its region omits fewer than six fives. First
colour the complement. Then take *any* proper field there and choose
one field of minimum vacancy count under whole component exchanges.
All remaining vacancies can move to the designated vertex, so at most
one survives. At a five any chosen incident edge can then be exposed.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable [Fintype W] [G.LocallyFinite] [DecidableEq W]

def Ready (R : Data G) (y : W) := (remote G (basin R y)).card < 6

theorem reached (a : (Finset.univ.filter
    (fun x => G.degree x = 5 ∧ ¬ Drawn R y x)).card < 6) : Ready R y := by
  refine lt_of_le_of_lt (Finset.card_le_card ?_) a
  intro i m
  obtain ⟨all,n,f,_⟩ := Finset.mem_filter.mp m
  exact Finset.mem_filter.mpr ⟨all,f,fun v => n (Drawn.mem v)⟩

theorem Ready.exterior (e : Ready R y) (geo : WheelGeometricDomain.Data R)
    (c : G.Preconnected) (balance : Euler G) : Peel G (basin R y) :=
  peel geo c balance (together R y) ⟨y,Drawn.start.mem⟩ e

variable (d : Triple.Atlas R) (cut : SevenCuts R) (stars : StarCuts d.geo)
include d cut stars

omit [DecidableEq W] in
theorem deliver (y : W) (p : W → Ink) (ok : Vertex.Proper (erase G (· ∈ basin R y)) p) :
    Arrives G (basin R y) p y := by
  classical
  obtain ⟨u,sub,q,m⟩ := direct_to (a := {y})
    (fun i mi => (in_basin.mp mi).direct d cut stars) ok
  exact ⟨q,m.reach,reopen sub m.ok⟩

omit [DecidableEq W] in
theorem aim_spoke (deg : G.degree y = 5) (e : G.Adj h y)
    (ok : Vertex.Proper (erase G (· ∈ basin R y)) p) :
    Finishes G (basin R y) p ∨ Available G (basin R y) p h y := by
  classical
  by_cases f : Finishes G (basin R y) p
  · exact .inl f
  obtain ⟨q,r,g⟩ := deliver d cut stars y p ok
  obtain ⟨u,w,z⟩ := (openings_at d Drawn.start.mem r g f).1 deg h e.symm
  exact .inr ⟨u,w,z.1.symm,fun _ _ i j => (z.2 i j).symm⟩

variable (c : G.Preconnected) (balance : Euler G)
include c balance

theorem Ready.remove (m : Ready R y) :
    ∃ p, Vertex.Proper (erase G (· = y)) p := by
  obtain ⟨p,h⟩ := (m.exterior d.geo c balance).field
  obtain ⟨q,_,u⟩ := deliver d cut stars y p h
  exact ⟨q,fun _ _ e => u ⟨by simpa using e.1,by simpa using e.2.1,e.2.2⟩⟩

theorem Ready.source (m : Ready R y) (deg : G.degree y = 5) (e : G.Adj h y) :
    (∃ p, Vertex.Proper G p) ∨ ∃ p, Defect G h y p := by
  obtain ⟨p,b⟩ := (m.exterior d.geo c balance).field
  rcases aim_spoke d cut stars deg e b with ⟨q,_,good⟩ | ⟨q,_,bad⟩
  · exact .inl ⟨q,good⟩
  exact .inr ⟨q,bad⟩

theorem Ready.returns (m : Ready R y) (deg : G.degree y = 5)
    {A : Finset G.Dart} {S : W → Prop} (net : Triple.Returns R S A)
    (e : G.Adj h y) (src : Triple.dart e ∈ A) : ∃ q, Vertex.Proper G q := by
  rcases m.source d cut stars c balance deg e with f|⟨q,w⟩
  · exact f
  obtain ⟨r,_,z⟩ := net.colour d src w
  exact ⟨r,z⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature
