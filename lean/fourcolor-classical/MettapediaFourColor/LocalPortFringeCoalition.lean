import MettapediaFourColor.LocalPortFringeHoles

/-!
# Joint vacancy transfer toward several targets
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Fringe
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

open FourColor.Augment.Local.Port.Height.Flood (Fives)

variable [Fintype W] [G.LocallyFinite] [DecidableEq W] (geo : WheelGeometricDomain.Data R)

/-- Two distinct reached regions can cooperate to add a six, and three
can cooperate to add a seven. Their future destinations may differ. -/
inductive Reached (R : Data G) [G.LocallyFinite] (a : Finset W) : W → Prop
  | start {x : W} : x ∈ a → Reached R a x
  | five {x v : W} : G.degree x = 5 → G.Adj x v → Reached R a v → Reached R a x
  | six {x v w : W} : G.degree x = 6 → G.Adj x v → G.Adj x w → v ≠ w →
      Reached R a v → Reached R a w → Reached R a x
  | seven {x : W} {r : Fin 7 → W} {i j : Fin 7} : RimAt R x r → Packs.Heptagon.Spread i j →
      Reached R a (r 0) → Reached R a (r i) → Reached R a (r j) → Reached R a x
  | petal {x v : W} : G.degree v = 5 → (∀ i, G.Adj v i → G.degree i = 5 ∨ G.degree i = 6) →
      G.Adj v x → Reached R a v → Reached R a x

def arena (R : Data G) (a : Finset W) :=
  Finset.univ.filter (Reached R a)

omit [DecidableEq W] in
@[simp] theorem in_arena : x ∈ arena R t ↔ Reached R t x :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

omit [DecidableEq W] in
theorem Reached.mem (h : Reached R t x) : x ∈ arena R t := in_arena.mpr h

theorem Reached.direct (l : Reached R t x) (d : Triple.Atlas R)
    (cuts : SevenCuts R) (stars : StarCuts d.geo) : Directs G (arena R t) t x := by
  induction l with
  | start m => exact .here m
  | @five x v deg e h f =>
    have m : Pull G (arena R t) {v} x :=
      .five deg e h.mem (.root (Finset.mem_singleton_self _))
    exact (m.direct d).bind fun i mi => (Finset.mem_singleton.mp mi).symm ▸ f
  | @six x v w deg e g n h k f j =>
    have m : Pull G (arena R t) {v,w} x :=
      .six deg e g n h.mem k.mem (.root (by simp)) (.root (by simp))
    refine (m.direct d).bind ?_
    intro i mi
    simp only [Finset.mem_insert,Finset.mem_singleton] at mi
    rcases mi with rfl|rfl
    exacts [f,j]
  | seven o b h k l f i j =>
    refine .seven d cuts o b ?_
    rintro u (rfl|rfl|rfl)
    exacts [⟨h.mem,f⟩,⟨k.mem,i⟩,⟨l.mem,j⟩]
  | @petal x v deg low e h f =>
    have b : FiveStar G (arena R t) v :=
      ⟨h.mem,deg,fun _ a => ⟨(Reached.petal deg low a h).mem,low _ a⟩⟩
    have m : Guide G (arena R t) {v} x :=
      .star b e (.path (.root (Finset.mem_singleton_self _)))
    exact (m.direct d stars).bind fun i mi => (Finset.mem_singleton.mp mi).symm ▸ f

omit [DecidableEq W] in
theorem coalition (d : Triple.Atlas R) (cuts : SevenCuts R) (stars : StarCuts d.geo)
    (ok : Vertex.Proper (erase G (· ∈ arena R t)) p) :
    ∃ q, Vertex.Route (erase G (· ∈ arena R t)) p q ∧ Vertex.Proper (erase G (· ∈ t)) q := by
  classical
  obtain ⟨u,sub,q,m⟩ := direct_to (a := t)
    (fun i mi => (in_arena.mp mi).direct d cuts stars) ok
  exact ⟨q,m.reach,reopen sub m.ok⟩

omit [DecidableEq W] in
theorem target (d : Triple.Atlas R) (cuts : SevenCuts R) (stars : StarCuts d.geo)
    (disks : Windows R) (c : G.Preconnected) (balance : Euler G)
    (few : (tax G (arena R t)).card < 12) : ∃ q, Vertex.Proper (erase G (· ∈ t)) q := by
  obtain ⟨p,h⟩ := holes d.geo disks c balance few
  obtain ⟨q,_,k⟩ := coalition d cuts stars h
  exact ⟨q,k⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Fringe
