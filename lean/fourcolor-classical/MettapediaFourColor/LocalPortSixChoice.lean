import MettapediaFourColor.LocalPortSixJoin

/-!
# The alternative on every six-sided face

The four exposed pairs all come from tours of the same starting
field. Outside those four choices we may also test any other pair.
No adjacent pair can remain clean if there is no improvement.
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

open Moment.Phase.Region.Splice Moment.Phase.Region.Splice.Barrier
variable {M N : SimpleGraph V} {w : Fin 6 ↪ V} {r : V → F2} {W : Finset V}

namespace Cycle

variable (c : Cycle D u d)

def Offers (w : Fin 6 ↪ V) (D : Data G) (u : Face D) (d : Fin 6 → G.Dart)
    (m : G.Dart) (f : Sym2 V → Ink) (i j : Fin 6) : Prop :=
  ∃ (t : Fin 6) (h : Sym2 V → Ink) (a : Ink),
    Tour D u (m,f) (d t,h) ∧ Single G (d t).fst (d t).snd h ∧ TwoSpokes D d h i j ∧
    a ≠ 0 ∧ Clean G (slice D u h a) w i j

include sphere g c

theorem boundary (t : Fin 6) :
    G.Adj (bases sphere g c t) (bases sphere g c (t + 1)) := by
  change G.Adj (d t).snd (d (t + 1)).snd
  rw [← sides c t]
  exact (d (t + 1)).adj

theorem offer_pairs (size : (rim D u).card = 6) (onrim : left D m = u)
    (start : Single G m.fst m.snd f) :
    TaitColorable G ∨ ∃ k, ∀ i j,
      Offers (bases sphere g c) D u d m f (Moment.Six.left k i) (Moment.Six.right k j) := by
  obtain ⟨p,h⟩ := integrate D sphere g (Port.entry start)
  have s : Model D u p m f := ⟨onrim,Port.entry start,p,h,fun _ _ => rfl⟩
  rcases fields sphere g c size.le s with done|⟨k,each⟩
  · exact .inl (done.colour sphere g s)
  refine .inr ⟨k,fun i j => ?_⟩
  obtain ⟨t,z,path,one,two⟩ := each i j
  obtain ⟨_,ok,a,na,rfl⟩ := clean sphere g c (c.mem t) (Port.entry one) two
  exact ⟨t,z,a,path,one,two,na,ok⟩

theorem test (size : (rim D u).card = 6) (state : Narrow G r W)
    (no : ¬∃ r', Better G r r') :
    (∀ i M, ¬Clean G M (bases sphere g c) i (i + 1)) ∧
    ∀ (m : G.Dart) (f : Sym2 V → Ink), left D m = u → Single G m.fst m.snd f →
      ∃ k, ∀ i j, Offers (bases sphere g c) D u d m f
        (Moment.Six.left k i) (Moment.Six.right k j) := by
  refine ⟨fun _ _ a => no (a.gain g (boundary sphere g c) state),?_⟩
  intro m f h s
  exact (offer_pairs sphere g c size h s).resolve_left (fun t => no (gain_of_tait g state t))

end Cycle

include sphere g in
theorem six_alternative (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (state : Narrow G r W) :
    (∃ r', Better G r r') ∨ NoSix D ∨
      ∃ w : Fin 6 ↪ V, (∀ t, G.Adj (w t) (w (t + 1))) ∧
      (∀ i M, ¬Clean G M w i (i + 1)) ∧
      ∃ k, ∀ i j, ∃ M, Clean G M w (Moment.Six.left k i) (Moment.Six.right k j) := by
  by_cases win : ∃ r', Better G r r'
  · exact .inl win
  by_cases none : NoSix D
  · exact .inr (.inl none)
  unfold NoSix at none
  push Not at none
  obtain ⟨v,len⟩ := none
  obtain ⟨e,rfl⟩ := exists_dartOrbitFace_eq D.toRotationSystem v
  have size : (rim D (left D e)).card = 6 := len
  obtain ⟨d,c,_⟩ := index (m := e) rfl size
  obtain ⟨f,s⟩ := all _ _ e.adj
  obtain ⟨apart,t⟩ := Cycle.test sphere g c size state win
  obtain ⟨k,cells⟩ := t e f rfl s
  refine .inr (.inr ⟨_,Cycle.boundary sphere g c,apart,k,fun i j => ?_⟩)
  obtain ⟨_,_,_,_,_,_,_,clean⟩ := cells i j
  exact ⟨_,clean⟩

end
end FourColor.Augment.Local.Port.Dual
