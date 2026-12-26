import MettapediaFourColor.LocalPortSixMixed

/-!
# A shared exterior pairing rules out a mixed obstruction

The retained pairing must avoid every edge of the resulting matching.
It may use edges discarded by the exchange. A single such pairing
makes every remaining remote circuit even at once.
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
open Moment.Phase.Region.Splice Moment.Phase.Region.Splice.Barrier
variable {V : Type} [Fintype V] [DecidableEq V] {G M N Q : SimpleGraph V}
  {w : Fin 6 ↪ V} {i j k l : Fin 6} {r : V → F2} {W : Finset V}

namespace Clean

theorem paired {B : SimpleGraph V} (s : OutsidePair G B (rimSet w))
    (avoid : ∀ ⦃x y⦄, B.Adj x y → ¬Q.Adj x y) : ¬Remote (G \ Q) w := by
  rintro ⟨x,odd,miss⟩
  apply odd
  apply (weight_even _ _).mpr
  have ok := weight_pair s.toPairingChange ((G \ Q).Reachable x) (by
    intro i p
    have e : i ∉ rimSet w := by
      intro h
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h
      exact miss t p
    obtain ⟨j,f⟩ := s.meet i e
    exact ⟨j,f,p.trans (Adj.reachable ⟨s.sub f,avoid f⟩)⟩)
  unfold Local.weight at ok
  convert ok using 2
  ext i
  simp only [Finset.mem_filter]

omit [Fintype V] [DecidableEq V] in
theorem avoids_move {B : SimpleGraph V}
    (one : ∀ ⦃x y⦄, B.Adj x y → ¬M.Adj x y)
    (two : ∀ ⦃x y⦄, B.Adj x y → ¬N.Adj x y) (s : V) :
    ∀ ⦃x y⦄, B.Adj x y → ¬(togglePath M N s).Adj x y := by
  intro x y e f
  rw [togglePath,(Bridge.component M N s).incidence] at f
  split at f
  · exact two e f
  exact one e f

variable [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem ring_colour (g : Geometry G) (a : Around G Q w)
    (safe : ¬ Remote (G \ Q) w) : TaitColorable G := by
  obtain ⟨m,_,b,h⟩ := (a.clear g 0).mpr safe
  exact duet_finish g m b h

theorem end_colour (g : Geometry G) (side : ∀ t, G.Adj (w t) (w (t + 1)))
    (f : EndSet G Q w) (free : ∀ t, ¬Q.Adj (w t) (w (t + 1)))
    (safe : ¬ Remote (G \ Q) w) : TaitColorable G := by
  rcases f with done|⟨t,one⟩
  · exact ring_colour g ⟨⟨done.toPairingChange,fun x => done.meet x (by simp)⟩,
      connect (i := 0) (fun u _ => ⟨side u,free u⟩)⟩ safe
  have c : Clean G Q w t (t + 1) := ⟨one,free,safe⟩
  refine ring_colour g ⟨c.full (side t),connect (i := t) ?_⟩ (c.safe (side t))
  intro u ne
  refine ⟨side u,?_⟩
  rintro (p|⟨e,_⟩|⟨e,h⟩)
  · exact free u p
  · exact ne (w.injective e)
  exact (show ∀ x y : Fin 6, x = y + 1 → x + 1 ≠ y by decide)
    u t (w.injective e) (w.injective h)

theorem fork_colour (g : Geometry G) (side : ∀ t, G.Adj (w t) (w (t + 1)))
    (a : Clean G M w i (j + 1)) (b : Clean G N w j (j + 2))
    (off : i ≠ j ∧ i ≠ j + 1 ∧ i ≠ j + 2) :
    TaitColorable G ∨ Mixed G M N w (w i) := by
  have h := fork a b off
  by_cases bad : Remote (G \ togglePath M N (w i)) w
  · exact .inr (mixed a b h.pairs bad)
  exact .inl (end_colour g side h (free_move a b _) bad)

theorem shared {B : SimpleGraph V} (g : Geometry G) (side : ∀ t, G.Adj (w t) (w (t + 1)))
    (a : Clean G M w i (j + 1)) (b : Clean G N w j (j + 2))
    (off : i ≠ j ∧ i ≠ j + 1 ∧ i ≠ j + 2)
    (s : OutsidePair G B (rimSet w))
    (one : ∀ ⦃x y⦄, B.Adj x y → ¬M.Adj x y)
    (two : ∀ ⦃x y⦄, B.Adj x y → ¬N.Adj x y) : TaitColorable G :=
  end_colour g side (fork a b off) (free_move a b _) (paired s (avoids_move one two _))

end Clean

end
end FourColor.Augment.Local.Port.Dual
