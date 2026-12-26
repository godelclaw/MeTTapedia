import MettapediaFourColor.LocalPortSixSlice
import MettapediaFourColor.LocalPortBarrierWindow

/-!
# An exposed pair with no remote odd circuit

A colour used on exactly four spokes pairs every vertex except
the other two bases. Both the pairing and its parity certificate
come from one and the same field.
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

structure Clean (G M : SimpleGraph V) (w : Fin 6 ↪ V) (i j : Fin 6) : Prop
    extends OutsidePair G M {w i,w j} where
  free : ∀ t, ¬ M.Adj (w t) (w (t+1))
  clear : ¬Remote (G \ M) w

namespace Cycle

variable (c : Cycle D u d)

def bases (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
    (g : Geometry G) (c : Cycle D u d) : Fin 6 ↪ V :=
  ⟨fun i => (d i).snd,fun i j h => c.inj (inject_end sphere g (c.mem i) (c.mem j) h)⟩

include c in
theorem sides (k : Fin 6) : (d (k+1)).fst = (d k).snd := by
  rw [← c.next]
  exact (ends (d k)).1

include sphere g c

theorem clear_slice {a b : Ink} (nb : b ≠ 0) (diff : a ≠ b)
    (onrim : left D m = u) (s : Opened G m.fst m.snd f) :
    ¬Remote (G \ slice D u f a) (bases sphere g c) := by
  rintro ⟨x,odd,avoid⟩
  apply odd
  apply (weight_even _ _).mpr
  have paired := weight_pair (slice_pair sphere g onrim s b) ((G \ slice D u f a).Reachable x) (by
    intro y h
    have off : ¬present D u y := by
      rintro ⟨e,r,rfl⟩
      obtain ⟨l,rfl⟩ := c.onto e ((on_rim _).mpr r)
      exact avoid l h
    obtain ⟨z,e⟩ := slice_meet g onrim s nb off
    refine ⟨z,e,h.trans (Adj.reachable ⟨e.1,fun t => ?_⟩)⟩
    exact diff (t.2.2.symm.trans e.2.2))
  unfold Local.weight at paired
  convert paired using 2
  ext i
  simp only [Finset.mem_filter]

theorem slice_outside {a : Ink} (na : a ≠ 0) (onrim : left D m = u)
    (s : Opened G m.fst m.snd f)
    (use : ∀ l, f (spoke D (d l)).edge = a ↔ ¬ (l = i ∨ l = j)) :
    OutsidePair G (slice D u f a) {(d i).snd,(d j).snd} := by
  have test (l : Fin 6) (y : V) (e : (slice D u f a).Adj (d l).snd y) :
      ¬ (l = i ∨ l = j) := by
    obtain rfl := only_spoke sphere g (c.mem l) e.1 e.2.1
    exact (use l).mp e.2.2
  refine ⟨slice_pair sphere g onrim s a,?_,?_⟩
  · intro x y e h
    rcases (show x = (d i).snd ∨ x = (d j).snd by simpa using h) with rfl|rfl
    · exact test i y e (.inl rfl)
    exact test j y e (.inr rfl)
  intro x ne
  by_cases on : present D u x
  · obtain ⟨e,r,rfl⟩ := on
    obtain ⟨l,rfl⟩ := c.onto e ((on_rim _).mpr r)
    have h : ¬(l = i ∨ l = j) := by
      rintro (rfl | rfl) <;> simp at ne
    exact ⟨_,(spoke D (d l)).adj,spoke_off sphere g (c.mem l),(use l).mpr h⟩
  exact slice_meet g onrim s na on

theorem clean (onrim : left D m = u) (s : Opened G m.fst m.snd f)
    (sp : TwoSpokes D d f i j) :
    ∃ M, Clean G M (bases sphere g c) i j ∧
      ∃ a : Ink, a ≠ 0 ∧ M = slice D u f a := by
  obtain ⟨a,b,na,nb,diff,t⟩ := sp
  have use (l) : f (spoke D (d l)).edge = a ↔ ¬(l = i ∨ l = j) := by
    rw [t]
    split <;> simp_all [diff.symm]
  refine ⟨_,⟨slice_outside sphere g c na onrim s use,?_,clear_slice sphere g c nb diff onrim s⟩,
    a,na,rfl⟩
  intro t e
  apply e.2.1
  refine ⟨d (t+1),?_,c.mem _⟩
  change s((d (t+1)).fst,(d (t+1)).snd) = s((d t).snd,(d (t+1)).snd)
  rw [sides c]
end Cycle

end
end FourColor.Augment.Local.Port.Dual
