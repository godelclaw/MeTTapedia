import MettapediaFourColor.LocalPortFloodSewnTurns566665

/-!
# Keep the common seam fixed when reversing a ring
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


variable {k : ℕ} [NeZero k] {L M : Layout 1 k} {A B : Set (Fin k)}

def SeamFlip (L M : Layout 1 k) := ∀ i j, L.Joined i j → M.Joined (5-i) (-j)

theorem SeamFlip.ready (s : SeamFlip L M) {w : Word k}
    (r : M.Ready (fun i => w (-i))) : L.Ready w := by
  obtain ⟨a,x,f⟩ := r
  refine ⟨a,fun i => x (5-i),fun i => ⟨(f _).1,?_,?_⟩⟩
  · have adj := (f (5-(i+1))).2.1
    rw [show (5 : Index 1)-(i+1)+1 = 5-i by abel] at adj
    exact adj.symm
  intro t
  obtain ⟨u,h⟩ := s i _ ⟨t,rfl⟩
  simpa only [h,neg_neg] using (f (5-i)).2.2 u

theorem SeamFlip.route (s : SeamFlip L M) {w : Word k}
    (r : Reaches M.Ready (fun i => w (-i))) : Reaches L.Ready w := by
  intro V _ G z cuts p use agree
  obtain ⟨q,m,e⟩ := r (PlanarCuts.reverse_divides cuts) p use
    (congrArg (fun l : Word k => fun i => l (-i)) agree)
  exact ⟨q,m,s.ready (w := q ∘ z) e⟩

theorem SeamFlip.strategy (s : SeamFlip L M)
    (marks : ∀ i, -i ∈ B ↔ i ∈ A) (play : M.Strategy A) : L.Strategy B := by
  intro w ok a tie
  apply s.route
  have prop : Proper (fun i => w (-i)) := by
    intro i
    change w (-i) ≠ w (-(i+1))
    have adj := ok (-(i+1))
    rw [neg_add,add_assoc,neg_add_cancel,add_zero] at adj
    rw [neg_add]
    exact adj.symm
  intro W _ H z dv
  exact play _ prop a (fun i => (tie _).trans (marks i)) dv

def otherName (w : Word k) : Word k :=
  relabel (w 0) (w (-1)) (w (-2)) ∘ (fun i => w (-i))

abbrev EitherName (L : Layout 1 k) (w : Word k) (fills words : List ℕ) :=
  Partition.Options L w fills words ∨ Partition.Options L (otherName w) fills words

theorem SeamFlip.names (s : SeamFlip L L) {w : Word k} {fills words : List ℕ}
    (test : EitherName L w fills words) (done : Covers L words) : Reaches L.Ready w := by
  rcases test with a|a
  · exact Partition.options _ a done
  apply s.route
  intro V _ G z cuts p use agree
  have step := naming use (w 0) (w (-1)) (w (-2))
  obtain ⟨q,m,h⟩ := Partition.options _ a done cuts _ (Vertex.route_proper use step)
    (congrArg (relabel (w 0) (w (-1)) (w (-2)) ∘ ·) agree)
  exact ⟨q,step.trans m,h⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
