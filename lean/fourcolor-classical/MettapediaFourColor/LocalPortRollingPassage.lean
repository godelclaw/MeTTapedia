import MettapediaFourColor.LocalPortRollingCouple
import MettapediaFourColor.LocalPortHeptagonSpokes
import MettapediaFourColor.LocalPortOppositeRoute

/-!
# Returning opening counts through fans of two and four exits
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

namespace Passage
open Triple (Blocked dart rate Lead)
variable {W : Type} {G : SimpleGraph W} {R : Data G} [G.LocallyFinite]
  {P : (W → Ink) → Prop} {S : W → Prop} {e a : G.Dart} {n : ℕ}

def Disks (R : Data G) : Prop :=
  ∀ {h} {z : Fin 7 → W}, RimAt R h z → Divides (erase G (· = h)) z

/-- An incoming dart of a strip and the edge at its forward exit.
The number of hexagons is the number of moves plus three. -/
inductive Strip (G : SimpleGraph W) [G.LocallyFinite] (S : W → Prop) :
    G.Dart → G.Dart → ℕ → Prop
  | along {x y i j k h a b c : W} {n : ℕ} (m : Current.Mouth G S x y a b c)
      (ray : Current.Ray G S a b c n i j k) (long : 4 ≤ n) (exit : Turn G i j k h) :
      Strip G S (dart m.right.ab) (dart exit.cd) (n + 3)

/-- Every branch ends at a marked dart. The cost is a rational upper
bound relative to a maximum over those darts. Each occurrence of the
same leaf contributes separately. The Boolean flag controls whether
the strip transition is available. -/
inductive Tree (R : Data G) (S : W → Prop) (A : Finset G.Dart) (strips : Bool) :
    G.Dart → ℚ → Prop
  | leaf {e : G.Dart} (mark : e ∈ A) : Tree R S A strips e 1
  | via {e a : G.Dart} {i : ℚ} (link : Lead R S e a)
      (rest : Tree R S A strips a i) : Tree R S A strips e i
  | six {h : W} {r : Fin 6 → W} {i j : ℚ} (rim : RimAt R h r) (sh : S h)
      (left : Tree R S A strips (dart (rim.spoke 3)) i)
      (right : Tree R S A strips (dart (rim.spoke 4)) j) :
      Tree R S A strips (dart (rim.spoke 0)) (i + j)
  | pair {h x y z : W} {i j : ℚ} (sh : S h) (six : G.degree h = 6)
      (hx : G.Adj h x) (hy : G.Adj h y) (hz : G.Adj h z) (ne : y ≠ z)
      (left : Tree R S A strips (dart hy) i) (right : Tree R S A strips (dart hz) j) :
      Tree R S A strips (dart hx) (toll G y z * (i + j))
  | seven {h : W} {r : Fin 7 → W} {i j k l : ℚ} (rim : RimAt R h r) (sh : S h)
      (first : Tree R S A strips (dart (rim.spoke 2)) i)
      (second : Tree R S A strips (dart (rim.spoke 3)) j)
      (third : Tree R S A strips (dart (rim.spoke 4)) k)
      (last : Tree R S A strips (dart (rim.spoke 5)) l) :
      Tree R S A strips (dart (rim.spoke 0)) (i + j + k + l)
  | fork {e a b : G.Dart} {i j : ℚ} (link : Triple.Fork R S e a b)
      (left : Tree R S A strips a i) (right : Tree R S A strips b j) :
      Tree R S A strips e ((i + j) / 3)
  | send {e a : G.Dart} {i : ℚ} (link : Moment.Opposite.Send R S e a)
      (rest : Tree R S A strips a i) : Tree R S A strips e (4 * i / 9)
  | bend {e a : G.Dart} {i : ℚ} (link : Moment.Opposite.Step R S e a)
      (rest : Tree R S A strips a i) : Tree R S A strips e (4 * i / 5)
  | stretch {e a : G.Dart} {i : ℚ} {n : ℕ} (on : strips = true) (link : Strip G S e a n)
      (rest : Tree R S A strips a i) : Tree R S A strips e ((52 / 59)^n * i)

variable {A : Finset G.Dart} {b : Bool} {i : ℚ}

theorem Tree.flip (h : Tree R S A b e i) : Tree R S A b e.symm i :=
  .via (.flip _) h

theorem Strip.count [Fintype W] [DecidableEq W] (path : Strip G S e a n)
    (pass : Current.Passed) (plane : Plane R) (blocked : Blocked R S P) :
    59^n * rate P e ≤ 52^n * rate P a := by
  cases path with
  | @along x y i j k h a b c n m ray long exit =>
    have fail : Failure (erase G S) G P := ⟨blocked.stable,blocked.no⟩
    have r := Current.individual pass blocked.atlas.geo plane fail m ray long exit
    rw [symmetric P G a y] at r
    exact r

end Passage

end
end FourColor.Augment.Local.Port.Dual.Rolling
