import MettapediaFourColor.StraightPivotDecision
import MettapediaFourColor.LocalPortVirtual
import MettapediaFourColor.LocalPortReverse

/-!
# Reading the two sides of the heptagonal opening
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {H : SimpleGraph V} {p q : V → Ink} {d : Ink}

namespace Window
variable {s : Window H}

open Dual

/-- Starting at b makes reflection send position i to −i. -/
def rim (s : Window H) : Fin 7 → V := ![s.b,s.k,s.v,s.z,s.w,s.u,s.j]
def Disk (s : Window H) := PlanarCuts H s.rim

theorem Disk.reverse (disk : s.Disk) : s.mirror.Disk := by
  have eq : s.mirror.rim = fun i => s.rim (-i) := by
    funext i
    fin_cases i <;> rfl
  unfold Disk
  rw [eq]
  exact PlanarCuts.reverse disk

/-- Two paths on alternating terminals must meet. In particular
the other path is impossible if its start is in the other pair. -/
theorem stop (disk : s.Disk) (ok : Vertex.Proper H p) (nz : d ≠ 0)
    (i j k l : Fin 7) (ord : PlanarCuts.Ordered i j k l)
    (first : (Vertex.chains H p d).Reachable (s.rim i) (s.rim k))
    (distinct : p (s.rim i) ≠ p (s.rim j)) (other : d ≠ p (s.rim i) + p (s.rim j)) :
    ¬ (Vertex.chains H p d).Reachable (s.rim j) (s.rim l) :=
  fun second => separated distinct other (PlanarCuts.ordered_join disk ok nz ord first second)

theorem apart_of_back (disk : s.Disk) (ok : Vertex.Proper H p)
    (e : s.Paired p) (a : s.Aligned p) (back : s.Back p) : s.Apart p := by
  have uv := (ok s.vz).symm
  have bz := a.1
  intro h
  refine stop disk ok ((ink_zero _ _).not.mpr (ok s.wu).symm) 0 2 3 5
    (by unfold PlanarCuts.Ordered; decide +kernel) back ?_ ?_ h.symm
  · change p s.b ≠ p s.v
    rwa [bz]
  change p s.u + p s.w ≠ p s.b + p s.v
  rw [bz,←e.1,add_comm (p s.z)]
  exact fun h => ok s.zw (add_left_cancel h.symm)

end Window

end
end FourColor.Augment.Local.Straight
