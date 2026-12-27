import Mettapedia.Combinatorics.WitnessRigidity.DistinctGraphNeighbours
import Mettapedia.Combinatorics.WitnessRigidity.DistinctGraphUnion

/-!
# Separation on an entire cycle component
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DistinctGraph
open Finset DynamicCover Profile MenuForce ForestCut CycleLists
open scoped Classical

variable {V : Type*} {E F : V → V → Prop} {s t : Finset V}
variable {u v w : V} {x y z : V → Colour}
variable {l p q : List V}

variable (thin : Thin E s) (sym : Std.Symm E) (nd : l.Nodup)
  (long : 3 ≤ l.length) (h : Closed E l) (sub : l.toFinset ⊆ s)
include thin sym nd long h sub

theorem Thin.row_iff (x y : V → Colour) :
    Test E l.toFinset x y ↔ RingRow x y l := by
  rw [row]
  constructor
  · intro test
    exact ⟨test.2,h.map fun i hi j hj => test.1 _ (by simpa) _ (by simpa)⟩
  rintro ⟨avoid,d⟩
  refine ⟨?_,avoid⟩
  intro i hi j hj e
  exact (thin.control sym nd long h d sub i hi j (sub hj) e).2.elim id Ne.symm

theorem Thin.component (ev : l.length % 2 = 0) : Exact E l.toFinset := by
  constructor
  · intro x
    obtain ⟨y,hy⟩ := CycleLists.nonempty x nd ev
    exact ⟨y,(thin.row_iff sym nd long h sub x y).mpr hy⟩
  intro x z same v hv
  obtain ⟨y,hy⟩ := CycleLists.nonempty x nd ev
  have eq : Equal x z l := by
    intro w
    rw [← thin.row_iff sym nd long h sub,← thin.row_iff sym nd long h sub]
    exact same w
  exact eq.exactly nd ev hy v (List.mem_toFinset.mp hv)

theorem Thin.apart : Apart E l.toFinset (s \ l.toFinset) := by
  refine ⟨disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi,?_⟩
  intro i hi j hj e
  obtain ⟨mem,out⟩ := mem_sdiff.mp hj
  exact out (thin.control sym nd long h h sub i hi j mem e).1

end Mettapedia.Combinatorics.WitnessRigidity.DistinctGraph
