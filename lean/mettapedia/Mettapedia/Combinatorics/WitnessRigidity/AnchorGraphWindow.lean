import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphCycle

/-!
# Two parity checks with just one exceptional difference
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead PortLine TripleCNF SkipLaw
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Eight

def tag (w : Plane) := (xor (xor (w 1) (w 3)) (w 7),xor (w 5) (w 7))

def patch (p : Bool × Bool) : Plane := ![p.1,p.1,false,p.2,p.2,false,false,false]

def both : Plane := patch (true,true)

theorem tag_zero {u v : Plane} (he : tag u = tag v) :
    tag (add u v) = (false,false) := by
  simp only [tag,add,Prod.mk.injEq] at *
  constructor
  · have := he.1
    revert this
    generalize u 1 = a
    generalize u 3 = b
    generalize u 7 = c
    generalize v 1 = d
    generalize v 3 = e
    generalize v 7 = f
    revert a b c d e f
    decide
  · have := he.2
    revert this
    generalize u 5 = a
    generalize u 7 = b
    generalize v 5 = c
    generalize v 7 = d
    revert a b c d
    decide

set_option maxHeartbeats 800000 in
theorem exception : ∀ w : Plane, Good w → tag w = (false,false) →
    w = origin Site ∨ w = both := by
  apply all_words
  unfold Good
  simp only [funext_iff]
  decide +kernel

set_option maxHeartbeats 800000 in
theorem window : ∀ w : Plane, Good w → Good (add w both) → w = patch (w 0,w 3) := by
  apply all_words
  unfold Good
  simp only [funext_iff]
  decide +kernel

theorem patch_good : ∀ u v, Related (patch u) (patch v) := by
  simp_rw [iff_good]
  unfold Good
  decide +kernel

theorem patch_injective : Function.Injective patch := by
  intro u v he
  exact Prod.ext (congrFun he 0) (congrFun he 3)

end Eight

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
