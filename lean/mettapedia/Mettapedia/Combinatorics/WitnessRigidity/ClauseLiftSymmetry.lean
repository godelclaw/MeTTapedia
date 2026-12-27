import Mettapedia.Combinatorics.WitnessRigidity.ClauseLiftGame

/-!
# The rectangle score is independent of the output vertex
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ClauseLift
open Finset SignedSearch
open scoped Classical

noncomputable section

theorem addition : ∀ (v : V) (x y : E),
    view v (plus x y) = plus (view v x) (view v y) := by
  decide +kernel

theorem multiplication : ∀ (v : V) (x y : E),
    view v (times x y) = times (view v x) (view v y) := by
  decide +kernel

theorem reading (v : V) (x : E) (y : Column) :
    view v (read x y) = read (view v x) (view v y.1,view v y.2) := by
  rw [read,addition,multiplication]
  rfl

theorem natural : ∀ (v : V) (h : U) (x : E),
    move v (total h x) = total (move v h) (view v x) := by
  decide +kernel

theorem invariant : ∀ (v : V) (t : E) (r : U),
    weight (view v t) (move v r) = weight t r := by
  decide +kernel

theorem translate (v : V) (h : U) (x : E) (y : Column) :
    score h x y = score (move v h) (view v x) (view v y.1,view v y.2) := by
  unfold score
  rw [← invariant v, natural, reading]

end

end Mettapedia.Combinatorics.WitnessRigidity.ClauseLift
