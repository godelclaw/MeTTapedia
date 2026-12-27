import Mettapedia.Combinatorics.WitnessRigidity.VertexLiftLocal

/-!
# Project the vertex search onto its star and its opposite triangle
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexLift
open Finset SignedSearch ClauseLift
open scoped Classical

noncomputable section

def selector (v : V) (x : E) := (view v x).1
def starInput (h : U) (v : V) (y : Column) : E :=
  ((view v y.1).1, move v h ^^^ (view v y.2).1)
def correction (i : U) (j : E) := j.2 ^^^ (i &&& j.1)
def other (v : V) (i : U) (j : E) (y : Column) : E :=
  ((view v y.1).2,(view v y.2).2 ^^^ correction i j)

theorem shift (h : U) (v : V) (x : E) (y : Column) :
    move v h ^^^ (view v (read x y)).1 = correction (selector v x) (starInput h v y) := by
  have assoc : ∀ a b c : U, a ^^^ (b ^^^ c) = (a ^^^ b) ^^^ c := by decide +kernel
  rw [reading]
  exact assoc _ _ _

theorem admissible {h : U} {v : V} {x : E} {y : Column} (ok : wins h v x y) :
    good (selector v x) (starInput h v y) := by
  unfold wins bad at ok
  rw [shift] at ok
  exact ok

theorem change_cost : ∀ (v : V) (t : E) (r : U), cost (view v t) (move v r) = cost t r :=
  by decide +kernel

theorem chart {h : U} {v : V} {x : E} {y : Column} {i : U} {j : E}
    (hi : selector v x = i) (hj : starInput h v y = j) (ok : good i j) :
    points h x y = kernel j.1 (view v x).2 (other v i j y) := by
  subst i j
  have e : ∀ a b c : U, even a = true →
      a ^^^ bd (b ^^^ c) = bd ((b ^^^ a) ^^^ c) := by decide +kernel
  have assoc : ∀ a b c : U, a ^^^ (b ^^^ c) = (a ^^^ b) ^^^ c := by decide +kernel
  rw [points,← change_cost v,natural,total,assoc,shift,reading]
  exact congrArg (cost (view v y.1)) (e (correction (selector v x) (starInput h v y))
    (view v y.2).2 ((view v x).2 &&& (view v y.1).2) ok)

theorem distinguish {h : U} {v : V} {y z : Column} {i : U} {j : E}
    (hy : starInput h v y = j) (hz : starInput h v z = j) (e : other v i j y = other v i j z) :
    y = z := by
  have a := congrArg Prod.fst (hy.trans hz.symm)
  have b := congrArg Prod.snd (hy.trans hz.symm)
  have c := congrArg Prod.fst e
  have d := congrArg Prod.snd e
  refine Prod.ext (injective v (Prod.ext a c)) (injective v (Prod.ext ?_ ?_))
  · have inv : ∀ p q : U, p ^^^ (p ^^^ q) = q := by decide +kernel
    simpa only [starInput,inv] using congrArg (fun z => move v h ^^^ z) b
  · simpa only [other,cancel] using congrArg (fun z => z ^^^ correction i j) d

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexLift
