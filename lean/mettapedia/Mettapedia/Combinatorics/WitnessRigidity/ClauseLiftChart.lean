import Mettapedia.Combinatorics.WitnessRigidity.ClauseLiftSymmetry
import Mettapedia.Combinatorics.WitnessRigidity.ClauseLiftResidual

/-!
# Change of coordinates on a rectangle with a common clause

The output supplies the star selectors and values. The difference of
the star values and the translated charge has even parity, so Bob can
absorb it into his three residual first bits without changing any slope.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ClauseLift
open Finset SignedSearch
open scoped Classical

noncomputable section

def row (l : Label) (x : E) := (view l.1 x).2

def column (h : U) (l : Label) (y : Column) : Slice :=
  (view l.1 y.1, (view l.1 y.2).2 ^^^ (move l.1 h ^^^ l.2.2))

theorem cancel : ∀ a b : U, (a ^^^ b) ^^^ b = a := by decide +kernel

theorem restore {l : Label} {h : U} {x : E} {y : Column} (ok : Legal h l x y) :
    (view l.1 y.2).1 = l.2.2 ^^^ (l.2.1 &&& (view l.1 y.1).1) := by
  have e := ok.2.1
  rw [reading] at e
  change (view l.1 y.2).1 ^^^ ((view l.1 x).1 &&& (view l.1 y.1).1) = l.2.2 at e
  rw [ok.1] at e
  rw [← e,cancel]

theorem chart {l : Label} {h : U} {x : E} {y : Column} (ok : Legal h l x y) :
    score h x y = residual (row l x) (column h l y) := by
  have e : ∀ a b c : U, even a = true →
      a ^^^ bd (b ^^^ c) = bd ((b ^^^ a) ^^^ c) := by decide +kernel
  have assoc : ∀ a b c : U, a ^^^ (b ^^^ c) = (a ^^^ b) ^^^ c := by decide +kernel
  rw [translate l.1,score,total,← reading,ok.2.1,assoc,reading]
  exact congrArg (weight (view l.1 y.1)) (e _ (view l.1 y.2).2
    ((view l.1 x).2 &&& (view l.1 y.1).2) ok.2.2)

theorem columns {l : Label} {h : U} {x : E} {y z : Column}
    (hy : Legal h l x y) (hz : Legal h l x z) (e : column h l y = column h l z) :
    y = z := by
  have a : view l.1 y.1 = view l.1 z.1 := congrArg Prod.fst e
  have b : (view l.1 y.2).2 = (view l.1 z.2).2 := by
    have d := congrArg (fun w : Slice => w.2 ^^^ (move l.1 h ^^^ l.2.2)) e
    simpa only [column,cancel] using d
  refine Prod.ext (injective l.1 a) (injective l.1 (Prod.ext ?_ b))
  rw [restore hy,restore hz,a]

end

end Mettapedia.Combinatorics.WitnessRigidity.ClauseLift
