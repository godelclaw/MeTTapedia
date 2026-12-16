import Mettapedia.Combinatorics.WitnessRigidity.LayerPrices

/-!
# Small restriction codes used in the sharp construction

Each use of a literal adds a fresh variable. Each certificate runs
by kernel reduction of the two finite quantifiers.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan



def coversTest (D : Diagram) [DecidableEq (Code D.Live)] (k w : ℕ) : Bool :=
  decide (∀ r, ∃ v, D.cut v = r ∧ k ≤ D.bits true v ∧ D.bits true v ≤ k + w)

theorem covered (D : Diagram) [DecidableEq (Code D.Live)] (k w : ℕ)
    (test : coversTest D k w = true) : D.Covers k w := by
  simpa [coversTest, Diagram.Covers] using test

namespace Examples

def x := inner false
def u := outer false
def v := outer true

local infixr:65 " ⋏ " => node false
local infixr:60 " ⋎ " => node true

def one := (u ⋏ v) ⋎ (u ⋏ x)
def oneWide := u ⋎ (u ⋏ x)
def twoWide := (v ⋎ x) ⋏ (u ⋎ (u ⋏ x))
def two := (u ⋎ (u ⋏ x)) ⋏ (v ⋎ (v ⋏ x))
def three := (u ⋏ x) ⋎ ((u ⋎ x) ⋏ ((u ⋏ v) ⋎ (v ⋏ x)))
def four := (u ⋎ (v ⋏ x) ⋎ (v ⋏ x)) ⋏ ((u ⋏ v) ⋎ (v ⋏ x) ⋎ (v ⋏ x))

local instance : DecidableEq x.Live := inferInstanceAs (DecidableEq Unit)
local instance : DecidableEq u.Live := inferInstanceAs (DecidableEq Empty)
local instance : DecidableEq v.Live := inferInstanceAs (DecidableEq Empty)
local instance (a : Bool) (D E : Diagram) [DecidableEq D.Live] [DecidableEq E.Live] :
    DecidableEq (node a D E).Live := inferInstanceAs (DecidableEq (Branch D.Live E.Live))

theorem one_formula : Formula one := by
  unfold one u v x
  repeat' first | apply Formula.node | apply Formula.inner | apply Formula.outer

theorem one_covers : one.Covers 1 0 := by
  unfold one
  apply covered
  decide +kernel

theorem oneWide_formula : Formula oneWide := by
  unfold oneWide u x
  repeat' first | apply Formula.node | apply Formula.inner | apply Formula.outer

theorem oneWide_covers : oneWide.Covers 0 1 := by
  unfold oneWide
  apply covered
  decide +kernel

theorem twoWide_formula : Formula twoWide := by
  unfold twoWide u v x
  repeat' first | apply Formula.node | apply Formula.inner | apply Formula.outer

theorem twoWide_covers : twoWide.Covers 1 1 := by
  unfold twoWide
  apply covered
  decide +kernel

theorem two_formula : Formula two := by
  unfold two u v x
  repeat' first | apply Formula.node | apply Formula.inner | apply Formula.outer

theorem two_covers : two.Covers 2 0 := by
  unfold two
  apply covered
  decide +kernel

theorem three_formula : Formula three := by
  unfold three u v x
  repeat' first | apply Formula.node | apply Formula.inner | apply Formula.outer

set_option synthInstance.maxSize 4096 in
theorem three_covers : three.Covers 2 0 := by
  unfold three
  apply covered
  decide +kernel

theorem four_formula : Formula four := by
  unfold four u v x
  repeat' first | apply Formula.node | apply Formula.inner | apply Formula.outer

set_option synthInstance.maxSize 4096 in
theorem four_covers : four.Covers 2 0 := by
  unfold four
  apply covered
  decide +kernel

end Examples

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
