import Mettapedia.Combinatorics.WitnessRigidity.PriceProducts

/-!
# Small generators for the threshold region

The partial two-literal examples also supply the absorber
at budgets (2,2). All the tests use the Lean kernel.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Examples


local infixr:65 " ⋏ " => node false
local infixr:60 " ⋎ " => node true

def unit := u ⋎ x
def pair3 := u ⋎ (v ⋏ x) ⋎ (v ⋏ x)
def pair4 := (u ⋏ v) ⋎ (v ⋏ x) ⋎ (v ⋏ x)
def pair6 := (u ⋏ v) ⋎ ((u ⋎ v) ⋏ x) ⋎ ((u ⋎ v) ⋏ x)
def skew := (u ⋏ x) ⋎ (v ⋏ ((u ⋎ x) ⋏ (u ⋎ x)))
def middle := (u ⋏ x) ⋎ (u ⋏ ((u ⋎ x) ⋏ (u ⋎ x)))
def cost5 := (u ⋏ x) ⋎ ((u ⋎ v) ⋏ ((u ⋎ x) ⋏ (u ⋎ x)))
def cost7 := (u ⋏ x) ⋎ ((u ⋎ v) ⋏ (((u ⋏ v) ⋎ x) ⋏ ((u ⋏ v) ⋎ x)))

local instance : DecidableEq x.Live := inferInstanceAs (DecidableEq Unit)
local instance : DecidableEq u.Live := inferInstanceAs (DecidableEq Empty)
local instance : DecidableEq v.Live := inferInstanceAs (DecidableEq Empty)
local instance (a : Bool) (D E : Diagram) [DecidableEq D.Live] [DecidableEq E.Live] :
    DecidableEq (node a D E).Live := inferInstanceAs (DecidableEq (Branch D.Live E.Live))

set_option synthInstance.maxSize 4096

theorem unit_tree : Formula unit := by
  unfold unit u x
  repeat' first | apply Formula.node | apply Formula.inner | apply Formula.outer

theorem unit_cost : unit.Partial 1 1 := by
  unfold unit Diagram.Partial Diagram.Within
  decide +kernel

theorem pair3_tree : Formula pair3 := by
  unfold pair3 u v x
  repeat' first | apply Formula.node | apply Formula.inner | apply Formula.outer

theorem pair3_cost : pair3.Partial 1 3 := by
  unfold pair3 Diagram.Partial Diagram.Within
  decide +kernel

theorem pair3_zero : pair3.Within 2 2 (.inl false) := by
  unfold pair3 Diagram.Within
  decide +kernel

theorem pair4_tree : Formula pair4 := by
  unfold pair4 u v x
  repeat' first | apply Formula.node | apply Formula.inner | apply Formula.outer

theorem pair4_cost : pair4.Partial 1 2 := by
  unfold pair4 Diagram.Partial Diagram.Within
  decide +kernel

theorem pair4_zero : pair4.Within 2 2 (.inl false) := by
  unfold pair4 Diagram.Within
  decide +kernel

theorem pair4_grows : pair4.Grows := by
  unfold pair4 u v x
  apply Diagram.Grows.left (Diagram.Grows.mixed false)
  repeat' first | apply Formula.node | apply Formula.inner | apply Formula.outer

theorem pair6_tree : Formula pair6 := by
  unfold pair6 u v x
  repeat' first | apply Formula.node | apply Formula.inner | apply Formula.outer

theorem pair6_cost : pair6.Partial 1 1 := by
  unfold pair6 Diagram.Partial Diagram.Within
  decide +kernel

theorem pair6_zero : pair6.Within 2 2 (.inl false) := by
  unfold pair6 Diagram.Within
  decide +kernel

theorem pair6_grows : pair6.Grows := by
  unfold pair6 u v x
  apply Diagram.Grows.left (Diagram.Grows.mixed false)
  repeat' first | apply Formula.node | apply Formula.inner | apply Formula.outer

theorem skew_tree : Formula skew := by
  unfold skew u v x
  repeat' first | apply Formula.node | apply Formula.inner | apply Formula.outer

theorem skew_cost : skew.Supplies 2 4 := by
  unfold skew Diagram.Supplies Diagram.Within
  decide +kernel

theorem middle_tree : Formula middle := by
  unfold middle u x
  repeat' first | apply Formula.node | apply Formula.inner | apply Formula.outer

theorem middle_cost : middle.Supplies 3 3 := by
  unfold middle Diagram.Supplies Diagram.Within
  decide +kernel

theorem cost5_tree : Formula cost5 := by
  unfold cost5 u v x
  repeat' first | apply Formula.node | apply Formula.inner | apply Formula.outer

theorem cost5_cost : cost5.Supplies 2 3 := by
  unfold cost5 Diagram.Supplies Diagram.Within
  decide +kernel

theorem cost5_grows : cost5.Grows := by
  unfold cost5 u v x
  apply Diagram.Grows.right
  · apply Diagram.Grows.left (Diagram.Grows.mixed true)
    repeat' first | apply Formula.node | apply Formula.inner | apply Formula.outer
  repeat' first | apply Formula.node | apply Formula.inner | apply Formula.outer

theorem cost7_tree : Formula cost7 := by
  unfold cost7 u v x
  repeat' first | apply Formula.node | apply Formula.inner | apply Formula.outer

theorem cost7_cost : cost7.Supplies 2 2 := by
  unfold cost7 Diagram.Supplies Diagram.Within
  decide +kernel

theorem cost7_grows : cost7.Grows := by
  unfold cost7 u v x
  apply Diagram.Grows.right
  · apply Diagram.Grows.left (Diagram.Grows.mixed true)
    repeat' first | apply Formula.node | apply Formula.inner | apply Formula.outer
  repeat' first | apply Formula.node | apply Formula.inner | apply Formula.outer

end Examples

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
