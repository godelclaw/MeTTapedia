import Mettapedia.Combinatorics.WitnessRigidity.PriorityDoubling
import Mettapedia.Combinatorics.WitnessRigidity.SevenWords

/-!
# Exact mixed costs for the seven-word predicate

The seven-word support admits no NAND substitution and no
single-field affine presentation. Its joint presentation has
the exact priority cost predicted by the two-field bound.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Seven

open Priority Corner

def fields : Bool → Type
  | false => ZMod 2
  | true => F

instance (s : Bool) : Field (fields s) := by
  cases s
  · exact inferInstanceAs (Field (ZMod 2))
  exact inferInstanceAs (Field F)

theorem combined : Mixed fields accepts := by
  intro x bad
  by_cases a : binary x = 0
  · by_cases b : left x = 0
    · exact ⟨true,right,right_linear,fun e => bad ((system x).mpr ⟨a,b,e⟩),
        fun y hy => ((system y).mp hy).2.2⟩
    exact ⟨true,left,left_linear,b,fun y hy => ((system y).mp hy).2.1⟩
  exact ⟨false,binary,binary_linear,a,fun y hy => ((system y).mp hy).1⟩

theorem no_corner : ¬ Minor accepts (Nand (0 : Fin 2) 1) := combined.no_nand

theorem unstable : ¬ Stable accepts := by
  intro s
  exact not_closed (s.closed_iff.mpr (not_exists.mp (mt nand_iff.mpr no_corner)))

def input (strict : Bool) (x : Finset (Fin 3)) : Finset I :=
  let a := decide (0 ∈ x)
  let b := decide (1 ∈ x)
  let c := decide (2 ∈ x)
  univ.filter (fun i =>
    (if strict then
       if i < 2 then a else if i < 4 then !b else if i < 6 then c else true
     else
       if i < 2 then !c else if i = 2 then b else if i = 3 then !a
       else if i = 4 then a else if i = 5 then !b else c) = true)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem two_sums : BothSums accepts := by
  intro s
  refine ⟨input s,signed_iff.mpr ?_,?_⟩
  · revert s
    decide
  unfold accepts
  revert s
  decide

theorem maximum (J : Type*) [Fintype J] [DecidableEq J] (sat : Bool) (k : ℕ) :
    let n := Fintype.card J
    IsGreatest (costs accepts J k sat)
      (k * (2*n - Nat.clog 2 (n+1) + (!sat).toNat)) := by
  simpa [mixedSize] using mixed_maximum (T := Bool) (by decide)
    combined two_sums J sat k

end Seven

end Mettapedia.Combinatorics.WitnessRigidity
