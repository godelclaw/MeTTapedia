import Mettapedia.Combinatorics.WitnessRigidity.FourPlaceTable

/-!
# Fifty-nine anchored tables witnessing failures of small test sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FourPlace
open Finset Equiv EdgeRank PlaceArc
open scoped Classical

variable {K : Type*} [Field K]

/-- Each row stores a Boolean table, with the identity in bit zero. -/
def examples : Fin 59 → ℕ :=
  ![282079,8564283,749871,560879,466773,1262973,4329405,1108935,
    307695,16709,2146307,4421,2099297,20741,20549,2621537,
    55,31,3162115,47,61,526433,59,279071,
    1054775,3674217,2106427,535653,462997,557359,4325501,3686675,
    267109,2152459,1067341,577621,2132337,4346119,8522929,8458049,
    3915475,5128061,2061757,507359,4325309,9346811,9894867,2344993,
    85345,266455,217141,975,3315,618593,532715,10618933,
    10488645,10670085,10519055]

def exampleAt (j : Fin 59) (i : Point) := (examples j).testBit i.val

/-- Each column records which examples satisfy one square equation. -/
def bank : Index → ℕ :=
  ![395027864433450943,468339168112475519,576037399523880703,
    566318787783800575,144044802065791871,206881220590567359,
    213347586717644783,571389650022628319,144044748325765111,
    556176952113716703,373796290867232751,468339141908361207,
    544547702178840573,556176721274208251,566318826983817214,
    571389800917995515,572377165648101373,576037440268005886]

theorem anchored : ∀ j, exampleAt j 0 = true := by decide +kernel

theorem misses : ∀ j i, ¬ fixed (exampleAt j) i := by
  unfold fixed
  decide +kernel

set_option maxHeartbeats 1800000 in
theorem agrees : ∀ i j, (bank i).testBit j.val = true → test (exampleAt j) i := by
  unfold test Pairs
  decide +kernel

/-- Intersection of the columns leaves a witness for every choice
of at most k of the remaining equations. -/
def cover : List Index → ℕ → ℕ → Bool
  | [], _, mask => mask != 0
  | _ :: _, 0, mask => mask != 0
  | a :: l, k+1, mask => cover l k (mask &&& bank a) && cover l (k+1) mask

set_option maxHeartbeats 3400000 in
theorem checked : cover (List.finRange 18) 11 (2^59-1) = true := by decide +kernel

end Mettapedia.Combinatorics.WitnessRigidity.FourPlace
