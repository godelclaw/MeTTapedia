import Mettapedia.Combinatorics.WitnessRigidity.CoreMinorProfiles

/-!
# The twenty-four-letter bound and mixtures with the five-letter test
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CoreMinor
open Finset Matrix SubsetTest ResidualKernel SquarePair
open scoped Classical

variable {K V A : Type*} [Field K] [Fintype V] [DecidableEq V]
  [CommRing A] [Algebra K A] {n t h r : ℕ}

open EdgeRank TestTensor

theorem ten (odd : (2 : K) ≠ 0) : Has (FieldOf K (Fin 6) (Fin 4)) 10 39 6 := by
  have h := test (by simp) (four_profile odd) 6
  rwa [show total 2 6 four = 39 by decide +kernel] at h

theorem twelve (odd : (2 : K) ≠ 0) : Has (FieldOf K (Fin 8) (Fin 4)) 12 58 6 := by
  have h := test (by simp) (four_profile odd) 8
  rwa [show total 2 8 four = 58 by decide +kernel] at h

theorem eighteen (odd : (2 : K) ≠ 0) : Has (FieldOf K (Fin 12) (Fin 6)) 18 612 20 := by
  have h := test (by simp) (six_profile odd) 12
  rwa [show total 3 12 six = 612 by decide +kernel] at h

theorem twenty_four (odd : (2 : K) ≠ 0) : Has (FieldOf K (Fin 16) (Fin 8)) 24 6714 70 := by
  have h := test (by simp) (eight_profile odd) 16
  rwa [show total 4 16 eight = 6714 by decide +kernel] at h

variable {T : Type*} [Fintype T] {s m : ℕ}

theorem mixed (odd : (2 : K) ≠ 0) (size : 5*s+24*m ≤ n)
    (p : Border T (signValue K (Y := Fin n))) :
    5^s * 6714^m ≤ Fintype.card T * (2^s * 70^m) := by
  let F := FieldOf K (Fin 16) (Fin 8)
  have ok : (2 : F) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff (algebraMap K F)
      (algebraMap K F).injective).mpr odd
  exact extended ((((test_five ok).repeat s).add ((twenty_four odd).repeat m)).pad size) p

theorem border (odd : (2 : K) ≠ 0) (size : 24*m ≤ n)
    (p : Border T (signValue K (Y := Fin n))) : 6714^m ≤ Fintype.card T * 70^m :=
  extended (((twenty_four odd).repeat m).pad size) p

theorem base : 70 * 120942368^24 < 6714 * 100000000^24 := by decide +kernel

end Mettapedia.Combinatorics.WitnessRigidity.CoreMinor
