import Mettapedia.Combinatorics.WitnessRigidity.PersistentProbeDecision

/-!
# Conditioning on previously observed sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
open Finset
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {H G W : Finset (Finset I)} {C : Finset I → Finset I} {D N : ℕ}

variable {F : QueryTree I Bool Bool d}


/-- Size bound on the sites accessible with at most k new positives. -/
def mass (D k : ℕ) := ∑ j ∈ range (k+1), D.choose (j+1)

theorem mass_zero (D : ℕ) : mass D 0 = D := by simp [mass]

theorem mass_succ (D k : ℕ) :
    mass (D+1) (k+1) = mass D (k+1) + mass D k + 1 := by
  simp only [mass,Nat.choose_succ_succ, sum_add_distrib]
  rw [sum_range_succ' (fun j => D.choose j) (k+1),Nat.choose_zero_right]
  simp only [Nat.succ_eq_add_one]
  omega

variable {u : Bool → QueryTree I Bool Bool d}

theorem new_path (hi : i ∉ S) (u : Bool → QueryTree I Bool Bool d) (X : Finset I) :
    path (.ask i u) X \ S = insert i (path (u (word X i)) X \ insert i S) := by
  ext j
  simp only [mem_sdiff,path,QueryTree.trace,mem_insert]
  by_cases hj : j = i
  · simp [hj,hi]
  tauto

theorem fresh (hi : i ∉ S) (X : Finset I) :
    (path (.ask i u) X \ S).card =
      (path (u (word X i)) X \ insert i S).card + 1 := by
  rw [new_path hi,card_insert_of_notMem (by simp)]

theorem stale (hi : i ∈ S) (X : Finset I) :
    path (.ask i u) X \ S = path (u (word X i)) X \ S := by
  ext j
  simp only [mem_sdiff,path,QueryTree.trace,mem_insert]
  by_cases hj : j = i
  · simp [hj,hi]
  tauto

end

end Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
