import Mettapedia.Combinatorics.WitnessRigidity.HoleDegree

/-!
# Classification by the two omitted words
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Hole
open scoped Classical
open Finset Module Locus
variable {I : Type*} [Fintype I] [DecidableEq I]

variable {S : Finset (Cube I)} {x y z : Cube I} {d r : ℕ}

theorem correct (n : Fintype.card I = d+1) (a : y ∉ S) (e : parity x ≠ parity y) :
    ∃ f ∈ space sign (Bit I) d,
      (∀ w, f w = 0 ∨ f w = 1) ∧ ∀ w ∈ S, f w = if w = x then 1 else 0 := by
  refine ⟨delta x + delta y,?_,fun w => ?_,fun w h => ?_⟩
  · rw [alt_ker n,LinearMap.mem_ker,map_add,alt_delta,alt_delta]
    exact (by decide : ∀ t u : F, t ≠ 0 → u ≠ 0 → t ≠ u → t + u = 0)
      _ _ (parity_ne x) (parity_ne y) e
  · have ne : x ≠ y := mt (congrArg parity) e
    by_cases q : w = x
    · simp [delta,q,ne]
    by_cases p : w = y <;> simp [delta,q,p,Ne.symm ne]
  have ne : w ≠ y := by rintro rfl; contradiction
  simp [delta,ne]

theorem boolean_of_two (n : Fintype.card I = d+1)
    (a : y ∉ S) (b : z ∉ S) (ne : y ≠ z) : BooleanTests S d := by
  intro x t
  by_cases e : parity x = parity y
  swap
  · exact correct n a e
  by_cases p : parity x = parity z
  swap
  · exact correct n b p
  refine ⟨delta x + delta y + delta z,?_,fun w => ?_,fun w h => ?_⟩
  · rw [alt_ker n,LinearMap.mem_ker,map_add,map_add,alt_delta,alt_delta,alt_delta,← e,← p]
    exact (by decide : ∀ v : F, v + v + v = 0) _
  · have xy : x ≠ y := by rintro rfl; contradiction
    have xz : x ≠ z := by rintro rfl; contradiction
    by_cases q : w = x
    · simp [delta,q,xy,xz]
    by_cases u : w = y
    · simp [delta,u,ne,Ne.symm xy]
    by_cases v : w = z <;> simp [delta,q,u,v,Ne.symm xz,Ne.symm ne]
  have wy : w ≠ y := by rintro rfl; contradiction
  have wz : w ≠ z := by rintro rfl; contradiction
  simp [delta,wy,wz]

theorem boolean_iff (n : Fintype.card I = d+1) (big : 1 < Fintype.card I) :
    BooleanTests S d ↔ #S + 2 ≤ 2 ^ Fintype.card I := by
  refine ⟨two big (by omega),fun h => ?_⟩
  have b : 1 < #(Sᶜ) := by
    rw [card_compl,show Fintype.card (Cube I) = 2^Fintype.card I by simp [Cube]]
    omega
  obtain ⟨y,a⟩ := card_pos.mp (by omega : 0 < #(Sᶜ))
  obtain ⟨z,t,u⟩ := exists_mem_ne b y
  exact boolean_of_two n (mem_compl.mp t) (mem_compl.mp a) u

/-- At odd length at least five, a largest class supports local readings
exactly when the omitted words have opposite parity. -/
theorem local_classification (n : Fintype.card I = 2*r+1) (big : 3 < Fintype.card I)
    (ne : y ≠ z) :
    Local ({y,z} : Finset (Cube I))ᶜ r ↔ parity y ≠ parity z :=
  ⟨distinct_parity big (by omega) ne,opposite n (by simp) (by simp)⟩

end Mettapedia.Combinatorics.WitnessRigidity.Hole
