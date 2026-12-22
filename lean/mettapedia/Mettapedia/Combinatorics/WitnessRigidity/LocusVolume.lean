import Mettapedia.Combinatorics.WitnessRigidity.LocusWeight

/-!
# Exact sign volume and the mixed grid of signs and free trits
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Locus
open scoped Classical
open Finset Module
variable {I : Type*} [Fintype I] [DecidableEq I]

def ones (a : Index (Bit I)) := univ.filter (fun i => (a i).val = 1)

omit [DecidableEq I] in
theorem weight_ones (a : Index (Bit I)) : weight a = #(ones a) := by
  have t (i : I) : (a i).val = if (a i).val = 1 then 1 else 0 := by
    have e : (a i).val < 2 := (a i).isLt
    split <;> omega
  rw [weight,ones,card_filter]
  exact sum_congr rfl fun i _ => t i

theorem binary_cost (d : ℕ) :
    cost (Bit I) d = ∑ n ∈ range (d+1), (Fintype.card I).choose n := by
  let S := univ.filter (fun s : Finset I => #s ≤ d)
  have e : cost (Bit I) d = #S := by
    refine card_bij (fun a _ => ones a) ?_ ?_ ?_
    · intro a ha
      exact mem_filter.mpr ⟨mem_univ _,(weight_ones a).symm.le.trans (mem_filter.mp ha).2⟩
    · intro a _ b _ h
      funext i
      apply Fin.ext
      have u : (a i).val < 2 := (a i).isLt
      have v : (b i).val < 2 := (b i).isLt
      have r : i ∈ ones a ↔ i ∈ ones b := by rw [h]
      simp only [ones,mem_filter,mem_univ,true_and] at r
      omega
    · intro s hs
      let a : Index (Bit I) := fun i => if i ∈ s then 1 else 0
      have r : ones a = s := by
        ext i
        by_cases h : i ∈ s <;> simp [ones,a,h,Bit]
      exact ⟨a,mem_filter.mpr ⟨mem_univ _,by rw [weight_ones,r]; exact (mem_filter.mp hs).2⟩,r⟩
  have maps : Set.MapsTo Finset.card (↑S : Set (Finset I)) (↑(range (d+1)) : Set ℕ) :=
    fun _ h => mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp h).2)
  rw [e,card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro i hi
  have le : i ≤ d := Nat.le_of_lt_succ (mem_range.mp hi)
  have w : S.filter (fun x => x.card = i) = (univ : Finset I).powersetCard i := by
    ext x
    simp only [S,mem_filter,mem_powersetCard,subset_univ,mem_univ,true_and]
    exact and_iff_right_of_imp fun h => h.le.trans le
  rw [w,card_powersetCard,card_univ]

abbrev Vec (I : Type*) := I → F
abbrev Cube (I : Type*) := I → Bool
def sign (x : Cube I) : Vec I := fun i => if x i then 1 else -1

omit [Fintype I] [DecidableEq I] in
theorem sign_grid : Grid (sign (I := I)) (Bit I) := by
  intro i a
  obtain ⟨t,h,v⟩ := (by decide : ∀ a : Fin 2, ∃ t : Fin 2, t.val ≤ a.val + 1 ∧
    ∀ x : Bool, (if x then (1:F) else -1)^t.val =
      (if x then (1:F) else -1)^a.val * (if x then (1:F) else -1)) a
  exact ⟨t,h,fun x => v (x i)⟩

omit [Fintype I] [DecidableEq I] in
theorem mixed_grid {J : Type*} (w : Cube I → Vec J) :
    Grid (fun x => Sum.elim (sign x) (w x)) (mixed I J) := by
  rintro (i|j) a
  · exact sign_grid i a
  · obtain ⟨t,h,v⟩ := (by decide : ∀ a : Fin 3, ∃ t : Fin 3, t.val ≤ a.val + 1 ∧
      ∀ x : F, x^t.val = x^a.val * x) a
    exact ⟨t,h,fun x => v (w x j)⟩

end Mettapedia.Combinatorics.WitnessRigidity.Locus
