import Mettapedia.Combinatorics.WitnessRigidity.DisplacementShear

/-!
# Exact message counts over every finite field of odd order
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Displacement
open Finset
variable {K : Type*} [Field K]

variable [Fintype K]

theorem straight_exact :
    Exact (reveal K (straight (K := K))) (univ : Finset K) := by
  apply exact_reveal straight_polar (fun a => (0,a,0)) (fun v => v.2.1) (by intros; rfl)
  · intro x y h
    exact ⟨_,mem_univ _,(straight_difference h).symm⟩
  refine ⟨(0,-1,0), fun a _ => ⟨(-1,a,-1),(-1,0,-1),?_,?_,?_⟩⟩
  all_goals simp [straight]

variable [DecidableEq K]

def chords (K : Type*) [Field K] [Fintype K] [DecidableEq K] :=
  insert ((0,0) : K × K) ((univ.erase (0 : K)) ×ˢ (univ : Finset K))

theorem chord_mem (a c : K) : (a,c) ∈ chords K ↔ (a = 0 → c = 0) := by
  simp [chords]
  by_cases e : a = 0 <;> simp [e]

theorem chord_count (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    #(chords K) = (Fintype.card K - 1) * Fintype.card K + 1 := by
  rw [chords,card_insert_of_notMem (by simp),card_product,card_erase_of_mem (mem_univ _),
    card_univ]

theorem bent_exact (two : (2 : K) ≠ 0) :
    Exact (reveal K (bent (K := K))) (chords K) := by
  apply exact_reveal bent_polar (fun a => (a.1,0,a.2)) (fun v => (v.1,v.2.2))
    (by intros; rfl)
  · intro x y h
    obtain ⟨i,j⟩ := bent_difference h
    exact ⟨_,(chord_mem _ _).mpr j,i.symm⟩
  refine ⟨(0,-1,0),?_⟩
  rintro ⟨a,c⟩ i
  obtain ⟨x,y,u,v⟩ := chord two a c ((chord_mem _ _).mp i)
  exact ⟨(x,-1,-x^2),(y,-1,-y^2),by simp [bent],by simp [bent],by ext <;> simp [u,v]⟩

omit [DecidableEq K] in
theorem prices (two : (2 : K) ≠ 0) (n r : ℕ) :
    let q := Fintype.card K
    let B := copies n (reveal K (bent (K := K)))
    let L := copies n (reveal K (straight (K := K)))
    ((Before B r ↔ ((q-1)*q+1)^n ≤ r) ∧ (After B r ↔ ((q-1)*q+1)^n ≤ r)) ∧
    ((Before L r ↔ q^n ≤ r) ∧ (After L r ↔ q^n ≤ r)) := by
  classical
  simpa only [chord_count,card_univ] using
    And.intro ((bent_exact two).powers n r) ((straight_exact (K := K)).powers n r)

end Mettapedia.Combinatorics.WitnessRigidity.Displacement
