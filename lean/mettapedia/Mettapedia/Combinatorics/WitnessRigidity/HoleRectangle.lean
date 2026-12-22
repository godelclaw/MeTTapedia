import Mettapedia.Combinatorics.WitnessRigidity.HoleBlock

/-!
# Two omissions of the same parity force a rectangle
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Hole
open scoped Classical
open Finset Module Locus
variable {I : Type*} [Fintype I] [DecidableEq I]

variable {r : ℕ} {x y z : Cube I}

theorem rectangle (T : Finset I) (y z : Cube I) (c : F)
    (k : ∀ i ∈ T, (if y i = z i then (1:F) else -1) = c) :
    mask (changes (swap T y) z) = mask (changes (swap T y) (swap T z)) +
      c • mask (changes (swap T y) y) := by
  funext i
  have eq (a b : Cube I) : mask (changes a b) i = if a i = b i then 0 else 1 := by
    by_cases h : a i = b i <;> simp [mask,changes,h]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,eq]
  by_cases a : i ∈ T
  · rw [← k i a]
    cases b : y i <;> cases d : z i <;> simp [swap,a,b,d]
  simp [swap,a]

theorem same_pair (big : 3 < Fintype.card I) (y z : Cube I) (l : I) :
    ∃ T : Finset I, #T = 2 ∧ l ∉ T ∧
      ∃ c : F, ∀ i ∈ T, (if y i = z i then (1:F) else -1) = c := by
  let f : I → Bool := fun i => decide (y i = z i)
  have size : #(univ : Finset Bool) < #(univ.erase l) := by
    rw [card_erase_of_mem (mem_univ _),card_univ,card_univ,Fintype.card_bool]
    omega
  have maps : Set.MapsTo f (↑(univ.erase l) : Set I) (↑(univ : Finset Bool)) :=
    fun _ _ => mem_univ _
  obtain ⟨i,a,j,b,n,p⟩ := exists_ne_map_eq_of_card_lt_of_maps_to size maps
  have il := (mem_erase.mp a).1
  have jl := (mem_erase.mp b).1
  refine ⟨{i,j},card_pair n,by simp [Ne.symm il,Ne.symm jl],
    (if y i = z i then 1 else -1),fun u t => ?_⟩
  rcases mem_insert.mp t with rfl|e
  · rfl
  rw [mem_singleton.mp e]
  have eq : y i = z i ↔ y j = z j := by simpa [f] using p
  simp only [eq]

theorem distinct_parity (big : 3 < Fintype.card I) (small : 2*r < Fintype.card I)
    (ne : y ≠ z) (h : Local ({y,z} : Finset (Cube I))ᶜ r) : parity y ≠ parity z := by
  intro p
  obtain ⟨l,d⟩ := Function.ne_iff.mp ne
  obtain ⟨T,t,u,c,v⟩ := same_pair big y z l
  let x := swap T y
  let w := swap T z
  have diff (a : Cube I) : swap T a ≠ a := by
    intro e
    have q := swap_changes T a
    rw [e] at q
    have f : T = ∅ := by simpa [changes] using q.symm
    rw [f] at t
    contradiction
  have xy : x ≠ y := diff y
  have wz : w ≠ z := diff z
  have xz : x ≠ z := fun e => d (by simpa [x,swap,u] using congrFun e l)
  have wy : w ≠ y := fun e => d (by simpa [w,swap,u] using congrFun e.symm l)
  have px : parity x = parity y := by
    by_contra n
    have a := (parity_odd y x).mp (Ne.symm n)
    rw [show changes y x = T from swap_changes T y,t] at a
    exact (by decide : ¬ Odd 2) a
  obtain ⟨L,ok⟩ := local_iff.mp h x (by simp [xy,xz])
  have iso (a : Cube I) (ay : a ≠ y) (az : a ≠ z) := ok a (by simp [ay,az])
  have ez := forced small L xy px (z := z) iso
  have ey := forced small L xz (px.trans p) (z := y) (fun a b d => iso a d b)
  have eq := congrArg L (rectangle T y z c v)
  change L (mask (changes x z)) = L (mask (changes x w) + c • mask (changes x y)) at eq
  rw [map_add,map_smul,ey,smul_zero,add_zero,ez] at eq
  exact ne ((swap T).injective (iso w wy wz eq.symm).symm)

end Mettapedia.Combinatorics.WitnessRigidity.Hole
