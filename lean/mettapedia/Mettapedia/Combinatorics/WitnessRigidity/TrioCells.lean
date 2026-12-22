import Mettapedia.Combinatorics.WitnessRigidity.SecantQuadratic

/-!
# The two possible fibre profiles of a seven-valued observation
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Trio
open Finset
open scoped Classical
open Jet Mass Tensor Minor

variable {Y : Type*} {f : Point 2 → Y}

def Flat (f : Point 2 → Y) : Prop :=
  ∃ y, #(cell f y) = 3 ∧ ∑ x ∈ cell f y, x = 0

def Exact {n : ℕ} (f : Point n → Y) (a : ℚ) : Prop := Supports f a ∧ Bound f a

theorem Exact.iff {n : ℕ} {f : Point n → Y} {a : ℚ} (e : Exact f a) (b : ℚ) : Supports f b ↔ b ≤ a :=
  ⟨fun h => duality h e.2, fun l => Minor.Supports.weaken e.1 l⟩

theorem points : #(univ : Finset (Point 2)) = 9 := by simp [Point]

theorem hits {y : Y} : 0 < #(cell f y) ↔ y ∈ univ.image f := by
  rw [card_pos]
  exact ⟨fun ⟨x,e⟩ => mem_image.mpr ⟨x,mem_univ _,in_cell.mp e⟩,
    fun e => by obtain ⟨x,_,rfl⟩ := mem_image.mp e; exact ⟨x,member f x⟩⟩

theorem spare (size : #(univ.image f) = 7) :
    ∑ y ∈ univ.image f, (#(cell f y) - 1) = 2 := by
  have t : ∑ y ∈ univ.image f, #(cell f y) = 9 := by
    have m := sum_card_fiberwise_eq_card_filter univ (univ.image f) f
    rw [filter_true_of_mem (fun x p => mem_image_of_mem f p),points] at m
    refine Eq.trans ?_ m
    apply sum_congr rfl
    intro y _
    congr 1
  have e := sum_congr (s₁ := univ.image f) rfl (fun y m =>
    Nat.sub_add_cancel (show 1 ≤ #(cell f y) from hits.mpr m))
  rw [sum_add_distrib,sum_const_nat (m := 1) (fun _ _ => rfl),size,t] at e
  omega

theorem small (size : #(univ.image f) = 7) (y : Y) : #(cell f y) ≤ 3 := by
  by_cases p : 0 < #(cell f y)
  · have a := single_le_sum (f := fun z => #(cell f z) - 1)
      (fun _ _ => Nat.zero_le _) (hits.mp p)
    rw [spare size] at a
    omega
  omega

theorem outside (size : #(univ.image f) = 7) {y : Y} (p : #(cell f y) = 3)
    {x : Point 2} (e : f x ≠ y) : share f x = 1 := by
  have a : y ∈ univ.image f := hits.mp (by omega)
  have l := spare size
  rw [← add_sum_erase _ _ a,p] at l
  have b := single_le_sum (f := fun z => #(cell f z) - 1) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨e,mem_image_of_mem f (mem_univ x)⟩)
  have u : 0 < #(cell f (f x)) := hits.mpr (mem_image_of_mem f (mem_univ _))
  simp [share,show #(cell f (f x)) = 1 by omega]

theorem low (size : #(univ.image f) = 7) (x : Point 2) : 1/3 ≤ share f x := by
  have t := share_min f (small size) x
  norm_num at t
  linarith

end Mettapedia.Combinatorics.WitnessRigidity.Trio
