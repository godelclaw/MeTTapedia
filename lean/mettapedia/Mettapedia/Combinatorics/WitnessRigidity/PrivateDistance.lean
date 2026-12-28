import Mettapedia.Combinatorics.WitnessRigidity.PrivateStar

/-!
# Distances of centers with disjoint neighborhoods
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
open Finset CrossRead RereadGap
open scoped Classical

noncomputable section

variable {A : Type*} [Fintype A] {U : Finset (Bits A)} {x y z : Bits A}

def distance (x y : Bits A) := (univ.filter fun i => x i ≠ y i).card
def weight (x : Bits A) := (univ.filter fun i => x i = true).card
def parity (x : Bits A) : Fin 2 := ⟨weight x % 2, Nat.mod_lt _ (by decide)⟩

theorem card_eq_sum {C : Type*} (T : Finset C) (P : C → Prop) [DecidablePred P] :
    (T.filter P).card = ∑ i ∈ T, if P i then 1 else 0 := by
  rw [← sum_filter];simp

theorem two_common (x y : Bits A) :
    distance x y + 2 * (univ.filter fun i => x i = true ∧ y i = true).card =
      weight x + weight y := by
  simp only [distance,weight,card_eq_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases x i <;> cases y i <;> simp

theorem two_intersect (h : distance x y = 2) : ¬ Disjoint (star x) (star y) := by
  obtain ⟨i,j,hij,he⟩ := card_eq_two.mp h
  have hh (k) : x k ≠ y k ↔ k = i ∨ k = j := by
    simpa using Finset.ext_iff.mp he k
  have hu : toggle x i = toggle y j := by
    funext k
    unfold toggle
    have := hh k
    by_cases hki : k = i
    · have hkj : k ≠ j := fun h' => hij (hki.symm.trans h')
      simp only [ite_eq_left hki,ite_eq_right hkj]
      revert this
      cases x k <;> cases y k <;> simp [hki]
    by_cases hkj : k = j
    · simp only [ite_eq_left hkj,ite_eq_right hki]
      revert this
      cases x k <;> cases y k <;> simp [hkj]
    · simp [hki,hkj] at this ⊢
      exact this
  intro hd
  exact disjoint_left.mp hd (mem_image_of_mem _ (mem_univ i))
    (mem_image.mpr ⟨j,mem_univ _,hu.symm⟩)

theorem far (ha : 0 < Fintype.card A) (hp : parity x = parity y)
    (hd : Disjoint (star x) (star y)) : 4 ≤ distance x y := by
  have hz : distance x y ≠ 0 := by
    intro he
    have hxy : x = y := by
      funext i
      by_contra hn
      have hh : i ∈ univ.filter (fun k => x k ≠ y k) := mem_filter.mpr ⟨mem_univ i,hn⟩
      rw [card_eq_zero.mp he] at hh
      exact notMem_empty _ hh
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp ha
    rw [hxy] at hd
    exact disjoint_left.mp hd (mem_image_of_mem _ (mem_univ i)) (mem_image_of_mem _ (mem_univ i))
  have hn : distance x y ≠ 2 := fun h => two_intersect h hd
  have hp' : weight x % 2 = weight y % 2 := congrArg Fin.val hp
  have := two_common x y
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
