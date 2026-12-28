import Mettapedia.Combinatorics.WitnessRigidity.SkipEdgeDirect

/-!
# A class retaining its share of a signed count
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipMask
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {A : Type*} {M L C : Finset A} {ℓ : ℕ}

abbrev Color := Fin 16
abbrev Mask (A : Type*) := A → Color

def partOf (M : Finset A) (f : Mask A) (j : Color) := M.filter fun p => f p = j

def Enough (M L : Finset A) (ℓ : ℕ) (f : Mask A) (j : Color) :=
  16 * (2 * (partOf L f j).card) + ℓ ≤ 16 * (partOf M f j).card

theorem all_parts (M : Finset A) (f : Mask A) :
    (∑ j, (partOf M f j).card) = M.card := by
  exact (card_eq_sum_card_fiberwise (f := f) (s := M) (t := univ)
    (fun p _ => mem_univ (f p))).symm

theorem one_color (h : 2 * L.card + ℓ ≤ M.card) (f : Mask A) :
    ∃ j, Enough M L ℓ f j := by
  by_contra! hh
  have he : (∑ j, 16 * (partOf M f j).card) <
      ∑ j, (16 * (2 * (partOf L f j).card) + ℓ) :=
    sum_lt_sum_of_nonempty univ_nonempty (fun j _ => lt_of_not_ge (hh j))
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,all_parts,all_parts] at he
  simp [Color] at he
  omega

def swapOff (C : Finset A) (j : Color) (f : Mask A) (p : A) :=
  if p ∈ C then f p else Equiv.swap j 0 (f p)

theorem swap_twice (C : Finset A) (j : Color) :
    Function.Involutive (swapOff C j) := by
  intro f
  funext p
  by_cases hp : p ∈ C <;> simp [swapOff,hp]

theorem swap_part (hd : Disjoint M C) (j : Color) (f : Mask A) :
    partOf M (swapOff C j f) 0 = partOf M f j := by
  apply filter_congr
  intro p hp
  have hn := disjoint_left.mp hd hp
  rw [swapOff,ite_eq_right hn]
  exact ⟨fun h => (Equiv.swap j 0).injective (h.trans (Equiv.swap_apply_left _ _).symm),
    fun h => by rw [h,Equiv.swap_apply_left]⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipMask
