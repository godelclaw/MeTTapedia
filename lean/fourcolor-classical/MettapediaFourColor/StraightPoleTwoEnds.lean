import MettapediaFourColor.StraightPoleRunCredit

/-!
# Cut at one large neighbour and mark the first and last low vertices
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c d u : W}

open Port.Wheel Fin.NatCast
variable {n : ℕ}

theorem two_ends (f : Index n → ℕ) (anchor : 7 ≤ f 0)
    (room : peaks f + 2 ≤ n+5) : 2 ≤ runEnds f := by
  let L := Finset.univ.filter fun i => ¬7 ≤ f i
  have two : 2 ≤ L.card := by
    have e : peaks f + L.card = n+5 := by
      unfold peaks elevated L
      rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one,
        Finset.card_filter_add_card_filter_not,Finset.card_univ,Fintype.card_fin]
    omega
  have pos := Finset.card_pos.mp (show 0 < L.card by omega)
  let a := L.min' pos
  let b := L.max' pos
  have ma : a ∈ L := L.min'_mem pos
  have mb : b ∈ L := L.max'_mem pos
  have la := (Finset.mem_filter.mp ma).2
  have lb := (Finset.mem_filter.mp mb).2
  have ne : a ≠ b := by
    intro eq
    have t : L ⊆ {a} := by
      intro i hi
      have l : a ≤ i := L.min'_le i hi
      have r : i ≤ b := L.le_max' i hi
      exact Finset.mem_singleton.mpr (le_antisymm (r.trans_eq eq.symm) l)
    have := Finset.card_le_card t
    rw [Finset.card_singleton] at this
    omega
  have first : 7 ≤ f (a-1) := by
    by_contra fail
    have lt : a ≤ a - 1 := L.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,fail⟩)
    have nz : a ≠ 0 := by intro h; rw [h] at la; exact la anchor
    rw [Fin.le_def,Fin.val_sub_one_of_ne_zero nz] at lt
    have : a.val ≠ 0 := fun h => nz (Fin.ext h)
    omega
  have last : 7 ≤ f (b+1) := by
    by_contra fail
    have lt : b + 1 ≤ b := L.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,fail⟩)
    by_cases h : b = Fin.last (n+4)
    · rw [h,Fin.last_add_one] at fail
      exact fail anchor
    rw [Fin.le_def,Fin.val_add_one,ite_eq_right h] at lt
    omega
  let s := fun i => endpoint (f i) (f (i+1)) (f (i+1+1))
  have distinct : a-1 ≠ b-1 := fun e => ne (by rw [← sub_add_cancel a 1,e,sub_add_cancel])
  have bound : ∑ i ∈ ({a-1,b-1} : Finset (Index n)), s i ≤ runEnds f :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_pair distinct] at bound
  simpa [s,endpoint,lt_of_not_ge la,lt_of_not_ge lb,first,last] using bound

end
end FourColor.Augment.Local.Straight.Surround
