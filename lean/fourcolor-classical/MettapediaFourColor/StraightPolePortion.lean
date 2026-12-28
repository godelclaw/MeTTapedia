import MettapediaFourColor.StraightPoleExclusive

/-!
# Charge a shared neighbour to two selected vertices
-/
namespace FourColor.Augment.Local.Straight.Surround.Selection
open SimpleGraph
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {W : Type} {G : SimpleGraph W} {s I : Finset W} {w : W → ℕ} {a b c x y z : W}

def portion (G : SimpleGraph W) (s I : Finset W) (w : W → ℕ) (x y : W) :=
  if y ∈ links G s x then (if y ∈ exclusive G s I x then 2 * w y else w y) else 0

def loadAt (G : SimpleGraph W) (s I : Finset W) (w : W → ℕ) (x : W) :=
  2 * w x + ∑ y ∈ s, portion G s I w x y

theorem portion_edge (hy : y ∈ s) (h : G.Adj x y) :
    w y ≤ portion G s I w x y := by
  have yes : y ∈ links G s x := Finset.mem_filter.mpr ⟨hy,h⟩
  rw [portion,ite_eq_left yes]
  split <;> omega

variable (opt : Best G s w I)
include opt

theorem Best.shared (hy : y ∈ s) (away : y ∉ I) :
    2 * w y ≤ ∑ x ∈ I, portion G s I w x y := by
  obtain ⟨x,hx,e⟩ := opt.covers hy away
  by_cases only : ∀ z ∈ I, G.Adj y z → z = x
  · have one := Finset.single_le_sum (f := fun x => portion G s I w x y)
      (fun _ _ => Nat.zero_le _) hx
    have sole := mem_exclusive.mpr ⟨hy,e.symm,only⟩
    rwa [portion,ite_eq_left (exclusive_subset G s I x sole),ite_eq_left sole] at one
  push Not at only
  obtain ⟨z,hz,f,ne⟩ := only
  have sub : ({z,x} : Finset W) ⊆ I := Finset.insert_subset hz (Finset.singleton_subset_iff.mpr hx)
  have two := Finset.sum_le_sum_of_subset_of_nonneg (f := fun v => portion G s I w v y)
    sub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair ne] at two
  rw [two_mul]
  exact (Nat.add_le_add (portion_edge hy f.symm) (portion_edge hy e.symm)).trans two

theorem Best.total : 2 * ∑ y ∈ s, w y ≤ ∑ x ∈ I, loadAt G s I w x := by
  have per (y) (m : y ∈ s) : 2 * w y ≤
      (if y ∈ I then 2 * w y else 0) + ∑ x ∈ I, portion G s I w x y := by
    split
    · exact Nat.le_add_right _ _
    next outside => simpa only [zero_add] using opt.shared m outside
  have h := Finset.sum_le_sum per
  have eq : s.filter (· ∈ I) = I := by
    ext x
    simp only [Finset.mem_filter,and_iff_right_iff_imp]
    exact fun t => opt.subset t
  rw [Finset.sum_add_distrib,← Finset.sum_filter,eq,Finset.sum_comm (s := s)] at h
  rw [Finset.mul_sum]
  simpa only [loadAt,Finset.sum_add_distrib] using h

end
end FourColor.Augment.Local.Straight.Surround.Selection
