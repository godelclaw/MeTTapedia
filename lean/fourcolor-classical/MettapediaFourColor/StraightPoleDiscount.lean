import MettapediaFourColor.StraightPoleFourSeparated

/-!
# Private neighbours and the discount for a second owner
-/
namespace FourColor.Augment.Local.Straight.Surround.Selection
open SimpleGraph
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {W : Type} {G : SimpleGraph W} {s I : Finset W} {w : W → ℕ} {a b c x y z : W}

variable {N : W → ℕ}

structure Credit (G : SimpleGraph W) (s : Finset W) (w N : W → ℕ) : Prop where
  degree : ∀ x ∈ s, (links G s x).card ≤ N x
  full : ∀ x ∈ s, w x ≤ 116
  shared : ∀ x ∈ s, 2 ≤ N x → w x ≤ 100
  corner : ∀ x ∈ s, N x = 2 → Linked G s x → w x ≤ 87
  triple : ∀ x ∈ s, N x = 3 → w x ≤ 64
  four : ∀ x ∈ s, N x = 4 → w x ≤ 36
  small : ∀ x ∈ s, N x ≤ 4

variable (opt : Best G s w I) (price : Credit G s w N) (hx : x ∈ I)
include opt price hx

theorem Best.discount (hy : y ∈ links G s x) (shared : y ∉ exclusive G s I x) :
    w y ≤ 100 := by
  obtain ⟨my,xy⟩ := Finset.mem_filter.mp hy
  have another : ¬∀ z ∈ I, G.Adj y z → z = x :=
    fun h => shared (mem_exclusive.mpr ⟨my,xy,h⟩)
  push Not at another
  obtain ⟨z,hz,yz,ne⟩ := another
  refine price.shared y my (le_trans ?_ (price.degree y my))
  exact Finset.one_lt_card_iff.mpr ⟨z,x,Finset.mem_filter.mpr ⟨opt.subset hz,yz⟩,
    Finset.mem_filter.mpr ⟨opt.subset hx,xy.symm⟩,ne⟩

theorem Best.discount_sum :
    let p := (exclusive G s I x).card
    loadAt G s I w x ≤ 2*w x + p * (2*w x) + (N x-p)*100 := by
  let R := links G s x
  let P := exclusive G s I x
  have sub : P ⊆ R := exclusive_subset G s I x
  have mx := opt.subset hx
  unfold loadAt portion
  have filter : s.filter (· ∈ links G s x) = R := by
    ext y
    simp only [Finset.mem_filter,R,and_iff_right_iff_imp]
    exact fun h => links_subset s x h
  rw [← Finset.sum_filter,filter]
  change 2 * w x + (∑ y ∈ R, if y ∈ P then 2 * w y else w y) ≤ _
  rw [← Finset.sum_sdiff sub,add_comm (∑ _y ∈ R \ P, _), ← add_assoc]
  apply Nat.add_le_add (Nat.add_le_add_left _ _)
  · calc
      _ ≤ ∑ _y ∈ R \ P, 100 := by
        apply Finset.sum_le_sum
        intro y my
        obtain ⟨inside,out⟩ := Finset.mem_sdiff.mp my
        rw [ite_eq_right out]
        exact opt.discount price hx inside out
      _ ≤ (N x - P.card) * 100 := by
        rw [Finset.sum_const,smul_eq_mul,Finset.card_sdiff_of_subset sub]
        exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (price.degree x mx) _)
  calc
    _ ≤ ∑ _y ∈ P, 2 * w x := by
      apply Finset.sum_le_sum
      intro y my
      rw [ite_eq_left my]
      exact Nat.mul_le_mul_left 2 (opt.below hx my)
    _ = _ := by rw [Finset.sum_const,smul_eq_mul]

end
end FourColor.Augment.Local.Straight.Surround.Selection
