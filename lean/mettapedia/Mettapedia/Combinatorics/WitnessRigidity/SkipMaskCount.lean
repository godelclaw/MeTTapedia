import Mettapedia.Combinatorics.WitnessRigidity.SkipMaskColor

/-!
# The exact cost of suppressing conflicts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipMask
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {A : Type*} {M L C : Finset A} {ℓ : ℕ}
variable [Fintype A]

def Avoid (C : Finset A) (f : Mask A) := ∀ p ∈ C, f p ≠ 0

def avoiding (C : Finset A) := univ.filter (Avoid C)

def useful (M L C : Finset A) (ℓ : ℕ) :=
  (avoiding C).filter fun f => Enough M L ℓ f 0

theorem count_avoid (C : Finset A) :
    (avoiding C).card * 16^C.card = Fintype.card (Mask A) * 15^C.card := by
  let s (p : A) := if p ∈ C then (univ : Finset Color).erase 0 else univ
  have he : avoiding C = Fintype.piFinset s := by
    ext f
    simp only [avoiding,mem_filter,mem_univ,true_and,Fintype.mem_piFinset,Avoid]
    exact forall_congr' fun p => by by_cases hp : p ∈ C <;> simp [s,hp]
  have hs (p : A) : (s p).card = if p ∈ C then 15 else 16 := by
    by_cases hp : p ∈ C <;> simp [s,hp,Color]
  rw [he,Fintype.card_piFinset]
  simp_rw [hs]
  rw [prod_ite,prod_const,prod_const]
  have hh : (univ.filter fun p => p ∈ C) = C := by ext; simp
  rw [hh]
  have hn : (univ.filter fun p => p ∉ C).card + C.card = Fintype.card A := by
    rw [← hh] -- identify the two complementary classes
    simp only [mem_filter,mem_univ,true_and]
    rw [Nat.add_comm,card_filter_add_card_filter_not,card_univ]
  rw [mul_assoc,← pow_add,hn]
  simp [Mask,Color,mul_comm]

theorem count_useful (hd : Disjoint M C) (hl : L ⊆ M)
    (h : 2 * L.card + ℓ ≤ M.card) :
    (avoiding C).card ≤ 16 * (useful M L C ℓ).card := by
  classical
  have hd' := disjoint_of_subset_left hl hd
  have hu (j : Color) : ((avoiding C).filter fun f => Enough M L ℓ f j).card ≤
      (useful M L C ℓ).card := by
    apply card_le_card_of_injOn (swapOff C j) _ (swap_twice C j).injective.injOn
    intro f hf
    obtain ⟨hg,he⟩ := mem_filter.mp hf
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · intro p hp
      simpa [swapOff,hp] using (mem_filter.mp hg).2 p hp
    · rw [Enough,swap_part hd',swap_part hd]
      exact he
  have hs : avoiding C ⊆ univ.biUnion (fun j => (avoiding C).filter fun f => Enough M L ℓ f j) := by
    intro f hf
    obtain ⟨j,hj⟩ := one_color h f
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hf,hj⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum (s := univ) (fun j _ => hu j)).trans_eq (by simp [Color])

theorem enough_masks (hd : Disjoint M C) (hl : L ⊆ M)
    (h : 2 * L.card + ℓ ≤ M.card) :
    (Fintype.card (Mask A) : ℝ) ≤
      16 * (16 / 15)^C.card * (useful M L C ℓ).card := by
  have ha : Fintype.card (Mask A) * 15^C.card ≤
      16 * (useful M L C ℓ).card * 16^C.card := by
    rw [← count_avoid]
    exact Nat.mul_le_mul_right _ (count_useful hd hl h)
  rw [div_pow]
  have hh : (Fintype.card (Mask A) : ℝ) * 15^C.card ≤
      16 * (useful M L C ℓ).card * 16^C.card := by exact_mod_cast ha
  exact (le_div_iff₀ (by positivity : 0 < (15:ℝ)^C.card)).mpr hh |>.trans_eq (by ring)

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipMask
