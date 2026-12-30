import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesPotential

/-!
# Balanced degrees in a family of any prescribed size
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

namespace Balance

variable {x y z : J} {Z : I → Finset J}

variable [Fintype I] [Fintype J]

def EvenDegrees (Z : I → Finset J) :=
  ∀ x y, (columnsToRows Z x).card ≤ (columnsToRows Z y).card + 1

theorem uniform_exists (hc : Fintype.card I ≤ (Fintype.card J).choose k) :
    ∃ Z : I → Finset J, Function.Injective Z ∧ (∀ i, (Z i).card = k) ∧ EvenDegrees Z := by
  let W := (univ : Finset J).powersetCard k
  let C := (univ : Finset (I → Finset J)).filter
    (fun Z => Function.Injective Z ∧ ∀ i, (Z i).card = k)
  have he : Fintype.card I ≤ Fintype.card (↥W) := by simpa [W] using hc
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le he
  have hn : C.Nonempty :=
    ⟨fun i => (f i).val,mem_filter.mpr ⟨mem_univ _,fun _ _ h => f.injective (Subtype.ext h),
      fun i => (mem_powersetCard.mp (f i).property).2⟩⟩
  obtain ⟨Z,hz,hl⟩ := exists_min_image C energy hn
  obtain ⟨_,hi,hw⟩ := mem_filter.mp hz
  refine ⟨Z,hi,hw,?_⟩
  intro x y
  by_contra! hh
  obtain ⟨i,hf⟩ := exchange hi (show (columnsToRows Z y).card < (columnsToRows Z x).card
    from by omega)
  exact (fresh_improves hf hh).not_ge (hl _ (mem_filter.mpr
    ⟨mem_univ _,hf.injective hi,uniform_move hw i x y⟩))

theorem uniform_sum (hw : ∀ i, (Z i).card = k) :
    ∑ y, (columnsToRows Z y).card = Fintype.card I * k := by
  rw [← total_ones]
  simp [hw]

theorem EvenDegrees.upper (h : EvenDegrees Z) (hw : ∀ i, (Z i).card = k)
    (hu : Fintype.card I * k ≤ Fintype.card J * m) (x : J) :
    (columnsToRows Z x).card ≤ m := by
  by_contra! hh
  have he : ∑ _y : J, m < ∑ y, (columnsToRows Z y).card :=
    sum_lt_sum (fun y _ => by have := h x y; omega) ⟨x,mem_univ _,hh⟩
  rw [uniform_sum hw,sum_const,card_univ,smul_eq_mul] at he
  exact he.not_ge hu

theorem EvenDegrees.lower (h : EvenDegrees Z) (hw : ∀ i, (Z i).card = k)
    (hu : Fintype.card J * m ≤ Fintype.card I * k) (x : J) :
    m ≤ (columnsToRows Z x).card := by
  by_contra! hh
  have he : ∑ y, (columnsToRows Z y).card < ∑ _y : J, m :=
    sum_lt_sum (fun y _ => by have := h y x; omega) ⟨x,mem_univ _,hh⟩
  rw [uniform_sum hw,sum_const,card_univ,smul_eq_mul] at he
  exact he.not_ge hu

end Balance

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
