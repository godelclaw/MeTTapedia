import Mettapedia.Combinatorics.WitnessRigidity.IntegralPermanentIdentity

/-!
# Exact integer tensor rank of the permanent at every odd scale
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralPermanent
open Finset FrameCount
open scoped Classical

variable {n : ℕ} {T : Type*} [Fintype T]

noncomputable section

def kept (n : ℕ) : Finset (Finset (Fin n)) :=
  univ \ univ.image (fun i : Fin n => ({i} : Finset (Fin n)))

theorem kept_card (n : ℕ) : (kept n).card = 2^n-n := by
  have a : Function.Injective (fun i : Fin n => ({i} : Finset (Fin n))) := by
    intro i j h
    simpa using h
  rw [kept,card_sdiff_of_subset (subset_univ _),card_image_of_injective _ a,
    card_univ,card_univ,Fintype.card_finset,Fintype.card_fin]

theorem shortened (n : ℕ) :
    Formula (1:ℤ) (fun S : ↥(kept n) => weight S.val) (fun S => factor S.val) := by
  intro u
  rw [sum_coe_sort (kept n) (fun S => weight S * ∏ i, factor S i (u i))]
  refine Eq.trans (sum_subset (subset_univ (kept n)) ?_) (signed u)
  intro x _ h
  have e : ∃ a : Fin n, ({a} : Finset (Fin n)) = x := by simpa [kept] using h
  obtain ⟨a,rfl⟩ := e
  rw [singleton_zero, mul_zero]

theorem upper (d : ℤ) (n : ℕ) : Decomposition d n (2^n-n) := by
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe (kept n)).trans (kept_card n))).symm
  refine ⟨fun i => d * weight (e i).val,fun i => factor (e i).val,?_⟩
  intro u
  simp_rw [mul_assoc,← mul_sum]
  have h := shortened n u
  rw [Fintype.sum_equiv e _ (fun S => weight S.val * ∏ i, factor S.val i (u i)) (fun _ => rfl),h]
  simp [mul_ite]

theorem odd_exact {d : ℤ} (a : Odd d) (n : ℕ) :
    IsLeast {r | Decomposition d n r} (2^n-n) := by
  refine ⟨upper d n,?_⟩
  rintro r ⟨c,A,h⟩
  simpa only [Fintype.card_fin] using odd_floor h a

theorem four :
    IsLeast {r | Decomposition (1:ℤ) 4 r} 12 := by
  exact odd_exact (by norm_num) 4

theorem binary_exact (n : ℕ) : IsLeast {r | Decomposition (1:F) n r} (2^n-n) := by
  obtain ⟨c,A,h⟩ := upper 1 n
  have e := cast_formula h F
  rw [Int.cast_one] at e
  refine ⟨⟨_,_,e⟩,?_⟩
  rintro r ⟨b,B,g⟩
  simpa only [Fintype.card_fin] using binary_floor g one_ne_zero

end

end Mettapedia.Combinatorics.WitnessRigidity.IntegralPermanent
