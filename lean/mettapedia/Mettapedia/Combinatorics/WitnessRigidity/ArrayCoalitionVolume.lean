import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionNoise

/-!
# The sphere inequality for recovery with coordinate errors
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies
variable {I : Type} [Fintype I] {V A B : Finset (Finset I)}
variable {i x y : I} {d : ℕ} {u : Bool}
variable {C : Family I I} {t : ℕ}
variable {M : Type} [Fintype M]
variable [Nonempty M] {s : ℝ} {a b : I → Bool}


def volume (n t : ℕ) := ∑ k ∈ range (t+1), n.choose k
def ball (t : ℕ) (b : I → Bool) := univ.filter fun a => closeWord t a b

theorem error_inj (b : I → Bool) : Function.Injective fun a => diffSet a b := by
  intro a c h
  dsimp only at h
  funext i
  have he : i ∈ diffSet a b ↔ i ∈ diffSet c b := by rw [h]
  simp only [diffSet,mem_filter,mem_univ,true_and] at he
  revert he
  cases a i <;> cases b i <;> cases c i <;> decide

theorem sphere (t : ℕ) (b : I → Bool) : (ball t b).card ≤ volume (Fintype.card I) t := by
  let B (k : ℕ) := powersetCard k (univ : Finset I)
  have he : (ball t b).image (fun a => diffSet a b) ⊆ (range (t+1)).biUnion B := by
    intro S hs
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
    have hh : (diffSet a b).card ≤ t := (mem_filter.mp ha).2
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_iff.mpr hh),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  rw [← card_image_of_injective _ (error_inj b)]
  refine (card_le_card he).trans (card_biUnion_le.trans ?_)
  simp [volume,B]

theorem union_bound (D : Finset (I → Bool)) (t : ℕ) :
    (covered (closeWord t) D).card ≤ D.card * volume (Fintype.card I) t := by
  have he : covered (closeWord t) D = D.biUnion (ball t) := by
    ext a
    simp [mem_covered,ball]
  rw [he]
  refine card_biUnion_le.trans ((sum_le_sum (fun b _ => sphere t b)).trans ?_)
  rw [sum_const,smul_eq_mul]

omit [Nonempty M] in
theorem error_bound (h : Attain M (closeWord (I := I) t) s) :
    (2:ℝ)^Fintype.card I * s ≤
      (Fintype.card M : ℝ) * volume (Fintype.card I) t := by
  obtain ⟨D,hd,hs⟩ := h
  have he := (union_bound D t).trans (Nat.mul_le_mul_right _ hd)
  simp only [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] at hs
  exact hs.trans (by exact_mod_cast he)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
