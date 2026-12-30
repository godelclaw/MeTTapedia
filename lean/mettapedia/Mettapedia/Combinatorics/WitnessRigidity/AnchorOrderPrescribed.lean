import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderColorable

/-!
# A finite family of prescribed Boolean restrictions can be avoided simultaneously
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Pairing

variable {I H P K U V W X Y : Type*} {n a b : ℕ}

variable [Fintype X] [Fintype Y]

def cylinder (T : Finset X) (p : X → Prop) : Finset (X → Bool) :=
  univ.filter (fun f => ∀ x ∈ T, (f x = true ↔ p x))

theorem prescribed (T : Finset X) (p : X → Prop) :
    (cylinder T p).card * 2^T.card ≤ 2^Fintype.card X := by
  let V := univ \ T
  let r (f : ↥(cylinder T p)) (x : ↥V) := f.val x
  have hi : Function.Injective r := by
    intro f g he
    apply Subtype.ext
    funext x
    by_cases h : x ∈ T
    · have ha := (mem_filter.mp f.property).2 x h
      have hb := (mem_filter.mp g.property).2 x h
      exact Bool.eq_iff_iff.mpr (ha.trans hb.symm)
    exact congrFun he ⟨x,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩
  have hl := Fintype.card_le_of_injective r hi
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_coe,Fintype.card_bool] at hl
  have hh := Nat.mul_le_mul_right (2^T.card) hl
  rwa [← pow_add,show V.card + T.card = Fintype.card X from
    (card_sdiff_add_card_eq_card (subset_univ T)).trans card_univ] at hh

theorem avoid (T : Y → Finset X) (p : Y → X → Prop) (h : ∀ y, (T y).card = a)
    (hu : Fintype.card Y < 2 ^ a) :
    ∃ f : X → Bool, ∀ y, ¬∀ x ∈ T y, (f x = true ↔ p y x) := by
  let B (y) := cylinder (T y) (p y)
  have he (y) (_ : y ∈ univ) : (B y).card * 2^a ≤ 2^Fintype.card X := by
    simpa only [h y] using prescribed (T y) (p y)
  have hh : (univ.biUnion B).card < (univ : Finset (X → Bool)).card := by
    apply card_biUnion_le.trans_lt
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^a))
    rw [sum_mul]
    apply (sum_le_sum he).trans_lt
    rw [sum_const,card_univ,smul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_bool,mul_comm]
    exact Nat.mul_lt_mul_of_pos_left hu (by positivity)
  obtain ⟨f,_,hf⟩ := exists_mem_notMem_of_card_lt_card hh
  exact ⟨f,fun y hy => hf (mem_biUnion.mpr ⟨y,mem_univ _,mem_filter.mpr ⟨mem_univ _,hy⟩⟩)⟩

end Pairing
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
