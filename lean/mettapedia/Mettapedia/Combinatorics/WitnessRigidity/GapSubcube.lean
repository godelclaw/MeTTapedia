import Mettapedia.Combinatorics.WitnessRigidity.GapSelection

/-!
# Count the smallest free subcubes that witness a forbidden exposure
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RereadGap
open Finset CrossRead CrossMass
open scoped Classical

noncomputable section


variable {A L V K : Type*} [Fintype A]

def forget (L : Type*) (S : Finset A) (y : A → L) (a : (univ \ S : Finset A)) := y a

theorem forget_eq {S : Finset A} {y d : A → L} :
    forget L S y = forget L S d ↔ ∀ i ∉ S, y i = d i := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩
  · intro h
    funext a
    exact h a (mem_sdiff.mp a.property).2

variable [Fintype L] [Fintype K]

variable [Nonempty L]

theorem subcube_cost (t : ℕ) (h : (Fintype.card A).choose t * Fintype.card K <
    Fintype.card L ^ t) :
    (∑ S ∈ univ.filter (fun S : Finset A => ¬ S.card ≠ t),
      Fintype.card K * Fintype.card (↥(univ \ S : Finset A) → L)) <
      Fintype.card (A → L) := by
  have he : univ.filter (fun S : Finset A => ¬ S.card ≠ t) = univ.powersetCard t := by
    ext S
    simp
  rw [he,Fintype.card_fun]
  have hu (S : Finset A) (hs : S ∈ univ.powersetCard t) :
      Fintype.card (↥(univ \ S : Finset A) → L) =
        Fintype.card L ^ (Fintype.card A - t) := by
    rw [Fintype.card_fun,Fintype.card_coe,card_sdiff_of_subset (subset_univ _),
      card_univ,(mem_powersetCard.mp hs).2]
  rw [sum_congr rfl (fun S hS => congrArg (Fintype.card K * ·) (hu S hS)),
    sum_const,smul_eq_mul,card_powersetCard,card_univ,← mul_assoc]
  rcases le_or_gt t (Fintype.card A) with ht|ht
  · exact (Nat.mul_lt_mul_of_pos_right h (pow_pos Fintype.card_pos _)).trans_eq
      (by rw [← pow_add,Nat.add_sub_of_le ht])
  · rw [Nat.choose_eq_zero_of_lt ht,zero_mul,zero_mul]
    exact pow_pos Fintype.card_pos _

theorem subcube_avoid (e : (A → L) → V) (F : K → Finset V)
    (t : ℕ) (h : (Fintype.card A).choose t * Fintype.card K < Fintype.card L ^ t) :
    ∃ d, ∀ T : Finset A, t ≤ T.card → ∀ k, ¬ exposed (forget L) e F T k d := by
  obtain ⟨d,hd⟩ := avoid (forget L) e F (fun S => S.card ≠ t) (by
    convert subcube_cost t h using 1
    exact sum_congr (by ext; simp) (fun _ _ => rfl))
  refine ⟨d,fun T ht k hk => ?_⟩
  obtain ⟨S,hs,hh⟩ := le_card_iff_exists_subset_card.mp ht
  apply hd S (not_not.mpr hh) k
  refine ⟨hk.1,fun y hy he => hk.2 y hy (forget_eq.mpr ?_)⟩
  exact fun i hi => forget_eq.mp he i (fun hu => hi (hs hu))

end

end Mettapedia.Combinatorics.WitnessRigidity.RereadGap
