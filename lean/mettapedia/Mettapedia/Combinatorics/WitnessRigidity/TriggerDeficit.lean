import Mettapedia.Combinatorics.WitnessRigidity.TriggerLoss

/-!
# A lower bound on the deficit in terms of essential supports
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
open Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E F : Finset I} {i j : I}
variable {x y : Pair I} {X Y : Finset (Pair I)} {a b : Option Bool}
variable {P Q : Finset I → Prop}

theorem deficit (hp : Antitone P) (hq : Antitone Q)
    (he : E ⊆ S) (hf : F ⊆ S) (hi : i ∈ E) (_hj : i ∈ F)
    (ho : Pivot P i (E.erase i)) (hk : Pivot Q i (F.erase i)) :
    tally S (fun x => P (active x) ∧ Q (passive x)) + 2^(S \ (E ∪ F)).card ≤
      tally S (fun x => P (active x) ∧ Q (active x)) := by
  let U := switches S E F i
  have hu : U ⊆ S := (erase_subset _ _).trans
    (union_subset (inter_subset_left.trans he) sdiff_subset)
  rw [← first,← last]
  apply le_trans _ (increase hp hq (insert_subset (he hi) hu) (Subset.refl _))
  rw [gain hp hq (he hi) (show i ∉ U from notMem_erase _ _)]
  apply Nat.add_le_add (increase hp hq (empty_subset _) hu)
  let W := (S \ (E ∪ F)).powerset
  let m := fun x => mark (Pivot P i (active x) ∧ Pivot Q i (other U x))
  have hs : W.image (choice E F i) ⊆ cube (S.erase i) :=
    image_subset_iff.mpr fun _ ht => choice_in he hf hi (mem_powerset.mp ht)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := m) hs (fun _ _ _ => Nat.zero_le _))
  rw [sum_image (choice_inj S E F i)]
  have hw (T) (ht : T ∈ W) : m (choice E F i T) = 1 := by
    have hh := choice_other hi (mem_powerset.mp ht)
    have ha : active (choice E F i T) = E.erase i := painted _ _
    simp [m,U,mark,ha,hh,ho,hk]
  rw [sum_congr rfl hw,sum_const,smul_eq_mul,mul_one,card_powerset]

variable {Γ : Finset I → Prop} {σ : Finset I → Bool} {b₁ : Bool}

omit [Fintype I] in
theorem shade_pivot (he : shade Γ σ b₁ E) (hi : i ∈ E) :
    Pivot (Ban (shade Γ σ b₁)) i (E.erase i) := by
  constructor
  · intro U hu hh
    exact he.1.2 U ⟨hu.trans (erase_subset _ _),fun h => notMem_erase _ _ (hu (h hi))⟩ hh.1.1
  rw [insert_erase hi]
  exact fun h => h E (Subset.refl _) he

theorem orientation_loss (he : E ⊆ S) (hf : F ⊆ S) (hi : i ∈ E) (hj : i ∈ F)
    (ho : shade Γ σ true E) (hk : shade Γ σ false F) :
    (oriented S Γ σ).card + 2^(S \ (E ∪ F)).card ≤ (model S Γ).card := by
  have h := deficit (ban_anti _) (ban_anti _) he hf hi hj (shade_pivot ho hi) (shade_pivot hk hj)
  have heq : (fun x : Pair I => Ban (shade Γ σ true) (active x) ∧
      Ban (shade Γ σ false) (active x)) = (fun x => Ban Γ (active x)) :=
    funext fun _ => propext (shades _ _ _)
  rw [heq] at h
  exact h

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
