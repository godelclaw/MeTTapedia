import Mettapedia.Combinatorics.WitnessRigidity.PublicDepthClass
import Mettapedia.Combinatorics.WitnessRigidity.PublicDepthRealize

/-!
# Matched bounds up to an additive constant in the number of moves
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
open Set Interleaving Interleaving.Tree Interleaving.Three
open scoped Classical
variable {m n d : ℕ} {f g : Game}
theorem capacity (d : ℕ) :
    ∃ (A : Type) (_ : Fintype A) (tag : Game → A),
      Adequate d tag ∧ Fintype.card A + 3 ≤ tower (3+d) := by
  induction d with
  | zero => exact ⟨_,inferInstance,leaf,leaf_ok,by decide⟩
  | succ d ih =>
    obtain ⟨A,_,tag,h,hs⟩ := ih
    refine ⟨_,inferInstance,refineTag tag,refine_ok h,?_⟩
    rw [← Nat.add_assoc,tower,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool,Fintype.card_set]
    have hh := Nat.pow_le_pow_right (n := 2) (by decide) hs
    have hu := Nat.pow_pos (n := Fintype.card A) (a := 2) (by decide)
    rw [pow_add] at hh
    omega

theorem distinct {Y : Type*} {R : Fin n → Y → Prop}
    (hs : ∀ i j, (∀ y, R i y → R j y) → i = j) (h : realizes d R) :
    n + 3 ≤ tower (3+d) := by
  obtain ⟨g,b,hg,_,_,_,hr⟩ := h
  obtain ⟨A,_,t,ht,hh⟩ := capacity d
  have he : Function.Injective (t ∘ g) := by
    intro i j h
    have hj := ht _ _ (hg i) (hg j) h
    exact hs i j fun y hy => (hr j y).mp (Tree.replace ((hr i y).mpr hy) hj)
  have hn := Fintype.card_le_of_injective (t ∘ g) he
  rw [Fintype.card_fin] at hn
  omega

theorem depth_needed (h : realizes d (fun i j : Fin n => i = j)) :
    n + 3 ≤ tower (3+d) :=
  distinct (fun i _ h => (h i rfl).symm) h

end Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
