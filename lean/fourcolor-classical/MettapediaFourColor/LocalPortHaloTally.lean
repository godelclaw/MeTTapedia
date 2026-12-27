import MettapediaFourColor.LocalPortHaloRepeat

/-!
# Counting actual vertices in a chain

When the pole terms have been set to zero within a block, the
two row sums count exactly its vertices. There are just two
remaining entries in the sum over the complete graph.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces EndPiece
variable {I : Type} {s : Equiv.Perm I} {i j : I}

open Place
variable {k : ℕ}

variable [Fintype I]

def mass (f : Node k I → ℕ) (j : Fin (k + 1)) :=
  score false (cut f j false) + score false (cut f j true)

theorem half (f : Node k I → ℕ) (j : Fin (k + 1)) (b : Bool) :
    (∑ t : Fin 6, ∑ i, f (.inr (j,b,t,i))) = score false (cut f j b) := by
  simp [score,row,cut,site,Fin.sum_univ_succ]
  omega

theorem tally (f : Node k I → ℕ) :
    (∑ v, f v) = f (.inl false) + f (.inl true) + ∑ j, mass f j := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool,add_comm (f (.inl true)) (f (.inl false)),
    Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact ((congrArg₂ Nat.add (half f j true) (half f j false))).trans (add_comm _ _)

theorem mark_count (k : ℕ) :
    (∑ v : Node k I, takeSet v) = 2 + (k + 1) * (4 * Fintype.card I) := by
  rw [tally]
  have entry (j : Fin (k + 1)) (b : Bool) :
      score false (cut (takeSet (I := I)) j b) = 2 * Fintype.card I := by
    simp [score,cut,row,site,takeSet,project,marked,rowAt,center,two_mul]
  simp only [mass,entry,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rw [show 2 * Fintype.card I + 2 * Fintype.card I = 4 * Fintype.card I by omega]
  rfl

theorem choice.bound {f : Node k I → ℕ} (a : choice s k f) (move : ∀ i, s i ≠ i)
    (j : Fin (k + 1)) : mass f j ≤ 4 * Fintype.card I := by
  have b (z) := (a.read move j z).open_bound (by simp [cut])
  unfold mass
  have := b false
  have := b true
  omega

theorem choice.maximum {f : Node k I → ℕ} (a : choice s k f) (move : ∀ i, s i ≠ i) :
    ∑ v, f v ≤ ∑ v : Node k I, takeSet v := by
  have b : (∑ j, mass f j) ≤ ∑ _ : Fin (k + 1), 4 * Fintype.card I :=
    Finset.sum_le_sum (fun j _ => a.bound move j)
  rw [tally,mark_count]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at b
  exact Nat.add_le_add (Nat.add_le_add (a.1 _) (a.1 _)) b
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
