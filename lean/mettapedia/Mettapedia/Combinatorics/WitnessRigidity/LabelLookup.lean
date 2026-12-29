import Mettapedia.Combinatorics.WitnessRigidity.LabelBudget

/-!
# Two affine stages with a logarithmic number of cells
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

abbrev Letter (t : ℕ) := Fin t → Fin 2

def indexBits (t : ℕ) := Nat.clog 2 (2*t)

abbrev Index (t : ℕ) := Letter (indexBits t)

abbrev Table (Y : Type*) (t : ℕ) :=
  Seed Y (Index t) × (Index t → Seed Y (Letter t))

theorem letters (t : ℕ) : Fintype.card (Letter t) = 2^t := by simp [Letter]

theorem cells {t : ℕ} (ht : 0 < t) :
    2*t ≤ Fintype.card (Index t) ∧ Fintype.card (Index t) < 4*t := by
  rw [letters]
  have hv : 1 < 2*t := by omega
  have hp := Nat.clog_pos (by decide : 1 < 2) hv
  have hu := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hv
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  rw [show indexBits t = (Nat.clog 2 (2*t)).pred + 1 from
    (Nat.succ_pred_eq_of_pos hp).symm,pow_succ]
  omega

variable {Y : Type*} [Fintype Y] {t : ℕ}

def lookup (w : Table Y t) (y : Bits Y) := label (w.2 (label w.1 y)) y

theorem lookup_raw (ht : 0 < t) :
    DeletionBound (lookup (Y := Y) (t := t))
      (cost (Fintype.card (Index t)) (2^t-1)+1) := by
  have hq : 1 < 2^t := Nat.one_lt_pow ht.ne' (by decide)
  have he : Fintype.card (Index t) = Fintype.card (Index t)-1+1 :=
    (Nat.sub_add_cancel Fintype.card_pos).symm
  have hr := regular (I := Y) (L := Letter t)
  rw [letters] at hr
  exact split_loss ((regular (I := Y) (L := Index t)).collisions he) hr
    (by omega) (letters t).le ht (cells ht).1

theorem lookup_deletions (ht : 0 < t) :
    DeletionBound (lookup (Y := Y) (t := t)) (24*t*2^t) := by
  apply (lookup_raw ht).mono
  have he := (cells ht).2
  have hq : 1 < 2^t := Nat.one_lt_pow ht.ne' (by decide)
  have hh : 2^t - 1 + 1 = 2^t := by omega
  unfold cost
  nlinarith only [show Fintype.card (Index t) + 1 ≤ 4*t from he,Nat.mul_le_mul_right (2^t-1) he.le,
    congrArg (fun x => t*x) hh,Nat.mul_le_mul_left t (show 2 ≤ 2^t from hq)]

theorem lookup_complete {K : Type*} [Fintype K] (ht : 0 < t)
    (F : K → Finset (Bits Y))
    (hr : Fintype.card K * (24*t*2^t) < 2^Fintype.card Y) :
    ∃ (w : Table Y t) (d : Bits Y), Complete (lookup w) F d := by
  exact (lookup_deletions ht).exists_complete F (by simpa [Bits] using hr)

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
