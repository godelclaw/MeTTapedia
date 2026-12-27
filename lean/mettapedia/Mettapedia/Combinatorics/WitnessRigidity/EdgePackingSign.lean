import Mettapedia.Combinatorics.WitnessRigidity.EdgePackingArray

/-!
# The ordinary rational rank of permutation signs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
open Matrix Finset

open Equiv
variable {K I L V : Type*} [Field K] [Fintype I] [DecidableEq I]
  [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V]
variable (P : Layout I L V)

def parity {Y : Type*} [Fintype Y] [DecidableEq Y] (p : Perm Y) : ℚ :=
  ((Perm.sign p : ℤ) : ℚ)

theorem parity_ne {Y : Type*} [Fintype Y] [DecidableEq Y] (p : Perm Y) : parity p ≠ 0 := by
  unfold parity
  exact_mod_cast (Perm.sign p).ne_zero

theorem flip_sign (b : Bool) : parity (flip b) = if b then -1 else 1 := by
  cases b <;> simp [parity,flip,Perm.sign_swap (show false ≠ true by decide)]

namespace Layout

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem extra_sign (t : Bool) : parity (P.extra t) = if t then -1 else 1 := by
  cases t <;> simp [parity,extra,Perm.sign_swap P.ne]

omit [Fintype V] [DecidableEq V] in
theorem wiring_sign (f : I → Bool) (t : Bool) :
    parity (P.wiring f t) = (∏ i, if f i then (-1 : ℚ) else 1) * (if t then -1 else 1) := by
  rw [← P.extra_sign t]
  simp_rw [← flip_sign]
  simp [parity,wiring,Perm.sign_sumCongr,Perm.sign_prodCongrRight]

def orientation (j : I → Tri) := parity ((P.src j).symm.trans (P.dst j))

omit [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] in
theorem orientation_ne (j : I → Tri) : P.orientation j ≠ 0 := parity_ne _

theorem label_sign (j : I → Tri) (f : I → Bool) (t : Bool) :
    parity (P.label j f t) = P.orientation j * parity (P.wiring f t) := by
  have e : P.label j f t = ((P.src j).symm.trans (P.dst j)).trans
      ((P.dst j).permCongr (P.wiring f t)) := by
    ext x
    simp [label]
  rw [e]
  simp [parity,orientation,Perm.sign_trans,Perm.sign_permCongr,mul_comm]

theorem sign_rank : P.signs.rank = 6 ^ Fintype.card I := by
  rw [← rank_signed]
  apply dense_rank (-1) (fun _ t => if t then -1 else 1)
    P.orientation (fun _ => 1) P.orientation_ne (fun _ => one_ne_zero)
    (fun _ => by simp) (fun _ => by norm_num)
  intro r c
  change parity (P.label _ _ _) = _
  rw [P.label_sign,P.wiring_sign]
  ring

end Layout

end Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
