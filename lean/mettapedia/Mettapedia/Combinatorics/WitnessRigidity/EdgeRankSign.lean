import Mettapedia.Combinatorics.WitnessRigidity.EdgeRankOdd

/-!
# Transport the parity calculation through the integers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeRank
open Matrix Finset EdgePacking
open scoped Classical

open Equiv
variable {K I L V : Type*} [Field K] [Fintype I] [DecidableEq I]
  [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V]

def signValue (K : Type*) [Field K] {Y : Type*} [Fintype Y] [DecidableEq Y] (p : Perm Y) : K :=
  ((Perm.sign p : ℤ) : K)

theorem sign_ne {Y : Type*} [Fintype Y] [DecidableEq Y] (p : Perm Y) :
    signValue K p ≠ 0 := by
  exact ((Perm.sign p).map (Int.castRingHom K).toMonoidHom).ne_zero

variable (P : Layout I L V)

theorem label (j : I → Tri) (f : I → Bool) (t : Bool) :
    signValue K (P.label j f t) = signValue K ((P.src j).symm.trans (P.dst j)) *
       ((∏ i, if f i then (-1 : K) else 1) * (if t then -1 else 1)) := by
  let Q := (P.src j).symm.trans (P.dst j)
  have e : (Perm.sign (P.label j f t) : ℤ) = (Perm.sign Q : ℤ) *
      ((∏ i, if f i then (-1 : ℤ) else 1) * (if t then -1 else 1)) := by
    apply Int.cast_injective (α := ℚ)
    have h := P.label_sign j f t
    rw [P.wiring_sign] at h
    simpa [Layout.orientation,parity,Q] using h
  unfold signValue
  rw [e]
  simp [Q]

theorem signed_rank (odd : (2 : K) ≠ 0) :
    (test P.board (signValue K)).rank = 6 ^ Fintype.card I := by
  rw [← rank_odd odd]
  have ne : (-1 : K) ≠ 1 := fun e => odd (by rw [show (2 : K) = 1+1 by norm_num,← neg_eq_iff_add_eq_zero]; exact e)
  apply dense_rank (-1) (fun _ t => if t then -1 else 1)
    (fun j => signValue K ((P.src j).symm.trans (P.dst j))) (fun _ => 1)
    (fun _ => sign_ne _) (fun _ => one_ne_zero) (fun _ => one_ne_zero) (fun _ => ne)
  intro r c
  change signValue K (P.label _ _ _) = _
  rw [label]
  ring

end Mettapedia.Combinatorics.WitnessRigidity.EdgeRank
