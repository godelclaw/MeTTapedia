import Mettapedia.Combinatorics.WitnessRigidity.CutGapWiring

/-!
# A matrix lookup for arbitrary tables of even length

Diagonal products select two half-words. The matrix between them
can store an arbitrary value for each ordered pair.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CutGap
open Finset Matrix PrefixRank
open scoped Classical

variable {K R A U V W : Type*} [Field K] [CommRing R] [Algebra K R]
variable [AddCommGroup A] [Module K A] {w : ℕ}

variable {E : Type*} {n h : ℕ}

theorem diagonal_run (d : Fin n → E → Fin w → R) (x : Word E n) :
    run (fun i a => diagonal (d i a)) x = diagonal fun j => ∏ i, d i (x i) j := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have e := ih (fun i => d i.succ) (fun i => x i.succ)
    unfold run at *
    rw [List.ofFn_succ,List.prod_cons,e,diagonal_mul_diagonal]
    congr 1
    funext j
    rw [Fin.prod_univ_succ]

noncomputable def mask (e : Fin w ≃ Word E h) : Layers E R h w :=
  fun i a => diagonal fun j => if e j i = a then 1 else 0

def pick (j : Fin w) : Sq R w := diagonal fun i => if i = j then 1 else 0

theorem choose_word (e : Fin w ≃ Word E h) (x : Word E h) :
    run (mask (R := R) e) x = pick (e.symm x) := by
  unfold mask pick
  rw [diagonal_run]
  congr 1
  funext j
  simp [prod_ite_zero,← funext_iff,Equiv.eq_symm_apply]

def ones (R : Type*) [One R] (w : ℕ) : Sq R w := Matrix.of fun _ _ => 1

theorem lookup (B : Sq R w) (i j k l : Fin w) :
    (ones R w * pick (R := R) j * (B * pick (R := R) k * ones R w)) i l = B j k := by
  rw [Matrix.mul_apply,sum_eq_single j]
  · unfold pick
    rw [mul_diagonal,Matrix.mul_apply]
    simp [ones,mul_diagonal]
  · intro p _ hp
    simp [pick,mul_diagonal,hp]
  · simp

theorem table (f : Word E (h+h) → R) (e : Fin w ≃ Word E h) (i : Fin w)
    (hh : 0 < h) : Realizes f w := by
  let B : Sq R w := Matrix.of fun j k => f (Fin.append (e j) (e k))
  obtain ⟨L,hL⟩ := left (mask e) hh (ones R w)
  obtain ⟨M,hM⟩ := left (mask e) hh B
  obtain ⟨N,hN⟩ := right M hh (ones R w)
  apply block (n := h) (m := h) f (Fin.append L N) i i
  intro x y
  rw [joined,hL,hN,hM,choose_word,choose_word,lookup]
  simp [B]

theorem half [Fintype E] [Nonempty E] (f : Word E (h+h) → R) (hh : 0 < h) :
    Realizes f (Fintype.card E ^ h) := by
  let e : Fin (Fintype.card E ^ h) ≃ Word E h :=
    Fintype.equivOfCardEq (by simp [Word])
  exact table f e (e.symm (fun _ => Classical.arbitrary E)) hh

end Mettapedia.Combinatorics.WitnessRigidity.CutGap
