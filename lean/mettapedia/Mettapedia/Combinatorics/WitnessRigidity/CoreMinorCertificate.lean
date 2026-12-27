import Mettapedia.Combinatorics.WitnessRigidity.CoreMinorInverse

/-!
# Transfer decoded minors to the original doubled-row matrices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CoreMinor
open Finset Matrix SubsetTest ResidualKernel SquarePair
open scoped Classical

variable {K V A : Type*} [Field K] [Fintype V] [DecidableEq V]
  [CommRing A] [Algebra K A] {n t h r : ℕ}

abbrev SliceList (n r : ℕ) := Fin r → List (Fin n)

def indices (n t r code : ℕ) [NeZero n] : SliceList n r :=
  fun i => List.ofFn fun j : Fin t => Fin.ofNat n (code / n ^ (i.val*t+j.val))

def valid (t : ℕ) (s : SliceList n r) :=
  (List.finRange r).all fun i => decide ((s i).Nodup ∧ (s i).length = t)

theorem data {s : SliceList n r} (hs : valid t s) (i : Fin r) :
    (s i).Nodup ∧ (s i).length = t :=
  of_decide_eq_true (List.all_eq_true.mp hs i (by simp))

def select (s : SliceList n r) (hs : valid t s) (i : Fin r) : Slice (Fin n) t :=
  ⟨(s i).toFinset,by rw [List.toFinset_card_of_nodup (data hs i).1,(data hs i).2]⟩

def cells (a : Fin h → Row n) (s u : SliceList n r) (b : Table) :=
  (List.finRange r).all fun i => (List.finRange r).all fun j =>
    decide (cell a (s i) (u j) = b i.val j.val)

theorem verify (a : Fin h → Row n) (s u : SliceList n r) (c b : Table)
    (k : ℕ) (size : 2*t+2*h = n) (hs : valid t s) (hu : valid t u)
    (values : cells a s u b) (inv : inverse r k c b) (odd : (2 : K) ≠ 0) :
    r ≤ (matrix t (twiceRows (castRows K a))).rank := by
  let M := matrix t (twiceRows (castRows K a))
  have eq : M.submatrix (select s hs) (select u hu) = (mat r b).map (Int.castRingHom K) := by
    ext i j
    have e := of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp values i (by simp)) j (by simp))
    unfold M
    rw [submatrix_apply,entry (Concrete.laws (K := K)) a _ _
      (data hs i).1 (data hu j).1 _ _ rfl rfl size,e]
    rfl
  exact (sufficient c b k inv odd).trans (eq ▸ rank_submatrix_le M (select s hs) (select u hu))

end Mettapedia.Combinatorics.WitnessRigidity.CoreMinor
