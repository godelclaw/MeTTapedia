import Mettapedia.Combinatorics.WitnessRigidity.CentralTraceCuts

/-!
# At most one extra vertex per internal layer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
open Finset Matrix PrefixRank BezoutWidth
open scoped Classical

variable {E F R : Type*} [CommRing R] {n a b s t i j : ℕ}

theorem split_bound {f : List E → R} (test : Through (face f i j) t) :
    Through (PrefixRank.split (m := i) (q := j) (lift f)) (t+1) := by
  rw [decompose]
  exact plus (before_bound test) (Through.one _ _)

theorem cut_bound {f : List E → R} (le : i ≤ n)
    (test : Through (face f i (n-i)) t) :
    Through (cut (lift (n := n) f) i) (t+1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left] at test
  have eq : cut (lift (n := i+j) f) i =
      (PrefixRank.split (m := i) (q := j) (lift f)).submatrix
        (fun u p => u (Fin.castAdd j p)) (fun v q => v (Fin.natAdd i q)) := by
    ext x y
    exact congrArg (lift f) (slice_append x y)
  rw [eq]
  exact (split_bound test).sub _ _

def internal (n : ℕ) (w : ℕ → ℕ) := ∑ i ∈ range n, w (i+1)

theorem upper [Fintype E] [IsBezout R] {f : List E → R} (h : Short (n+1) f)
    (w : ℕ → ℕ) (test : ∀ i, 0 < i → i ≤ n → Through (face f i (n+1-i)) (w i)) :
    Traces (n+1) f (2 + internal n w + n) := by
  have p := synthesis (lift (n := n+1) f) (fun j => w (j+1) + 1)
    (fun j hj => cut_bound (by omega) (test (j+1) (by omega) hj))
  refine ⟨_,?_,section_lift h⟩
  have e : 1 + (∑ j ∈ range n, (w (j+1)+1)) + 1 = 2 + internal n w + n := by
    rw [internal,sum_add_distrib]
    simp
    omega
  rwa [e] at p

theorem finite_rows {I J : Type*} [Fintype I] (A : Matrix I J R) :
    Through A (Fintype.card I) := by
  let e := Fintype.equivFin I
  refine ⟨Matrix.of fun i j => if e i = j then 1 else 0,Matrix.of fun j => A (e.symm j),?_⟩
  ext i j
  simp [Matrix.mul_apply,ite_mul,e]

theorem realizable [Fintype E] [IsBezout R] {f : List E → R} (h : Short (n+1) f) :
    ∃ t, Traces (n+1) f t :=
  ⟨_,_,synthesis (lift f) (fun _ => Fintype.card (Word (Option E) (n+1)))
    (fun _ _ => finite_rows _),section_lift h⟩

end Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
