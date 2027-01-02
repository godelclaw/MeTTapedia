import Mettapedia.Combinatorics.WitnessRigidity.CentralTraceLayered

/-!
# Different budgets at different cuts

A prefix basis is chosen inside the actual row module. Taking
linear combinations of the residual rows cannot increase any
later inner rank.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
open Finset Matrix PrefixRank BezoutWidth
open scoped Classical

variable {E F R : Type*} [CommRing R] {n a b s t i j : ℕ}

variable [Nonempty E]

theorem front_cut (f : Fin a → Word E (n+1) → R)
    (test : Through (joint f 1) b) : Through (front f) b := by
  let d := Classical.arbitrary E
  let row : Fin a × E → Fin a × Word E (n+1) :=
    fun p => (p.1,PrefixRank.cons p.2 (fun _ => d))
  have eq : front f = (joint f 1).submatrix row (PrefixRank.cons d) := by
    ext x y
    have e : splice 0 (fun _ : Fin n => d) y = y := by funext l; simp [splice]
    simp only [front,joint,submatrix_apply,of_apply,row,splice_cons 0,e]
  rw [eq]
  exact test.sub _ _

variable [Fintype E]

theorem residual (f : Fin a → Word E (n+1) → R)
    (C : Matrix (Fin b) (Fin a × E) R)
    (test : Through (joint f (j+1)) t) :
    Through (joint (C * front f) j) t := by
  obtain ⟨L,G,eq⟩ := test
  let c := PrefixRank.cons (Classical.arbitrary E) (n := n)
  let row (x : Word E n) (i : Fin a × E) := (i.1,PrefixRank.cons i.2 x)
  let T : Matrix (Fin b × Word E n) (Fin t) R :=
    Matrix.of fun x k => (C * L.submatrix (row x.2) id) x.1 k
  refine ⟨T,G.submatrix id c,?_⟩
  ext ⟨u,x⟩ y
  have e : (joint (C * front f) j) (u,x) y =
      (C * (joint f (j+1)).submatrix (row x) c) u y := by
    simp [joint,front,c,row,splice_cons,Matrix.mul_apply]
  have sub : (L * G).submatrix (row x) c = L.submatrix (row x) id * G.submatrix id c := rfl
  rw [e,eq,sub,← Matrix.mul_assoc]
  rfl

variable [IsBezout R]

theorem construct (f : Fin a → Word E (n+1) → R) (w : ℕ → ℕ)
    (test : ∀ j < n, Through (joint f (j+1)) (w j)) :
    Layered f (a + (∑ j ∈ range n, w j) + 1) := by
  induction n generalizing a w with
  | zero => simpa using single f
  | succ n ih =>
    obtain ⟨L,C,e⟩ := (recoverable_iff _).mpr
      (front_cut f (test 0 (Nat.succ_pos n)))
    let g : Fin (w 0) → Word E (n+1) → R := C * front f
    have tail := ih g (fun j => w (j+1))
      (fun j hj => residual f C (test _ (Nat.succ_lt_succ hj)))
    rw [sum_range_succ',show a + ((∑ j ∈ range n, w (j+1)) + w 0) + 1 =
      a + (w 0 + (∑ j ∈ range n, w (j+1)) + 1) by omega]
    exact .step (fun x => Matrix.of fun i j => L (i,x) j) tail
      (fun i x y => congrArg (fun M => M (i,x) y) e)

theorem synthesis (f : Word E (n+1) → R) (w : ℕ → ℕ)
    (test : ∀ j < n, Through (cut f (j+1)) (w j)) :
    Produces f (1 + (∑ j ∈ range n, w j) + 1) :=
  construct (fun _ : Fin 1 => f) w (fun j hj => (test j hj).sub Prod.snd id)

end Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
