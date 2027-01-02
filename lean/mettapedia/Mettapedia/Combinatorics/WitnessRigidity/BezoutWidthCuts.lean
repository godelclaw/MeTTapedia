import Mettapedia.Combinatorics.WitnessRigidity.BezoutWidthFactor

/-!
# The necessary cut test over any commutative ring
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BezoutWidth
open Finset Matrix PrefixRank
open scoped Classical

variable {A B R : Type*} [CommRing R] {w : ℕ}

variable {E : Type*} {n m q : ℕ}

def Tests (f : Word E n → R) (w : ℕ) := ∀ j ≤ n, Through (cut f j) w

theorem through_split (f : Word E (m+q) → R) (h : Realizes f w) :
    Through (PrefixRank.split (m := m) (q := q) f) w := by
  obtain ⟨M,i,j,hM⟩ := h
  refine ⟨Matrix.of fun a r => run (fun t => M (Fin.castAdd q t)) a i r,
    Matrix.of fun r b => run (fun t => M (Fin.natAdd m t)) b r j,?_⟩
  ext a b
  simp [PrefixRank.split,hM,run_append,Matrix.mul_apply]

theorem necessary {f : Word E n → R} (h : Realizes f w) : Tests f w := by
  intro m hm
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hm
  have eq : cut f m = (PrefixRank.split (m := m) (q := q) f).submatrix
      (fun u i => u (Fin.castAdd q i)) (fun v j => v (Fin.natAdd m j)) := by
    ext u v
    exact congrArg f (slice_append u v)
  rw [eq]
  exact (through_split f h).sub _ _

def Together (f : A → Word E n → R) (w : ℕ) := ∀ j ≤ n, Through (joint f j) w

variable [Nonempty E]

theorem first {f : A → Word E (n+1) → R} (h : Together f w) :
    Through (front f) w := by
  let a := Classical.arbitrary E
  let row : A × E → A × Word E (n+1) := fun x => (x.1,PrefixRank.cons x.2 (fun _ => a))
  have eq : front f = (joint f 1).submatrix row (PrefixRank.cons a) := by
    ext x y
    have e : splice 0 (fun _ : Fin n => a) y = y := by funext i; simp [splice]
    simp only [front,joint,submatrix_apply,of_apply,row,splice_cons 0,e]
  rw [eq]
  exact (h 1 (by omega)).sub _ _

theorem mix [Fintype A] [Fintype E] {f : A → Word E (n+1) → R} (h : Together f w)
    (C : Matrix B (A × E) R) : Together (C * front f) w := by
  intro m hm
  obtain ⟨L,G,eq⟩ := h (m+1) (by omega)
  let c := PrefixRank.cons (Classical.arbitrary E) (n := n)
  let row (x : Word E n) (i : A × E) := (i.1,PrefixRank.cons i.2 x)
  let T : Matrix (B × Word E n) (Fin w) R :=
    Matrix.of fun x j => (C * L.submatrix (row x.2) id) x.1 j
  refine ⟨T,G.submatrix id c,?_⟩
  ext ⟨b,x⟩ y
  have e : (joint (C * front f) m) (b,x) y =
      (C * (joint f (m+1)).submatrix (row x) c) b y := by
    simp [joint,front,c,row,splice_cons,Matrix.mul_apply]
  have sub : (L * G).submatrix (row x) c = L.submatrix (row x) id * G.submatrix id c := rfl
  rw [e,eq,sub,← Matrix.mul_assoc]
  rfl

end Mettapedia.Combinatorics.WitnessRigidity.BezoutWidth
