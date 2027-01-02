import Mettapedia.Combinatorics.WitnessRigidity.CentralTraceFactor

/-!
# One factorization for the entire dehomogenized Hankel matrix

Charge an empty ordinary prefix to the current vertex. For a
nonempty prefix, the first edge either emits the central letter
or consumes the first ordinary letter. Both branches use the
same suffix factor.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
open Finset Matrix PrefixRank BezoutWidth
open scoped Classical

variable {E F R : Type*} [CommRing R] {n a b s t i j : ℕ}

def move {I : Type*} (M : Option E → Matrix (Fin a) (Fin b) R)
    (L : Matrix (Fin b × List E) I R) : Matrix (Fin a × List E) I R :=
  Matrix.of fun p k =>
    match p.2 with
    | [] => 0
    | x :: u => (∑ j, M none p.1 j * L (j,x::u) k) +
        ∑ j, M (some x) p.1 j * L (j,u) k

theorem move_mul (M : Option E → Matrix (Fin a) (Fin b) R)
    (L : Matrix (Fin b × List E) (Fin s) R) (G : Matrix (Fin s) (List E) R) :
    move M L * G = move M (L * G) := by
  ext ⟨i,u⟩ v
  cases u with
  | nil => simp [move,Matrix.mul_apply]
  | cons x u =>
    simp only [move,Matrix.mul_apply,of_apply,add_mul,sum_mul,sum_add_distrib,
      Finset.mul_sum,mul_assoc]
    exact congrArg₂ (· + ·) sum_comm sum_comm

theorem step_hankel {f : Fin a → Word (Option E) (n+1) → R}
    {g : Fin b → Word (Option E) n → R}
    (M : Option E → Matrix (Fin a) (Fin b) R)
    (eq : ∀ i x y, f i (PrefixRank.cons x y) = ∑ j, M x i j * g j y)
    (ih : Through (hankel fun j => collect (g j)) t) :
    Through (hankel fun i => collect (f i)) (a+t) := by
  let A := fun i => collect (f i)
  let B := hankel fun j => collect (g j)
  have tail : Through (move M B) t := by
    obtain ⟨L,G,e⟩ := ih
    exact ⟨move M L,G,by rw [move_mul,← e]⟩
  suffices e : hankel A = (Matrix.of fun p : Fin a × List E => fun v =>
      if p.2 = [] then A p.1 v else 0) + move M B from
    e.symm ▸ plus (empty_rows A) tail
  ext ⟨i,u⟩ v
  cases u with
  | nil => simp [move,hankel]
  | cons x u =>
    have h (z) : (f i ∘ PrefixRank.cons z) = fun y => ∑ j, M z i j * g j y :=
      funext (eq i z)
    simp [move,A,B,hankel,collect,h,collect_linear]

theorem all_words {g : Fin a → Word (Option E) n → R}
    (p : Layered g s) : Through (hankel fun i => collect (g i)) s := by
  induction p with
  | stop => exact sink
  | step M _ eq ih => exact step_hankel M eq ih

theorem full {f : List E → R} (p : Traces n f s) :
    Through (Matrix.of fun u v => f (u ++ v)) s := by
  obtain ⟨g,hg,rfl⟩ := p
  exact (all_words hg).sub (fun u => (0,u)) id

end Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
