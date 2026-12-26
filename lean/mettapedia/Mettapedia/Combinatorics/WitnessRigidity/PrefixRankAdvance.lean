import Mettapedia.Combinatorics.WitnessRigidity.PrefixRankLower

/-!
# Advancing a shared family by one symbol

A family of word observations can share one suffix computation. After
choosing actual rows at the first cut, every later cut of the residual
family is obtained by sampling a later cut of the original family.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixRank
open Matrix Finset
open scoped Classical

variable {U E K : Type*} {n m w : ℕ} [Field K]

def joint (f : U → Word E n → K) (m : ℕ) :
    Matrix (U × Word E n) (Word E n) K :=
  Matrix.of fun x y => f x.1 (splice m x.2 y)

def cons (a : E) (x : Word E n) : Word E (n+1) :=
  Fin.cons (α := fun _ => E) a x

def front (f : U → Word E (n+1) → K) : Matrix (U × E) (Word E n) K :=
  Matrix.of fun u y => f u.1 (cons u.2 y)

def advance (f : U → Word E (n+1) → K) (r : Fin w → U × E) (i : Fin w) (y : Word E n) :=
  f (r i).1 (cons (r i).2 y)

theorem splice_cons (m : ℕ) (a b : E) (x y : Word E n) :
    splice (m+1) (cons a x) (cons b y) = cons a (splice m x y) := by
  funext i
  cases i using Fin.cases <;> simp [splice,cons]

variable [Fintype E] [Fintype U] [Nonempty E]

omit [Fintype U] in
theorem front_rank (f : U → Word E (n+1) → K) : (front f).rank ≤ (joint f 1).rank := by
  let a := Classical.arbitrary E
  let row : U × E → U × Word E (n+1) := fun x => (x.1,cons x.2 (fun _ => a))
  have eq : front f = (joint f 1).submatrix row (cons a) := by
    ext x y
    have e : splice 0 (fun _ : Fin n => a) y = y := by funext i; simp [splice]
    simp only [front,joint,submatrix_apply,of_apply,row,splice_cons 0,e]
  rw [eq]
  exact rank_submatrix_le _ _ _

omit [Fintype U] in
theorem advance_rank (f : U → Word E (n+1) → K) (r : Fin w → U × E) (m : ℕ) :
    (joint (advance f r) m).rank ≤ (joint f (m+1)).rank := by
  let row : Fin w × Word E n → U × Word E (n+1) :=
    fun x => ((r x.1).1,cons (r x.1).2 x.2)
  have eq : joint (advance f r) m =
      (joint f (m+1)).submatrix row (cons (Classical.arbitrary E)) := by
    ext x y
    simp only [joint,advance,submatrix_apply,of_apply,row,splice_cons]
  rw [eq]
  exact rank_submatrix_le _ _ _

def Shared (f : U → Word E n → K) (w : ℕ) : Prop :=
  ∀ m ≤ n, (joint f m).rank ≤ w

theorem step [Nonempty U] {f : U → Word E (n+1) → K} (h : Shared f w) :
    ∃ (L : E → Matrix U (Fin w) K) (g : Fin w → Word E n → K), Shared g w ∧
      ∀ u a y, f u (cons a y) = ∑ i, L a u i * g i y := by
  obtain ⟨r,T,eq⟩ := factor ((front_rank f).trans (h 1 (by omega)))
  refine ⟨fun a => Matrix.of fun u i => T (u,a) i, advance f r,
    fun m hm => (advance_rank f r m).trans (h _ (by omega)), ?_⟩
  intro u a y
  have e := congrArg (fun M => M (u,a) y) eq
  exact e

end Mettapedia.Combinatorics.WitnessRigidity.PrefixRank
