import Mettapedia.Combinatorics.WitnessRigidity.PrefixRankSpecialize
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Consecutive cuts of finite words

The full-word convention repeats identical rows and columns. It is
equivalent in rank to indexing by an actual prefix and suffix. The
full-word form keeps the length fixed during induction over a cut.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixRank
open Matrix Finset
open scoped Classical

abbrev Word (E : Type*) (n : ℕ) := Fin n → E
variable {E K : Type*} {n m q w : ℕ}

def splice (m : ℕ) (u v : Word E n) : Word E n :=
  fun i => if i.val < m then u i else v i

def cut (f : Word E n → K) (m : ℕ) : Matrix (Word E n) (Word E n) K :=
  Matrix.of fun u v => f (splice m u v)

def split (f : Word E (m+q) → K) : Matrix (Word E m) (Word E q) K :=
  Matrix.of fun a b => f (Fin.append a b)

theorem slice_append (u v : Word E (m+q)) :
    splice m u v = Fin.append (fun i => u (Fin.castAdd q i)) (fun j => v (Fin.natAdd m j)) := by
  funext i
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left]; simp [splice]
  | right j =>
    rw [Fin.append_right, splice, ite_eq_right]
    simp

theorem splice_append (a c : Word E m) (b d : Word E q) :
    splice m (Fin.append a b) (Fin.append c d) = Fin.append a d := by
  rw [slice_append]
  simp only [Fin.append_left, Fin.append_right]

variable [Fintype E] [Field K]

theorem cut_eq_split [Nonempty E] (f : Word E (m+q) → K) :
    (cut f m).rank = (split (m := m) (q := q) f).rank := by
  let e := Classical.arbitrary E
  apply le_antisymm
  · have eq : cut f m = (split f).submatrix (fun u i => u (Fin.castAdd q i))
        (fun v j => v (Fin.natAdd m j)) := by
      ext u v
      exact congrArg f (slice_append u v)
    rw [eq]
    exact rank_submatrix_le _ _ _
  · have eq : split (m := m) (q := q) f = (cut f m).submatrix
        (fun a => Fin.append a (fun _ : Fin q => e))
        (fun b => Fin.append (fun _ : Fin m => e) b) := by
      ext a b
      exact congrArg f (splice_append a _ _ b).symm
    rw [eq]
    exact rank_submatrix_le _ _ _

/-- All prefix rank tests, including the endpoint tests. -/
def Bounded (f : Word E n → K) (w : ℕ) : Prop :=
  ∀ m ≤ n, (cut f m).rank ≤ w

theorem bounded_iff [Nonempty E] (f : Word E n → K) :
    Bounded f w ↔ ∀ (m q : ℕ) (e : m+q = n),
      (split (m := m) (q := q) (fun u => f (u ∘ Fin.cast e.symm))).rank ≤ w := by
  constructor
  · intro h m q e
    subst n
    simpa only [Fin.cast_refl, Function.comp_id, cut_eq_split (q := q)] using
      h m (Nat.le_add_right _ _)
  · intro h m le
    generalize e : n - m = q
    have eq : m + q = n := by omega
    subst n
    rw [cut_eq_split (q := q)]
    exact h m q rfl

end Mettapedia.Combinatorics.WitnessRigidity.PrefixRank
