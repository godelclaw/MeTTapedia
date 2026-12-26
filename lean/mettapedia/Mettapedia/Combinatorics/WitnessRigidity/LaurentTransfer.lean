import Mettapedia.Combinatorics.WitnessRigidity.LaurentPair
import Mettapedia.Combinatorics.WitnessRigidity.LaurentField
import Mettapedia.Combinatorics.WitnessRigidity.LaurentClasses

/-!
# Partitions by one fixed column ratio per class

For any selection of dependent, pairwise nonparallel columns, a
positive index and a negative index suffice to label a class.
The resulting number of classes is at most the square of the
selection size divided by four.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Laurent
open Matrix

variable {Γ I J R : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Finite R] [Fintype J] {u : R → J → Γ} {s : I → J} {a : I → Γ}

def observe (u : R → J → Γ) (s : I → J) (a : I → Γ) (r : R) (i : I) := u r (s i) + a i

theorem drop (distinct : Distinct (matrix u) s) {i j : I} (ne : i ≠ j) {S : Set R}
    (tie : ∀ r ∈ S, observe u s a r i = observe u s a r j) :
    height (matrix u) S < (matrix u).rank := by
  refine distinct.drop ne (term (a j-a i)) fun r hr => term_ratio ?_
  have h := tie r hr
  unfold observe at h
  exact sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm _ _))

variable [Fintype I] {c : I → Pol Γ}

theorem tied_partition (distinct : Distinct (matrix u) s)
    (law : Law c) (solutions : ∀ r, Solves c (observe u s a r))
    {d k : ℕ} (rank : (matrix u).rank ≤ d+1) (room : (pairs c).card ≤ k) :
    Partition (matrix u) d k := by
  classical
  let S (p : ↥(pairs c)) := {r | observe u s a r p.val.1 = observe u s a r p.val.2}
  apply partition_of_cover S _ _ (by simpa using room)
  · intro r
    obtain ⟨i,j,p,n,e⟩ := law.cross (solutions r)
    exact ⟨⟨(i,j),(pair_spec ..).mpr ⟨p,n⟩⟩,e⟩
  · intro p
    obtain ⟨x,y⟩ := (pair_spec ..).mp p.property
    have low := drop (a := a) (S := S p) distinct (Split.distinct x y) (fun _ h => h)
    omega

theorem from_selection (distinct : Distinct (matrix u) s)
    (low : ((matrix u).submatrix id s).rank < Fintype.card I) {d k : ℕ}
    (rank : (matrix u).rank ≤ d+1) (room : (Fintype.card I)^2 / 4 ≤ k) :
    Partition (matrix u) d k := by
  obtain ⟨c,a,law,sol⟩ := relation (fun r i => u r (s i)) low
  exact tied_partition (a := a) distinct law sol rank (by have := rectangle c; omega)

theorem quadratic {r : ℕ} (rank : (matrix u).rank = r)
    (extra : ∃ f : Fin (r+1) → J, Distinct (matrix u) f) :
    Partition (matrix u) (r-1) ((r+1)^2/4) := by
  obtain ⟨f,h⟩ := extra
  refine from_selection h ?_ (by omega) (by simp)
  have := rank_submatrix_le (matrix u) (id : R → R) f
  rw [Fintype.card_fin]
  omega

theorem rank_two (rank : (matrix u).rank = 2)
    (extra : ∃ f : Fin 3 → J, Distinct (matrix u) f) :
    Partition (matrix u) 1 2 := quadratic rank extra

end Mettapedia.Combinatorics.WitnessRigidity.Laurent
