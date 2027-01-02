import Mettapedia.Combinatorics.WitnessRigidity.CentralTraceMonomial

/-!
# Exact inner rank of a monomial cut

The admissible split positions of the ordinary word form an interval.
Different positions have different prefix and suffix lengths, even
when every letter of the monomial is the same.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
open Finset Matrix PrefixRank BezoutWidth
open scoped Classical

variable {E F R : Type*} [CommRing R] {n a b s t i j : ℕ}

def count (m i j : ℕ) := min i m + 1 - (m-j)

def atCut {m : ℕ} (p : Fin (count m i j)) := m-j+p.val

theorem admissible {m : ℕ} (p : Fin (count m i j)) :
    atCut p ≤ m ∧ atCut p ≤ i ∧ m - atCut p ≤ j := by
  have t := p.isLt
  unfold count at t
  unfold atCut
  omega

theorem at_inj {m : ℕ} {p q : Fin (count m i j)} (eq : atCut p = atCut q) : p = q :=
  Fin.ext (Nat.add_left_cancel eq)

theorem identity_cut (u : List E) :
    (face (atom R u) i j).submatrix
      (fun p : Fin (count u.length i j) => u.take (atCut p))
      (fun q : Fin (count u.length i j) => u.drop (atCut q)) = 1 := by
  ext p q
  obtain ⟨le,lp,_⟩ := admissible p
  obtain ⟨le',_,lq⟩ := admissible q
  have iff : u.take (atCut p) ++ u.drop (atCut q) = u ↔ p = q := by
    constructor
    · intro e
      have l := congrArg List.length e
      rw [List.length_append,List.length_take,List.length_drop,min_eq_left le] at l
      exact at_inj (by omega)
    · rintro rfl
      exact List.take_append_drop _ _
  simp [face,atom,Matrix.one_apply,min_eq_left le,lp,lq,iff]

theorem required [Nontrivial R] (u : List E) (t : Through (face (atom R u) i j) s) :
    count u.length i j ≤ s := by
  have h := t.sub (fun p : Fin (count u.length i j) => u.take (atCut p))
      (fun q : Fin (count u.length i j) => u.drop (atCut q))
  rw [identity_cut] at h
  obtain ⟨L,G,e⟩ := h
  have le := (rank_mul_le_left L G).trans (rank_le_card_width L)
  simpa only [← e,rank_one,Fintype.card_fin] using le

theorem sufficient (u : List E) : Through (face (atom R u) i j) (count u.length i j) := by
  refine ⟨Matrix.of fun x p => if x = u.take (atCut p) then 1 else 0,
    Matrix.of fun p y => if y = u.drop (atCut p) then 1 else 0,?_⟩
  ext x y
  have inv (p : Fin (count u.length i j)) (ex : x = u.take (atCut p))
      (ey : y = u.drop (atCut p)) :
      x.length ≤ i ∧ y.length ≤ j ∧ x ++ y = u ∧ x.length = atCut p := by
    obtain ⟨le,lp,lq⟩ := admissible p
    simp [ex,ey,min_eq_left le,lp,lq]
  rw [Matrix.mul_apply]
  by_cases e : x.length ≤ i ∧ y.length ≤ j ∧ x ++ y = u
  · obtain ⟨hx,hy,rfl⟩ := e
    let p : Fin (count (x++y).length i j) :=
      ⟨x.length - ((x++y).length-j), by simp only [count,List.length_append]; omega⟩
    have ep : atCut p = x.length := by simp only [atCut,p,List.length_append]; omega
    rw [sum_eq_single p]
    · simp [face,atom,ep,hx,hy]
    · intro q _ ne
      have ex : x ≠ (x++y).take (atCut q) := by
        intro h
        have len := congrArg List.length h
        rw [List.length_take,min_eq_left (admissible q).1] at len
        exact ne (at_inj (len.symm.trans ep.symm))
      simp [ex]
    · simp
  · rw [sum_eq_zero]
    · simp only [face,of_apply,atom]
      split_ifs <;> first | rfl | exact False.elim (e (by tauto))
    · intro p _
      simp only [of_apply]
      split_ifs with ex ey
      · obtain ⟨hx,hy,t,_⟩ := inv p ex ey
        exact (e ⟨hx,hy,t⟩).elim
      all_goals simp

end Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
