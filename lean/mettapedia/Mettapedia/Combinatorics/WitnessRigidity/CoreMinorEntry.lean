import Mettapedia.Combinatorics.WitnessRigidity.CoreMinorExpansion

/-!
# Correctness of the entry checker over any field
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CoreMinor
open Finset Matrix SubsetTest ResidualKernel SquarePair
open scoped Classical

variable {K V A : Type*} [Field K] [Fintype V] [DecidableEq V]
  [CommRing A] [Algebra K A] {n t h r : ℕ}

def cell (a : Fin h → Row n) (s u : List (Fin n)) :=
  if (s ++ u).Nodup then expand (List.ofFn a ++ List.ofFn a) (s ++ u) else 0

def castRows (K : Type*) [Field K] (a : Fin h → Row n) (i : Fin h) (j : Fin n) : K := a i j

theorem factors (x : Fin n → A) (a : Fin h → Row n) :
    (∏ i, form x (twiceRows (castRows K a) i)) =
      multiply K x (List.ofFn a ++ List.ofFn a) := by
  rw [Fintype.prod_sum_type]
  simp only [multiply,List.map_append,List.prod_append,List.map_ofFn,List.prod_ofFn]
  rfl

theorem entry {x : Fin n → A} (hx : Laws K x) (a : Fin h → Row n)
    (s u : List (Fin n)) (hs : s.Nodup) (hu : u.Nodup)
    (I J : Slice (Fin n) t) (ei : I.val = s.toFinset) (ej : J.val = u.toFinset)
    (size : 2*t+2*h = n) :
    matrix t (twiceRows (castRows K a)) I J = (cell a s u : K) := by
  have dim : Fintype.card (Fin n) = 2*t + Fintype.card (Pair h) := by
    simp [Pair,two_mul] at size ⊢
    omega
  apply smul_left_injective K hx.top
  dsimp only
  rw [← SquarePair.full hx.vanish dim,ei,ej,factors]
  have ok : (s ++ u).Nodup ↔ Disjoint s.toFinset u.toFinset := by
    rw [List.nodup_append,List.disjoint_toFinset_iff_disjoint,List.disjoint_iff_ne]
    simp [hs,hu]
  by_cases sep : Disjoint s.toFinset u.toFinset
  · have eq : word x s.toFinset * word x u.toFinset = word x (s ++ u).toFinset := by
      rw [List.toFinset_append,word,word,word,prod_union sep]
    rw [eq,cell,ite_eq_left (ok.mpr sep)]
    apply recur hx.vanish
    rw [List.toFinset_append,card_union_of_disjoint sep,← ei,← ej,I.property,J.property,
      List.length_append,List.length_ofFn]
    omega
  rw [overlap hx.vanish sep,zero_mul,cell,ite_eq_right (mt ok.mp sep),Int.cast_zero,zero_smul]

end Mettapedia.Combinatorics.WitnessRigidity.CoreMinor
