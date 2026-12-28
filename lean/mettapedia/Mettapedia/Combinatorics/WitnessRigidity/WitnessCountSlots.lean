import Mettapedia.Combinatorics.WitnessRigidity.WitnessCountOrder

/-!
# Canonical padding of subsets by inactive slots
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost CommonPhase
open scoped Classical

variable {X Y Z W : Type*}

noncomputable section

variable {p r q n m i j t a b : ℕ}

abbrev Row (W : Type*) (n : ℕ) := Fin n → Bool × W

def rest (z : Row W (n+1)) : Row W n := fun i => z i.succ

def cons (a : Bool × W) (u : Row W n) : Row W (n+1) :=
  Fin.cons (α := fun _ => Bool × W) a u

@[simp] theorem cons_head (a : Bool × W) (u : Row W n) : cons a u 0 = a := rfl
@[simp] theorem rest_cons (a : Bool × W) (u : Row W n) : rest (cons a u) = u := by
  funext i
  exact Fin.cons_succ (α := fun _ => Bool × W) a u i

theorem row_ext {z z' : Row W (n+1)} (hh : z 0 = z' 0) (ht : rest z = rest z') : z = z' := by
  funext i
  exact Fin.cases hh (fun j => congrFun ht j) i

variable [LinearOrder W] {D : W} {s t : Finset W}

def afterRow (s : Finset W) (w : Bool × W) :=
  s.filter fun t => w.1 = true ∧ w.2 < t

def admissible (D : W) (s : Finset W) (w : Bool × W) :=
  if w.1 then w.2 ∈ s else w.2 = D

def Legal (D : W) : {n : ℕ} → Finset W → Row W n → Prop
  | 0, _, _ => True
  | _+1, s, z => admissible D s (z 0) ∧ Legal D (afterRow s (z 0)) (rest z)

def contents : {n : ℕ} → Row W n → Finset W
  | 0, _ => ∅
  | _+1, z =>
    if (z 0).1 then insert (z 0).2 (contents (rest z)) else contents (rest z)

theorem legal_sub {z : Row W n} (hz : Legal D s z) : contents z ⊆ s := by
  induction n generalizing s with
  | zero => exact empty_subset _
  | succ n ih =>
    rw [Legal] at hz
    have hh := (ih hz.2).trans (filter_subset _ _)
    rw [contents]
    split
    · rename_i h
      exact insert_subset (by simpa [admissible,h] using hz.1) hh
    exact hh

theorem head_absent {z : Row W (n+1)} (hz : Legal D s z) :
    (z 0).2 ∉ contents (rest z) := by
  rw [Legal] at hz
  exact fun h => lt_irrefl _ (mem_filter.mp (legal_sub hz.2 h)).2.2

theorem legal_bound {z : Row W n} (hz : Legal D s z) : (contents z).card ≤ n := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    have hh := head_absent hz
    rw [Legal] at hz
    have := ih hz.2
    rw [contents]
    split
    · rw [card_insert_of_notMem hh]; omega
    omega

theorem no_tail {z : Row W (n+1)} (hz : Legal D s z) (h : (z 0).1 = false) :
    contents z = ∅ := by
  rw [Legal] at hz
  rw [contents,ite_eq_right (by simp [h])]
  exact eq_empty_iff_forall_notMem.mpr fun _ ht => Bool.false_ne_true
    (h.symm.trans (mem_filter.mp (legal_sub hz.2 ht)).2.1)

theorem legal_head {z : Row W (n+1)} (hz : Legal D s z) (h : (z 0).1 = true) :
    (z 0).2 ∈ contents z ∧ ∀ t ∈ contents z, (z 0).2 ≤ t := by
  rw [Legal] at hz
  rw [contents,ite_eq_left h]
  refine ⟨mem_insert_self _ _,?_⟩
  intro t ht
  rcases mem_insert.mp ht with rfl|ht
  · exact le_rfl
  exact (mem_filter.mp (legal_sub hz.2 ht)).2.2.le

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
