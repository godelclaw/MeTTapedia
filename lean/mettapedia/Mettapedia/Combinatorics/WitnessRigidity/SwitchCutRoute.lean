import Mettapedia.Combinatorics.WitnessRigidity.SwitchCutChain

/-!
# Path sums as entries of matrix products

The ordered product uses one matrix per step, in list order.
The internal vertices of a path index the summands in its entry.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
open Matrix Finset
open scoped Classical

namespace Chain
variable {n : ℕ} {V K : Type*}

theorem route_out (a b : V) (g : Fin n → V) (i : Fin n) :
    (route a b g i.castSucc).2 = g i := by simp [route]

theorem route_start (a b : V) (g : Fin n → V) :
    (route a b g 0).1 = a := by simp [route]

theorem route_end (a b : V) (g : Fin n → V) :
    (route a b g (Fin.last n)).2 = b := by simp [route]

theorem route_in (a b : V) (g : Fin n → V) (i : Fin n) :
    (route a b g i.succ).1 = g i := by simp [route]

theorem route_head (a b v : V) (g : Fin n → V) :
    route a b (Fin.cons (α := fun _ => V) v g) 0 = (a,v) := by
  apply Prod.ext
  · exact route_start _ _ _
  have e := route_out a b (Fin.cons (α := fun _ => V) v g) 0
  simpa using e

theorem route_tail (a b v : V) (g : Fin n → V) (i : Fin (n+1)) :
    route a b (Fin.cons (α := fun _ => V) v g) i.succ = route v b g i := by
  apply Prod.ext
  · rw [route_in]
    cases i using Fin.cases <;> simp [route_in,route_start]
  · cases i using Fin.lastCases with
    | last => simp [route_end]
    | cast j =>
      rw [← Fin.castSucc_succ, route_out, route_out, Fin.cons_succ]

variable [Fintype V] [DecidableEq V] [Field K]

theorem entry (M : Fin (n+1) → Matrix V V K) (a b : V) :
    (List.ofFn M).prod a b =
      ∑ g : Fin n → V, ∏ i, M i (route a b g i).1 (route a b g i).2 := by
  induction n generalizing a with
  | zero =>
    rw [Fintype.sum_unique, Fin.prod_univ_succ]
    have e : (route a b (default : Fin 0 → V) 0).2 = b := route_end a b _
    simp [e,route_start]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    let e := Fin.consEquiv (n := n) (fun _ => V)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    rw [ih, mul_sum]
    refine sum_congr rfl fun g _ => ?_
    conv_rhs => rw [Fin.prod_univ_succ]
    have eq : e (v,g) = Fin.cons (α := fun _ => V) v g := rfl
    simp only [eq, route_head, route_tail]

omit [DecidableEq V] in
theorem route_valid (a b : V) (g : Fin n → V) :
    (graph (complete a b (fun _ => univ))).valid (route a b g) := by
  constructor
  · intro i
    exact ⟨fun h => h ▸ route_start a b g, fun h => h ▸ route_end a b g,
      fun _ _ => mem_univ _, fun _ _ => mem_univ _⟩
  · intro h
    exact (route_out a b g h).trans (route_in a b g h).symm

omit [DecidableEq V] in
theorem of_valid {a b : V} {p : Fin (n+1) → V × V}
    (ok : (graph (complete a b (fun _ => univ))).valid p) :
    route a b (fun i : Fin n => (p i.castSucc).2) = p := by
  funext i
  apply Prod.ext
  · cases i using Fin.cases with
    | zero => exact (route_start a b _).trans ((ok.1 0).1 rfl).symm
    | succ j => exact (route_in a b _ j).trans (ok.2 j)
  · cases i using Fin.lastCases with
    | last => exact (route_end a b _).trans ((ok.1 _).2.1 rfl).symm
    | cast j => exact route_out a b _ j

end Chain

end Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
