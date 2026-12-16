import Mettapedia.Combinatorics.WitnessRigidity.RowElimination

/-!
# Executable interpolation in a graded table

Row selection and degree truncation happen before elimination.
An explicit numbering indexes vector entries. The solver is
correct for any numbering.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LayerClosure

namespace Table

variable {K X : Type*} [Field K] {m : ℕ} (A : Table K X)
  (e : X ≃ Fin m) (d : ℕ) (E : ℕ → Bool) (v : ℕ → K)

def equation (x : X) : Row K m where
  entries := Vector.ofFn fun i => if A.wt (e.symm i) ≤ d then A.eval x (e.symm i) else 0
  rhs := v (A.wt x)

def equations : List (Row K m) :=
  (((List.finRange m).map e.symm).filter fun x => E (A.wt x)).map (A.equation e d v)

def truncate (c : Fin m → K) (x : X) : K := if A.wt x ≤ d then c (e x) else 0

def check [DecidableEq K] : Bool :=
  Row.solve (List.finRange m) (A.equations e d E v)

theorem mem_equations {r : Row K m} :
    r ∈ A.equations e d E v ↔ ∃ x, E (A.wt x) = true ∧ A.equation e d v x = r := by
  have b (x : X) : x ∈ (List.finRange m).map e.symm :=
    List.mem_map.mpr ⟨e x,List.mem_finRange _,e.symm_apply_apply _⟩
  rw [equations,List.mem_map]
  simp only [List.mem_filter,b,true_and]

variable [Fintype X]

theorem equation_lhs (c : Fin m → K) (x : X) :
    (A.equation e d v x).lhs (List.finRange m) c = A.apply (A.truncate e d c) x := by
  have eq : (List.finRange m).toFinset = univ := by ext; simp
  rw [Row.lhs,← List.sum_toFinset _ (List.nodup_finRange m),eq]
  rw [← e.sum_comp]
  apply sum_congr rfl
  intro t _
  by_cases h : A.wt t ≤ d <;> simp [equation,Row.atCol,truncate,h]

theorem check_iff [DecidableEq K] :
    A.check e d E v = true ↔ Interpolate A d {i | E i = true} v := by
  rw [check,Row.solve_iff (List.nodup_finRange _)]
  constructor
  · rintro ⟨c,h⟩
    refine ⟨A.truncate e d c,fun t ht => by simp [truncate,not_le.mpr ht],?_⟩
    intro x hx
    rw [← A.equation_lhs e d v c x]
    exact h _ ((A.mem_equations e d E v).mpr ⟨x,hx,rfl⟩)
  rintro ⟨c,hc,h⟩
  refine ⟨c ∘ e.symm,?_⟩
  intro r hr
  obtain ⟨x,hx,rfl⟩ := (A.mem_equations e d E v).mp hr
  have eq : A.truncate e d (c ∘ e.symm) = c := by
    funext t
    by_cases b : A.wt t ≤ d
    · simp [truncate,b]
    simp [truncate,b,hc _ (not_le.mp b)]
  rw [equation_lhs,eq]
  exact h _ hx

end Table

end LayerClosure

end Mettapedia.Combinatorics.WitnessRigidity
