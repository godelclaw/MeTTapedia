import Mettapedia.Combinatorics.WitnessRigidity.ClosureTest

/-!
# A decision procedure for finite systems of linear equations

Eliminate a variable by a row operation with a nonzero pivot.
The solver never divides. The reverse implication uses the field
axioms to recover the value of the eliminated variable. Materialize
each new row in a vector to avoid repeated evaluation.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LayerClosure

structure Row (K : Type*) (m : ℕ) where
  entries : Vector K m
  rhs : K

namespace Row

variable {K : Type*} [Field K] {m : ℕ} {u r : Row K m}
  {i : Fin m} {cols : List (Fin m)} {rows : List (Row K m)}

def atCol (r : Row K m) (i : Fin m) : K := r.entries[i.val]

def lhs (r : Row K m) (cols : List (Fin m)) (x : Fin m → K) :=
  (cols.map fun i => r.atCol i * x i).sum

def Soluble (cols : List (Fin m)) (rows : List (Row K m)) : Prop :=
  ∃ x, ∀ r ∈ rows, r.lhs cols x = r.rhs

def cancel (i : Fin m) (u r : Row K m) : Row K m where
  entries := Vector.ofFn fun j => u.atCol i * r.atCol j - r.atCol i * u.atCol j
  rhs := u.atCol i * r.rhs - r.atCol i * u.rhs

theorem lhs_cons (r : Row K m) (i : Fin m) (cols : List (Fin m)) (x : Fin m → K) :
    r.lhs (i::cols) x = r.atCol i * x i + r.lhs cols x := by simp [lhs]

theorem lhs_update (r : Row K m) (x : Fin m → K) (h : i ∉ cols) (v : K) :
    r.lhs cols (Function.update x i v) = r.lhs cols x := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]

theorem cancel_lhs (i : Fin m) (u r : Row K m) (x : Fin m → K) :
    (cancel i u r).lhs cols x = u.atCol i * r.lhs cols x - r.atCol i * u.lhs cols x := by
  induction cols with
  | nil => simp [lhs]
  | cons j cols ih =>
    have e : (cancel i u r).atCol j = u.atCol i * r.atCol j - r.atCol i * u.atCol j := by
      simp [atCol,cancel]
    rw [lhs_cons,ih,e,lhs_cons,lhs_cons]
    ring

theorem eliminate (hi : i ∉ cols) (hu : u ∈ rows) (nz : u.atCol i ≠ 0) :
    Soluble (i::cols) rows ↔ Soluble cols (rows.map (cancel i u)) := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨x,?_⟩
    intro w hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
    rw [cancel_lhs]
    change _ = u.atCol i * r.rhs - r.atCol i * u.rhs
    rw [← h r hr,← h u hu,lhs_cons,lhs_cons]
    ring
  rintro ⟨x,h⟩
  let v := (u.rhs - u.lhs cols x) / u.atCol i
  have he : v * u.atCol i = u.rhs - u.lhs cols x := div_mul_cancel₀ _ nz
  refine ⟨Function.update x i v,?_⟩
  intro r hr
  have c := h _ (List.mem_map_of_mem (f := cancel i u) hr)
  rw [cancel_lhs] at c
  change _ = u.atCol i * r.rhs - r.atCol i * u.rhs at c
  rw [lhs_cons,lhs_update r x hi,Function.update_self]
  apply mul_left_cancel₀ nz
  calc
    _ = r.atCol i * (v * u.atCol i) + u.atCol i * r.lhs cols x := by ring
    _ = _ := by rw [he]; linear_combination c

theorem skip (h : ∀ r ∈ rows, atCol r i = 0) :
    Soluble (i::cols) rows ↔ Soluble cols rows := by
  unfold Soluble
  apply exists_congr
  intro x
  exact forall_congr' fun r => forall_congr' fun hr => by simp [lhs_cons,h r hr]

variable [DecidableEq K]

def solve : List (Fin m) → List (Row K m) → Bool
  | [], rs => rs.all fun r => decide (r.rhs = 0)
  | j::js, rs => match rs.find? (fun r => decide (r.atCol j ≠ 0)) with
    | none => solve js rs
    | some pivot => solve js (rs.map (cancel j pivot))

theorem solve_iff (nd : cols.Nodup) : solve cols rows = true ↔ Soluble cols rows := by
  induction cols generalizing rows with
  | nil =>
    simp only [solve,List.all_eq_true,decide_eq_true_eq]
    constructor
    · exact fun h => ⟨0,fun r hr => by simp [lhs,h r hr]⟩
    rintro ⟨x,h⟩ r hr
    simpa [lhs] using (h r hr).symm
  | cons i cols ih =>
    obtain ⟨hi,hc⟩ := List.nodup_cons.mp nd
    rw [solve]
    split
    · rename_i e
      have zero : ∀ r ∈ rows, r.atCol i = 0 := by
        simpa using List.find?_eq_none.mp e
      rw [ih hc,skip zero]
    · rename_i u e
      have nz : u.atCol i ≠ 0 := by simpa using List.find?_some e
      rw [ih hc,eliminate hi (List.mem_of_find?_eq_some e) nz]

end Row

end LayerClosure

end Mettapedia.Combinatorics.WitnessRigidity
