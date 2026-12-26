import Mettapedia.Combinatorics.WitnessRigidity.SwitchCutChanges

/-!
# Layered branching programs with sparse transitions

The edge predicate may enforce source and sink and may omit arbitrary
transitions. A state at a switch is the common vertex of its two edges.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
open Matrix Finset
open scoped Classical

namespace Chain

abbrev Edges (n : ℕ) (V : Type*) := Fin (n+1) → V × V → Prop

variable {n : ℕ} {V K : Type*}
variable {R : Edges n V} {W : Fin n → Finset V}

def graph (R : Edges n V) : Network (Fin (n+1)) (Fin n) (V × V) V where
  allowed := R
  src := Fin.castSucc
  dst := Fin.succ
  send _ := Prod.snd
  read _ := Prod.fst

theorem loopless (R : Edges n V) (i : Fin n) : (graph R).src i ≠ (graph R).dst i := by
  change i.castSucc ≠ i.succ
  intro e
  simpa using congrArg Fin.val e

theorem boundary (R : Edges n V) (s : Finset (Fin (n+1))) :
    (graph R).boundary s = changes s := by
  ext i
  simp only [Network.boundary,changes,mem_filter,mem_univ,true_and]
  rfl

theorem total (R : Edges n V) (W : Fin n → Finset V) :
    (∑ s, (graph R).capacity W s) = 2 * ∏ i, (1+(W i).card) := by
  simp only [Network.capacity, boundary]
  exact partition _

variable [Fintype V]

theorem rank_bound {A B : Type*} [Fintype B] [Field K]
    (bound : (graph R).Within W)
    (x : A → Fin (n+1) → V × V → K) (y : B → Fin (n+1) → V × V → K) :
    (evaluate (indicator K (graph R).valid) x y).rank ≤ 2 * ∏ i, (1+(W i).card) := by
  rw [← total R]
  exact ((graph R).rank_le x y).trans (sum_le_sum fun s _ => bound.le s)

theorem maximal (K : Type*) [Field K]
    (bound : (graph R).Within W) (pos : ∀ i, (W i).Nonempty) :
    (evaluate (indicator K (graph R).valid) (grid K) (grid K)).rank =
      2 * ∏ i, (1+(W i).card) ↔ (graph R).Full W := by
  rw [← total R]
  exact bound.maximal (loopless R) pos K

/-- All edge choices with a fixed source, fixed sink, and intermediate sets W. -/
def complete (a b : V) (W : Fin n → Finset V) : Edges n V :=
  fun i e =>
    (i = 0 → e.1 = a) ∧ (i = Fin.last n → e.2 = b) ∧
    (∀ j : Fin n, i = j.castSucc → e.2 ∈ W j) ∧
    (∀ j : Fin n, i = j.succ → e.1 ∈ W j)

omit [Fintype V] in
theorem complete_within (a b : V) (W : Fin n → Finset V) :
    (graph (complete a b W)).Within W :=
  fun _ hp i => (hp.1 i.castSucc).2.2.1 i rfl

def route (a b : V) (g : Fin n → V) (i : Fin (n+1)) : V × V :=
  (Fin.cons (α := fun _ => V) a g i, Fin.snoc (α := fun _ => V) g b i)

omit [Fintype V] in
theorem complete_full (a b : V) (W : Fin n → Finset V) :
    (graph (complete a b W)).Full W := by
  intro g hg
  refine ⟨route a b g, ⟨?_,?_⟩,?_⟩
  · intro i
    refine ⟨fun e => ?_,fun e => ?_,fun j e => ?_,fun j e => ?_⟩
    all_goals subst i; simp [route,hg]
  · intro h
    simp [graph,route]
  · intro h
    simp [graph,route]

theorem complete_rank (K : Type*) [Field K] (a b : V) (W : Fin n → Finset V)
    (pos : ∀ i, (W i).Nonempty) :
    (evaluate (indicator K (graph (complete a b W)).valid) (grid K) (grid K)).rank =
      2 * ∏ i, (1+(W i).card) :=
  (maximal K (complete_within a b W) pos).mpr (complete_full a b W)

theorem uniform_rank (K : Type*) [Field K] (a b : V) (n : ℕ) :
    (evaluate (indicator K (graph (complete a b (fun _ : Fin n => univ))).valid)
        (grid K) (grid K)).rank = 2 * (Fintype.card V + 1)^n := by
  rw [complete_rank K a b _ (fun _ => ⟨a,mem_univ _⟩)]
  simp [add_comm]

end Chain

end Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
