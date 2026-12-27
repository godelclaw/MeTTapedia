import Mettapedia.Combinatorics.WitnessRigidity.BlockLiftShared

/-!
# Disjoint cubes at singletons must forbid one another
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BlockLift
open Finset CommonItem IntervalBoxes
open scoped Classical

variable {I U B : Type*} [Fintype I] [Fintype U] [DecidableEq U] [Fintype B]

def point (u : U) : U → Bool := fun v => decide (v = u)
def together (u v : U) : U → Bool := fun w => decide (w = u ∨ w = v)

omit [Fintype U] [Fintype B] in
theorem distinct {C : B → U → Option Bool} (h : DisjointCover any C) {b : B}
    {u v : U} (ne : u ≠ v) (a : fits (C b) (point u)) (d : fits (C b) (point v)) : False := by
  have bad : any (fun _ : U => false) := by
    refine (h.1 _).mpr ⟨b,fun w => ?_⟩
    by_cases e : w = u
    · simpa [e,point,ne] using d w
    simpa [point,e] using a w
  simp [any] at bad

omit [Fintype U] in
theorem enlarge {c : U → Option Bool} {u v : U} (ne : u ≠ v) (a : fits c (point u))
    (ok : c v ≠ some false) : fits c (together u v) := by
  intro w
  by_cases e : w = v
  · subst w
    have d : accepts (c v) false := by simpa [point,ne.symm] using a v
    exact .inl (d.resolve_right ok)
  simpa [together,point,e] using a w

def arc (C : B → U → Option Bool) (f : U → B) (u v : U) : ℕ :=
  if C (f u) v = some false then 1 else 0

omit [Fintype U] [Fintype B] in
theorem edge {C : B → U → Option Bool} (h : DisjointCover any C)
    (f : U → B) (holds : ∀ u, fits (C (f u)) (point u)) (u v : U) :
    (if v = u then 0 else 1) ≤ arc C f u v + arc C f v u := by
  by_cases e : u = v
  · simp [e]
  by_cases a : C (f u) v = some false
  · simp [arc,a,Ne.symm e]
  by_cases d : C (f v) u = some false
  · simp [arc,a,d,Ne.symm e]
  have p := enlarge e (holds u) a
  have q : fits (C (f v)) (together u v) := by
    have g : together u v = together v u := by funext w; simp [together,or_comm]
    rw [g]
    exact enlarge (Ne.symm e) (holds v) d
  have eq := h.2 _ _ _ p q
  exact False.elim (distinct h e (holds u) (by rw [eq]; exact holds v))

end Mettapedia.Combinatorics.WitnessRigidity.BlockLift
