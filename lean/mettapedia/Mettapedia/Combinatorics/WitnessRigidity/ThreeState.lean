import Mettapedia.Combinatorics.WitnessRigidity.Evidence

/-!
# An executable three-entry recurrence

Each transition reads a materialized triple. This avoids evaluating a
tree of recursive calls to recompute the preceding coefficients. Any
order of the labels gives the same answer. The code only needs the list
of columns, their two weights, and the constant from pinned labels.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {J R : Type*} [CommSemiring R]

structure Triple (R : Type*) where
  r₀ : R
  r₁ : R
  r₂ : R
deriving Repr, DecidableEq

namespace Triple

def get (v : Triple R) (a : F) : R :=
  if a = 0 then v.r₀ else if a = 1 then v.r₁ else v.r₂

def tabulate (h : F → R) : Triple R := ⟨h 0,h 1,h 2⟩

omit [CommSemiring R] in
theorem get_tabulate (h : F → R) (a : F) : (tabulate h).get a = h a := by
  rcases (show ∀ x : F, x = 0 ∨ x = 1 ∨ x = 2 by decide) a with rfl|rfl|rfl <;> rfl

def delta : Triple R := ⟨1,0,0⟩

theorem get_delta (a : F) : (delta : Triple R).get a = if 0 = a then 1 else 0 := by
  simp [get,delta,eq_comm]

def step (v : Triple R) (c : F) (w₀ w₁ : R) : Triple R :=
  tabulate fun a => w₀ * v.get a + w₁ * v.get (a - c)

def run (c : J → F) (w : J → F → R) : List J → Triple R
  | [] => delta
  | j :: js => (run c w js).step (c j) (w j 0) (w j 1)

theorem run_eq [DecidableEq J] {l : List J} (h : l.Nodup)
    (c : J → F) (w : J → F → R) (a : F) :
    (run c w l).get a = (enumerator l.toFinset c w).coeff a := by
  induction l generalizing a with
  | nil => rw [run,List.toFinset_nil,enumerator_empty,get_delta]
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp h
    rw [run,step,get_tabulate,ih hl,ih hl,List.toFinset_cons,
      enumerator_step (by simpa using hj)]

theorem permute [DecidableEq J] {l l' : List J} (h : l.Nodup) (e : l.Perm l')
    (c : J → F) (w : J → F → R) (a : F) :
    (run c w l).get a = (run c w l').get a := by
  rw [run_eq h,run_eq (e.nodup_iff.mp h), show l.toFinset = l'.toFinset by
    ext j; simpa using e.mem_iff (a := j)]

end Triple

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {f : Finset ι → F} {D : CopyMap ι J} {U S : Finset J} {a : F}

theorem Encodes.run_eq (h : Encodes f D U (slice U S a)) {l : List J}
    (hl : l.Nodup) (hu : l.toFinset = U) (w : ι → F → R) :
    partition (models f) w =
      pins U (D.collect w) * (Triple.run (fun j => bit F j S) (D.collect w) l).get a := by
  rw [h.weighted, Triple.run_eq hl, hu]

theorem Encodes.run_condition (h : Encodes f D U (slice U S a)) {l : List J}
    (hl : l.Nodup) (hu : l.toFinset = U) (w : ι → F → R) (T x : Finset ι) :
    partition (models (condition f T x)) w =
      let v := D.collect (clamp T x w)
      pins U v * (Triple.run (fun j => bit F j S) v l).get a := by
  rw [partition_clamp]
  exact h.run_eq hl hu _

end Mettapedia.Combinatorics.WitnessRigidity
