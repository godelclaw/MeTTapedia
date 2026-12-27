import Mettapedia.Combinatorics.WitnessRigidity.FairCubeLocal

/-!
# The only freedom is the law of the disagreement vector
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FairCube
open Finset JointTest
open scoped Classical

variable {I : Type*}

noncomputable section

variable [Fintype I] {w : Table I}

def mask (s : Finset I) : Vec I := fun i => decide (i ∈ s)
def active (x : Vec I) : Finset I := univ.filter (fun i => x i = true)

theorem restore (x : Vec I) : mask (active x) = x := by ext; simp [mask,active]

omit [Fintype I] in
theorem successor {s : Finset I} {i : I} (hi : i ∉ s) (x : Vec I) :
    diff (mask (insert i s)) x = flip i (diff (mask s) x) := by
  ext j
  by_cases he : j = i
  · subst j
    simp [diff,mask,flip,hi]
  simp [diff,mask,flip,he]

theorem Stable.move (h : Stable w) (a x y : Vec I) :
    w (diff a x) (diff a y) = w x y := by
  rw [← restore a]
  generalize active a = s
  induction s using Finset.induction_on with
  | empty => simp [show mask (∅ : Finset I) = blank by ext; simp [mask,blank],blank_left]
  | @insert i s hi ih => rw [successor hi,successor hi,← h,ih]

def orbit (w : Table I) (d : Vec I) := w blank d
def noise (f : Vec I → ℝ) : Table I := fun x y => f (diff x y)

omit [Fintype I] in
theorem recover (f : Vec I → ℝ) : orbit (noise f) = f := by
  funext x
  simp [noise,orbit,blank_left]

omit [Fintype I] in
theorem fair_noise (f : Vec I → ℝ) : Fair (noise f) := by
  apply fair_iff.mpr
  intro i x y
  simp only [noise,same]

theorem Fair.entries (h : Fair w) (x y : Vec I) :
    w x y = orbit w (diff x y) := by
  have he := (fair_iff.mp h).move x x y
  have hx : diff x x = blank := by ext; simp [diff,blank]
  rw [hx] at he
  exact he.symm

theorem classify : Fair w ↔ ∃! f, w = noise f := by
  constructor
  · intro h
    refine ⟨orbit w,funext fun x => funext (h.entries x),?_⟩
    rintro f rfl
    exact (recover f).symm
  rintro ⟨f,rfl,_⟩
  exact fair_noise f

end

end Mettapedia.Combinatorics.WitnessRigidity.FairCube
