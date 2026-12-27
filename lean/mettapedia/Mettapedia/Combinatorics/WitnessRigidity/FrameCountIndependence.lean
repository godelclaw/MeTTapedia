import Mettapedia.Combinatorics.WitnessRigidity.FrameCountRecurrence

/-!
# When are all the tests simultaneously independent?
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FrameCount
open Finset Submodule Module
open scoped Classical

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [Fintype V] {k n : ℕ}

noncomputable section

/-- Every prescribed tuple of test values can occur on one common input. -/
def Free (f : Fin k → V →ₗ[K] K) : Prop :=
  ∀ y : Fin k → K, ∃ v, ∀ i, f i v = y i

omit [Fintype K] [Fintype V] in
theorem Free.tail {g : V →ₗ[K] K} {f : Fin k → V →ₗ[K] K}
    (a : Free (Fin.cons g f)) : Free f := by
  intro y
  obtain ⟨v,h⟩ := a (Fin.cons 0 y)
  exact ⟨v,fun i => by simpa using h i.succ⟩

omit [Fintype K] [Fintype V] in
theorem free_iff (g : V →ₗ[K] K) (f : Fin k → V →ₗ[K] K) :
    Free (Fin.cons g f) ↔ g ≠ 0 ∧ Free (restrictTo g f) := by
  constructor
  · intro a
    constructor
    · obtain ⟨v,h⟩ := a (fun _ => 1)
      intro z
      simpa [z] using h 0
    intro y
    obtain ⟨v,h⟩ := a (Fin.cons 0 y)
    have b : g v = 0 := by simpa using h 0
    exact ⟨⟨v,b⟩,fun i => by simpa [restrictTo] using h i.succ⟩
  rintro ⟨a,b⟩ y
  obtain ⟨v,h⟩ := DFunLike.ne_iff.mp a
  change g v ≠ 0 at h
  let w := (y 0 / g v) • v
  have e : g w = y 0 := by simp [w,h]
  obtain ⟨u,h'⟩ := b (fun i => y i.succ - f i w)
  refine ⟨u.val + w,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => simp [show g u.val = 0 from u.property,e]
  | succ i =>
    have d : f i u.val = y i.succ - f i w := h' i
    simp [d]

theorem free_coords (K : Type*) [Field K] (k : ℕ) :
    Free (fun i : Fin k => LinearMap.proj i : Fin k → (Fin k → K) →ₗ[K] K) :=
  fun y => ⟨y,fun _ => rfl⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.FrameCount
