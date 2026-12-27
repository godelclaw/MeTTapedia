import Mettapedia.Combinatorics.WitnessRigidity.CycleMaskSmall

/-!
# The universal observation preserved by an endomorphism
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.InvariantMask
open Finset OrderedBlocks BlockMobius Equiv CycleMask
open scoped Classical

variable {I : Type*} [DecidableEq I] [Fintype I]

noncomputable section

/-- Classify a point by every predicate invariant under one step. -/
def label (f : I → I) (i : I) : {p : I → Prop // ∀ j, p j ↔ p (f j)} → Prop :=
  fun p => p.val i

def moved (f : I → I) := univ.filter (fun i => f i ≠ i)

def targets (f : I → I) := (moved f).image f

def feasible (f : I → I) (s : Finset I) := targets f ⊆ s ∧ s ⊆ moved f

variable {f : I → I} {s : Finset I}

omit [Fintype I] [DecidableEq I] in
theorem constant (f : I → I) (i : I) : label f (f i) = label f i :=
  funext fun p => propext (p.property i).symm

omit [Fintype I] [DecidableEq I] in
theorem test {i j : I} (e : label f i = label f j) (p : I → Prop)
    (a : ∀ x, p x ↔ p (f x)) : p i ↔ p j :=
  Iff.of_eq (congrFun e ⟨p,a⟩)

theorem closed (h : feasible f s) {i : I} (u : i ∈ s) : f i ∈ s :=
  h.1 (mem_image_of_mem f (h.2 u))

theorem fixed_image (h : feasible f s) : s.image (label f) = (targets f).image (label f) := by
  apply Subset.antisymm _ (image_mono _ h.1)
  intro x hx
  obtain ⟨i,u,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨f i,mem_image_of_mem f (h.2 u),constant f i⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.InvariantMask
