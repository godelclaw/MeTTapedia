import Mettapedia.Combinatorics.WitnessRigidity.InvariantMaskLabel

/-!
# An accepting history preserves every covered block under the observer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.InvariantMask
open Finset OrderedBlocks BlockMobius Equiv CycleMask
open scoped Classical

variable {I : Type*} [DecidableEq I] [Fintype I]

noncomputable section

variable {f : I → I} {p : Parts I} {b : Finset I}

theorem sandwiched (a : passes p f) : feasible f (cover p) := by
  constructor
  · intro j hj
    obtain ⟨i,u,rfl⟩ := mem_image.mp hj
    by_cases h : i ∈ cover p
    · obtain ⟨c,g,_,v⟩ := (inside a h).2
      exact covered.mpr ⟨c,g,v⟩
    exact (outside a h).resolve_left (mem_filter.mp u).2
  exact fun i hi => mem_filter.mpr ⟨mem_univ _,(inside a hi).1⟩

theorem same_block (hp : p ∈ families I) (a : passes p f) (hb : b ∈ p) {i : I}
    (hi : i ∈ cover p) : i ∈ b ↔ f i ∈ b := by
  constructor
  · exact fun g => unique hp hb g (inside a hi).2
  intro g
  obtain ⟨c,hc,u,v⟩ := (inside a hi).2
  by_cases e : b = c
  · rwa [e]
  exact False.elim (disjoint_left.mp ((member.mp hp).2 b hb c hc e) g v)

/-- Membership of the successor in a selected block is globally invariant,
even if the original point was not covered. -/
theorem invariant (hp : p ∈ families I) (a : passes p f) (hb : b ∈ p) (x : I) :
    f x ∈ b ↔ f (f x) ∈ b := by
  by_cases v : f x = x
  · simp [v]
  exact same_block hp a hb ((sandwiched a).1
    (mem_image_of_mem f (mem_filter.mpr ⟨mem_univ x,v⟩)))

theorem preserves (hp : p ∈ families I) (a : passes p f) (hb : b ∈ p) :
    saturated (cover p) (label f) b := by
  intro i hi j hj e
  have g : i ∈ cover p := covered.mpr ⟨b,hb,hi⟩
  apply (same_block hp a hb hj).mpr
  exact (test e (fun x => f x ∈ b) (invariant hp a hb)).mpr ((same_block hp a hb g).mp hi)

end

end Mettapedia.Combinatorics.WitnessRigidity.InvariantMask
