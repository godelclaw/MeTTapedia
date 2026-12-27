import Mettapedia.Combinatorics.WitnessRigidity.InvariantMaskStable

/-!
# All accepting histories at a fixed covered set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.InvariantMask
open Finset OrderedBlocks BlockMobius Equiv CycleMask
open scoped Classical

variable {I : Type*} [DecidableEq I] [Fintype I]

noncomputable section

variable {f : I → I} {p : Parts I} {s : Finset I}

theorem big (a : feasible f s) {b : Finset I} (r : b ⊆ s) (ne : b.Nonempty)
    (g : saturated s (label f) b) : 2 ≤ b.card := by
  obtain ⟨i,u⟩ := ne
  exact one_lt_card.mpr
    ⟨f i,g _ u _ (closed a (r u)) (constant f i),i,u,(mem_filter.mp (a.2 (r u))).2⟩

theorem sufficient (a : feasible f s) (t : cover p = s)
    (g : ∀ b ∈ p, saturated s (label f) b) : passes p f := by
  intro i
  rw [accepts]
  by_cases e : i ∈ cover p
  · rw [ite_eq_left e]
    obtain ⟨b,hb,u⟩ := covered.mp e
    rw [t] at e
    exact ⟨(mem_filter.mp (a.2 e)).2,b,hb,u,g _ hb i u _ (closed a e) (constant f i)⟩
  rw [ite_eq_right e,t]
  by_cases v : f i = i
  · exact Or.inl v
  exact Or.inr (a.1 (mem_image_of_mem f (mem_filter.mpr ⟨mem_univ i,v⟩)))

theorem fibre (a : feasible f s) :
    ((families I).filter (fun p => passes p f)).filter (fun p => cover p = s) =
      (partials (saturated s (label f)) s).filter (fun p => s \ cover p = ∅) := by
  ext p
  rw [mem_filter,mem_filter,mem_filter,sdiff_eq_empty_iff_subset]
  constructor
  · rintro ⟨⟨hp,k⟩,rfl⟩
    refine ⟨member.mpr ⟨?_,(member.mp hp).2⟩,Subset.rfl⟩
    intro b hb
    exact block.mpr ⟨fun i hi => covered.mpr ⟨b,hb,hi⟩,
      (block.mp ((member.mp hp).1 hb)).2.1,preserves hp k hb⟩
  rintro ⟨hp,g⟩
  have t := Subset.antisymm (contained hp) g
  refine ⟨⟨member.mpr ⟨?_,(member.mp hp).2⟩,sufficient a t ?_⟩,t⟩
  · intro b hb
    obtain ⟨r,v,e⟩ := block.mp ((member.mp hp).1 hb)
    exact block.mpr ⟨subset_univ _,v,big a r v e⟩
  exact fun b hb => (block.mp ((member.mp hp).1 hb)).2.2

end

end Mettapedia.Combinatorics.WitnessRigidity.InvariantMask
