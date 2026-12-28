import Mettapedia.Combinatorics.WitnessRigidity.ReadPartitionCover

/-!
# Every read is indispensable and its owner is stable across a change
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ReadPartition
open Finset
open scoped Classical

variable {I J A B : Type*} [DecidableEq I] [Fintype J] [DecidableEq J]

noncomputable section

variable {P : Finset I} {F : (I → A) → J → B} {f g : I → A}
  {D L : J → Finset I} {i : I} {j : J}

variable [Nonempty J]

omit [DecidableEq I] in
theorem Tight.unique (h : Tight P F f D) (hf : Detects P F) (hi : i ∈ D j) :
    i ∈ P ∧ ∀ k, i ∈ D k → j = k := by
  obtain ⟨c,hc⟩ := h.partition hf
  obtain ⟨hp,he⟩ := mem_filter.mp ((hc j) ▸ hi : i ∈ P.filter (fun a => c a = j))
  exact ⟨hp,fun k hk => he.symm.trans (mem_filter.mp
    (show i ∈ P.filter (fun a => c a = k) from hc k ▸ hk)).2⟩

omit [DecidableEq I] in
theorem Tight.forced (h : Tight P F f D) (hf : Detects P F) (hi : i ∈ D j) :
    ∃ g, (∀ a, a ≠ i → f a = g a) ∧ F f j ≠ F g j := by
  obtain ⟨hp,hu⟩ := h.unique hf hi
  obtain ⟨g,he,hn⟩ := hf f i hp
  refine ⟨g,he,fun hh => hn ?_⟩
  funext k
  by_cases hk : i ∈ D k
  · exact hu k hk ▸ hh
  exact h.valid k g fun a ha => he a (fun e => hk (e ▸ ha))

omit [DecidableEq I] in
theorem Tight.included (h : Tight P F f D) (hf : Detects P F)
    (hg : Local F g L) (he : ∀ a ∈ L j, f a = g a) : D j ⊆ L j := by
  intro i hi
  obtain ⟨u,hu,hn⟩ := h.forced hf hi
  by_contra he'
  apply hn
  exact (hg j f fun a ha => (he a ha).symm).symm.trans (hg j u fun a ha =>
    (he a ha).symm.trans (hu a (fun e => he' (e ▸ ha))))

omit [DecidableEq I] in
theorem Tight.step (h : Tight P F f D) (hf : Detects P F)
    (hg : Tight P F g L) (he : ∀ a, a ≠ i → f a = g a) : D = L := by
  have aux (k : J) (hn : i ∉ D k) : D k = L k := by
    have hh : L k ⊆ D k := hg.included hf h.valid fun a ha =>
      (he a (fun e => hn (e ▸ ha))).symm
    exact Subset.antisymm (h.included hf hg.valid fun a ha =>
      he a (fun e => hn (e ▸ hh ha))) hh
  have sub (k : J) : D k ⊆ L k := by
    intro x hx
    by_cases hn : i ∈ D k
    · obtain ⟨j,hj⟩ := hg.valid.need hf (h.unique hf hx).1
      by_cases hj' : i ∈ D j
      · exact (h.unique hf hn).2 j hj' |>.symm ▸ hj
      have hh := (h.unique hf hx).2 j ((aux j hj').symm ▸ hj)
      exact hh.symm ▸ hj
    exact aux k hn ▸ hx
  funext k
  refine Subset.antisymm (sub k) ?_
  intro x hx
  obtain ⟨j,hj⟩ := h.valid.need hf (hg.unique hf hx).1
  exact (hg.unique hf hx).2 j (sub j hj) |>.symm ▸ hj

end

end Mettapedia.Combinatorics.WitnessRigidity.ReadPartition
