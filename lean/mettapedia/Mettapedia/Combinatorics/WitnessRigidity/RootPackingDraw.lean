import Mettapedia.Combinatorics.WitnessRigidity.RootPackingPool

/-!
# Continuations in surviving directed regions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RootPacking
open Finset
open scoped Classical

variable {X I : Type*}

noncomputable section

variable {root : I → X} {R : X → X → Prop} {A : Parts I X}
    {J : Finset I} {S D U : Finset X} {u : I → ℕ} {x : X} {i : I}

theorem Draw.start (h : Function.Injective root) (R : X → X → Prop)
    (hd : Fault root J D) (hi : i ∈ J) : Draw root R J D (root i) :=
  ⟨i,hi,_,.start,mem_singleton_self _,disjoint_singleton_right.mpr (hd.2 i),
    fun _ hj => h (mem_singleton.mp hj)⟩

theorem Draw.add (p : Draw root R J D x) {y : X}
    (hy : ∀ i, y ≠ root i) (h : R x y) (hd : y ∉ D) : Draw root R J D y := by
  obtain ⟨i,hi,S,hs,hx,h₀,hr⟩ := p
  refine ⟨i,hi,_,hs.add hx h,mem_insert_self _ _,disjoint_insert_right.mpr ⟨hd,h₀⟩,?_⟩
  intro j hj
  exact hr _ ((mem_insert.mp hj).resolve_left (Ne.symm (hy _)))

theorem Draw.next [Fintype X] (p : Draw root R J D x) {y : X}
    (hy : ∀ i, y ≠ root i) (h : R x y) : y ∈ pool root R J D := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_cases hd : y ∈ D
  · exact .inl hd
  · exact .inr (p.add hy h hd)

theorem pool_mem [Fintype X] : x ∈ pool root R J D ↔ x ∈ D ∨ Draw root R J D x := by
  simp [pool]

theorem core_mem [Fintype X] :
    x ∈ core root R J ↔ ∀ D, Fault root J D → x ∈ pool root R J D := by
  simp [core]

/-- Count nonroot supply separately from the guaranteed starting roots. -/
theorem pool_count [Fintype I] [Fintype X] {R : (I ⊕ X) → (I ⊕ X) → Prop}
    {D : Finset (I ⊕ X)} (hd : Fault Sum.inl J D) (S : Finset X)
    (ha : ∀ x ∈ S, Sum.inr x ∈ pool Sum.inl R J D) :
    J.card + S.card ≤ (pool Sum.inl R J D).card := by
  rw [← card_disjSum]
  refine card_le_card ?_
  rintro (i|x) hx
  · have hi : i ∈ J := by simpa using hx
    exact pool_mem.mpr (.inr (Draw.start Sum.inl_injective R hd hi))
  · exact ha x (by simpa using hx)

theorem Draw.terminal (p : Draw root R J D (root i)) : i ∈ J := by
  obtain ⟨j,hj,S,_,hi,_,he⟩ := p
  rwa [he i hi]

theorem Built.incoming (h : Built R x S) {y : X} (hy : y ∈ S) (hn : y ≠ x) :
    ∃ z ∈ S, R z y := by
  induction h with
  | start => exact False.elim (hn (mem_singleton.mp hy))
  | @add V a b _ ha hr ih =>
    rcases mem_insert.mp hy with rfl|ho
    · exact ⟨a,mem_insert_of_mem ha,hr⟩
    obtain ⟨z,hz,hzy⟩ := ih ho
    exact ⟨z,mem_insert_of_mem hz,hzy⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.RootPacking
