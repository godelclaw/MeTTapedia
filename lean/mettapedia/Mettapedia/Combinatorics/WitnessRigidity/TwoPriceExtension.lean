import Mettapedia.Combinatorics.WitnessRigidity.TwoPricePatterns

/-!
# Extend either price block by the same number of private choices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoPrice
open Finset DynamicCover Profile ForestCut DistinctGraph MarkedLists MarkedTable MarkedWidth MarkedVolume Priced TaggedWitness
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s t : Finset V} {v : V}

theorem Witness.add (m : Witness E A s) (sym : Std.Symm E) (irr : ∀ i, ¬E i i)
    (fresh : v ∉ s) {B : Type} [Fintype B] (q : m.I → B → Colour × Bool)
    (w : m.I → B → Colour) (good : ∀ i a, (q i a).2 = true → v ∈ A)
    (free : ∀ i a, Available E s v (m.word i) (w i a))
    (matchAt : ∀ i a b, admits (q i a) (w i b) ↔ a = b) :
    ∃ n : Witness E A (insert v s), n.size = m.size * Fintype.card B := by
  let n : Witness E A (insert v s) := {
    I := m.I × B
    fi := inferInstance
    price := fun z => m.price z.1
    word := fun z => Function.update (m.word z.1) v (w z.1 z.2)
    lists := fun z => Function.update (m.lists z.1) v (q z.1 z.2)
    valid := by
      rintro ⟨i,a⟩ u
      by_cases e : u = v
      · subst u
        rw [Function.update_self]
        exact good i a
      rw [Function.update_of_ne e]
      exact m.valid i u
    proper := by
      rintro ⟨i,a⟩
      have h : Accept E s (Function.update (m.lists i) v (q i a)) (m.word i) := by
        refine ⟨m.proper i,?_⟩
        intro u hu
        rw [Function.update_of_ne (by rintro rfl; contradiction : u ≠ v)]
        exact (m.diag i i le_rfl).mpr rfl u hu
      exact (h.put sym irr fresh (free i a) (by
        rw [Function.update_self]
        exact (matchAt i a a).mpr rfl)).1
    diag := by
      rintro ⟨i,a⟩ ⟨j,b⟩ le
      change m.price i ≤ m.price j at le
      simp only [MarkedWidth.update fresh,m.diag i j le,Prod.mk.injEq]
      by_cases e : i = j
      · subst j
        rw [matchAt]
      simp [e] }
  exact ⟨n,Fintype.card_prod _ _⟩

theorem Witness.join (p : Witness E A s) (q : Minor E A t) (sym : Std.Symm E) (apart : Apart E s t) :
    ∃ r : Witness E A (s ∪ t), r.size = p.size * q.size := by
  let r : Witness E A (s ∪ t) := {
    I := p.I × q.I
    fi := inferInstance
    price := fun z => p.price z.1
    word := fun z => CycleVolume.mix s (p.word z.1) (q.word z.2)
    lists := fun z => MarkedVolume.splice s (p.lists z.1) (q.lists z.2)
    valid := by
      intro z v
      by_cases h : v ∈ s
      · simpa [MarkedVolume.splice,h] using p.valid z.1 v
      simpa [MarkedVolume.splice,h] using q.valid z.2 v
    proper := fun z => CycleVolume.legal_mix sym apart (p.proper z.1) (q.proper z.2)
    diag := by
      rintro ⟨i,a⟩ ⟨j,b⟩ le
      constructor
      · intro h
        refine Prod.ext ((p.diag i j le).mp ?_) ((q.diag a b).mp ?_)
        · intro v hv
          simpa [MarkedVolume.splice,CycleVolume.mix,hv] using h v (mem_union_left _ hv)
        intro v hv
        have out := disjoint_right.mp apart.1 hv
        simpa [MarkedVolume.splice,CycleVolume.mix,out] using h v (mem_union_right _ hv)
      intro eq v hv
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rcases mem_union.mp hv with left | right
      · simpa [MarkedVolume.splice,CycleVolume.mix,left] using (p.diag i i le_rfl).mpr rfl v left
      have out := disjoint_right.mp apart.1 right
      simpa [MarkedVolume.splice,CycleVolume.mix,out] using (q.diag a a).mpr rfl v right }
  exact ⟨r,Fintype.card_prod _ _⟩


variable (sym : Std.Symm E) (irr : ∀ i, ¬E i i)
include sym irr

theorem Witness.grow (m : Witness E A s) (fresh : v ∉ s) (h : Step E A s v) :
    ∃ n : Witness E A (insert v s), n.size = m.size * choices A v := by
  by_cases mark : v ∈ A
  · obtain ⟨n,eq⟩ := m.add sym irr fresh
      (fun _ c => (c,true)) (fun _ c => c) (fun _ _ _ => mark)
      (fun _ _ u hu e => (h.2 mark u hu e).elim) (fun _ _ _ => eq_comm)
    exact ⟨n,by simpa [choices,mark,Colour] using eq⟩
  choose c hc using fun i => h.1.choose (m.word i)
  have free (i : m.I) (a : Bool) : Available E s v (m.word i) (shade (c i) a) := by
    intro u hu e
    rw [hc _ _ hu e]
    exact Ne.symm ((shade_range _ _).mpr ⟨a,rfl⟩)
  obtain ⟨n,eq⟩ := m.add sym irr fresh (fun i a => (shade (c i) (!a),false))
    (fun i a => shade (c i) a) (by simp) free (fun i => twin (c i))
  exact ⟨n,by simpa [choices,mark] using eq⟩

end Mettapedia.Combinatorics.WitnessRigidity.TwoPrice
