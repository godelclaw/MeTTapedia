import Mettapedia.Combinatorics.WitnessRigidity.MarkedVolumeProduct

/-!
# A lower bound that distinguishes marked sites from unmarked sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedVolume
open Finset DynamicCover Profile ForestCut DistinctGraph MarkedLists MarkedTable MarkedWidth
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s t : Finset V} {v : V}

def Bare (E : V → V → Prop) (A s : Finset V) :=
  ∃ m : Minor E A s, 13^s.card ≤ m.size^4

def Plenty (E : V → V → Prop) (A s : Finset V) :=
  ∃ m : Minor E A s, 81^(s ∩ A).card * 13^(s \ A).card ≤ m.size^4

theorem Bare.weaken (h : Bare E A s) (avoid : ∀ i ∈ s, i ∉ A) : Plenty E A s := by
  obtain ⟨m,size⟩ := h
  have away : Disjoint s A := disjoint_left.mpr avoid
  refine ⟨m,?_⟩
  rw [disjoint_iff_inter_eq_empty.mp away,sdiff_eq_self_of_disjoint away]
  simpa

variable (sym : Std.Symm E) (irr : ∀ i, ¬E i i)
include sym irr

theorem bare (sparse : Sparse E) (bip : Bipartite E) (A s : Finset V) : Bare E A s := by
  apply CycleVolume.induction_on sparse sym irr bip (Bare E A) _ _ _ _ s
  · exact convert_supply (CycleVolume.start _ _ _) A
  · intro t u fresh leaf prev
    obtain ⟨m,le⟩ := prev
    choose c hc using fun i => leaf.choose (m.word i)
    have free (i : m.I) (a : Bool) : Available E t u (m.word i) (shade (c i) a) := by
      intro j hj e
      rw [hc _ _ hj e]
      exact Ne.symm ((shade_range _ _).mpr ⟨a,rfl⟩)
    obtain ⟨n,eq⟩ := m.extend sym irr fresh (fun i a => (shade (c i) (!a),false))
      (fun i a => shade (c i) a) (by simp) free (fun i => twin (c i))
    refine ⟨n,?_⟩
    rw [eq,mul_pow,Fintype.card_bool,card_insert_of_notMem fresh,pow_succ]
    exact Nat.mul_le_mul le (by decide)
  · intro t thin l nd long cycle sub ev
    exact convert_supply (CycleIsolation.isolated thin sym nd long cycle sub ev) A
  intro t r apart left right
  obtain ⟨p,hp⟩ := left
  obtain ⟨q,hq⟩ := right
  obtain ⟨m,eq⟩ := product p q sym apart
  refine ⟨m,?_⟩
  rw [card_union_of_disjoint apart.1,pow_add,eq,mul_pow]
  exact Nat.mul_le_mul hp hq

theorem Plenty.add (h : Plenty E A s) (fresh : v ∉ s) (step : Step E A s v) :
    Plenty E A (insert v s) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨m,eq⟩ := p.grow sym irr fresh step
  refine ⟨m,?_⟩
  rw [eq,mul_pow]
  by_cases mark : v ∈ A
  · have away : v ∉ s ∩ A := fun m => fresh (mem_inter.mp m).1
    rw [insert_inter_of_mem mark,insert_sdiff_of_mem _ mark,
      card_insert_of_notMem away,pow_succ,choices,ite_eq_left mark,mul_right_comm]
    exact Nat.mul_le_mul_right _ hp
  have away : v ∉ s \ A := fun m => fresh (mem_sdiff.mp m).1
  rw [insert_inter_of_notMem mark,insert_sdiff_of_notMem _ mark,
    card_insert_of_notMem away,pow_succ,choices,ite_eq_right mark,← mul_assoc]
  exact Nat.mul_le_mul hp (by decide)

theorem plenty (safe : Safe E A) (sparse : Sparse E) (bip : Bipartite E)
    (s : Finset V) : Plenty E A s :=
  safe.induct _ (fun t avoid => (bare sym irr sparse bip A t).weaken avoid)
    (fun _ _ fresh step prev => prev.add sym irr fresh step) s

end Mettapedia.Combinatorics.WitnessRigidity.MarkedVolume
