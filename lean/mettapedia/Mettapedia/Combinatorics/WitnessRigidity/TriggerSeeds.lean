import Mettapedia.Combinatorics.WitnessRigidity.TriggerDominance
import Mettapedia.Combinatorics.WitnessRigidity.TriggerExactSize

/-!
# Hereditary tests on the singleton intersections of a column
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

def hits (F : Finset (Finset I)) (E : Finset I) :=
  E.filter fun i => ∃ T ∈ F, E ∩ T = {i}

def Good (F : Finset (Finset I)) (H : Finset I → Prop) (x : Pair I) :=
  passive x ∈ F ∧ H (hits F (active x))

def total (S : Finset I) (F : Finset (Finset I)) (H : Finset I → Prop) :=
  tally S (Good F H)

def best (S : Finset I) (H : Finset I → Prop) := tally S (fun x => H (active x))

def Supports (S : Finset I) (H : Finset I → Prop) (R : Finset I) :=
  R ⊆ S ∧ ∀ i ∈ S, H {i} → i ∈ R

omit [Fintype I] in
theorem hit : i ∈ hits F E ↔ ∃ T ∈ F, E ∩ T = {i} := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨T,_,ht⟩ := h
  exact (mem_inter.mp (ht.symm ▸ mem_singleton_self _ : i ∈ E ∩ T)).1

omit [Fintype I] in
theorem hits_mono (h : F ⊆ G) (E : Finset I) : hits F E ⊆ hits G E := by
  intro i hi
  obtain ⟨T,ht,he⟩ := hit.mp hi
  exact hit.mpr ⟨T,h ht,he⟩

omit [Fintype I] in
theorem hit_power (S E : Finset I) : hits S.powerset E = E ∩ S := by
  ext i
  constructor
  · intro h
    obtain ⟨T,ht,he⟩ := hit.mp h
    have hu := mem_inter.mp (he.symm ▸ mem_singleton_self _ : i ∈ E ∩ T)
    exact mem_inter.mpr ⟨hu.1,mem_powerset.mp ht hu.2⟩
  intro h
  obtain ⟨ha,hb⟩ := mem_inter.mp h
  exact hit.mpr ⟨{i},mem_powerset.mpr (singleton_subset_iff.mpr hb),
    inter_eq_right.mpr (singleton_subset_iff.mpr ha)⟩

theorem full (S : Finset I) (H : Finset I → Prop) : total S S.powerset H = best S H := by
  rw [total,best,as_sum,as_sum]
  refine sum_congr rfl fun x hx => ?_
  simp [Good,passive_in hx,hit_power,inter_eq_left.mpr (active_in hx)]

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
