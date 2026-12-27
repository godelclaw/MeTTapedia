import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-!
# Disjoint blocks chosen from a hereditary ground set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.OrderedBlocks
open Finset
open scoped Classical

variable {I R : Type*} [DecidableEq I] [CommSemiring R]

noncomputable section

abbrev Parts (I : Type*) := Finset (Finset I)

def blocks (A : Finset I → Prop) (s : Finset I) : Parts I :=
  s.powerset.filter (fun b => b.Nonempty ∧ A b)

def partials (A : Finset I → Prop) (s : Finset I) : Finset (Parts I) :=
  (blocks A s).powerset.filter fun p => ∀ b ∈ p, ∀ c ∈ p, b ≠ c → Disjoint b c

variable {A : Finset I → Prop} {s b : Finset I} {p : Parts I}

omit [DecidableEq I] in
theorem block : b ∈ blocks A s ↔ b ⊆ s ∧ b.Nonempty ∧ A b := by
  simp only [blocks,mem_filter,mem_powerset]

theorem member : p ∈ partials A s ↔
    p ⊆ blocks A s ∧ ∀ b ∈ p, ∀ c ∈ p, b ≠ c → Disjoint b c := by
  simp only [partials,mem_filter,mem_powerset]

theorem empty : ∅ ∈ partials A s := member.mpr ⟨empty_subset _,by simp⟩

theorem absent (h : p ∈ partials A (s \ b)) : b ∉ p := by
  intro t
  obtain ⟨e,⟨x,hx⟩,_⟩ := block.mp ((member.mp h).1 t)
  exact (mem_sdiff.mp (e hx)).2 hx

theorem drop (h : p ∈ partials A s) (a : b ∈ p) : p.erase b ∈ partials A (s \ b) := by
  obtain ⟨e,d⟩ := member.mp h
  refine member.mpr ⟨?_,fun c hc t ht => d c (mem_of_mem_erase hc) t (mem_of_mem_erase ht)⟩
  intro c hc
  obtain ⟨u,v⟩ := mem_erase.mp hc
  obtain ⟨w,z⟩ := block.mp (e v)
  exact block.mpr ⟨subset_sdiff.mpr ⟨w,d c v b a u⟩,z⟩

theorem join (a : b ∈ blocks A s) (h : p ∈ partials A (s \ b)) :
    insert b p ∈ partials A s := by
  obtain ⟨e,d⟩ := member.mp h
  have g : ∀ c ∈ p, c ∈ blocks A s ∧ Disjoint c b := by
    intro c v
    obtain ⟨w,z⟩ := block.mp (e v)
    obtain ⟨v1,v2⟩ := subset_sdiff.mp w
    exact ⟨block.mpr ⟨v1,z⟩,v2⟩
  refine member.mpr ⟨?_,?_⟩
  · intro c v
    rcases mem_insert.mp v with rfl|u
    · exact a
    exact (g _ u).1
  intro c hc t ht ne
  rcases mem_insert.mp hc with rfl|u <;> rcases mem_insert.mp ht with rfl|v
  · exact False.elim (ne rfl)
  · exact (g _ v).2.symm
  · exact (g _ u).2
  exact d _ u _ v ne

end

end Mettapedia.Combinatorics.WitnessRigidity.OrderedBlocks
