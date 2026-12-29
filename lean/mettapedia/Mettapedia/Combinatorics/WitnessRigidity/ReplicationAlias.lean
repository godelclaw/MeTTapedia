import Mettapedia.Combinatorics.WitnessRigidity.ReplicationTrace

/-!
# Distinct retests under a bit projection
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Replication
open Finset CrossRead CrossMass SkipTrace SkipProgram ProbeProjection
open scoped Classical

noncomputable section

variable {I J K : Type*} {p : Wiring I J} {q : Wiring J K}
variable {h l : List I} {i : I} {j : J}

/-- The source sites with at least two addresses in a support. -/
def aliases (p : Wiring I J) (u : Finset J) :=
  (p.support u).filter fun i => ∃ j ∈ u, ∃ k ∈ u,
    j ≠ k ∧ p.tap j = some i ∧ p.tap k = some i

theorem mem_aliases {u : Finset J} :
    i ∈ aliases p u ↔ ∃ j ∈ u, ∃ k ∈ u, j ≠ k ∧ p.tap j = some i ∧ p.tap k = some i := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨j,hj,_,_,_,he,_⟩ := h
  exact (p.mem_support u i).mpr ⟨j,hj,he⟩

theorem aliases_mono (p : Wiring I J) {u v : Finset J} (hu : u ⊆ v) :
    aliases p u ⊆ aliases p v := by
  intro i hi
  obtain ⟨j,hj,k,hk,h⟩ := mem_aliases.mp hi
  exact mem_aliases.mpr ⟨j,hu hj,k,hu hk,h⟩

theorem aliases_empty (p : Wiring I J) (u : Finset J) :
    aliases p u = ∅ ↔ p.Separate u := by
  rw [eq_empty_iff_forall_notMem]
  constructor
  · intro h j hj k hk i he he'
    exact Classical.byContradiction fun hn =>
      h i (mem_aliases.mpr ⟨j,hj,k,hk,hn,he,he'⟩)
  · intro h i hi
    obtain ⟨j,hj,k,hk,hn,he,he'⟩ := mem_aliases.mp hi
    exact hn (h _ hj _ hk _ he he')

theorem mem_trace {l : List J} :
    i ∈ p.trace l ↔ ∃ j ∈ l, p.tap j = some i := by
  simp [Wiring.trace,List.mem_filterMap]

theorem trace_cons {l : List J} :
    i ∈ reused (p.trace (j :: l)) ↔
      (p.tap j = some i ∧ i ∈ p.trace l) ∨ i ∈ reused (p.trace l) := by
  cases h : p.tap j with
  | none => simp [Wiring.trace,h]
  | some k => simp [Wiring.trace,h,reused_cons,eq_comm]

/-- Images of physically repeated addresses and aliases may overlap.
Their union is exact even when the support contains silent addresses. -/
theorem reused_trace (p : Wiring I J) (l : List J) :
    reused (p.trace l) = p.support (reused l) ∪ aliases p l.toFinset := by
  induction l with
  | nil => simp [Wiring.trace,aliases,Wiring.support,reused]
  | cons j l ih =>
    ext i
    rw [trace_cons,mem_trace,ih]
    simp only [mem_union,Wiring.mem_support,mem_aliases,reused_cons,
      List.mem_toFinset,List.mem_cons]
    constructor
    · rintro (⟨he,k,hk,hk'⟩|⟨k,hk,he⟩|⟨a,ha,c,hc,h⟩)
      · by_cases hh : j = k
        · exact Or.inl ⟨k,Or.inl ⟨hh.symm,hk⟩,hk'⟩
        · exact Or.inr ⟨j,Or.inl rfl,k,Or.inr hk,hh,he,hk'⟩
      · exact Or.inl ⟨k,Or.inr hk,he⟩
      · exact Or.inr ⟨a,Or.inr ha,c,Or.inr hc,h⟩
    · rintro (⟨k,⟨rfl,hk⟩|hk,he⟩|⟨a,ha,c,hc,hn,he,hf⟩)
      · exact Or.inl ⟨he,_,hk,he⟩
      · exact Or.inr (Or.inl ⟨k,hk,he⟩)
      · rcases ha with rfl|ha <;> rcases hc with rfl|hc
        · exact (hn rfl).elim
        · exact Or.inl ⟨he,c,hc,hf⟩
        · exact Or.inl ⟨hf,a,ha,he⟩
        · exact Or.inr (Or.inr ⟨a,ha,c,hc,hn,he,hf⟩)

end

end Mettapedia.Combinatorics.WitnessRigidity.Replication
