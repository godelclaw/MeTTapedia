import Mettapedia.Combinatorics.WitnessRigidity.PercentCharges

/-!
# The surviving charges on a submatching after the revelation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipEdge
open scoped Classical

noncomputable section

variable {I B : Type*} {G : I → I → Prop} {x y z : Bits I} {i j : I}
variable {H K T : Finset (I × I)} {p q : I × I} {m : Bits I → ℝ}
variable {d : B → Block I} {a c : B} [Fintype I] [Fintype B] {h r e f : ℕ}

omit [Fintype I] in
theorem shared_edge {U : Finset I} (hp : p ∈ released G H (outside d a c) x)
    (hi : Incident p i)
    (hh : i ∈ ((d a).reads x \ U) ∩ ((d c).reads x \ U)) :
    i ∈ shared d a c x ∧ p ∈ clash H d a c x := by
  obtain ⟨hu,hl,hr,_⟩ := mem_filter.mp hp
  obtain ⟨hf,hg⟩ := mem_inter.mp hh
  have he : i ∈ shared d a c x := by
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_sdiff.mp hf).1,(mem_sdiff.mp hg).1⟩,?_⟩
    rcases hi with rfl|rfl <;> assumption
  refine ⟨he,mem_filter.mpr ⟨hu,?_⟩⟩
  rcases hi with rfl|rfl
  · exact Or.inl he
  · exact Or.inr he

omit [Fintype I] in
theorem free_edge {U : Finset I} (hp : p ∈ released G H (outside d a c) x)
    (hn : p ∉ T) (ht : spent G H d a c x ⊆ T)
    (hh : sharedAt ((d a).reads x \ U) ((d c).reads x \ U) p.1 p.2) :
    x p.1 = false ∧ x p.2 = false := by
  have hc : p ∈ clash H d a c x := by
    rcases hh with hh|hh
    · exact (shared_edge hp (Or.inl rfl) hh).2
    · exact (shared_edge hp (Or.inr rfl) hh).2
  have hg : ¬ (x p.1 = true ∨ x p.2 = true) := fun h => no_active_overlap ht hp hn h hc
  simpa using hg

omit [Fintype I] in
theorem live_endpoint {U : Finset I} (hp : p ∈ released G H (outside d a c) x)
    (hn : p ∉ T) (ht : spent G H d a c x ⊆ T) (hi : Incident p i)
    (hh : i ∈ ((d a).reads x \ U) ∩ ((d c).reads x \ U)) :
    i ∈ resting G d a c x := by
  have ho : sharedAt ((d a).reads x \ U) ((d c).reads x \ U) p.1 p.2 := by
    rcases hi with rfl|rfl
    · exact Or.inl hh
    · exact Or.inr hh
  have he := free_edge hp hn ht ho
  have hz (k) (hk : Incident p k) : x k = false := by
    rcases hk with rfl|rfl
    · exact he.1
    · exact he.2
  refine mem_filter.mpr ⟨(shared_edge hp hi hh).1,hz i hi,?_⟩
  intro j hj
  by_cases hu : Incident p j
  · exact hz _ hu
  · exact (mem_filter.mp hp).2.2.2 i j hi hj hu

omit [Fintype I] in
theorem after_bounds {U : Finset I} (hg : Induced G K)
    (hk : K ⊆ released G H (outside d a c) x \ T)
    (ht : spent G H d a c x ⊆ T)
    (hr : onArc H (resting G d a c x) ≤ r)
    (he : (lit G H d a c x \ T).card ≤ e) :
    Bounds (lhs K) (rhs K) ((d a).reads x \ U) ((d c).reads x \ U) x r e := by
  refine ⟨?_,?_,(active_bound hk ht).trans he⟩
  · rw [← footprint hg.pairs]
    refine le_trans (Nat.add_le_add ?_ ?_) hr
    · refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
      intro p hp
      obtain ⟨hu,hn⟩ := mem_sdiff.mp (hk p.property)
      exact mem_filter.mpr ⟨(mem_filter.mp hu).1,
        live_endpoint hu hn ht (Or.inl rfl) (mem_filter.mp hp).2⟩
    · refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
      intro p hp
      obtain ⟨hu,hn⟩ := mem_sdiff.mp (hk p.property)
      exact mem_filter.mpr ⟨(mem_filter.mp hu).1,
        live_endpoint hu hn ht (Or.inr rfl) (mem_filter.mp hp).2⟩
  · intro p hh
    obtain ⟨hu,hn⟩ := mem_sdiff.mp (hk p.property)
    exact free_edge hu hn ht hh

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
