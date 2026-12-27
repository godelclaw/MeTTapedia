import Mettapedia.Combinatorics.WitnessRigidity.RootPackingReach

/-!
# The small cut supplied by a failed demand
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RootPacking
open Finset
open scoped Classical

variable {X I : Type*}

noncomputable section

/-- A set of roots, their disjoint prefixes, and a region U which
contains all prefixes and all their one-point continuations other
than roots. Fewer than one point per root lies beyond the prefixes. -/
structure Region (G : System I X) (J : Finset I) (A : Parts I X)
    (U : Finset X) : Prop where
  ok : ∀ i ∈ J, G.ok i (A i)
  sep : ∀ ⦃i j x⦄, i ∈ J → j ∈ J → x ∈ A i → x ∈ A j → i = j
  inside : J.biUnion A ⊆ U
  roots : ∀ i, G.root i ∈ U → i ∈ J
  small : (U \ J.biUnion A).card < J.card
  block : ∀ i ∈ J, ∀ b, (∀ j, b ≠ G.root j) → G.ok i (insert b (A i)) → b ∈ U

/-- Only prefixes strictly below their respective demands need checking. -/
def LocalSupply (G : System I X) (u : I → ℕ) :=
  ∀ ⦃J A U⦄, Region G J A U → (∀ i ∈ J, (A i).card < u i) → ∑ i ∈ J, u i ≤ U.card

variable {G : System I X} {P A K : Parts I X} {i j r : I} {S T : Finset X} {a b : X}
    {t : I → ℕ}
variable {J : Finset I} {B U : Finset X} {u : I → ℕ}

theorem Frame.region (f : Frame G t r A K) (hr : r ∈ J)
    (hj : ∀ i, i ∈ J ↔ (A i).Nonempty) (h : ∀ b, Free K b → ¬ Touch G A b) :
    Region G J A (J.biUnion K) := by
  obtain ⟨P,p⟩ := f.extend
  have he (i : I) := (f.sub i).trans (p.incl i)
  refine ⟨fun i hi => (f.active i).resolve_left ((hj i).mp hi).ne_empty,
    fun {i j _} _ _ hi hh => p.sep (he i hi) (he j hh),?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i,hi,f.sub i hx⟩
  · intro i hi
    obtain ⟨j,h₀,h₁⟩ := mem_biUnion.mp hi
    rwa [p.sep (G.fixed (p.ok i)) (p.incl j h₁)]
  · have hs : (J.biUnion K \ J.biUnion A) ⊆ J.biUnion (fun i => K i \ A i) := by
      intro x hx
      obtain ⟨h₀,h₁⟩ := mem_sdiff.mp hx
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp h₀
      exact mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr
        ⟨hx,fun hh => h₁ (mem_biUnion.mpr ⟨i,hi,hh⟩)⟩⟩
    refine lt_of_le_of_lt ((card_le_card hs).trans card_biUnion_le) ?_
    have hc : (∑ _ ∈ J, 1 : ℕ) = J.card := by simp
    rw [← hc]
    apply sum_lt_sum
    · intro i _
      by_cases hi : i = r
      · simp [hi,f.full]
      · simp [card_sdiff_of_subset (f.sub i),f.gap i hi]
    exact ⟨r,hr,by simp [f.full]⟩
  · intro i _ b hn hb
    by_contra ho
    refine h b ?_ ⟨i,hb⟩
    intro j h₀
    have hh : j ∉ J := fun hj => ho (mem_biUnion.mpr ⟨j,hj,h₀⟩)
    have hz : A j = ∅ := not_nonempty_iff_eq_empty.mp (mt (hj j).mpr hh)
    have heq : K j = {G.root j} := by
      refine (eq_of_subset_of_card_le (singleton_subset_iff.mpr (G.fixed (f.part j))) ?_).symm
      simp [f.gap j (fun h => hh (h ▸ hr)),hz]
    exact hn j (mem_singleton.mp (heq ▸ h₀))

end

end Mettapedia.Combinatorics.WitnessRigidity.RootPacking
