import Mettapedia.Combinatorics.WitnessRigidity.ArrayAssemblyCover

/-!
# Restriction to any prescribed smaller set of columns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAssembly
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane TwoFamilies

variable {G J I K : Type} {b r l n p d s m w u k t v : ℕ}


variable [Fintype K] {V : Finset (Finset I)} {i : K} {A : Finset I}

def keep (f : K ↪ I) (A : Finset I) := univ.filter fun k => f k ∈ A

theorem keep_mem {f : K ↪ I} : i ∈ keep f A ↔ f i ∈ A := by simp [keep]

theorem keep_bound (f : K ↪ I) (A : Finset I) : (keep f A).card ≤ A.card := by
  rw [← card_image_of_injective _ f.injective]
  exact card_le_card (image_subset_iff.mpr fun _ h => keep_mem.mp h)

theorem trim (f : K ↪ I)
    (hc : CoverTwo V) (hu : ∀ A ∈ V, A.card ≤ u) :
    CoverTwo (V.image (keep f)) ∧ (∀ A ∈ V.image (keep f), A.card ≤ u) ∧
    (Separates V → Separates (V.image (keep f))) := by
  refine ⟨?_,?_,?_⟩
  · intro i j h
    obtain ⟨A,ha,hi,hj⟩ := hc _ _ (f.injective.ne h)
    exact ⟨_,mem_image_of_mem _ ha,keep_mem.mpr hi,keep_mem.mpr hj⟩
  · intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    exact (keep_bound _ _).trans (hu _ hb)
  intro hs i j h
  obtain ⟨A,ha,hi,hj⟩ := hs _ _ (f.injective.ne h)
  exact ⟨_,mem_image_of_mem _ ha,keep_mem.mpr hi,mt keep_mem.mp hj⟩

theorem complete (h : 2 ≤ Fintype.card K) {V : Finset (Finset K)}
    (hc : CoverTwo V) (hu : ∀ A ∈ V, A.card ≤ u) (hs : Separates V) :
    arrayMinimum K u ≤ V.card+1 := by
  have hh : Patterns (insert ∅ V) :=
    ⟨fun i j he => by
      obtain ⟨A,ha,hr⟩ := hc i j he
      exact ⟨_,mem_insert_of_mem ha,hr⟩,
    fun i j he => by
      obtain ⟨A,ha,hr⟩ := hs i j he
      exact ⟨_,mem_insert_of_mem ha,hr⟩,
    fun _ _ _ => ⟨∅,mem_insert_self ..,notMem_empty _,notMem_empty _⟩⟩
  refine ((hh.covers h).at_least ?_).trans (card_insert_le ..)
  intro A ha
  rcases mem_insert.mp ha with rfl|ha
  · simp
  exact hu _ ha

theorem trimmed (f : K ↪ I)
    (hc : CoverTwo V) (hu : ∀ A ∈ V, A.card ≤ u) :
    pairMinimum K u ≤ V.card ∧
    (2 ≤ Fintype.card K → Separates V → arrayMinimum K u ≤ V.card+1) := by
  obtain ⟨hc',hu',hy'⟩ := trim f hc hu
  constructor
  · have hh : pairMinimum K u ≤ (V.image (keep f)).card := by
      unfold pairMinimum
      exact Nat.sInf_le ⟨_,hc',rfl,hu'⟩
    exact hh.trans card_image_le
  exact fun hk hs => (complete hk hc' hu' (hy' hs)).trans (Nat.add_le_add_right card_image_le _)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAssembly
