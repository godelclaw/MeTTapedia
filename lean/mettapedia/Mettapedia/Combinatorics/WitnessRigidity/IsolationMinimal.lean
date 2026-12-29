import Mettapedia.Combinatorics.WitnessRigidity.IsolationRows

/-!
# Every incidence table contains the canonical rows up to renaming
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead LabelCover
open scoped Classical

noncomputable section

variable {I L Y K : Type*} {s : Finset (Bits I)} {T : I → Finset L}

theorem name_forced (ht : Represents T (fun x => ¬ generates s x)) (a : ↥(basis s)) :
    ∃ b, ∀ i, b ∈ T i ↔ a.val i = true := by
  have ha : generates s a.val := ⟨_,basis_subset s a.property,le_rfl⟩
  have hb : ∃ b, Enabled T a.val b :=
    Classical.byContradiction fun h => (ht _).mpr h ha
  obtain ⟨b,hb⟩ := hb
  let z := fun i => decide (b ∈ T i)
  have he (i : I) : z i = true ↔ b ∈ T i := by simp [z]
  have hg : generates s z := by
    by_contra hn
    exact (ht z).mp hn ⟨b,hb.1,fun i hi => (he i).mpr hi⟩
  have hz : z ≤ a.val := bit_order.mpr fun i hi => hb.2 i ((he i).mp hi)
  have eq := basis_forced a.property hg hz
  exact ⟨b,fun i => by rw [← he,eq]⟩

theorem rows_embed (ht : Represents T (fun x => ¬ generates s x)) :
    ∃ f : ↥(basis s) ↪ L, ∀ i a, f a ∈ T i ↔ a ∈ rows s i := by
  choose f hf using name_forced ht
  have hinj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply le_antisymm <;> rw [bit_order] <;> intro i <;> rw [← hf,← hf,h] <;> exact id
  exact ⟨⟨f,hinj⟩,fun i a => (hf a i).trans (mem_rows i a).symm⟩

theorem rows_min (ht : Represents T (fun x => ¬ generates s x)) (i : I) :
    (rows s i).card ≤ (T i).card := by
  obtain ⟨f,hf⟩ := rows_embed ht
  rw [← card_map (f := f)]
  apply card_le_card
  intro b hb
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hb
  exact (hf i a).mpr ha

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
