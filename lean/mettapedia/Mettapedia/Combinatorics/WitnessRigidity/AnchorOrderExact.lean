import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderSchedule

/-!
# The sharp cost of forgetting local rankings
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I : Type*} {K : I → Type*} {h : ∀ i, K i → ℕ}

variable [Fintype I] [∀ i, Fintype (K i)] {V C : Type*}

theorem event_count (h : ∀ i, K i → ℕ) :
    Fintype.card (Σ k, Event h k) = bound h := by
  simp only [Event,Fintype.card_sigma,Fintype.card_option,Fintype.card_fin,bound]

theorem chain_lower [Fintype C] {f : (∀ i, Letter h i) → C} (hf : Proper (Product (chain h)) f) :
    bound h ≤ Fintype.card C := by
  let e := (Fintype.equivFin (Tick h)).toEmbedding.trans Fin.valEmbedding
  rw [← event_count]
  exact Fintype.card_le_of_injective _ (many e hf)

theorem chain_upper (h : ∀ i, K i → ℕ) :
    ∃ f : (∀ i, Letter h i) → Fin (bound h), Proper (Product (chain h)) f :=
  layer_upper (chain_rise h) (fun _ y => Nat.le_of_lt_succ y.2.isLt)

omit [Fintype I] [∀ i, Fintype (K i)] in
theorem chain_self (y : ∀ i, Letter h i) : Product (chain h) y y := fun _ _ => le_rfl

theorem chain_min [Fintype C] {e : (∀ i, Letter h i) → V} (he : Function.Injective e) :
    (∃ F : C → Finset V, Anchors (Product (chain h)) e F) ↔ bound h ≤ Fintype.card C := by
  rw [colors_iff chain_self he]
  constructor
  · exact fun ⟨_,hf⟩ => chain_lower hf
  intro hn
  obtain ⟨f,hf⟩ := chain_upper h
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (bound h)) ≤ Fintype.card C by simpa)
  exact ⟨j ∘ f,fun _ _ hr ha => hf _ _ hr (j.injective ha)⟩

theorem repeated (I K : Type*) [Fintype I] [Fintype K] (d : ℕ) :
    bound (K := fun _ : I => K) (fun _ _ => d) =
      Fintype.card K ^ Fintype.card I * (Fintype.card I*d + 1) := by
  simp [bound]

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
