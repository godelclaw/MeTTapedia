import Mettapedia.Combinatorics.WitnessRigidity.TriggerRecurrence

/-!
# Equality forces equality on all three sections
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
open Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E F : Finset I} {i j : I}
variable {x y : Pair I} {X Y : Finset (Pair I)} {a b : Option Bool}
variable {Γ Δ : Finset I → Prop} {σ τ : Finset I → Bool} {b₁ b₂ : Bool}

theorem diagonal (x : Pair I) : cross x x = ∅ := by
  ext i
  simp [mem_cross]
  grind

theorem Safe.bound (h : Safe Γ X) (hx : X ⊆ cube S) : X.card ≤ (model S Γ).card := by
  induction S using Finset.induction_on generalizing Γ X with
  | empty =>
    apply card_le_card
    intro x h'
    refine mem_filter.mpr ⟨hx h',fun T ht => ?_⟩
    have hu := h _ h' _ h' (diagonal x)
    rw [diagonal] at hu
    rwa [subset_empty.mp (ht.trans (active_in (hx h')))]
  | @insert i S hi ih =>
    have hu := ih (h.cut hi true) (filter_subset _ _)
    have hv := ih (h.cut hi false) (filter_subset _ _)
    have hw := ih (h.both hi) (filter_subset _ _)
    have he := census hi hx
    rw [recurrence _ hi]
    omega

structure Sections (S : Finset I) (Γ : Finset I → Prop) (X : Finset (Pair I)) (i : I) : Prop where
  cuts : ∀ b : Bool, Sharp S Γ (cut S X i b)
  shared : Sharp S (contract Γ i) (both S X i)
  lines : ∀ x ∈ cube S, Regular X i x

theorem Sharp.sections (h : Sharp (insert i S) Γ X) (hi : i ∉ S) : Sections S Γ X i := by
  have ha (b) := (h.safe.cut hi b).bound (filter_subset _ _)
  have hu := ha true
  have hv := ha false
  have hw := (h.safe.both hi).bound (filter_subset _ _)
  have he := census hi h.inside
  have hm := h.size
  rw [recurrence _ hi] at hm
  refine ⟨fun b => ⟨filter_subset _ _,h.safe.cut hi b,?_⟩,
    ⟨filter_subset _ _,h.safe.both hi,by omega⟩,regular_iff.mp (by omega)⟩
  cases b <;> omega

theorem Sections.shrink (h : Sections S Γ X i) (he : cut S X i true = cut S X i false) (hx : x ∈ X) (hs : x ∈ cube (insert i S)) :
    put i none x ∈ X := by
  have hu := clear_in hs
  have ht : put i (x i) (put i none x) ∈ X := by simpa [put_same]
  by_contra hn
  have hw : put i none (put i none x) ∉ X := by simpa only [put_put]
  have hr := h.lines _ hu
  cases ha : x i with
  | none => exact hn (by rwa [← ha,put_same])
  | some b =>
    rw [ha] at ht
    have hh : put i none x ∈ cut S X i b := mem_cut.mpr ⟨hu,Or.inl ht⟩
    have hd : put i none x ∈ cut S X i true ∧ put i none x ∈ cut S X i false := by
      cases b
      · exact ⟨he.symm ▸ hh,hh⟩
      exact ⟨hh,he ▸ hh⟩
    exact hw (hr.1 ⟨(mem_cut.mp hd.1).2.resolve_right hw,(mem_cut.mp hd.2).2.resolve_right hw⟩)

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
