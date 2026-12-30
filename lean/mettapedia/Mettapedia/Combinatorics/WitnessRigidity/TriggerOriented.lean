import Mettapedia.Combinatorics.WitnessRigidity.TriggerEdges

/-!
# All consistent orientations have the same size, and every switch loses words
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
open Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E F : Finset I} {i j : I}
variable {x y : Pair I} {X Y : Finset (Pair I)} {a b : Option Bool}
variable {Γ Δ : Finset I → Prop} {σ τ : Finset I → Bool} {b₁ b₂ : Bool}

def admissible (Γ : Finset I → Prop) (σ : Finset I → Bool) (x : Pair I) :=
  Ban (shade Γ σ true) (active x) ∧ Ban (shade Γ σ false) (passive x)

def oriented (S : Finset I) (Γ : Finset I → Prop) (σ : Finset I → Bool) :=
  (cube S).filter (admissible Γ σ)

def model (S : Finset I) (Γ : Finset I → Prop) :=
  (cube S).filter fun x => Ban Γ (active x)

def Safe (Γ : Finset I → Prop) (X : Finset (Pair I)) :=
  ∀ x ∈ X, ∀ y ∈ X, cross y x = ∅ → ¬ Γ (cross x y)

structure Sharp (S : Finset I) (Γ : Finset I → Prop) (X : Finset (Pair I)) : Prop where
  inside : X ⊆ cube S
  safe : Safe Γ X
  size : X.card = (model S Γ).card

omit [Fintype I] in
theorem consistent_iff :
    Consistent S Γ σ ↔ Independent S (Ban (shade Γ σ true)) (Ban (shade Γ σ false)) := by
  constructor
  · intro h i hi hu hv
    obtain ⟨E,he,h₁,hE,hp⟩ := (colored_uses hi).mp hu
    obtain ⟨F,hf,h₂,hF,hq⟩ := (colored_uses hi).mp hv
    exact (by decide : true ≠ false) (hp.symm.trans ((h E he hE F hf hF i h₁ h₂).trans hq))
  intro h E he hE F hf hF i hi hj
  have hh := h i (he hi)
  rw [colored_uses (he hi),colored_uses (he hi)] at hh
  cases h₁ : σ E <;> cases h₂ : σ F
  · rfl
  · exact (hh ⟨F,hf,hj,hF,h₂⟩ ⟨E,he,hi,hE,h₁⟩).elim
  · exact (hh ⟨E,he,hi,hE,h₁⟩ ⟨F,hf,hj,hF,h₂⟩).elim
  rfl

theorem oriented_size (S : Finset I) (Γ : Finset I → Prop) (σ : Finset I → Bool) :
    (oriented S Γ σ).card ≤ (model S Γ).card ∧
    ((oriented S Γ σ).card = (model S Γ).card ↔ Consistent S Γ σ) := by
  have he : (fun x : Pair I => Ban (shade Γ σ true) (active x) ∧
      Ban (shade Γ σ false) (active x)) = (fun x => Ban Γ (active x)) :=
    funext fun _ => propext (shades _ _ _)
  have h := comparison (ban_anti (shade Γ σ true)) (ban_anti (shade Γ σ false)) S
  have h' := comparison_eq (S := S) (ban_anti (shade Γ σ true)) (ban_anti (shade Γ σ false))
  rw [he] at h h'
  rw [← consistent_iff] at h'
  exact ⟨h,h'⟩

theorem avoids (hx : x ∈ oriented S Γ σ) (hy : y ∈ oriented S Γ σ) : ¬ Γ (cross x y) := by
  intro h
  obtain ⟨T,ht,he⟩ := minimal (Γ := Γ) (S := cross x y) (fun hb => hb _ (Subset.refl _) h)
  cases hs : σ T
  · exact (mem_filter.mp hy).2.2 T (fun _ hj =>
      mem_passive.mpr (mem_cross.mp (ht hj)).2) ⟨he,hs⟩
  exact (mem_filter.mp hx).2.1 T (fun _ hj =>
    mem_active.mpr (mem_cross.mp (ht hj)).1) ⟨he,hs⟩

theorem Consistent.sharp (h : Consistent S Γ σ) : Sharp S Γ (oriented S Γ σ) :=
  ⟨filter_subset _ _,fun _ hx _ hy _ => avoids hx hy,(oriented_size _ _ _).2.mpr h⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
