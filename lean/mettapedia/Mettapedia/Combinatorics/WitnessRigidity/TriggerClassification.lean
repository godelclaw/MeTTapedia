import Mettapedia.Combinatorics.WitnessRigidity.TriggerSizes
import Mettapedia.Combinatorics.WitnessRigidity.TriggerComponents

/-!
# Classification of all maximizers for arbitrary exact forbidden intersections
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
open Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E F : Finset I} {i j : I}
variable {x y : Pair I} {X Y : Finset (Pair I)} {a b : Option Bool}
variable {Γ Δ : Finset I → Prop} {σ τ : Finset I → Bool} {b₁ b₂ : Bool}

theorem model_safe (S : Finset I) (Γ : Finset I → Prop) : Safe Γ (model S Γ) :=
  fun _ hx _ _ _ => (mem_filter.mp hx).2 _
    fun _ hj => mem_active.mpr (mem_cross.mp hj).1

theorem cube_all (I : Type) [Fintype I] : cube (univ : Finset I) = univ := by
  ext
  simp [mem_cube]

theorem maximum (Γ : Finset I → Prop) :
    IsGreatest {m : ℕ | ∃ Y : Finset (Pair I), Y.card = m ∧ Safe Γ Y}
      (model univ Γ).card := by
  refine ⟨⟨_,rfl,model_safe _ _⟩,?_⟩
  rintro _ ⟨Y,rfl,h⟩
  exact h.bound (by rw [cube_all]; exact subset_univ _)

theorem canonical_size (Γ : Finset I → Prop) :
    (model univ Γ).card = ∑ E ∈ (univ : Finset (Finset I)).filter (fun E => ∀ T ⊆ E, ¬ Γ T),
        2^(Fintype.card I - E.card) := by
  exact (maximum Γ).unique (forbidden Γ)

theorem extremizers (hn : ¬ Γ ∅) :
    (Safe Γ X ∧ X.card = ∑ E ∈ (univ : Finset (Finset I)).filter (fun E => ∀ T ⊆ E, ¬ Γ T),
        2^(Fintype.card I - E.card)) ↔
      ∃ σ, Consistent univ Γ σ ∧ X = oriented univ Γ σ := by
  rw [← canonical_size]
  refine Iff.trans ?_ (classify hn)
  exact ⟨fun h => ⟨by rw [cube_all];exact subset_univ _,h.1,h.2⟩,fun h => ⟨h.safe,h.size⟩⟩

theorem Sharp.full (h : Sharp S Γ X) (hn : ¬ Γ ∅) :
    ∀ x ∈ X, ∀ y ∈ X, ¬ Γ (cross x y) := by
  obtain ⟨σ,_,rfl⟩ := (classify hn).mp h
  exact fun _ hx _ hy => avoids hx hy

theorem Sharp.hereditary (h : Sharp S Γ X) (hn : ¬ Γ ∅) :
    ∀ x ∈ X, ∀ y ∈ X, Ban Γ (cross x y) := by
  obtain ⟨σ,_,rfl⟩ := (classify hn).mp h
  intro x hx y hy
  by_contra hb
  obtain ⟨T,ht,he⟩ := minimal hb
  cases hs : σ T
  · exact (mem_filter.mp hy).2.2 T (fun _ hj =>
      mem_passive.mpr (mem_cross.mp (ht hj)).2) ⟨he,hs⟩
  exact (mem_filter.mp hx).2.1 T (fun _ hj =>
    mem_active.mpr (mem_cross.mp (ht hj)).1) ⟨he,hs⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
