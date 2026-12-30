import Mettapedia.Combinatorics.WitnessRigidity.TriggerPure

/-!
# Two different extremizers must disagree on a pure pair
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
open Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E F : Finset I} {i j : I}
variable {x y : Pair I} {X Y : Finset (Pair I)} {a b : Option Bool}
variable {Γ Δ : Finset I → Prop} {σ τ : Finset I → Bool} {b₁ b₂ : Bool}

theorem oriented_mono (he : ∀ T ⊆ S, Edge Γ T → σ T = τ T) :
    oriented S Γ σ ⊆ oriented S Γ τ := by
  intro x hx
  obtain ⟨hu,ha,hd⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hu,?_,?_⟩
  · intro T ht hh
    exact ha T ht ⟨hh.1,(he T (ht.trans (active_in hu)) hh.1).trans hh.2⟩
  intro T ht hh
  exact hd T ht ⟨hh.1,(he T (ht.trans (passive_in hu)) hh.1).trans hh.2⟩

theorem oriented_iff (hn : ¬ Γ ∅) :
    oriented S Γ σ = oriented S Γ τ ↔ ∀ T ⊆ S, Edge Γ T → σ T = τ T := by
  constructor
  · intro h T ht he
    apply (read_sign hn ht he).mp
    rw [h]
    exact (read_sign hn ht he).mpr rfl
  intro h
  exact Subset.antisymm (oriented_mono h) (oriented_mono fun T ht he => (h T ht he).symm)

theorem differs (hn : ¬ Γ ∅) (h₁ : Formed S Γ X) (h₂ : Formed S Γ Y)
    (h : X ≠ Y) :
    ∃ T ⊆ S, Edge Γ T ∧ ∀ b, pureWord T b ∉ X ∩ Y := by
  obtain ⟨σ,_,rfl⟩ := h₁
  obtain ⟨τ,_,rfl⟩ := h₂
  rw [ne_eq,oriented_iff hn] at h
  push Not at h
  obtain ⟨T,ht,he,hne⟩ := h
  refine ⟨T,ht,he,fun b hb => ?_⟩
  have ha := mt (read_sign (σ := σ) (b₁ := b) hn ht he).mpr (not_not.mpr (mem_inter.mp hb).1)
  have hd := mt (read_sign (σ := τ) (b₁ := b) hn ht he).mpr (not_not.mpr (mem_inter.mp hb).2)
  exact hne (by cases b <;> cases hs : σ T <;> cases hu : τ T <;> simp_all)

theorem both_subset (S : Finset I) (X : Finset (Pair I)) (i : I) :
    both S X i ⊆ cut S X i true ∩ cut S X i false := by
  intro x hx
  obtain ⟨h,h₁,h₂⟩ := mem_both.mp hx
  exact mem_inter.mpr ⟨mem_cut.mpr ⟨h,.inl h₁⟩,mem_cut.mpr ⟨h,.inl h₂⟩⟩

theorem Sections.nonzero (h : Sections S Γ X i) (hx : x ∈ cut S X i b₁) :
    put i (some true) x ∈ X ∨ put i (some false) x ∈ X := by
  obtain ⟨hu,hh|hh⟩ := mem_cut.mp hx
  · cases b₁
    · exact .inr hh
    exact .inl hh
  exact (h.lines _ hu).2 hh

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
