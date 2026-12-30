import Mettapedia.Combinatorics.WitnessRigidity.TriggerStrict

/-!
# Minimal forbidden patterns and their essential coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
open Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E F : Finset I} {i j : I}
variable {x y : Pair I} {X Y : Finset (Pair I)} {a b : Option Bool}
variable {Γ Δ : Finset I → Prop} {σ τ : Finset I → Bool} {b₁ b₂ : Bool}

def Ban (Γ : Finset I → Prop) (E : Finset I) := ∀ T ⊆ E, ¬ Γ T

def Edge (Γ : Finset I → Prop) (T : Finset I) := Γ T ∧ ∀ U ⊂ T, ¬ Γ U

def shade (Γ : Finset I → Prop) (σ : Finset I → Bool) (b : Bool) (T : Finset I) :=
  Edge Γ T ∧ σ T = b

def Consistent (S : Finset I) (Γ : Finset I → Prop) (σ : Finset I → Bool) :=
  ∀ E ⊆ S, Edge Γ E → ∀ F ⊆ S, Edge Γ F → ∀ i ∈ E, i ∈ F → σ E = σ F

omit [Fintype I] in
theorem ban_anti (Γ : Finset I → Prop) : Antitone (Ban Γ) :=
  fun _ _ h hu T ht => hu T (ht.trans h)

omit [Fintype I] in
theorem minimal (h : ¬ Ban Γ S) : ∃ T ⊆ S, Edge Γ T := by
  unfold Ban at h
  push Not at h
  obtain ⟨U,hu,hg⟩ := h
  obtain ⟨T,ht,hm⟩ := exists_min_image (S.powerset.filter Γ) card
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr hu,hg⟩⟩
  have he := mem_powerset.mp (mem_filter.mp ht).1
  refine ⟨T,he,(mem_filter.mp ht).2,fun V hv hV => ?_⟩
  exact (card_lt_card hv).not_ge (hm V (mem_filter.mpr
    ⟨mem_powerset.mpr (hv.1.trans he),hV⟩))

omit [Fintype I] in
theorem Edge.only (ht : Edge Γ T) (hu : U ⊆ T) (hg : Γ U) : U = T := by
  exact Subset.antisymm hu (by_contra (fun hn => ht.2 U ⟨hu,hn⟩ hg))

omit [Fintype I] in
theorem shades (Γ : Finset I → Prop) (σ : Finset I → Bool) (E : Finset I) :
    Ban (shade Γ σ true) E ∧ Ban (shade Γ σ false) E ↔ Ban Γ E := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨T,ht,he⟩ := minimal hn
    cases hs : σ T
    · exact h.2 _ ht ⟨he,hs⟩
    exact h.1 _ ht ⟨he,hs⟩
  intro h
  exact ⟨fun T ht he => h T ht he.1.1,fun T ht he => h T ht he.1.1⟩

omit [Fintype I] in
theorem colored_uses (his : i ∈ S) :
    Uses S (Ban (shade Γ σ b₁)) i ↔ ∃ T ⊆ S, i ∈ T ∧ shade Γ σ b₁ T := by
  constructor
  · rintro ⟨E,he,hn,hp,hq⟩
    obtain ⟨T,ht,hh⟩ := minimal hq
    have hi : i ∈ T := by
      by_contra hu
      exact hp T (fun j hj => (mem_insert.mp (ht hj)).resolve_left
        (fun h => hu (h ▸ hj))) hh.1
    exact ⟨T,fun j hj => (mem_insert.mp (ht hj)).elim
       (fun h => by subst j; exact his) (fun h => he h),hi,hh.1⟩
  rintro ⟨T,ht,hi,hg⟩
  refine ⟨T.erase i,(erase_subset _ _).trans ht,notMem_erase _ _,?_,?_⟩
  · intro U hu he
    have heq := hg.1.only (hu.trans (erase_subset _ _)) he.1.1
    exact notMem_erase i T (hu (heq.symm ▸ hi))
  rw [insert_erase hi]
  exact fun h => h _ (Subset.refl _) hg

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
