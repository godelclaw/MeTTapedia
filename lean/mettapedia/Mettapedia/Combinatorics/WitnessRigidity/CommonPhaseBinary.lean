import Mettapedia.Combinatorics.WitnessRigidity.CommonPhasePrefix

/-!
# Once both polarities of a binary distinction are known, all of its Boolean observations are free
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U : Pool X} {p q r f : X → Bool} {k a b s t i j n m : ℕ}
variable {F G : Pool X} {u v : X → ℕ}

variable {d l : ℕ} {x y : X} {e : Y → X}

variable {z : Y → Bool}

def Fibres (u : X → ℕ) (d : ℕ) (e : Y → X) (z : Y → Bool) :=
  ∀ y w, z y = z w → u (e y) / 2^d = u (e w) / 2^d

def Both (U : Pool Y) (z : Y → Bool) := z ∈ U ∧ GateBudget.flip z ∈ U

theorem Both.grow (h : Both (pull e S) z) (hs : S ⊆ T) : Both (pull e T) z := by
  have hh : pull e S ⊆ pull e T := union_subset_union (image_mono _ hs) (Subset.refl _)
  exact ⟨hh h.1,hh h.2⟩

theorem binary_alternative (h : Varies (p ∘ e)) (hs : ∀ y w, z y = z w → p (e y) = p (e w)) :
    p ∘ e = z ∨ p ∘ e = GateBudget.flip z := by
  obtain ⟨y,w,hn⟩ := h
  change p (e y) ≠ p (e w) at hn
  have hz : z y ≠ z w := fun h => hn (hs y w h)
  have he (v) : (z v = z y ∧ p (e v) = p (e y)) ∨ (z v = z w ∧ p (e v) = p (e w)) := by
    by_cases h : z v = z y
    · exact .inl ⟨h,hs v y h⟩
    have hh : z v = z w := by cases hv : z v <;> cases hy : z y <;> cases hw : z w <;> simp_all
    exact .inr ⟨hh,hs v w hh⟩
  by_cases h : p (e y) = z y
  · have hh : p (e w) = z w := by
      rw [h] at hn
      cases h₁ : z y <;> cases h₂ : z w <;> cases h₃ : p (e w) <;> simp_all
    exact .inl (funext fun v => (he v).elim (fun ha => ha.2.trans (h.trans ha.1.symm))
      (fun ha => ha.2.trans (hh.trans ha.1.symm)))
  have ha : p (e y) = !z y := by cases h₁ : z y <;> cases h₂ : p (e y) <;> simp_all
  have hb : p (e w) = !z w := by
    rw [ha] at hn
    cases h₁ : z y <;> cases h₂ : z w <;> cases h₃ : p (e w) <;> simp_all
  right
  funext v
  change p (e v) = !z v
  rcases he v with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> assumption

theorem both_after (hp : p ∈ S) (h : Varies (p ∘ e))
    (hs : ∀ y w, z y = z w → p (e y) = p (e w)) :
    Both (pull e (insert (GateBudget.flip p) S)) z := by
  have he : GateBudget.flip p ∘ e = GateBudget.flip (p ∘ e) := rfl
  have hq := pull_wire e hp
  rw [pull_insert,he]
  rcases binary_alternative h hs with h'|h' <;> rw [h'] at hq ⊢
  · exact ⟨mem_insert_of_mem hq,mem_insert_self _ _⟩
  have hh : GateBudget.flip (GateBudget.flip z) = z := by funext y; simp [GateBudget.flip]
  rw [hh]
  exact ⟨mem_insert_self _ _,mem_insert_of_mem hq⟩

theorem reuse (hp : p ∈ S) (h : Varies (p ∘ e))
    (hs : ∀ y w, z y = z w → p (e y) = p (e w)) (hb : Both (pull e S) z) :
    Transfer e S (insert (GateBudget.flip p) S) 0 0 := by
  have hh : GateBudget.flip p ∘ e ∈ pull e S := by
    change GateBudget.flip (p ∘ e) ∈ _
    rcases binary_alternative h hs with h'|h' <;> rw [h']
    · exact hb.2
    rw [show GateBudget.flip (GateBudget.flip z) = z by funext y; simp [GateBudget.flip]]
    exact hb.1
  refine ⟨0,0,le_rfl,le_rfl,?_,tracks_inv e hp⟩
  rw [pull_known hh]
  exact .stop _

end

end Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
