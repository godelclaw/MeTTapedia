import Mettapedia.Combinatorics.WitnessRigidity.GateBudgetSignals

/-!
# Demanded signals can be traced backward through shared gates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GateBudget
open Finset InversionBatches SharedNot
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U D E : Pool X} {p q r f : X → Bool} {e : Y → X}
    {a b k n m i j : ℕ}

def Agree (U : Pool X) (x y : X) := ∀ p ∈ U, p x = p y

def Determines (U D : Pool X) := ∀ ⦃x y⦄, Agree U x y → Agree D x y

theorem Determines.trans (h : Determines S T) (g : Determines T U) :
    Determines S U := fun _ _ he => g (h he)

theorem Determines.constant (h : ¬ Varies p) : Determines (∅ : Pool X) {p} := by
  intro x y _ q hq
  obtain rfl := mem_singleton.mp hq
  exact not_ne_iff.mp fun he => h ⟨x,y,he⟩

theorem Determines.under (h : Determines S {p}) (D : Pool X) :
    Determines (S ∪ D.erase p) D := by
  intro x y hh q hq
  by_cases he : q = p
  · subst q
    exact h (fun _ hw => hh _ (mem_union_left _ hw)) _ (mem_singleton_self _)
  · exact hh _ (mem_union_right _ (mem_erase.mpr ⟨he,hq⟩))

/-- If the original fragment costs n binary gates and its restriction
costs m, the savings cover the extra frozen signals demanded upstream. -/
def Tracks (e : Y → X) (S T : Pool X) (n m : ℕ) :=
  ∀ D ⊆ T, ∃ U ⊆ S, Determines U D ∧ (loss e U).card + m ≤ (loss e D).card + n

theorem Tracks.stop (e : Y → X) (S : Pool X) : Tracks e S S 0 0 :=
  fun D hd => ⟨D,hd,fun _ _ h => h,le_rfl⟩

theorem Tracks.chain (h : Tracks e S T n m) (g : Tracks e T U a b) :
    Tracks e S U (n+a) (m+b) := by
  intro D hd
  obtain ⟨C,hc,h₁,h₂⟩ := g D hd
  obtain ⟨V,hv,h₃,h₄⟩ := h C hc
  exact ⟨V,hv,h₃.trans h₁,by omega⟩

theorem loss_union (e : Y → X) (S T : Pool X) :
    (loss e (S ∪ T)).card ≤ (loss e S).card + (loss e T).card := by
  unfold loss
  rw [filter_union]
  exact card_union_le _ _

theorem loss_cut (e : Y → X) (hd : p ∈ D) :
    (loss e (D.erase p)).card + (loss e {p}).card = (loss e D).card := by
  have hh : Disjoint (loss e (D.erase p)) (loss e {p}) := by
    refine disjoint_left.mpr fun q hq hr => ?_
    exact (mem_erase.mp (mem_filter.mp hq).1).1 (mem_singleton.mp (mem_filter.mp hr).1)
  rw [← card_union_of_disjoint hh,loss,loss,← filter_union,union_singleton,insert_erase hd]
  rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.GateBudget
