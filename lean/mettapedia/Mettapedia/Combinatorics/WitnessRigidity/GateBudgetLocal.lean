import Mettapedia.Combinatorics.WitnessRigidity.GateBudgetSupport

/-!
# One local charge suffices for arbitrary reuse of the gate
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GateBudget
open Finset InversionBatches SharedNot
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U D E : Pool X} {p q r f : X → Bool} {e : Y → X}
    {a b k n m i j : ℕ}

theorem Tracks.gate (h : m ≤ n) (hu : U ⊆ S) (hd : Determines U {p})
    (hl : (loss e U).card + m ≤ (loss e {p}).card + n) :
    Tracks e S (insert p S) n m := by
  intro D hD
  by_cases hp : p ∈ D
  · have hs : D.erase p ⊆ S := by
      intro q hq
      obtain ⟨he,hq⟩ := mem_erase.mp hq
      exact (mem_insert.mp (hD hq)).resolve_left he
    have hh := loss_union e U (D.erase p)
    have hc := loss_cut e hp
    exact ⟨_,union_subset hu hs,hd.under D,by omega⟩
  have hs : D ⊆ S := by
    intro q hq
    exact (mem_insert.mp (hD hq)).resolve_left (fun he => hp (he ▸ hq))
  exact ⟨D,hs,fun _ _ h => h,Nat.add_le_add_left h _⟩

theorem Tracks.use (h : m ≤ n) (hu : U ⊆ S) (hd : Determines U {p})
    (hl : Varies p → (loss e U).card + m ≤ (loss e {p}).card + n) :
    Tracks e S (insert p S) n m := by
  by_cases hv : Varies p
  · exact Tracks.gate h hu hd (hl hv)
  · apply Tracks.gate h (empty_subset _) (Determines.constant hv)
    simp [loss]; omega

theorem one_loss (e : Y → X) (p : X → Bool) :
    (loss e {p}).card = if frozen e p then 1 else 0 := by
  by_cases h : frozen e p <;> simp [h,loss,filter_singleton]

theorem tracks_inv (e : Y → X) (hp : p ∈ S) :
    Tracks e S (insert (flip p) S) 0 0 := by
  apply Tracks.use le_rfl (singleton_subset_iff.mpr hp)
  · intro x y he r hr
    obtain rfl := mem_singleton.mp hr
    exact congrArg Bool.not (he _ (mem_singleton_self _))
  · intro hv
    rw [one_loss,one_loss]
    by_cases h : frozen e p
    · have hh : frozen e (flip p) := by
        refine ⟨hv,?_⟩
        rintro ⟨x,y,hxy⟩
        exact h.2 ⟨x,y,fun he => hxy (congrArg Bool.not he)⟩
      simp [h,hh]
    simp [h]

end

end Mettapedia.Combinatorics.WitnessRigidity.GateBudget
