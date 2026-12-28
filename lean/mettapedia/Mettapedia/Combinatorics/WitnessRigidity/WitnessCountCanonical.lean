import Mettapedia.Combinatorics.WitnessRigidity.WitnessCountSlots

/-!
# Each bounded subset contributes once, in increasing order
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost CommonPhase
open scoped Classical

variable {X Y Z W : Type*}

noncomputable section

variable {p r q n m i j t a b : ℕ}

variable [LinearOrder W] {D : W} {s t : Finset W}

theorem legal_first {z w : Row W (n+1)} (hz : Legal D s z) (hw : Legal D s w)
    (he : contents z = contents w) : z 0 = w 0 := by
  cases h₁ : (z 0).1 <;> cases h₂ : (w 0).1
  · rw [Legal] at hz hw
    have hz' : (z 0).2 = D := by simpa [admissible,h₁] using hz.1
    have hw' : (w 0).2 = D := by simpa [admissible,h₂] using hw.1
    exact Prod.ext (h₁.trans h₂.symm) (hz'.trans hw'.symm)
  · have := (legal_head hw h₂).1
    rw [← he,no_tail hz h₁] at this
    contradiction
  · have := (legal_head hz h₁).1
    rw [he,no_tail hw h₂] at this
    contradiction
  · obtain ⟨hl,ha⟩ := legal_head hz h₁
    obtain ⟨hr,hb⟩ := legal_head hw h₂
    exact Prod.ext (h₁.trans h₂.symm)
      (le_antisymm (ha _ (he.symm ▸ hr)) (hb _ (he ▸ hl)))

theorem legal_injective {z w : Row W n} (hz : Legal D s z) (hw : Legal D s w)
    (he : contents z = contents w) : z = w := by
  induction n generalizing s with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    have hh := legal_first hz hw he
    apply row_ext hh
    have h₁ := head_absent hz
    have h₂ := head_absent hw
    rw [Legal,hh] at hz
    rw [Legal] at hw
    apply ih hz.2 hw.2
    rw [contents,contents,hh] at he
    rw [hh] at h₁
    cases h : (w 0).1 with
    | false => simpa [h] using he
    | true =>
      simp only [h,↓reduceIte] at he
      simpa only [erase_insert h₁,erase_insert h₂] using congrArg (fun u => u.erase (w 0).2) he

theorem legal_surjective (D : W) (ht : t ⊆ s) (hc : t.card ≤ n) :
    ∃ z : Row W n, Legal D s z ∧ contents z = t := by
  induction n generalizing s t with
  | zero =>
    have hh := card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    exact ⟨fun i => Fin.elim0 i,trivial,hh.symm⟩
  | succ n ih =>
    rcases t.eq_empty_or_nonempty with he|hne
    · subst t
      obtain ⟨u,hu,he⟩ := ih (s := afterRow s (false,D)) (empty_subset _) (by simp)
      refine ⟨cons (false,D) u,?_,?_⟩
      · simpa [Legal,admissible] using hu
      simpa [contents] using he
    let x := t.min' hne
    have hx : x ∈ t := t.min'_mem hne
    have hs : t.erase x ⊆ afterRow s (true,x) := fun y hy =>
      mem_filter.mpr ⟨ht (mem_erase.mp hy).2,rfl,t.min'_lt_of_mem_erase_min' hne hy⟩
    obtain ⟨u,hu,he⟩ := ih hs (by rw [card_erase_of_mem hx]; omega)
    refine ⟨cons (true,x) u,?_,?_⟩
    · simpa [Legal,admissible,ht hx] using hu
    simp [contents,he,insert_erase hx]

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
