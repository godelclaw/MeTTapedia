import Mettapedia.Combinatorics.WitnessRigidity.GateBudgetLocal

/-!
# Binary gates either retain both live inputs or save a charge
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GateBudget
open Finset InversionBatches SharedNot
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U D E : Pool X} {p q r f : X → Bool} {e : Y → X}
    {a b k n m i j : ℕ}

variable {op : Bool}

theorem Determines.binary (op : Bool) (p q : X → Bool) :
    Determines ({p} ∪ {q}) {GateBudget.binary op p q} := by
  intro x y he r hr
  obtain rfl := mem_singleton.mp hr
  simp only [GateBudget.binary,he p (by simp),he q (by simp)]

theorem tracks_save (e : Y → X) (op : Bool) (hp : p ∈ S) (hq : q ∈ S) :
    Tracks e S (insert (binary op p q) S) 1 0 := by
  apply Tracks.use (by decide)
    (union_subset (singleton_subset_iff.mpr hp) (singleton_subset_iff.mpr hq))
    (Determines.binary op p q)
  intro hv
  have h := loss_union e {p} {q}
  rw [one_loss,one_loss] at h
  by_cases ha : frozen e p
  · by_cases hb : frozen e q
    · have he : frozen e (binary op p q) := by
        refine ⟨hv,?_⟩
        rintro ⟨x,y,hxy⟩
        have h₁ : p (e x) = p (e y) := not_ne_iff.mp fun hn => ha.2 ⟨x,y,hn⟩
        have h₂ : q (e x) = q (e y) := not_ne_iff.mp fun hn => hb.2 ⟨x,y,hn⟩
        exact hxy (by simp only [Function.comp_apply,binary,h₁,h₂])
      rw [one_loss,ite_eq_left he]
      simp only [ite_eq_left ha,ite_eq_left hb] at h
      omega
    simp only [ite_eq_left ha,ite_eq_right hb] at h
    omega
  simp only [ite_eq_right ha] at h
  split at h <;> omega

theorem tracks_keep (op : Bool) (hp : p ∈ S) (hq : q ∈ S)
    (ha : Varies (p ∘ e)) (hb : Varies (q ∘ e)) :
    Tracks e S (insert (binary op p q) S) 1 1 := by
  apply Tracks.use le_rfl
    (union_subset (singleton_subset_iff.mpr hp) (singleton_subset_iff.mpr hq))
    (Determines.binary op p q)
  intro _
  have h := loss_union e {p} {q}
  rw [one_loss,one_loss,ite_eq_right (fun hf => hf.2 ha),ite_eq_right (fun hf => hf.2 hb)] at h
  omega

theorem binary_known (op : Bool) (hq : q ∈ S) (ha : ¬ Varies (p ∘ e)) :
    binary op p q ∘ e ∈ pull e S := by
  have h := constant_iff.mp ha
  have hq' := pull_wire e hq
  have hp' := pull_fixed (S := S) ha
  change binary op (p ∘ e) (q ∘ e) ∈ pull e S
  simp only [constants,mem_insert,mem_singleton] at h
  rcases h with h|h <;> rw [h] at hp' ⊢ <;> cases op <;>
    first
    | solve | convert hp' using 1; funext x; simp [binary]
    | solve | convert hq' using 1; funext x; simp [binary]

theorem binary_swap (op : Bool) (p q : X → Bool) : binary op p q = binary op q p := by
  funext x
  cases op <;> simp [binary,Bool.and_comm,Bool.or_comm]

end

end Mettapedia.Combinatorics.WitnessRigidity.GateBudget
