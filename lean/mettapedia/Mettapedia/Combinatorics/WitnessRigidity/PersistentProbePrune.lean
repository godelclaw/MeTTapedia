import Mettapedia.Combinatorics.WitnessRigidity.PersistentProbeRepair

/-!
# A deterministic decomposition into covered rows and a near set-pair system
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
open Finset
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {H G W : Finset (Finset I)} {C : Finset I → Finset I} {D N : ℕ}


theorem prune (H : Finset (Finset I)) (C : Finset I → Finset I) (k : ℕ) :
    ∃ G ⊆ H, ∃ W ⊆ H, (k+1) * G.card + W.card ≤ H.card ∧
      (∀ B ∈ H, B ∉ W → ∃ A ∈ G, A ≠ B ∧ Disjoint B (C A)) ∧
      (∀ A ∈ W, (missed W C A).card ≤ k) := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases hh : ∀ A ∈ H, (missed H C A).card ≤ k
    · exact ⟨∅,empty_subset _,H,Subset.refl _,by simp,fun _ hb hn => (hn hb).elim,hh⟩
    push Not at hh
    obtain ⟨A,ha,hk⟩ := hh
    have hm : missed H C A ⊆ H := filter_subset _ _
    have hc := card_sdiff_add_card_eq_card hm
    have he : H \ missed H C A ⊂ H :=
      ssubset_iff_of_subset sdiff_subset |>.mpr
        (by obtain ⟨B,hb⟩ := card_pos.mp (show 0 < (missed H C A).card by omega)
            exact ⟨B,hm hb,fun hh => (mem_sdiff.mp hh).2 hb⟩)
    obtain ⟨G,hg,W,hw,ht,hcov,hsmall⟩ := ih _ he
    refine ⟨insert A G,insert_subset ha (hg.trans he.1),W,hw.trans he.1,?_,?_,hsmall⟩
    · have h₁ := Nat.mul_le_mul_left (k+1) (card_insert_le A G)
      rw [Nat.mul_add,Nat.mul_one] at h₁
      omega
    intro B hb hn
    by_cases hh : B ∈ missed H C A
    · obtain ⟨_,hne,hd⟩ := mem_filter.mp hh
      exact ⟨A,mem_insert_self _ _,hne.symm,hd⟩
    obtain ⟨D,hd,hne,he⟩ := hcov B (mem_sdiff.mpr ⟨hb,hh⟩) hn
    exact ⟨D,mem_insert_of_mem hd,hne,he⟩

theorem decompose (ht : ∀ A ∈ H, A.card = t) (hd : ∀ A ∈ H, Disjoint A (C A))
    (load : Finset I → ℕ) (hc : ∀ A ∈ H, t + (C A).card + load A ≤ D) (k : ℕ) :
    ∃ G ⊆ H, ∃ W ⊆ H, (k+1) * G.card + W.card ≤ H.card ∧
      (∀ B ∈ H, B ∉ W → ∃ A ∈ G, A ≠ B ∧ Disjoint B (C A)) ∧
      ∑ A ∈ W, load A ≤ peak t (D+k) := by
  obtain ⟨G,hg,W,hw,he,hcov,hsmall⟩ := prune H C k
  exact ⟨_,hg,_,hw,he,hcov,repaired_peak (fun _ ha => ht _ (hw ha))
    (fun _ ha => hd _ (hw ha)) hsmall _ (fun _ ha => hc _ (hw ha))⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
