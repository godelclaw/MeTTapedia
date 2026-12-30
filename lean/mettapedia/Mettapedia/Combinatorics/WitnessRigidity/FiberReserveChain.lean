import Mettapedia.Combinatorics.WitnessRigidity.FiberReserveRank

/-!
# Simultaneously representing every set of a descending chain
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
open Finset CrossRead SkipProgram ResidualMemory FiberMonitor
open scoped Classical

noncomputable section


variable {I Q B : Type} {M : Machine I Q} {q : Q} {x y : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {U V : Finset I}

variable {F : Finset I → B} {r : Finset I → ℕ} {S T W : Finset I}

theorem Ranked.chain (h : Ranked F r) (D : ℕ → Finset I) (hd : Antitone D) (t : ℕ) :
    ∃ S, S ⊆ D 0 ∧ S.card ≤ r S ∧ ∀ k ≤ t, F (S ∩ D k) = F (D k) := by
  induction t generalizing D with
  | zero =>
    obtain ⟨S,hs,_,he,hr⟩ :=
      h.enlarge (Subset.refl ∅) rfl (by simp) (empty_subset (D 0))
    exact ⟨S,hs,hr,fun k _ => by rwa [show k = 0 by omega,inter_eq_left.mpr hs]⟩
  | succ t ih =>
    obtain ⟨S,hs,hr,he⟩ := ih (fun i => D (i+1)) (fun _ _ h => hd (by omega))
    have hh := he 0 (Nat.zero_le _)
    rw [inter_eq_left.mpr hs] at hh
    obtain ⟨T,ht,hts,hf,hr'⟩ := h.enlarge hs hh hr (hd (Nat.zero_le _))
    refine ⟨T,ht,hr',?_⟩
    rintro (_|k) hk
    · rwa [inter_eq_left.mpr ht]
    have hn : D (k+1) ⊆ D (0+1) := hd (by omega)
    rw [← inter_eq_right.mpr hn,← inter_assoc,hts,inter_eq_right.mpr hn]
    exact he k (by omega)

variable [Fintype I]

theorem decreasing (M : Machine I Q) (x : Bits I) :
    Antitone (fun t => (seen M x t)ᶜ) := by
  intro i j hij
  apply compl_le_compl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  unfold seen
  rw [split_read]
  exact subset_union_left

theorem Ranked.prefix (h : Ranked F r) (M : Machine I Q) (x : Bits I) (t : ℕ) :
    ∃ S, S.card ≤ r S ∧
      ∀ k ≤ t, F (S \ seen M x k) = F (seen M x k)ᶜ := by
  obtain ⟨S,_,hs,he⟩ := h.chain _ (decreasing M x) t
  exact ⟨S,hs,fun k hk => by rw [sdiff_eq_inter_compl]; exact he k hk⟩
end

end Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
