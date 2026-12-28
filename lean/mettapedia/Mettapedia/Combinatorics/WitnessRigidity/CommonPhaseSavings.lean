import Mettapedia.Combinatorics.WitnessRigidity.CommonPhasePaths

/-!
# Projecting every demanded output with the same gate savings
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U : Pool X} {p q r f : X → Bool} {k a b s t i j n m : ℕ}
variable {F G : Pool X} {u v : X → ℕ}

variable {d l : ℕ} {x y : X} {e : Y → X}

variable {P : Pool Y}

/-- Reuse a single multiscale transcript at all sections. Every subfamily
of outputs comes with a potentially different binary saving. -/
theorem project_all (ht : Transfer e (start S) T d n) (hf : F ⊆ T) (hp : Projects S P e) :
    ∃ j, j ≤ n ∧ Joint P (pull e F) d j ∧ Tracks e (start S) F n j := by
  obtain ⟨i,j,hi,hj,hb,hs⟩ := ht
  obtain ⟨V,hv,he⟩ := hb.enlarge hp.inputs
  have hh : pull e F ⊆ pull e T := union_subset_union (image_mono _ hf) (Subset.refl _)
  exact ⟨j,hj,⟨i,j,V,hi,le_rfl,hv,hh.trans he⟩,fun D hD => hs D (hD.trans hf)⟩

theorem savings (h : Tracks e (start S) F n j) (hf : G ⊆ F)
    (hd : ∀ U ⊆ start S, Determines U G → m ≤ (live id U).card) :
    j + m ≤ n + (live e (start S)).card + (loss e G).card := by
  obtain ⟨U,hu,hdet,hl⟩ := h _ hf
  have hc := hd U hu hdet
  have hh := card_le_card (live_mono e hu)
  have hs := split_count e U
  omega

theorem constant_pair (e : Y → X) (S : Pool X) : Both (pull e S) (fun _ => false) := by
  constructor
  · exact mem_union_right _ (by simp [constants])
  · apply mem_union_right
    rw [← constant_iff]
    rintro ⟨_,_,hne⟩
    exact hne rfl

theorem fits (hl : ∀ z, a ≤ u (e z)) (hh : ∀ z, u (e z) ≤ b)
    (h : ¬ jump d a ≤ b) :
    ∃ i j z, i+j = d ∧ Fibres u i e z ∧ (j = 0 → Both (pull e S) z) := by
  cases d with
  | zero =>
    rw [jump_zero] at h
    refine ⟨0,0,fun _ => false,rfl,?_,fun _ => constant_pair _ _⟩
    have eq (z) : u (e z) = a := le_antisymm ((hh z).trans (not_lt.mp h)) (hl z)
    exact fun z z' _ => by rw [eq z,eq z']
  | succ d =>
    rw [jump_iff] at h
    let p (z : Y) := decide (u (e z) / 2^d = a / 2^d)
    refine ⟨d,1,p,rfl,?_,fun he => by contradiction⟩
    have hlo (z) : a / 2^d ≤ u (e z) / 2^d := Nat.div_le_div_right (hl z)
    have hhi (z) : u (e z) / 2^d ≤ b / 2^d := Nat.div_le_div_right (hh z)
    intro z w heq
    simp only [p,decide_eq_decide] at heq
    have := hlo z
    have := hlo w
    have := hhi z
    have := hhi w
    omega

end

end Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
