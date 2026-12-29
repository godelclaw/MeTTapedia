import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutSplits

/-!
# Every common binary splitting forces a large information requirement
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
open Finset CrossRead ProbeProjection Isolation SkipLaw SkipEdge SkipTrace SkipSparse SkipLoad
open scoped Classical

noncomputable section

variable {I X J K Y T : Type*} {U : Finset I} {A P : Bits I → Prop}
variable {f : X → Bits I} {w : ℕ} {R : Bits I → Y → Prop} {F : K → Finset Y}

variable {G : I → I → Prop} {H : Finset (I × I)}
variable {d : Y} {k : K} {yes : K → Prop}

variable {C : Type*} {paint : I × I → C} {side : I → Bool} {s : ℕ} [Fintype I]

variable {D : Finset I → Prop} [Fintype C] [Nonempty I]

theorem colored_cut (hg : Host G side paint s) (U : Finset I) :
    ∃ H, Induced G H ∧ Crossing U H ∧ countTo G U Uᶜ ≤ Fintype.card C * H.card := by
  let P (p : I × I) := p.1 ∈ U ∧ p.2 ∈ Uᶜ
  let L (c : C) := (palette G paint c).filter P
  have : Nonempty C := ⟨paint (Classical.arbitrary _)⟩
  obtain ⟨c,_,hc⟩ := exists_max_image univ (fun c => (L c).card) univ_nonempty
  refine ⟨L c,(hg.classes c).sub (filter_subset _ _),?_,?_⟩
  · intro p hp
    exact ⟨(mem_filter.mp hp).2.1,mem_compl.mp (mem_filter.mp hp).2.2⟩
  have he := sum_le_sum hc
  rw [sum_const,card_univ,smul_eq_mul] at he
  exact (painted G paint P).symm.le.trans he

theorem Splits.load (h : Splits D) (hg : Host G side paint s) (hs : 0 < s) :
    ∃ U H, D U ∧ Induced G H ∧ Crossing U H ∧
      242424*s < Fintype.card C * H.card := by
  obtain ⟨T,ht⟩ := host_core hg
  obtain ⟨U,hu,hc⟩ := h.edges (by omega) ht
  obtain ⟨H,hi,hh,he⟩ := colored_cut hg U
  exact ⟨U,H,hu,hi,hh,by omega⟩

theorem Splits.requirement (h : Splits D) (hg : Host G side paint s) (hs : 0 < s)
    (hv : ∀ U, D U → View U (Legal G) (Legal G) (2^w)) :
    242424*s < Fintype.card C * w := by
  obtain ⟨U,H,hu,hi,hh,hc⟩ := h.load hg hs
  have hl := matching_view hi (fun i he => hg.across i i he rfl) hh (hv U hu)
  exact hc.trans_le (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hl))

theorem Splits.column (h : Splits D) (hg : Host G side paint s) (hs : 0 < s)
    (hd : Decodes (fun x => Success (R x) F) yes (Legal G))
    (ha : ∀ x, R x d) (hu : ∀ x, Legal G x → Alone (R x) d)
    (hk : d ∈ F k)
    (hv : ∀ U, D U → ∀ y ∈ (F k).erase d, View U (Legal G) (fun x => R x y) (2^w)) :
    242424*s < Fintype.card C * (w * ((F k).card-1)) := by
  apply h.requirement hg hs
  intro U hh
  have he := anchor_view (c := fun _ => 2^w) hd ha hu hk (hv U hh)
  rwa [prod_const,card_erase_of_mem hk,← pow_mul] at he

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
