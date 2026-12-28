import Mettapedia.Combinatorics.WitnessRigidity.GateBudgetTransfer

/-!
# Savings from essential inputs, including the cost of extracting an earlier result
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GateBudget
open Finset InversionBatches SharedNot
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U D E : Pool X} {p q r f : X → Bool} {e : Y → X}
    {a b k n m i j : ℕ}

variable {P : Pool Y} {d : ℕ}

/-- Every subfamily of the available input signals that determines the
answer needs at least d nonconstant signals. -/
def Essential (S : Pool X) (f : X → Bool) (d : ℕ) :=
  ∀ U ⊆ start S, Determines U {f} → d ≤ (live id U).card

theorem live_mono (e : Y → X) (h : S ⊆ T) : live e S ⊆ live e T :=
  filter_subset_filter _ h

theorem Tracks.bound (h : Tracks e (start S) T n j) (hf : f ∈ T)
    (hd : Essential S f d) (hm : (live e (start S)).card ≤ m)
    (hv : Varies (f ∘ e)) : j + d ≤ n + m := by
  obtain ⟨U,hu,hdet,hl⟩ := h {f} (singleton_subset_iff.mpr hf)
  have hc := hd U hu hdet
  have hh := (card_le_card (live_mono e hu)).trans hm
  have hs := split_count e U
  rw [one_loss,ite_eq_right (fun he => he.2 hv)] at hl
  omega

theorem Transfer.extract (h : Transfer e (start S) T k n) (hf : f ∈ T)
    (hd : Essential S f d) (hs : pull e (start S) ⊆ start P)
    (hm : (live e (start S)).card ≤ m) (hv : Varies (f ∘ e)) :
    ∃ i j, i ≤ k ∧ Cost P (f ∘ e) i j ∧ j + d ≤ n + m := by
  obtain ⟨i,j,hi,_,hb,ht⟩ := h
  obtain ⟨V,hv',he⟩ := hb.enlarge hs
  exact ⟨i,j,hi,⟨V,hv',he (pull_wire e hf)⟩,ht.bound hf hd hm hv⟩

theorem Cost.restrict (h : Cost S f k n) (hd : Essential S f d)
    (hs : pull e (start S) ⊆ start P) (hm : (live e (start S)).card ≤ m)
    (hv : Varies (f ∘ e)) :
    ∃ i j, i ≤ k ∧ Cost P (f ∘ e) i j ∧ j + d ≤ n + m := by
  obtain ⟨T,ht,hf⟩ := h
  exact (ht.transfer e).extract hf hd hs hm hv

/-- If an earlier wire already gives the restricted answer, discard the
rest of the circuit. Its savings still count towards the same bound. -/
theorem Builds.earlier (h : Builds (start S) U 0 a) (hp : p ∈ U)
    (g : Builds U T k b) (hf : f ∈ T) (he : p ∘ e = f ∘ e)
    (hd : Essential S f d) (hs : pull e (start S) ⊆ start P)
    (hm : (live e (start S)).card ≤ m) (hv : Varies (f ∘ e)) :
    ∃ j, Cost P (f ∘ e) 0 j ∧ j + d ≤ a + b + m := by
  obtain ⟨i,j,hi,_,hb,ht⟩ := h.transfer e
  obtain ⟨_,_,_,_,_,hu⟩ := g.transfer e
  obtain rfl := Nat.eq_zero_of_le_zero hi
  obtain ⟨V,hv',he'⟩ := hb.enlarge hs
  have hc := (ht.chain hu).bound hf hd hm hv
  exact ⟨j,⟨V,hv',he ▸ he' (pull_wire e hp)⟩,by omega⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.GateBudget
