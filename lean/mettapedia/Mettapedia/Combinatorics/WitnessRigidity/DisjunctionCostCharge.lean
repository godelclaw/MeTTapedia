import Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCostSection

/-!
# A needed output correction forces an extra essential signal
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCost
open Finset InversionBatches SharedNot GateBudget
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U D E : Pool X} {p q r f : X → Bool} {e : Y → X}
    {a b k n m i j : ℕ}
variable {V W D' U' : Pool (X × Bool)} {w : X × Bool → Bool}

def repair (e : Y → X) (w : X × Bool → Bool) (f : X → Bool) :=
  if w ∘ force e = f ∘ e then 0 else (1 : ℕ)

theorem needed_bit (h : V ⊆ exposed S) (hd : Determines V (demand p w))
    (hf : w ∘ honest p = f) (hn : w ∘ force e ≠ f ∘ e) :
    Prod.snd ∈ V := by
  by_contra hb
  apply hn
  rw [← hf]
  funext y
  have ha : Agree V (force e y) (honest p (e y)) := by
    intro q hq
    have hh := (mem_insert.mp (h hq)).resolve_left (fun he => hb (he ▸ hq))
    obtain ⟨_,_,rfl⟩ := mem_image.mp hh
    rfl
  exact hd ha _ (mem_union_right _ (mem_singleton_self _))

theorem needed_count (h : V ⊆ exposed (start S)) (hd : Determines V (demand p w))
    (hf : w ∘ honest p = f) (hs : Essential S f m) (hv : Varies (f ∘ e)) :
    m + repair e w f ≤ (live id V).card := by
  have hb := hs _ (base_sub h) (recover h hd hf)
  have he : m ≤ (live id (V.erase Prod.snd)).card :=
    hb.trans ((card_le_card (filter_subset _ _)).trans card_image_le)
  unfold repair
  split
  · exact he.trans (card_le_card (live_mono id (erase_subset _ _)))
  next hn =>
    have hm := needed_bit h hd hf hn
    obtain ⟨x,_,_⟩ := hv
    have hl : Prod.snd ∈ live id V :=
      mem_filter.mpr ⟨hm,⟨(e x,false),(e x,true),Bool.false_ne_true⟩⟩
    have hu : live id (V.erase Prod.snd) ⊆ (live id V).erase Prod.snd := by
      intro q hq
      exact mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hq).1).1,
        live_mono id (erase_subset _ _) hq⟩
    have hc := he.trans (card_le_card hu)
    have hh := card_erase_add_one hl
    omega

theorem no_loss (hp : Varies (p ∘ e)) (hw : Varies (w ∘ force e)) :
    (loss (force e) (demand p w)).card = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (loss_union _ _ _).trans
  rw [one_loss,one_loss,ite_eq_right (fun h => h.2 hp),ite_eq_right (fun h => h.2 hw)]

theorem charge (ht : Tracks (force e) (exposed (start S)) W n j)
    (hp : Varies (p ∘ e)) (hw : Varies (w ∘ force e)) (hv : Varies (f ∘ e))
    (hs : Essential S f m) (hf : w ∘ honest p = f)
    (hd : demand p w ⊆ W) :
    j + repair e w f + m ≤ n + (live e (start S)).card := by
  obtain ⟨V,h,hdet,hl⟩ := ht _ hd
  rw [no_loss hp hw] at hl
  have hh := needed_count h hdet hf hs hv
  have he := split_count (force e) V
  have hc := (card_le_card (live_mono _ h)).trans (force_count (start S) e)
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCost
