import Mettapedia.Combinatorics.WitnessRigidity.LabelSuccinct
import Mettapedia.Combinatorics.WitnessRigidity.PricedGrouping

/-!
# Representing a common placement by a bounded list of edits per group
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Priced
open Finset CrossRead Isolation LabelCover
open scoped Classical

noncomputable section

variable {W X P Y K : Type*} [Preorder P] {R : W → X → Prop} {p : W → X → P}
variable {s : Finset W} {F : K → Finset Y} {d : Y} {A : Y → Finset W}
variable {allowed : Finset W → Prop} {C : Finset (Finset W)}

def contents (C : Finset (Finset W)) (h : Y → Option ↥C) (y : Y) :=
  ((h y).map Subtype.val).getD ∅

theorem BlockCover.place (hc : BlockCover R p s allowed C) (h0 : allowed ∅)
    {h : Y → Option ↥C} (hh : Spans h F d) :
    Permitted s allowed (contents C h) ∧ Reveals R p s F d (contents C h) := by
  have ha : Permitted s allowed (contents C h) := by
    intro y
    unfold contents
    cases h y with
    | none => exact ⟨empty_subset _,h0⟩
    | some c => exact hc.1 c.val c.property
  refine ⟨ha,hc.reveal ha ?_⟩
  intro k hk c h'
  obtain ⟨y,hy,hne,he⟩ := hh k hk ⟨c,h'⟩
  exact ⟨y,hy,hne,by simp [contents,he]⟩

theorem BlockCover.edited [Fintype K] [Fintype Y]
    (hc : BlockCover R p s allowed C) (h0 : allowed ∅)
    {B : Type*} [Fintype B] [AddCommGroup B]
    (hb : 2 * C.card ≤ Fintype.card B ∧ Fintype.card B ≤ 4 * C.card)
    (hu : Fintype.card K * C.card < 2 ^ Fintype.card Y) (F : K → Finset (Bits Y)) :
    ∃ (w : FourSeed Y B) (d : Bits Y) (h : Bits Y → Option ↥C),
      Edited (four w) h ∧ Permitted s allowed (contents C h) ∧
        Reveals R p s F d (contents C h) := by
  have : Nonempty ↥C := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe]
    have := Fintype.card_pos (α := B)
    omega)
  have he := (succinct_iff (Y := Y) (K := K) (P := B) (L := ↥C)
    (by rwa [Fintype.card_coe])).mpr (by rwa [Fintype.card_coe])
  obtain ⟨w,d,h,hw,hh⟩ := he F
  exact ⟨w,d,h,hw,hc.place h0 hh⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Priced
