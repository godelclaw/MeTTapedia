import Mettapedia.GraphTheory.FourColor.RefinedCapTerminalWords
import Mettapedia.GraphTheory.FourColor.ZigzagTubePhaseReduction

/-!
# Shared cap choices accepted by the literal shortened tube

The cap's shell parity determines whether its two exceptional colours
agree. Equal colours cross every row unchanged; unequal colours exchange
at each row. Selecting both cap seeds with that same row history gives
actual ordered exterior words accepted by the phase-shortened tube.
-/

namespace Mettapedia.GraphTheory.FourColor.RefinedCapTerminalTransfer

open RefinedIcosahedralBelt RefinedIcosahedralRow RefinedIcosahedralSeam
open RefinedBeltExterior RefinedCapExteriorColouring RefinedCapLayerColouring
open RefinedCapTerminalWords GoertzelV24OpenTangleComposition ZigzagRing
open GoertzelV24CorridorPumping
open Fin.NatCast

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {k : ℕ} [NeZero k]

private theorem map_step {w : ℕ} [NeZero w] {x y : Fin w → Color}
    (f : Color ≃ Color) (zero : f 0 = 0) (h : Step w x y) :
    Step w (f ∘ x) (f ∘ y) := by
  obtain ⟨c,hc,left,right⟩ := h
  refine ⟨f ∘ c,⟨?_,?_,?_⟩,?_,?_⟩
  · intro d
    exact congrArg f (hc.1 d)
  · intro d e same different eq
    exact hc.2.1 same different (f.injective eq)
  · intro d eq
    exact hc.2.2 d (f.injective (eq.trans zero.symm))
  · change f ∘ (ring w).leftBoundaryColor c = f ∘ x
    rw [left]
  · change f ∘ (ring w).rightBoundaryColor c = f ∘ y
    rw [right]

theorem word_spikes (a b : Color) :
    word (k := k) a b =
      TwoExceptionalPortRow.spikes (5*k) (-(k : Fin (5*k))).val a b := by
  funext i
  simp only [word,TwoExceptionalPortRow.spikes,Fin.ext_iff,Fin.val_zero]

theorem special_positive : 0 < (-(k : Fin (5*k))).val := by
  by_contra! h
  have zero : -(k : Fin (5*k)) = 0 := by
    apply Fin.ext
    simpa only [Fin.val_zero] using (show (-(k : Fin (5*k))).val = 0 by omega)
  apply cast_k_ne_zero (k := k)
  simpa using congrArg Neg.neg zero

theorem exchange : Step (5*k) (word blue purple) (word purple blue) := by
  rw [word_spikes,word_spikes]
  exact TwoExceptionalPortRow.exchange (5*k) _ special_positive (Fin.isLt _)

theorem exchange_back : Step (5*k) (word purple blue) (word blue purple) := by
  let f : Color ≃ Color := Equiv.swap blue purple
  have blue_read : f blue = purple := by decide
  have purple_read : f purple = blue := by decide
  have mapped (a b : Color) : f ∘ word (k := k) a b = word (f a) (f b) := by
    funext i
    simp only [Function.comp_apply,word]
    split_ifs <;> rfl
  have h := map_step f (by decide) (exchange (k := k))
  simpa only [mapped,blue_read,purple_read] using h

def alternating (n : ℕ) : Fin (5*k) → Color :=
  if n%2 = 0 then word blue purple else word purple blue

theorem exchange_history (n : ℕ) :
    ExactRelationalTransfer (Step (5*k)) n (word blue purple) (alternating n) := by
  induction n with
  | zero => simpa [alternating] using (ExactRelationalTransfer.zero (word (k := k) blue purple))
  | succ n ih =>
    have step : Step (5*k) (alternating n) (alternating (n+1)) := by
      by_cases even : n%2 = 0
      · have odd : (n+1)%2 ≠ 0 := by omega
        simpa [alternating,even,odd] using (exchange (k := k))
      · have even' : (n+1)%2 = 0 := by omega
        simpa [alternating,even,even'] using (exchange_back (k := k))
    exact ih.comp (.succ step (.zero _))

theorem diagonal_history (n : ℕ) :
    ExactRelationalTransfer (Step (5*k)) n (word blue blue) (word blue blue) := by
  have row : Step (5*k) (word blue blue) (word blue blue) :=
    TwoExceptionalPortRow.two_colour_diagonal (5*k) _ (by
      intro i; simp only [word]; split_ifs <;> simp)
  induction n with
  | zero => exact .zero _
  | succ n ih => exact .succ row ih

def southFirst (n : ℕ) : Color :=
  if (k-1)%2 = 0 then (if (n+1)%2 = 0 then purple else blue) else blue

omit [NeZero k] in
theorem southFirst_nonRed (n : ℕ) : NonRed (southFirst (k := k) n) := by
  simp only [southFirst]
  split_ifs <;> simp [NonRed]

section Actual
variable (S : CompleteSlab k) (rotation : S.RotationCompatible)
  (input : ∀ i, (map k).alpha (S.ι (.inr (.inl i))) = (cut.order i).1.1)

/-- One shared choice supplies both actual cap words and a compatible
physical tube witness at every residual height and permitted phase. -/
theorem compatible_words (p : Fin k) (n : ℕ) :
    ∃ cn cs : Color, ∃ hn : NonRed cn, ∃ hs : NonRed cs,
      (phasedTube (5*k) (p.val : Fin (5*k)) n).AcceptsBoundaryWords
        (fun i => (actualExterior S rotation input 0 (Cell.reverse p).val cn cs hn hs).color
          (S.outsidePort (.inl i)).1)
        (fun i => (actualExterior S rotation input 0 (Cell.reverse p).val cn cs hn hs).color
          (S.outsidePort (.inr i)).1) := by
  obtain ⟨cn,hn,north⟩ := choose_first 0 (k-1) blue (Or.inl rfl)
  obtain ⟨cs,hs,south⟩ := choose_first (Cell.reverse p).val (k-1)
    (southFirst (k := k) n) (southFirst_nonRed n)
  have north' := RefinedCapColouring.colours_parity 0 (k-1) cn
  have south' := RefinedCapColouring.colours_parity (Cell.reverse p).val (k-1) cs
  rw [north] at north'
  rw [south] at south'
  refine ⟨cn,cs,hn,hs,?_⟩
  rw [north_word S rotation input (Cell.reverse p) cn cs hn hs,
    south_word S rotation input p cn cs hn hs]
  apply (phasedTube_accepts (5*k) (p.val : Fin (5*k)) n _ _).mpr
  apply (tube_accepts_iff (5*k) n _ _).mpr
  rw [north,north',south,south']
  by_cases even : (k-1)%2 = 0
  · by_cases rows : (n+1)%2 = 0
    · simpa [even,southFirst,rows,alternating] using (exchange_history (k := k) (n+1))
    · simpa [even,southFirst,rows,alternating] using (exchange_history (k := k) (n+1))
  · simpa [even,southFirst] using (diagonal_history (k := k) (n+1))

end Actual
end
end Mettapedia.GraphTheory.FourColor.RefinedCapTerminalTransfer
