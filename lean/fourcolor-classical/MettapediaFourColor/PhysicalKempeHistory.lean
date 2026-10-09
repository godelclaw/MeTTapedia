import MettapediaFourColor.PhysicalKempeBoundary
import Mettapedia.GraphTheory.FourColor.PortTangleKempeHistory

/-! # Kempe closure of finite reachable exterior histories

The observation retains a complete exterior colouring reachable from the
specified initial colouring. Global permutations are realized by physical
region switches. Each chromogram answer switches a union of components of
the current exterior, preserving its shared intermediate witness.

This theorem is uniform in boundary width. Noncrossing of the actual mate
is a geometric premise, separate from the history and reconstruction laws.
-/

namespace FourColor.PhysicalKempeHistory

open Mettapedia.GraphTheory.FourColor
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24PortTangleCutParity GoertzelV24HexagonPairingTargetAwareBoundary
open PortTangleKempeHistory
open PhysicalKempeBoundary (palette paletteAdd)

noncomputable section
variable {V I P : Type} [Fintype V] [Fintype I] [Fintype P]
  [DecidableEq V] [DecidableEq I] [DecidableEq P] {n : ℕ}
  (T : PortTangle V I P) (order : Fin n ≃ P)

def encode (c : Coloring T) : List Color :=
  List.ofFn fun i => palette.symm (word c (order i))

/-- Membership retains both the final field and a finite history from the
given input. It does not quantify over independently chosen boundary words. -/
def ReachableTrace (initial : Coloring T) (et : List Color) : Prop :=
  ∃ c : Coloring T, History T initial c ∧ encode T order c = et

def orderedMate (hcubic : IsCubic T) (c : Coloring T) (proper : IsProper c)
    (pair : TaitColorPair) (i : Fin n) : Fin n :=
  order.symm (physicalMate T hcubic c proper pair (order i))

/-- At most two saturated-region switches realize every palette permutation. -/
def permuted (c : Coloring T) : EdgePerm → Coloring T
  | .e123 => c
  | .e132 => globalSwitch T c .bluePurple
  | .e213 => globalSwitch T c .redBlue
  | .e321 => globalSwitch T c .redPurple
  | .e231 => globalSwitch T (globalSwitch T c .bluePurple) .redBlue
  | .e312 => globalSwitch T (globalSwitch T c .redBlue) .bluePurple

omit [Fintype V] [Fintype I] [Fintype P] [DecidableEq V] [DecidableEq I] [DecidableEq P] in
theorem permuted_history (c : Coloring T) (g : EdgePerm) :
    History T c (permuted T c g) := by
  cases g
  · exact .nil c
  · exact globalSwitch_history T c _
  · exact globalSwitch_history T c _
  · exact (globalSwitch_history T c _).trans T (globalSwitch_history T _ _)
  · exact (globalSwitch_history T c _).trans T (globalSwitch_history T _ _)
  · exact globalSwitch_history T c _

omit [Fintype V] [Fintype I] [Fintype P] [DecidableEq V] [DecidableEq I] [DecidableEq P] in
theorem permuted_color (c : Coloring T) (g : EdgePerm) (d : I ⊕ P) :
    palette.symm ((permuted T c g).color d) = g (palette.symm (c.color d)) := by
  cases g <;> simp only [permuted, globalSwitch_color]
  all_goals obtain ⟨x, hx⟩ := palette.surjective (c.color d)
  all_goals rw [← hx]
  all_goals cases x <;> decide +kernel

omit [Fintype V] [Fintype I] [Fintype P] [DecidableEq V] [DecidableEq I] [DecidableEq P] in
theorem encode_permuted (c : Coloring T) (g : EdgePerm) :
    encode T order (permuted T c g) = (encode T order c).map g := by
  simp only [encode, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact permuted_color T c g (.inr (order i))

omit [Fintype V] [Fintype I] [Fintype P] [DecidableEq V] [DecidableEq I] [DecidableEq P] in
private theorem active_iff (c : Coloring T) (proper : IsProper c) (i : Fin n) :
    pairActiveDart c .bluePurple (.inr (order i)) ↔
      palette.symm (word c (order i)) ≠ .c1 := by
  have hz : palette.symm (word c (order i)) ≠ 0 := by
    intro h
    exact proper.1 _ (by simpa [word] using congrArg palette h)
  have he := palette.apply_symm_apply (word c (order i))
  change pairActiveColor .bluePurple (word c (order i)) ↔ _
  rw [← he]
  cases hx : palette.symm (word c (order i)) <;>
    simp_all [pairActiveColor, TaitColorPair.colors, Color.twoColor,
      palette, red, blue, purple]

theorem orderedMate_fixed (hcubic : IsCubic T) (c : Coloring T)
    (proper : IsProper c) (i : Fin n) :
    orderedMate T order hcubic c proper .bluePurple i = i ↔
      palette.symm (word c (order i)) = .c1 := by
  have hm : orderedMate T order hcubic c proper .bluePurple i = i ↔
      physicalMate T hcubic c proper .bluePurple (order i) = order i := by
    constructor
    · intro h
      simpa [orderedMate] using congrArg order h
    · intro h
      simp [orderedMate, h]
  rw [hm]
  by_cases ha : pairActiveDart c .bluePurple (.inr (order i))
  · exact iff_of_false (physicalMate_ne_of_active T hcubic c proper _ _ ha)
      ((active_iff T order c proper i).mp ha)
  · have he := physicalMate_eq_self_of_inactive T hcubic c proper _ _ ha
    have hc : palette.symm (word c (order i)) = .c1 := by
      by_contra h
      exact ha ((active_iff T order c proper i).mpr h)
    exact iff_of_true he hc

/-- The reachable relation is Kempe-closed using the one actual matching of
each current colouring. Every answer is realized by a physical switch and
an appended finite history. -/
theorem reachable_closed (hcubic : IsCubic T) (initial : Coloring T)
    (proper : IsProper initial)
    (noncrossing : ∀ c (hc : IsProper c),
      KempeMatchingChromogram.Noncrossing (orderedMate T order hcubic c hc .bluePurple)) :
    KempeClosed (ReachableTrace T order initial) := by
  classical
  rintro et ⟨c, history, rfl⟩
  have hc := history.isProper T proper
  refine ⟨?_, ?_⟩
  · intro g
    exact ⟨permuted T c g, history.trans T (permuted_history T c g),
      encode_permuted T order c g⟩
  · let mate := orderedMate T order hcubic c hc .bluePurple
    let observed : Fin n → Color := fun i => palette.symm (word c (order i))
    have hinv : ∀ i, mate (mate i) = i := by
      intro i
      simp only [mate, orderedMate, Equiv.apply_symm_apply,
        physicalMate_involutive, Equiv.symm_apply_apply]
    have hz : ∀ i, observed i ≠ 0 := by
      intro i h
      exact hc.1 _ (by simpa [observed, word] using congrArg palette h)
    obtain ⟨hg, answers⟩ := KempeMatchingChromogram.reconstruct mate observed
      hinv (noncrossing c hc) hz (orderedMate_fixed T order hcubic c hc)
    refine ⟨KempeMatchingChromogram.gram mate observed, hg, ?_⟩
    intro et' matched
    obtain ⟨selected, hselected, he⟩ := answers et' matched
    let selectedPorts : Finset P := selected.map order.toEmbedding
    have closed : ∀ p, p ∈ selectedPorts ↔
        physicalMate T hcubic c hc .bluePurple p ∈ selectedPorts := by
      intro p
      have h := hselected (order.symm p)
      simpa [selectedPorts, mate, orderedMate] using h
    refine ⟨boundarySwitch T c .bluePurple selectedPorts,
      history.trans T (boundarySwitch_history T c .bluePurple selectedPorts), ?_⟩
    rw [← he]
    unfold encode
    apply congrArg List.ofFn
    funext i
    rw [boundarySwitch_word T hcubic c hc .bluePurple selectedPorts closed]
    by_cases hi : i ∈ selected
    · simp [selectedPorts, hi, observed, TaitColorPair.colors,
        PhysicalKempeBoundary.decode_swap]
    · simp [selectedPorts, hi, observed]

omit [Fintype V] [DecidableEq I] [DecidableEq P] in
theorem encode_valid [Finite V] (hcubic : IsCubic T) (c : Coloring T) (proper : IsProper c) :
    (encode T order c).length = n ∧ (0 : Color) ∉ encode T order c ∧
      (encode T order c).sum = 0 := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  refine ⟨by simp [encode], ?_, ?_⟩
  · intro h
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
    exact proper.1 _ (by simpa [word] using congrArg palette hi)
  · have hs := sum_boundaryWord_eq_zero T hcubic c proper
    have hs' : (∑ i : Fin n, word c (order i)) = 0 :=
      (order.sum_comp (word c)).trans hs
    apply palette.injective
    change paletteAdd ((encode T order c).sum) = paletteAdd 0
    rw [map_list_sum]
    change ((List.ofFn (fun i => palette.symm (word c (order i)))).map palette).sum = 0
    rw [List.map_ofFn, List.sum_ofFn]
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hs'

end
end FourColor.PhysicalKempeHistory
