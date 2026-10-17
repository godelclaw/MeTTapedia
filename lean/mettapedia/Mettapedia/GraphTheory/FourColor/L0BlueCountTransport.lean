import Mettapedia.GraphTheory.FourColor.L0BluePhysicalCounts

/-! # Literal endpoints of the blue-window exchange instructions

An optional global swap changes the whole field and its observations
together. These laws connect the finite descriptions to the uniform
physical cell bijections and to actual finishing histories.
-/
namespace Mettapedia.GraphTheory.FourColor.L0BlueCountTransport

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24HexagonPairingTargetAwareBoundary PortTangleKempeHistory
open L0BlueWindow L0BlueCountRows L0BluePhysicalCounts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

def rawLocal (r : Fin 102) (region : RegionConditions r) : Coloring patch :=
  switchRegion patch (profile (sourceProfile r)) (pair (moving r)) (selected r) (local_region r region)
def rawWord (r : Fin 102) : Contact → Color :=
  PortTangleKempeSewnCount.nextWord (pair (moving r)) (outsideWord (sourceProfile r)) (contacts r)

private theorem swap_twice : ∀ (p : TaitColorPair) (c : Color),
    Color.swap p.colors.1 p.colors.2 (Color.swap p.colors.1 p.colors.2 c) = c := by decide +kernel

theorem local_endpoint (r : Fin 102) (region : RegionConditions r) :
    L0BlueCountRows.nextLocal r = if complemented r then
      globalSwitch patch (rawLocal r region) (pair (moving r)) else rawLocal r region := by
  apply Coloring.ext'
  funext d
  cases h : complemented r <;> cases bit : (entry r 3).testBit (token d).val <;>
    simp [L0BlueCountRows.nextLocal,changedColour,h,bit,rawLocal,switchRegion,selected,
      globalSwitch_color,swap_twice]

theorem word_endpoint (r : Fin 102) :
    L0BlueCountRows.nextWord r = if complemented r then
      PortTangleKempePaletteCount.movedWord (pair (moving r)) (rawWord r) else rawWord r := by
  funext q
  cases h : complemented r <;> cases bit : (entry r 4).testBit (contactOrder q).val <;>
    simp [L0BlueCountRows.nextWord,changedColour,h,bit,rawWord,PortTangleKempeSewnCount.nextWord,
      contacts,PortTangleKempePaletteCount.movedWord,swap_twice]

theorem pair_endpoint : ∀ m o, pair (relabelPair m o) =
    PortTangleKempeClassCounting.conjugate (pair m) (pair o) := by decide +kernel

theorem no_seam (r : Fin 102) (seam : SeamConditions r) (empty : contacts r = ∅) :
    ∀ j, ¬ selected r (.inr (.inr j)) := by
  intro j
  have value := seam j
  simpa [empty] using value

theorem raw_word_empty (r : Fin 102) (empty : contacts r = ∅) :
    rawWord r = outsideWord (sourceProfile r) := by
  funext q
  simp [rawWord,PortTangleKempeSewnCount.nextWord,empty]

variable {W K : Type} [Fintype W] [Fintype K] [DecidableEq W] [DecidableEq K]
  (R : PortTangle W K Contact) (cubicR : IsCubic R)
  (first : Coloring (series patch R))

theorem normalization_counts (r : Fin 102) (region : RegionConditions r)
    (observer : TaitColorPair) (mate : Contact → Contact) :
    cellCount R cubicR first observer (rawLocal r region) (rawWord r) mate =
      cellCount R cubicR first
        (if complemented r then PortTangleKempeClassCounting.conjugate (pair (moving r)) observer else observer)
        (L0BlueCountRows.nextLocal r) (L0BlueCountRows.nextWord r) mate := by
  have localEq := local_endpoint r region
  have wordEq := word_endpoint r
  cases h : complemented r
  · simp [h] at localEq wordEq ⊢
    rw [localEq,wordEq]
  · simp [h] at localEq wordEq ⊢
    exact PortTangleKempePaletteCount.physical_class_counts patch R cubicR (pair (moving r))
      observer (PortTangleKempeClassCounting.conjugate (pair (moving r)) observer)
      (rawLocal r region) (L0BlueCountRows.nextLocal r) (rawWord r) (L0BlueCountRows.nextWord r)
      mate localEq.symm wordEq.symm rfl first

def finishField (r : Fin 102) (c : Coloring (series patch R)) : Coloring (series patch R) :=
  if complemented r then globalSwitch (series patch R) c (pair (moving r)) else c

theorem finish_history (r : Fin 102) (c : Coloring (series patch R)) :
    History (series patch R) c (finishField R r c) := by
  cases h : complemented r
  · simpa [finishField,h] using (History.nil (T := series patch R) c)
  · simpa [finishField,h] using globalSwitch_history (series patch R) c (pair (moving r))

theorem finish_local (r : Fin 102) (region : RegionConditions r) (c : Coloring (series patch R))
    (localEq : restrict₁ patch R c = rawLocal r region) :
    restrict₁ patch R (finishField R r c) = L0BlueCountRows.nextLocal r := by
  have endpoint := local_endpoint r region
  cases h : complemented r
  · simp [h] at endpoint
    simpa [finishField,h] using localEq.trans endpoint.symm
  · simp [h] at endpoint
    rw [show finishField R r c = globalSwitch (series patch R) c (pair (moving r)) by simp [finishField,h]]
    rw [PortTangleKempePaletteCount.global_left,localEq]
    exact endpoint.symm

theorem finish_word (r : Fin 102) (c : Coloring (series patch R))
    (wordEq : word (restrict₂ patch R c) = rawWord r) :
    word (restrict₂ patch R (finishField R r c)) = L0BlueCountRows.nextWord r := by
  have endpoint := word_endpoint r
  cases h : complemented r
  · simp [h] at endpoint
    simpa [finishField,h] using wordEq.trans endpoint.symm
  · simp [h] at endpoint
    rw [show finishField R r c = globalSwitch (series patch R) c (pair (moving r)) by simp [finishField,h]]
    rw [PortTangleKempePaletteCount.global_right]
    funext q
    exact (globalSwitch_color R (restrict₂ patch R c) (pair (moving r)) (.inr q)).trans
      ((congrArg (Color.swap (pair (moving r)).colors.1 (pair (moving r)).colors.2)
        (congrFun wordEq q)).trans (congrFun endpoint.symm q))

end
end Mettapedia.GraphTheory.FourColor.L0BlueCountTransport
