import Mettapedia.GraphTheory.FourColor.L0BlueCountTransport

/-! # The exchange balance laws count actual reachable colourings

Exterior-touching instructions use the current pair's actual matching.
Wholly local instructions retain the complete exterior and hence any
observed pair's matching. All intermediate fields remain in the same
original history class.
-/
namespace Mettapedia.GraphTheory.FourColor.L0BlueCountExchangeLaws

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24HexagonPairingTargetAwareBoundary PortTangleKempeHistory
open L0BlueWindow L0BlueCountRows L0BluePhysicalCounts L0BlueCountTransport
open PortTangleKempeSewnCount

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {W K : Type} [Fintype W] [Fintype K] [DecidableEq W] [DecidableEq K]
  (R : PortTangle W K Contact) (cubicR : IsCubic R)
  (first : Coloring (series patch R))

theorem source_count (r : Fin 102) (valid : PairSource r) :
    counts R cubicR first (source r) =
      cellCount R cubicR first (pair (varPair (source r))) (profile (sourceProfile r))
        (outsideWord (sourceProfile r)) (varContactMate (source r)) := by
  obtain ⟨⟨_,hp⟩,mode⟩ := valid
  unfold counts
  rw [mode]
  simp only [show ¬ (1:Nat)=0 by decide,ite_false]
  rw [hp]

theorem target_count (r : Fin 102) (valid : TargetCell r) :
    counts R cubicR first (target r) =
      cellCount R cubicR first
        (if complemented r then PortTangleKempeClassCounting.conjugate
          (pair (moving r)) (pair (varPair (source r))) else pair (varPair (source r)))
        (L0BlueCountRows.nextLocal r) (L0BlueCountRows.nextWord r) (varContactMate (source r)) := by
  obtain ⟨_,mode,hp,hl,hq,hm,ho⟩ := valid
  have mateEq : varContactMate (target r) = varContactMate (source r) :=
    congrArg (fun m : Fin 9 → Fin 9 => contactMate m) hm
  have observerEq : pair (varPair (target r)) = if complemented r then
      PortTangleKempeClassCounting.conjugate (pair (moving r)) (pair (varPair (source r)))
      else pair (varPair (source r)) := by
    rw [ho]
    cases h : complemented r <;> simp [h,pair_endpoint]
  unfold counts
  rw [mode]
  simp only [show ¬ (1:Nat)=0 by decide,ite_false]
  rw [hp,← hl,← hq,mateEq,observerEq]

theorem outside_equal (r : Fin 102) (region : RegionConditions r) (seam : SeamConditions r)
    (validSource : PairSource r) (observer : varPair (source r) = moving r)
    (closed : ClosedContacts r) (validTarget : TargetCell r) :
    counts R cubicR first (source r) = counts R cubicR first (target r) := by
  have before := source_count R cubicR first r validSource
  have after := target_count R cubicR first r validTarget
  rw [observer] at before after
  have raw : cellCount R cubicR first (pair (moving r)) (profile (sourceProfile r))
      (outsideWord (sourceProfile r)) (varContactMate (source r)) =
      cellCount R cubicR first (pair (moving r)) (rawLocal r region) (rawWord r) (varContactMate (source r)) :=
    PortTangleKempeSewnCount.physical_class_counts patch R cubicR (pair (moving r))
      (profile (sourceProfile r)) (outsideWord (sourceProfile r)) (varContactMate (source r))
      (selected r) (local_region r region) (contacts r) closed seam first
  exact before.trans (raw.trans ((normalization_counts R cubicR first r region
    (pair (moving r)) (varContactMate (source r))).trans after.symm))

theorem inside_equal (r : Fin 102) (region : RegionConditions r) (seam : SeamConditions r)
    (validSource : PairSource r) (empty : contacts r = ∅) (validTarget : TargetCell r) :
    counts R cubicR first (source r) = counts R cubicR first (target r) := by
  have raw : cellCount R cubicR first (pair (varPair (source r))) (profile (sourceProfile r))
      (outsideWord (sourceProfile r)) (varContactMate (source r)) =
      cellCount R cubicR first (pair (varPair (source r))) (rawLocal r region) (rawWord r) (varContactMate (source r)) := by
    rw [raw_word_empty r empty]
    exact PortTangleKempeLocalCount.physical_class_counts patch R cubicR (pair (moving r))
      (pair (varPair (source r))) (profile (sourceProfile r)) (rawLocal r region)
      (outsideWord (sourceProfile r)) (varContactMate (source r)) (selected r) (local_region r region)
      (no_seam r seam empty) rfl first
  exact (source_count R cubicR first r validSource).trans (raw.trans
    ((normalization_counts R cubicR first r region (pair (varPair (source r)))
      (varContactMate (source r))).trans (target_count R cubicR first r validTarget).symm))

variable (blocked : ∀ c, History (series patch R) first c →
  ¬ L0RimCoclosure.Ready (L0RimCoclosure.orderedWord nativeOrder c))

include blocked in
theorem finishing_impossible (r : Fin 102) (region : RegionConditions r)
    (ready : smallReady (observationWord (L0BlueCountRows.nextLocal r) (L0BlueCountRows.nextWord r)))
    (c : Coloring (series patch R)) (history : History (series patch R) first c)
    (localEq : restrict₁ patch R c = rawLocal r region)
    (wordEq : word (restrict₂ patch R c) = rawWord r) : False := by
  apply blocked (finishField R r c) (history.trans _ (finish_history R r c))
  rw [observed_word,finish_local R r region c localEq,finish_word R r c wordEq]
  exact (smallReady_iff _).mp ready

include blocked in
theorem outside_zero (r : Fin 102) (region : RegionConditions r) (seam : SeamConditions r)
    (validSource : PairSource r) (observer : varPair (source r) = moving r)
    (closed : ClosedContacts r)
    (ready : smallReady (observationWord (L0BlueCountRows.nextLocal r) (L0BlueCountRows.nextWord r))) :
    counts R cubicR first (source r) = 0 := by
  have sourceEq := source_count R cubicR first r validSource
  rw [observer] at sourceEq
  have : IsEmpty {c : Cell patch R cubicR (pair (moving r)) (profile (sourceProfile r))
      (outsideWord (sourceProfile r)) (varContactMate (source r)) // History (series patch R) first c.field} :=
    ⟨fun c => by
      let next := PortTangleKempeSewnCount.next patch R cubicR (pair (moving r))
        (profile (sourceProfile r)) (outsideWord (sourceProfile r)) (varContactMate (source r))
        (selected r) (local_region r region) (contacts r) closed seam c.val
      exact finishing_impossible R first blocked r region ready next.field
        (c.property.trans _ (PortTangleKempeSewnCount.next_history patch R cubicR (pair (moving r))
          (profile (sourceProfile r)) (outsideWord (sourceProfile r)) (varContactMate (source r))
          (selected r) (local_region r region) (contacts r) closed seam c.val)) next.local_eq next.boundary_eq⟩
  apply sourceEq.trans
  exact Nat.card_eq_zero.mpr (Or.inl this)

include blocked in
theorem inside_zero (r : Fin 102) (region : RegionConditions r) (seam : SeamConditions r)
    (validSource : TotalSource r) (empty : contacts r = ∅)
    (ready : smallReady (observationWord (L0BlueCountRows.nextLocal r) (L0BlueCountRows.nextWord r))) :
    counts R cubicR first (source r) = 0 := by
  obtain ⟨⟨_,hp⟩,mode⟩ := validSource
  have sourceEq : counts R cubicR first (source r) = totalCount R first (sourceProfile r) := by
    simp only [counts,mode,ite_true,hp]
  have : IsEmpty (Total R first (sourceProfile r)) := ⟨fun c => by
    let mate := physicalMate R cubicR (restrict₂ patch R c.field)
      (isProper_restrict₂ patch R c.proper) (pair (moving r))
    let original : Cell patch R cubicR (pair (moving r)) (profile (sourceProfile r))
        (outsideWord (sourceProfile r)) mate := ⟨c.field,c.proper,c.local_eq,c.boundary_eq,rfl⟩
    let next := PortTangleKempeLocalCount.mapCell patch R cubicR (pair (moving r)) (pair (moving r))
      (profile (sourceProfile r)) (rawLocal r region) (outsideWord (sourceProfile r)) mate
      (selected r) (local_region r region) (no_seam r seam empty) rfl original
    exact finishing_impossible R first blocked r region ready next.field
      (History.step c.history (pair (moving r)) _
        (PortTangleKempeLocalCount.whole_region patch R cubicR (pair (moving r)) (pair (moving r))
          (profile (sourceProfile r)) (outsideWord (sourceProfile r)) mate (selected r)
          (local_region r region) (no_seam r seam empty) original)) next.local_eq
      (next.boundary_eq.trans (raw_word_empty r empty).symm)⟩
  exact sourceEq.trans (Nat.card_eq_zero.mpr (Or.inl this))

end
end Mettapedia.GraphTheory.FourColor.L0BlueCountExchangeLaws
