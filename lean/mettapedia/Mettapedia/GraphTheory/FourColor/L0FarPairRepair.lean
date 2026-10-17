import Mettapedia.GraphTheory.FourColor.L0FarPairWindow
import Mettapedia.GraphTheory.FourColor.PortTangleKempeAtomicHistory

/-! # A direct far-placement repair retaining one outside matching

The plan reads the red/purple matching of the actual initial outside field.
When local preparation is needed, that entire field remains unchanged.
The same observed matching therefore supplies the second exchange. Every
case ends with a literal larger-rim witness, rather than an assumed future
matching or an independent marginal colouring.
-/
namespace Mettapedia.GraphTheory.FourColor.L0FarPairRepair

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24HexagonPairingTargetAwareBoundary PortTangleKempeHistory
open L0FarPairWindow PortTangleKempeSewnCount
open Compositional.CyclicBoundaryMatching

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {W K : Type} [Fintype W] [Fintype K] [DecidableEq W] [DecidableEq K]
  (R : PortTangle W K Contact) (cubicR : IsCubic R)

def actualMate (c : Coloring R) (proper : IsProper c) : Fin 9 → Fin 9 :=
  fun p => contactOrder (physicalMate R cubicR c proper .redPurple (contactOrder.symm p))

theorem actual_matching (c : Coloring R) (proper : IsProper c)
    (boundary : word c = outsideWord) :
    Compositional.BoundaryMatchingEnumeration.MatchingOn activeList.toFinset
      (actualMate R cubicR c proper) := by
  have active (p : Fin 9) : pairActiveDart c .redPurple (.inr (contactOrder.symm p)) ↔
      p ∈ activeList.toFinset := by
    change pairActiveColor .redPurple (word c (contactOrder.symm p)) ↔ _
    rw [boundary]
    exact active_iff p
  refine ⟨?_,?_,?_⟩
  · intro p
    simp only [actualMate,Equiv.symm_apply_apply,physicalMate_involutive,Equiv.apply_symm_apply]
  · intro p hp
    have member := (physicalMate_active_iff R cubicR c proper .redPurple
      (contactOrder.symm p)).mpr ((active p).mpr hp)
    constructor
    · apply (active _).mp
      simpa only [actualMate,Equiv.symm_apply_apply] using member
    · intro same
      apply physicalMate_ne_of_active R cubicR c proper .redPurple
        (contactOrder.symm p) ((active p).mpr hp)
      have eq := congrArg contactOrder.symm same
      simpa only [actualMate,Equiv.symm_apply_apply] using eq
  · intro p hp
    have inactive : ¬ pairActiveDart c .redPurple (.inr (contactOrder.symm p)) :=
      fun h => hp ((active p).mp h)
    exact (congrArg contactOrder (physicalMate_eq_self_of_inactive R cubicR c proper
      .redPurple (contactOrder.symm p) inactive)).trans (contactOrder.apply_symm_apply p)

/-- The finite plan covers the matching of the same actual input field. -/
theorem actual_case (c : Coloring R) (proper : IsProper c)
    (boundary : word c = outsideWord)
    (noncrossing : Compositional.CyclicBoundaryMatching.IsNoncrossingMatching (actualMate R cubicR c proper)) :
    ∃ i : Fin 14, actualMate R cubicR c proper = mate i := by
  have member : actualMate R cubicR c proper ∈ candidates :=
    Compositional.BoundaryMatchingEnumeration.exhaustive 9 activeList _
      (by decide +kernel) (by decide +kernel) (actual_matching R cubicR c proper boundary)
  have all := List.all_eq_true.mp covers_checked _ member
  rw [show decide (Compositional.CyclicBoundaryMatching.IsNoncrossingMatching (actualMate R cubicR c proper)) = true
    from decide_eq_true noncrossing] at all
  obtain ⟨i,_,same⟩ := List.any_eq_true.mp all
  exact ⟨i,(of_decide_eq_true same).symm⟩

private theorem preparation_local_endpoint :
    switchRegion patch (profile false) .redBlue
      (pairActiveDart (profile false) .redBlue) (globalRegion patch (profile false) .redBlue) = profile true := by
  apply Coloring.ext'
  funext d
  have observed := congrArg (fun c : Coloring patch => c.color d) preparation_eq
  by_cases active : pairActiveDart (profile false) .redBlue d <;>
    simpa only [switchRegion,active,ite_true,ite_false] using observed

def preparedCell (i : Fin 14)
    (c : Cell patch R cubicR .redPurple (profile false) outsideWord (contactMate i)) :
    Cell patch R cubicR .redPurple (profile true) outsideWord (contactMate i) :=
  PortTangleKempeLocalCount.mapCell patch R cubicR .redBlue .redPurple
    (profile false) (profile true) outsideWord (contactMate i)
    (pairActiveDart (profile false) .redBlue) (globalRegion patch (profile false) .redBlue)
    preparation_no_seam (by
      apply Coloring.ext'
      funext d
      have observed := congrArg (fun c : Coloring patch => c.color d) preparation_local_endpoint
      by_cases active : pairActiveDart (profile false) .redBlue d <;>
        simpa only [switchRegion,active,ite_true,ite_false] using observed) c

/-- Preparation retains every outside dart, beyond the ordered port word. -/
theorem prepared_outside (i : Fin 14)
    (c : Cell patch R cubicR .redPurple (profile false) outsideWord (contactMate i)) :
    restrict₂ patch R (preparedCell R cubicR i c).field = restrict₂ patch R c.field := by
  apply Coloring.ext'
  funext d
  change (if PortTangleKempeGluing.joinedSelection
      (pairActiveDart (profile false) .redBlue)
      (fun _ : K ⊕ Contact => False) (emb₂ d) then _ else _) = _
  simp only [PortTangleKempeGluing.joined_emb₂,ite_false]
  rfl

theorem prepared_history (i : Fin 14)
    (c : Cell patch R cubicR .redPurple (profile false) outsideWord (contactMate i)) :
    History (series patch R) c.field (preparedCell R cubicR i c).field :=
  .step (.nil c.field) .redBlue _
    (PortTangleKempeLocalCount.whole_region patch R cubicR .redBlue .redPurple
      (profile false) outsideWord (contactMate i) (pairActiveDart (profile false) .redBlue)
      (globalRegion patch (profile false) .redBlue) preparation_no_seam c)

def chosenCell (i : Fin 14)
    (c : Cell patch R cubicR .redPurple (profile false) outsideWord (contactMate i)) :
    Cell patch R cubicR .redPurple (profile (prepare i)) outsideWord (contactMate i) :=
  if h : prepare i = true then
    let d := preparedCell R cubicR i c
    { field := d.field
      proper := d.proper
      local_eq := by simpa only [h] using d.local_eq
      boundary_eq := d.boundary_eq
      mate_eq := d.mate_eq }
  else
    { field := c.field
      proper := c.proper
      local_eq := by simpa only [Bool.eq_false_iff.mpr h] using c.local_eq
      boundary_eq := c.boundary_eq
      mate_eq := c.mate_eq }

theorem chosen_history (i : Fin 14)
    (c : Cell patch R cubicR .redPurple (profile false) outsideWord (contactMate i)) :
    History (series patch R) c.field (chosenCell R cubicR i c).field := by
  unfold chosenCell
  split_ifs with h
  · exact prepared_history R cubicR i c
  · exact .nil c.field

omit [Fintype W] [Fintype K] [DecidableEq W] [DecidableEq K] in
theorem observed_word (c : Coloring (series patch R)) :
    L0RimCoclosure.orderedWord nativeOrder c =
      observationWord (restrict₁ patch R c) (word (restrict₂ patch R c)) := by
  funext p
  fin_cases p <;> rfl

/-- Arbitrary finite exterior size is allowed. Only the initial outside
matching is inspected; its full colouring survives the optional preparation. -/
theorem reconstructs (first : Coloring (series patch R)) (proper : IsProper first)
    (localEq : restrict₁ patch R first = profile false)
    (boundaryEq : word (restrict₂ patch R first) = outsideWord)
    (noncrossing : Compositional.CyclicBoundaryMatching.IsNoncrossingMatching
      (actualMate R cubicR (restrict₂ patch R first) (isProper_restrict₂ patch R proper))) :
    ∃ last : Coloring (series patch R),
      PortTangleKempeAtomicHistory.AtomicHistory (series patch R) first last ∧ IsProper last ∧
      Nonempty (Col FullereneL0ColourContract.expanded
        (L0RimCoclosure.orderedWord nativeOrder last)) := by
  obtain ⟨i,matching⟩ := actual_case R cubicR (restrict₂ patch R first)
    (isProper_restrict₂ patch R proper) boundaryEq noncrossing
  have matched : physicalMate R cubicR (restrict₂ patch R first)
      (isProper_restrict₂ patch R proper) .redPurple = contactMate i := by
    funext q
    apply contactOrder.injective
    have h := congrFun matching (contactOrder q)
    simpa only [actualMate,contactMate,Equiv.symm_apply_apply,Equiv.apply_symm_apply] using h
  let seed : Cell patch R cubicR .redPurple (profile false) outsideWord (contactMate i) :=
    ⟨first,proper,localEq,boundaryEq,matched⟩
  let middle := chosenCell R cubicR i seed
  let last := PortTangleKempeSewnCount.next patch R cubicR .redPurple
    (profile (prepare i)) outsideWord (contactMate i)
    (selected i) (local_region i) (contacts i) (mate_closed i) (seam i) middle
  have history : History (series patch R) first last.field :=
    (chosen_history R cubicR i seed).trans _
      (PortTangleKempeSewnCount.next_history patch R cubicR .redPurple
        (profile (prepare i)) outsideWord (contactMate i)
        (selected i) (local_region i) (contacts i) (mate_closed i) (seam i) middle)
  have extension : FullereneL0ColourContract.NewExtension
      (L0RimCoclosure.orderedWord nativeOrder last.field) (completion i) := by
    rw [observed_word,last.local_eq,last.boundary_eq]
    have sameLocal : PortTangleKempeSewnCount.nextLocal patch .redPurple
        (profile (prepare i)) (selected i) (local_region i) = L0FarPairWindow.nextLocal i := by
      apply Coloring.ext'
      funext d
      by_cases chosen : selected i d <;>
        simp only [PortTangleKempeSewnCount.nextLocal,L0FarPairWindow.nextLocal,
          switchRegion,chosen,ite_true,ite_false]
    rw [sameLocal]
    exact literal_extension i
  exact ⟨last.field,PortTangleKempeAtomicHistory.History.toAtomic _ history,last.proper,
    L0RimCoclosure.literal_rim extension⟩

end
end Mettapedia.GraphTheory.FourColor.L0FarPairRepair
