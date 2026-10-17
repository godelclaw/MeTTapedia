import Mettapedia.GraphTheory.FourColor.L0BlueCountExchangeLaws

/-! # A blue-window class contains a finishing colouring

The exterior may have arbitrary finite size. Its current physical
matching is read from the same complete field throughout each exchange.
The 102 local balance laws exclude a permanently blocked class containing
the blue input profile. Native occurrence supply is a separate obligation.
-/
namespace Mettapedia.GraphTheory.FourColor.L0BlueWindowSelection

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCutParity GoertzelV24PortTanglePhysicalKempeClosure
open PortTangleKempeHistory L0BlueWindow L0BlueCountRows
open L0BluePhysicalCounts L0BlueCountExchangeLaws
open Compositional.FiniteCountCancellation

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {W K : Type} [Fintype W] [Fintype K] [DecidableEq W] [DecidableEq K]
  (R : PortTangle W K Contact) (cubicR : IsCubic R)
  (first : Coloring (series patch R))
  (noncrossing : ∀ (c : Coloring R) (proper : IsProper c) (j : Fin 3),
    Compositional.CyclicBoundaryMatching.IsNoncrossingMatching
      (fun a => contactOrder (physicalMate R cubicR c proper (pair j) (contactOrder.symm a))))
  (blocked : ∀ c, History (series patch R) first c →
    ¬ L0RimCoclosure.Ready (L0RimCoclosure.orderedWord nativeOrder c))

include noncrossing blocked in
theorem row_balance (r : Fin 102) :
    mass (counts R cubicR first) L0BlueCountCertificate.rows[r.val]!.1 =
      mass (counts R cubicR first) L0BlueCountCertificate.rows[r.val]!.2 := by
  have valid := rows_valid r
  by_cases zero : entry r 0 = 0
  · apply partition_row R cubicR first noncrossing r
    simpa only [Valid,zero,ite_true] using valid
  unfold Valid at valid
  rw [if_neg zero] at valid
  obtain ⟨region,seam,rest⟩ := valid
  by_cases one : entry r 0 = 1
  · have data : TotalSource r ∧ contacts r = ∅ ∧
        smallReady (observationWord (L0BlueCountRows.nextLocal r) (L0BlueCountRows.nextWord r)) ∧
          LinearRow r [source r] [] := by simpa only [one,ite_true] using rest
    obtain ⟨src,empty,ready,linear⟩ := data
    have eq := inside_zero R cubicR first blocked r region seam src empty ready
    apply linear_balance R cubicR first r _ _ linear
    simpa only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using eq
  by_cases two : entry r 0 = 2
  · have data : PairSource r ∧ contacts r = ∅ ∧ TargetCell r ∧
        LinearRow r [source r] [target r] := by simpa [one,two] using rest
    obtain ⟨src,empty,tgt,linear⟩ := data
    have eq := inside_equal R cubicR first r region seam src empty tgt
    apply linear_balance R cubicR first r _ _ linear
    simpa only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using eq
  by_cases three : entry r 0 = 3
  · have data : PairSource r ∧ varPair (source r) = moving r ∧ ClosedContacts r ∧
        smallReady (observationWord (L0BlueCountRows.nextLocal r) (L0BlueCountRows.nextWord r)) ∧
          LinearRow r [source r] [] := by simpa [one,two,three] using rest
    obtain ⟨src,obs,closed,ready,linear⟩ := data
    have eq := outside_zero R cubicR first blocked r region seam src obs closed ready
    apply linear_balance R cubicR first r _ _ linear
    simpa only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using eq
  · have data : entry r 0 = 4 ∧ PairSource r ∧ varPair (source r) = moving r ∧
        ClosedContacts r ∧ TargetCell r ∧ LinearRow r [source r] [target r] := by
      simpa only [one,two,three,ite_false] using rest
    obtain ⟨_,src,obs,closed,tgt,linear⟩ := data
    have eq := outside_equal R cubicR first r region seam src obs closed tgt
    apply linear_balance R cubicR first r _ _ linear
    simpa only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using eq

include noncrossing blocked in
theorem all_balances : ∀ row ∈ L0BlueCountCertificate.rows,
    mass (counts R cubicR first) row.1 = mass (counts R cubicR first) row.2 := by
  intro row member
  obtain ⟨i,bound,value⟩ := List.mem_iff_getElem.mp member
  have bound102 : i < 102 := by rw [← L0BlueCountCertificate.dimensions.1];exact bound
  let r : Fin 102 := ⟨i,bound102⟩
  have actual : L0BlueCountCertificate.rows[r.val]! = row :=
    (getElem!_pos L0BlueCountCertificate.rows i bound).trans value
  simpa only [actual] using row_balance R cubicR first noncrossing blocked r

include noncrossing in
/-- The input is a complete proper colouring with the literal blue-window
profile. No desired future colouring or matching is assumed. -/
theorem reachable_ready (proper : IsProper first)
    (local_eq : restrict₁ patch R first = profile 9)
    (boundary_eq : word (restrict₂ patch R first) = outsideWord 9) :
    ∃ current : Coloring (series patch R), History (series patch R) first current ∧
      IsProper current ∧ L0RimCoclosure.Ready (L0RimCoclosure.orderedWord nativeOrder current) := by
  by_contra absent
  have blocked : ∀ c, History (series patch R) first c →
      ¬ L0RimCoclosure.Ready (L0RimCoclosure.orderedWord nativeOrder c) := by
    intro c history ready
    exact absent ⟨c,history,history.isProper _ proper,ready⟩
  have zero := L0BlueCountCertificate.blue_mass_zero (counts R cubicR first)
    (all_balances R cubicR first noncrossing blocked)
  have positive := L0BluePhysicalCounts.initial_positive R cubicR first proper local_eq boundary_eq
  omega

end
end Mettapedia.GraphTheory.FourColor.L0BlueWindowSelection
