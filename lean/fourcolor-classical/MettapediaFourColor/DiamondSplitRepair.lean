import MettapediaFourColor.DiamondSplitTransport
import FourColor.Bulk.Cfg.Grp07_00

/-!
# Repair descends through the first diamond insertion

Configuration 2's reference certificate covers every proper boundary trace.
The boundary-splitting law transfers that repair to configuration 1. Actual
graph colourings restrict across the inserted boundary triangle, and the
ordered ring traces collapse exactly. Configuration 1 therefore needs no
independent reducibility certificate.

The base certificate and its checker are Chris Emery's Lean realization of
the Robertson--Sanders--Seymour--Thomas and Gonthier--Werner mathematics. The
transfer does not assert that insertion in the opposite direction preserves
reducibility, or that the same contract works for longer fans.
-/

namespace FourColor.DiamondSplitRepair

open Color DiamondConfigurations KempeBoundarySplit

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
-- Inspect the 729 positions of the existing rank planes once.
/-- The existing base ranks cover all 546 proper seven-port traces. -/
theorem base_coverage : ∀ j : Fin (3 ^ 6),
    (Bulk.partialOf 6 j.val).sum ≠ 0 →
      (Bulk.knownMask 6 Bulk.Cfg001.R).testBit j.val = true := by
  decide +kernel

/-- Configuration 2 provides D-repair, using its existing certified rank planes. -/
theorem base_repair : Repairs ((cfmap cf002).map.RingTrace (cfring cf002).reverse) 7 := by
  intro et hlen hzero hsum
  have htlen : et.tail.length = 6 := by simp [List.length_tail, hlen]
  have htzero : (0 : Color) ∉ et.tail := fun h => hzero (List.mem_of_mem_tail h)
  let j := Bulk.indexOf 6 et.tail
  have hj := Bulk.indexOf_lt 6 et.tail
  have hpartial : Bulk.partialOf 6 j = et.tail := Bulk.partialOf_indexOf htlen htzero
  have hrot : et.rotate 1 = Bulk.traceOf 6 j := by
    rw [Bulk.traceOf, hpartial]
    cases et with
    | nil => simp at hlen
    | cons e t =>
      rw [List.sum_cons] at hsum
      rw [List.rotate_cons_succ, List.rotate_zero, List.tail_cons, completeTrace,
        Color.add_eq_zero_iff.mp hsum]
  have hproper : (Bulk.partialOf 6 j).sum ≠ 0 := by
    intro hz
    have hzmem : (0 : Color) ∈ et.rotate 1 := by
      rw [hrot, Bulk.traceOf, completeTrace, hz]
      simp
    exact hzero (List.mem_rotate.mp hzmem)
  have hknown := Bulk.known_coclosure Bulk.Cfg001.cf 6 Bulk.Cfg001.hcf
    Bulk.Cfg001.R Bulk.Cfg001.H Bulk.Cfg001.C
    (by rw [Bulk.Cfg001.hH, Bulk.length_minPerm]) (by decide)
    Bulk.Cfg001.hH Bulk.Cfg001.hgood Bulk.Cfg001.hchoice Bulk.Cfg001.hpairs
    j hj (base_coverage ⟨j, hj⟩ hproper)
  rw [← hrot] at hknown
  have hcf : Bulk.Cfg001.cf = cf002 := by rfl
  rw [hcf] at hknown
  have h := ring_rotate_back hknown
  simpa only [cfring, List.reverse_reverse] using h

/-- Configuration 1 inherits all its repair from configuration 2 through one split law. -/
theorem transferred_repair : Repairs ((cfmap cf001).map.RingTrace (cfring cf001).reverse) 6 := by
  have hbase : Repairs (GraphTrace graph002 [0, 1, 2, 3, 4, 5, 6]) 7 := by
    intro et hlen hzero hsum outside hclosed hold
    obtain ⟨et', ht', ho⟩ := base_repair et hlen hzero hsum outside hclosed hold
    exact ⟨et', (reducibilityTrace002 _).mp ht', ho⟩
  have htransfer := repairs_collapse reconstruct (by decide : 0 < 6) hbase
  intro et hlen hzero hsum outside hclosed hold
  have hr : KempeCoclosure (GraphTrace graph001 boundary001.reverse) et := by
    apply graph_rotate_back 2
    change KempeCoclosure (GraphTrace graph001 [0, 1, 2, 3, 4, 5]) (et.rotate 2)
    apply htransfer
    · simpa using hlen
    · exact fun h => hzero (List.mem_rotate.mp h)
    · rwa [(List.rotate_perm et 2).sum_eq]
  obtain ⟨et', ht', ho⟩ := hr outside hclosed hold
  exact ⟨et', (reducibilityTrace001 _).mpr ht', ho⟩

/-- The actual reference contract is reducible by the transferred family repair. -/
theorem reducible : CfReducible cf001 := by
  refine ⟨valid_contract, fun et ht => ?_⟩
  obtain ⟨hlen, hzero, hsum⟩ := contract_proper et ht
  exact transferred_repair et hlen hzero hsum

end FourColor.DiamondSplitRepair
