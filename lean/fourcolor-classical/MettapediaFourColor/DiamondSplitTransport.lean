import MettapediaFourColor.KempeBoundarySplit
import MettapediaFourColor.DiamondContract

/-!
# Transport and the contract of the first diamond

Deleting the vertex inserted in a boundary triangle preserves the
specified trace with the split edges combined. The reconstruction
and the geometric contract do not require a choice of repair proof
for the larger configuration.

The map encoding and the contract checker are from Chris Emery's
Lean port of the Gonthier–Werner formalization.
-/

namespace FourColor.DiamondSplitRepair

open Color DiamondConfigurations KempeBoundarySplit

/-- Delete the inserted boundary vertex, restoring the edge whose ends differ. -/
def restrict12 (k : graph002.Coloring Color) (distinct : k 0 ≠ k 2) : graph001.Coloring Color :=
  Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision.restrict graph001 0 1 6
    (SimpleGraph.coloringCongr DiamondInsertion.insert12.symm (Equiv.refl _) k) distinct

/-- Collapse the two ordered edge colours, retaining an actual colouring witness. -/
theorem reconstruct (a b : Color) (t : List Color) (_ha : a ≠ 0) (_hb : b ≠ 0)
    (hab : a ≠ b) (h : GraphTrace graph002 [0, 1, 2, 3, 4, 5, 6] (a :: b :: t)) :
    GraphTrace graph001 [0, 1, 2, 3, 4, 5] ((a + b) :: t) := by
  obtain ⟨k, hk⟩ := h
  have ha := congrArg (fun et => et.getD 0 0) hk
  have hb := congrArg (fun et => et.getD 1 0) hk
  have ht := congrArg (List.drop 2) hk
  change a = k 0 + k 1 at ha
  change b = k 1 + k 2 at hb
  have distinct : k 0 ≠ k 2 := by
    intro heq
    apply hab
    rw [ha, hb, heq, add_comm]
  refine ⟨restrict12 k distinct, ?_⟩
  rw [ha, hb]
  change t = (trace ([0, 1, 2, 3, 4, 5, 6].map k)).drop 2 at ht
  rw [ht]
  change (k 0 + k 1 + (k 1 + k 2)) ::
    (trace [k 0, k 1, k 2, k 3, k 4, k 5, k 6]).drop 2 =
    trace [k 0, k 2, k 3, k 4, k 5, k 6]
  simp only [trace_cons, List.cons_append, List.nil_append, pairmap_cons, pairmap_nil]
  congr 1
  rw [add_assoc, ← add_assoc (k 1), add_self, zero_add]

set_option maxRecDepth 32768 in
/-- Every boundary edge survives the specified contraction. -/
theorem boundary_edges : ∀ i : Fin 6, ∃ d : Fin 42,
    vertex001 (table001.map.edge d) = i.castLE (by decide) ∧
    vertex001 d = (i + 1).castLE (by decide) ∧
      d ∉ table001.map.insertE DiamondContract.darts001 := by
  decide +kernel

theorem contract_proper (et : List Color)
    (h : (cfmap cf001).map.CcRingTrace (cfcontract cf001) (cfring cf001).reverse et) :
    et.length = 6 ∧ (0 : Color) ∉ et ∧ et.sum = 0 := by
  obtain ⟨k, rfl⟩ := (DiamondContract.contractTrace001 et).mp h
  have adjacent (i : Fin 6) :
      k.val (i.castLE (by decide)) ≠ k.val ((i + 1).castLE (by decide)) := by
    obtain ⟨d, hd, hd', hnot⟩ := boundary_edges i
    rw [← hd, ← hd']
    exact fun heq => hnot ((k.property d).mp heq)
  refine ⟨by simp [boundary001], ?_, sum_trace _⟩
  have h0 := adjacent 0
  have h1 := adjacent 1
  have h2 := adjacent 2
  have h3 := adjacent 3
  have h4 := adjacent 4
  have h5 := adjacent 5
  change k.val 0 ≠ k.val 1 at h0
  change k.val 1 ≠ k.val 2 at h1
  change k.val 2 ≠ k.val 3 at h2
  change k.val 3 ≠ k.val 4 at h3
  change k.val 4 ≠ k.val 5 at h4
  change k.val 5 ≠ k.val 0 at h5
  change (0 : Color) ∉ trace [k.val 4, k.val 5, k.val 0, k.val 1, k.val 2, k.val 3]
  simpa only [trace_cons, List.cons_append, List.nil_append, pairmap_cons, pairmap_nil,
    List.mem_cons, List.not_mem_nil, or_false, not_or, eq_comm (a := (0 : Color)),
    Color.add_eq_zero_iff] using And.intro h4 (And.intro h5
      (And.intro h0 (And.intro h1 (And.intro h2 h3))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
-- Decode the geometric contract once; no reducibility certificate is checked here.
theorem valid_contract : (cfmap cf001).map.ValidContract (cfring cf001) (cfcontract cf001) := by
  have hs : (contractCtree cf001).isSome = true := by decide +kernel
  cases hc : contractCtree cf001 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1

end FourColor.DiamondSplitRepair
