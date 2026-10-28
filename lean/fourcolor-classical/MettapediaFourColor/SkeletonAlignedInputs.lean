import MettapediaFourColor.ConfigurationContract
import MettapediaFourColor.ExecutableContract
import MettapediaFourColor.BoundaryTriangleContractRepair
import FourColor.Configurations

/-!
# Native inputs for an alternative embedded-core alignment

The flat tables retain one ASCII byte per entry. Every complete
permutation table is checked against its native reference
construction. The selected contraction comes from the retained upper
member; it may differ from the lower member's published reducer. No new
colouring table or independent lower-member repair is supplied here.

The reference mathematics is due to Robertson, Sanders, Seymour and
Thomas, Gonthier and Werner, and Chris Emery.
-/

namespace FourColor.SkeletonAlignedInputs

open ExecutableConfiguration ConfigurationTable

set_option maxRecDepth 32768


def selected246 : Config := { cf246 with contract := [1, 2, 30] }
def program246 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 8,
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 8,
  .join, .rotate 7, .join, .rotate 2, .join, .rotate 9,
  .fork, .rotate 8, .fork, .rotate 4, .join, .rotate 1,
  .fork, .rotate 1, .fork, .fork, .rotate 3, .fork,
  .rotate 1, .fork, .rotate 2, .fork]
theorem reference246 : evaluate program246 = cfmap selected246 := evaluate_eq _
def table246 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015+\u0011\u001c\u0013\u0016\u001b\u001f\u0017F\u00196\u0014g\u001d\u0018" ++
    "%O!,#&\u0010/'W)\u0012$S-(5A1J3 ;I7B9<0E=c?2:_C>\u001a\\G84XKPM\"NTQ.R[U*LdY" ++
    "VH`]D^ia@Zhe\u001efb"
  faces :=
    "\u0012&\u0014+\u0010\u001c\u0018\u0015\u001a\u001f\u0016F\u001e\u0013\u0017g" ++
    "\"5$O ,(%*/\u0011W.#'S2<4A0J8\u001b:I6B>;@E1cD9=_H\u00197\\L3NX!PRM-TVQ)[ZKU" ++
    "d^GC`b]?ifY\u001dhae"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered246 : numbered program246 = table246.map := by
  apply table246.eq_of_tables
  decide +kernel
def vertex246 : Fin 90 → Fin 20 := lookup
  ("LKLMLABABQBCAMAQIHIRIJKJKNKMJRJNGFGPGHDCDTDEFEFSFPETESCQCTHPHOHRRORNNONMOPOM" ++
  "TQTSSQSPMPMQQP")
def representative246 : Fin 20 → Fin 90 := lookupBase 16
  ("\u0015\u0016\u001b6;10! %\u0011\u0010\u0013)M3\u0019#?9")
def graph246 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table246.map vertex246
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph246.Adj := by unfold graph246; infer_instance
def faces246 : ConfigurationFaceGraph.Presentation table246.map graph246 where
  vertex := vertex246
  representative := representative246
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization246 : Realization (cfmap selected246) table246 0 :=
  reference246 ▸
    ({
      numbering := (index program246).symm
      map_eq := numbered246
      point_eq := by decide +kernel } : Realization (evaluate program246) table246 0)
def ring246 : List (Fin 90) := [5, 0, 22, 21, 16, 37, 32, 44, 43, 38, 11, 6]
def boundary246 : List (Fin 20) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]
theorem cpring246 : table246.map.cpring 0 = ring246 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace246 (et : List Color) :
    (cfmap selected246).map.RingTrace (cfring selected246).reverse et ↔
      KempeBoundarySplit.GraphTrace graph246 boundary246.reverse et := by
  rw [cfring, List.reverse_reverse, realization246.forwardRingTrace,
    cpring246, faces246.ringTrace_iff]
  rfl
def darts246 : List (Fin 90) := [12, 27, 84]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration246 : (ctrenum selected246.prog).map realization246.numbering =
    numberedKernelEdges program246 :=
  Realization.map_numbering_of_heq (n := 90) (t := table246) (p := 0)
    {
      numbering := (index program246).symm
      map_eq := numbered246
      point_eq := by decide +kernel } reference246 (kernelEdges_heq program246)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract246 : (cfcontract selected246).map realization246.numbering =
    darts246 := by
  unfold cfcontract
  erw [← listMask_map, enumeration246]
  decide +kernel
theorem contractTrace246 (et : List Color) :
    (cfmap selected246).map.CcRingTrace (cfcontract selected246)
      (cfring selected246).reverse et ↔
      ∃ k : faces246.ContractAssignment darts246,
        et = trace (boundary246.reverse.map k.val) := by
  rw [realization246.ccRingTrace, contract246, cfring, List.reverse_reverse,
    realization246.ring, cpring246, faces246.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid246 : (cfmap selected246).map.ValidContract
    (cfring selected246) (cfcontract selected246) := by
  have hs : (contractCtree selected246).isSome = true := by decide +kernel
  cases hc : contractCtree selected246 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected261 : Config := { cf261 with contract := [15, 16, 33] }
def program261 : List Step := [
  .join, .rotate 10, .join, .rotate 2, .join, .rotate 12,
  .fork, .rotate 10, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 1,
  .fork, .rotate 7, .join, .rotate 1, .fork, .rotate 4,
  .fork, .rotate 1, .fork, .rotate 2, .join, .rotate 1,
  .fork, .rotate 1, .fork, .fork, .fork]
theorem reference261 : evaluate program261 = cfmap selected261 := evaluate_eq _
def table261 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u0015!\u0011V\u0013D\u001b/\u0017\"\u0019\u001c\u0010%\u001dU\u001f\u0012" ++
    "\u001aQ#\u001e+9',)\u0016*N-\u00185C163&4m7(?M;@=0>cA2I[EJG:H_K<.RO$PhS " ++
    "\u0014dW\\YFZ`]L^gaBXkebTlifj8"
  faces :=
    "\u0012\u001c\u0014!\u0010V\u0018+\u001a/\u0016\"\u001e\u001b %\u0011U$\u0019" ++
    "\u001dQ(5*9&,.)\u0017N2?4C0683'm<I>M:@B=1cF\u0015H[DJLG;_P-#RTO\u001fhX" ++
    "\u0013ZdE\\^YK`b]AgfWakjSel7i"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered261 : numbered program261 = table261.map := by
  apply table261.eq_of_tables
  decide +kernel
def vertex261 : Fin 94 → Fin 21 := lookup
  ("MLMNMAJIJSJKLKLOLNKSKOHGHPHIIPISFEFQFGGQGPDCDTDEETEQBABUBCCUCTSPSOOPONANARAU" ++
  "URUTTRTQRNRQNPNQQP")
def representative261 : Fin 21 → Fin 94 := lookupBase 16
  ("\u0015D;:10'&\u0017\u0016\u001b\u0011\u0010\u0013\u001f)3Y\u0019=G")
def graph261 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table261.map vertex261
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph261.Adj := by unfold graph261; infer_instance
def faces261 : ConfigurationFaceGraph.Presentation table261.map graph261 where
  vertex := vertex261
  representative := representative261
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization261 : Realization (cfmap selected261) table261 0 :=
  reference261 ▸
    ({
      numbering := (index program261).symm
      map_eq := numbered261
      point_eq := by decide +kernel } : Realization (evaluate program261) table261 0)
def ring261 : List (Fin 94) := [5, 0, 12, 11, 6, 27, 22, 37, 32, 47, 42, 57, 52]
def boundary261 : List (Fin 21) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0]
theorem cpring261 : table261.map.cpring 0 = ring261 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace261 (et : List Color) :
    (cfmap selected261).map.RingTrace (cfring selected261).reverse et ↔
      KempeBoundarySplit.GraphTrace graph261 boundary261.reverse et := by
  rw [cfring, List.reverse_reverse, realization261.forwardRingTrace,
    cpring261, faces261.ringTrace_iff]
  rfl
def darts261 : List (Fin 94) := [38, 51, 91]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration261 : (ctrenum selected261.prog).map realization261.numbering =
    numberedKernelEdges program261 :=
  Realization.map_numbering_of_heq (n := 94) (t := table261) (p := 0)
    {
      numbering := (index program261).symm
      map_eq := numbered261
      point_eq := by decide +kernel } reference261 (kernelEdges_heq program261)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract261 : (cfcontract selected261).map realization261.numbering =
    darts261 := by
  unfold cfcontract
  erw [← listMask_map, enumeration261]
  decide +kernel
theorem contractTrace261 (et : List Color) :
    (cfmap selected261).map.CcRingTrace (cfcontract selected261)
      (cfring selected261).reverse et ↔
      ∃ k : faces261.ContractAssignment darts261,
        et = trace (boundary261.reverse.map k.val) := by
  rw [realization261.ccRingTrace, contract261, cfring, List.reverse_reverse,
    realization261.ring, cpring261, faces261.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid261 : (cfmap selected261).map.ValidContract
    (cfring selected261) (cfcontract selected261) := by
  have hs : (contractCtree selected261).isSome = true := by decide +kernel
  cases hc : contractCtree selected261 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.SkeletonAlignedInputs
