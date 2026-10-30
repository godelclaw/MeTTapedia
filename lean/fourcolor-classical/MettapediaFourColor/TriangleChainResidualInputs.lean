import MettapediaFourColor.ConfigurationContract
import MettapediaFourColor.ExecutableContract
import MettapediaFourColor.BoundaryTriangleContractRepair
import FourColor.Configurations

/-!
# Native geometry for boundary-triangle repair extensions

Complete permutation tables, ring orders and selected edges are checked
against the reference constructors. The tables contain geometry only.
R360 retains the parent edges but fails the native contraction guard.
The companion module identifies the exact semantic obstruction.

The reference mathematics is due to Robertson, Sanders, Seymour and
Thomas, Gonthier and Werner, and Chris Emery.
-/

namespace FourColor.TriangleChainResidualInputs

open ExecutableConfiguration ConfigurationTable
set_option maxRecDepth 32768


def selected360 : Config := { cf360 with contract := [23, 25, 26] }
def program360 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 6, .join, .rotate 8,
  .join, .rotate 1, .fork, .rotate 8, .fork, .rotate 5,
  .join, .rotate 1, .fork, .rotate 6, .join, .rotate 1,
  .fork, .rotate 5, .join, .rotate 1, .fork, .rotate 4,
  .fork, .fork, .rotate 1, .fork]
theorem reference360 : evaluate program360 = cfmap selected360 := evaluate_eq _
def table360 : Data 90 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX"
  nodes := "\u0005\u0019\u0001\u000c\u0003\u0006\u000b\u000f\u0007*\t \u0004Y\r\u0008\u00153" ++
    "\u0011\u0016\u0013\u0000\u00147\u0017\u0002\u001f)\u001bB\u001d8%-!&#\u001a$L'\u001c" ++
    "\nP+\"\u0010=/41\u00122A5\u0018.G9>;0<K?6\u001eOCHE:FWI@(SMD,TQNRXUJV\u000e"
  faces := "\u0002\u0015\u0004\u0019\u0000\u000c\u0008\u0005\n\u000f\u0006*\u000e\u0003\u0007" ++
    "Y\u0012.\u00143\u0010\u0016\u0018\u0013\u00017\u001c%\u001e)\u001aB\"\u000b$- &(#" ++
    "\u001bL,\t!P082=\u0011461\u0017A:\u001f<G/>@;5KD\u001dFO9HJE?WN'CSR+MTVQIX\rU"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered360 : numbered program360 = table360.map := by
  apply table360.eq_of_tables
  decide +kernel
def vertex360 : Fin 90 → Fin 20 := lookup ("BCBMBALALRLKAMARDEDNDCCNCMHIHTHGJKJSJIISITKRKSEFEO" ++
    "ENNONMFGFPFOOPOMGTGQGPPQPMTSTQSRSQQRQMMR")
def representative360 : Fin 20 → Fin 90 := lookupBase 0 ("\u0005\u0000\u0001\u0010\u0011/" ++
    "\u001f\u001a\u001b \u000b\u0006\u0003\u00131;E\t#\u001d")
def graph360 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table360.map vertex360
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph360.Adj := by unfold graph360; infer_instance
def faces360 : ConfigurationFaceGraph.Presentation table360.map graph360 where
  vertex := vertex360
  representative := representative360
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization360 : Realization (cfmap selected360) table360 0 :=
  reference360 ▸
    ({
      numbering := (index program360).symm
      map_eq := numbered360
      point_eq := by decide +kernel } : Realization (evaluate program360) table360 0)
def ring360 : List (Fin 90) := [5, 0, 21, 16, 46, 56, 31, 26, 37, 32, 11, 6]
def boundary360 : List (Fin 20) := [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring360 : table360.map.cpring 0 = ring360 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace360 (et : List Color) :
    (cfmap selected360).map.RingTrace (cfring selected360).reverse et ↔
      KempeBoundarySplit.GraphTrace graph360 boundary360.reverse et := by
  rw [cfring, List.reverse_reverse, realization360.forwardRingTrace,
    cpring360, faces360.ringTrace_iff]
  rfl
def darts360 : List (Fin 90) := [58, 71, 75]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration360 : (ctrenum selected360.prog).map realization360.numbering =
    numberedKernelEdges program360 :=
  Realization.map_numbering_of_heq (n := 90) (t := table360) (p := 0)
    {
      numbering := (index program360).symm
      map_eq := numbered360
      point_eq := by decide +kernel } reference360 (kernelEdges_heq program360)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract360 : (cfcontract selected360).map realization360.numbering =
    darts360 := by
  unfold cfcontract
  erw [← listMask_map, enumeration360]
  decide +kernel
theorem contractTrace360 (et : List Color) :
    (cfmap selected360).map.CcRingTrace (cfcontract selected360)
      (cfring selected360).reverse et ↔
      ∃ k : faces360.ContractAssignment darts360,
        et = trace (boundary360.reverse.map k.val) := by
  rw [realization360.ccRingTrace, contract360, cfring, List.reverse_reverse,
    realization360.ring, cpring360, faces360.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- The transported contract is rejected before repair can be consumed. -/
theorem invalid360 : contractCtree selected360 = none := by decide +kernel


def selected377 : Config := { cf377 with contract := [12, 13, 27] }
def program377 : List Step := [
  .join, .rotate 2, .join, .rotate 12, .fork, .rotate 10,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 2,
  .join, .rotate 10, .fork, .rotate 8, .join, .rotate 8,
  .join, .rotate 1, .fork, .rotate 8, .fork, .rotate 6,
  .fork, .fork, .rotate 5, .join, .rotate 5, .fork,
  .rotate 2, .fork, .rotate 3, .fork, .rotate 1, .fork]
theorem reference377 : evaluate program377 = cfmap selected377 := evaluate_eq _
def table377 : Data 94 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\"
  nodes := "\u0005\u0019\u0001\u000c\u0003\u0006\u000b\u000f\u0007:\t0\u0004]\r\u0008\u0015%" ++
    "\u0011\u0016\u0013\u0000\u0014A\u0017\u0002\u001fK\u001b&\u001d \u0010)!>#\u0012" ++
    "\u001eB'\"/9+F-\u001a5=163*4L7,\nT;2$E?\u0018(SC@.OGPI\u001c8WMHJ[QD<XUNV\\YRZ\u000e"
  faces := "\u0002\u0015\u0004\u0019\u0000\u000c\u0008\u0005\n\u000f\u0006:\u000e\u0003\u0007" ++
    "]\u0012 \u0014%\u0010\u0016\u0018\u0013\u0001A\u001c/\u001eK\u001a&\"\u001f$)\u0011>" ++
    "(\u001d!B,5.9*F2\u000b4=0683+L<\t1T@#\u0017ED'?SH-JO\u001bPN7GWRIC[V;MXZUQ\\\rY"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered377 : numbered program377 = table377.map := by
  apply table377.eq_of_tables
  decide +kernel
def vertex377 : Fin 94 → Fin 21 := lookup ("BCBNBAMAMSMLANASDEDODCCOCNGHGQGFEFEPEOFQFPIJIUIHKL" ++
    "KTKJJTJULSLTOPONPQPNHUHRHQUTURQRQNTSTRRSRNNS")
def representative377 : Fin 21 → Fin 94 := lookupBase 0 ("\u0005\u0000\u0001\u0010\u0011\u001f" ++
    "\u001a\u001b*+0\u000b\u0006\u0003\u0013#\u001dI\t3-")
def graph377 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table377.map vertex377
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph377.Adj := by unfold graph377; infer_instance
def faces377 : ConfigurationFaceGraph.Presentation table377.map graph377 where
  vertex := vertex377
  representative := representative377
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization377 : Realization (cfmap selected377) table377 0 :=
  reference377 ▸
    ({
      numbering := (index program377).symm
      map_eq := numbered377
      point_eq := by decide +kernel } : Realization (evaluate program377) table377 0)
def ring377 : List (Fin 94) := [5, 0, 21, 16, 32, 31, 26, 47, 42, 53, 48, 11, 6]
def boundary377 : List (Fin 21) := [12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring377 : table377.map.cpring 0 = ring377 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace377 (et : List Color) :
    (cfmap selected377).map.RingTrace (cfring selected377).reverse et ↔
      KempeBoundarySplit.GraphTrace graph377 boundary377.reverse et := by
  rw [cfring, List.reverse_reverse, realization377.forwardRingTrace,
    cpring377, faces377.ringTrace_iff]
  rfl
def darts377 : List (Fin 94) := [38, 75, 83]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration377 : (ctrenum selected377.prog).map realization377.numbering =
    numberedKernelEdges program377 :=
  Realization.map_numbering_of_heq (n := 94) (t := table377) (p := 0)
    {
      numbering := (index program377).symm
      map_eq := numbered377
      point_eq := by decide +kernel } reference377 (kernelEdges_heq program377)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract377 : (cfcontract selected377).map realization377.numbering =
    darts377 := by
  unfold cfcontract
  erw [← listMask_map, enumeration377]
  decide +kernel
theorem contractTrace377 (et : List Color) :
    (cfmap selected377).map.CcRingTrace (cfcontract selected377)
      (cfring selected377).reverse et ↔
      ∃ k : faces377.ContractAssignment darts377,
        et = trace (boundary377.reverse.map k.val) := by
  rw [realization377.ccRingTrace, contract377, cfring, List.reverse_reverse,
    realization377.ring, cpring377, faces377.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid377 : (cfmap selected377).map.ValidContract
    (cfring selected377) (cfcontract selected377) := by
  have hs : (contractCtree selected377).isSome = true := by decide +kernel
  cases hc : contractCtree selected377 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.TriangleChainResidualInputs
