import MettapediaFourColor.ConfigurationContract
import MettapediaFourColor.ExecutableContract
import MettapediaFourColor.BoundaryTriangleContractRepair
import FourColor.Configurations

/-!
# Native input for a joint two-triangle contraction repair

The flat tables retain one ASCII byte per entry. Every complete
permutation table is checked against its native reference
construction. The selected contraction comes from the retained upper
member; it may differ from the lower member's published reducer. No new
colouring table or independent lower-member repair is supplied here.

The reference mathematics is due to Robertson, Sanders, Seymour and
Thomas, Gonthier and Werner, and Chris Emery.
-/

namespace FourColor.JointTriangleInputs

open ExecutableConfiguration ConfigurationTable

set_option maxRecDepth 32768


def selected151 : Config := { cf151 with contract := [26] }
def program151 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 2,
  .join, .rotate 9, .fork, .rotate 7, .join, .rotate 1,
  .fork, .rotate 7, .join, .rotate 7, .join, .rotate 7,
  .fork, .fork, .fork, .fork, .rotate 3, .fork,
  .fork]
theorem reference151 : evaluate program151 = cfmap selected151 := evaluate_eq _
def table151 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015\u001f\u0011J\u0013D\u001b)\u0017\u001c\u0019\u0010\u001aP\u001d\u0012" ++
    "%5!&#\u0016$T'\u0018/C+6-0 91X3\".\\72?I;@=*>cA,:OE`G<\u0014SKdMF\u001eWQL([" ++
    "UR4_YV8i]ZHgaBNhebf^"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010J\u0018%\u001a)\u0016\u001c\u001e\u0019\u0011P" ++
    "\"0$5 &(#\u0017T,?.C*62/49!X8-1\\<D>I:@B=+cF\u0015HO;`L\u0013NSEdR\u001dKWV'" ++
    "Q[Z3U_^7YibGAgfMah]e"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered151 : numbered program151 = table151.map := by
  apply table151.eq_of_tables
  decide +kernel
def vertex151 : Fin 90 → Fin 20 := lookup
  ("LKLNLAJIJOJKKOKNHGHPHIIPIOEDEREFGFGQGPFRFQCBCTCDDTDRBABSBTANAMASNONMOPOMPQPM" ++
  "QRQMTSTRSMSRRM")
def representative151 : Fin 20 → Fin 90 := lookupBase 16
  ("\u0015;:+*/! \u0017\u0016\u0011\u0010M\u0013\u0019#3-G=")
def graph151 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table151.map vertex151
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph151.Adj := by unfold graph151; infer_instance
def faces151 : ConfigurationFaceGraph.Presentation table151.map graph151 where
  vertex := vertex151
  representative := representative151
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization151 : Realization (cfmap selected151) table151 0 :=
  reference151 ▸
    ({
      numbering := (index program151).symm
      map_eq := numbered151
      point_eq := by decide +kernel } : Realization (evaluate program151) table151 0)
def ring151 : List (Fin 90) := [5, 0, 11, 6, 21, 16, 32, 31, 26, 47, 42, 52]
def boundary151 : List (Fin 20) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]
theorem cpring151 : table151.map.cpring 0 = ring151 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace151 (et : List Color) :
    (cfmap selected151).map.RingTrace (cfring selected151).reverse et ↔
      KempeBoundarySplit.GraphTrace graph151 boundary151.reverse et := by
  rw [cfring, List.reverse_reverse, realization151.forwardRingTrace,
    cpring151, faces151.ringTrace_iff]
  rfl
def darts151 : List (Fin 90) := [84]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration151 : (ctrenum selected151.prog).map realization151.numbering =
    numberedKernelEdges program151 :=
  Realization.map_numbering_of_heq (n := 90) (t := table151) (p := 0)
    {
      numbering := (index program151).symm
      map_eq := numbered151
      point_eq := by decide +kernel } reference151 (kernelEdges_heq program151)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract151 : (cfcontract selected151).map realization151.numbering =
    darts151 := by
  unfold cfcontract
  erw [← listMask_map, enumeration151]
  decide +kernel
theorem contractTrace151 (et : List Color) :
    (cfmap selected151).map.CcRingTrace (cfcontract selected151)
      (cfring selected151).reverse et ↔
      ∃ k : faces151.ContractAssignment darts151,
        et = trace (boundary151.reverse.map k.val) := by
  rw [realization151.ccRingTrace, contract151, cfring, List.reverse_reverse,
    realization151.ring, cpring151, faces151.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid151 : (cfmap selected151).map.ValidContract
    (cfring selected151) (cfcontract selected151) := by
  have hs : (contractCtree selected151).isSome = true := by decide +kernel
  cases hc : contractCtree selected151 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.JointTriangleInputs
