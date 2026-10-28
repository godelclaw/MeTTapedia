import MettapediaFourColor.ConfigurationContract
import MettapediaFourColor.ExecutableContract
import MettapediaFourColor.BoundaryTriangleContractRepair
import FourColor.Configurations

/-!
# Native prescribed-degree family on the R101 embedded core

The flat tables retain one ASCII byte per entry. Every complete
permutation table is checked against its native reference
construction. R360 records a rejected inheritance and has no validity
theorem here. Each other selected contraction comes from its proved upper
member; it may differ from the lower member's published reducer. No new
colouring table or independent lower-member repair is supplied here.

The reference mathematics is due to Robertson, Sanders, Seymour and
Thomas, Gonthier and Werner, and Chris Emery.
-/

namespace FourColor.R101DegreeInputs

open ExecutableConfiguration ConfigurationTable

set_option maxRecDepth 32768


def selected101 : Config := { cf101 with contract := [15, 16, 31] }
def program101 : List Step := [
  .join, .rotate 3, .join, .rotate 12, .join, .rotate 12,
  .fork, .rotate 10, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 8,
  .join, .rotate 1, .fork, .rotate 8, .fork, .rotate 6,
  .fork, .rotate 5, .join, .rotate 6, .fork, .rotate 3,
  .fork, .fork, .rotate 3, .fork, .rotate 1, .fork]
theorem reference101 : evaluate program101 = cfmap selected101 := evaluate_eq _
def table101 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u0015/\u0011\"\u0013\u001c\u001b!\u0017J\u0019@\u0016%\u001dm\u001f\u0018" ++
    "\u0014Q#\u001e+9',)\u0010*N-\u00125W163&4\\7(?I;R=0EMAFC:DXG<\u001adKB._O$>[" ++
    "S`U2HgYT8c]PVka^LheZflibj "
  faces :=
    "\u0012+\u0014/\u0010\"\u0018\u001c\u001a!\u0016J\u001e\u0015 %\u0017m$\u0013" ++
    "\u001dQ(5*9&,.)\u0011N2?4W0683'\\<E>I:RB\u001bDM@FHC;XL\u0019AdP-#_T=V[1`ZGS" ++
    "g^7OcbU]kfKYhjeal\u001fi"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered101 : numbered program101 = table101.map := by
  apply table101.eq_of_tables
  decide +kernel
def vertex101 : Fin 94 → Fin 21 := lookup
  ("FEFUFGIHIQIJHGHRHQGUGRDCDTDEETEUBABSBCCSCTMLMOMAKJKPKLLPLOJQJPUTURAOANASOPON" ++
  "TSTRSNSRPQPNNQNRRQ")
def representative101 : Fin 21 → Fin 94 := lookupBase 16
  ("10'&\u0011\u0010\u0015\u0017\u0016\u001b@;:U=C\u0019\u001f3)\u0013")
def graph101 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table101.map vertex101
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph101.Adj := by unfold graph101; infer_instance
def faces101 : ConfigurationFaceGraph.Presentation table101.map graph101 where
  vertex := vertex101
  representative := representative101
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization101 : Realization (cfmap selected101) table101 0 :=
  reference101 ▸
    ({
      numbering := (index program101).symm
      map_eq := numbered101
      point_eq := by decide +kernel } : Realization (evaluate program101) table101 0)
def ring101 : List (Fin 94) := [5, 0, 27, 22, 37, 32, 47, 42, 53, 48, 11, 6, 12]
def boundary101 : List (Fin 21) := [7, 8, 9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6]
theorem cpring101 : table101.map.cpring 0 = ring101 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace101 (et : List Color) :
    (cfmap selected101).map.RingTrace (cfring selected101).reverse et ↔
      KempeBoundarySplit.GraphTrace graph101 boundary101.reverse et := by
  rw [cfring, List.reverse_reverse, realization101.forwardRingTrace,
    cpring101, faces101.ringTrace_iff]
  rfl
def darts101 : List (Fin 94) := [38, 71, 83]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration101 : (ctrenum selected101.prog).map realization101.numbering =
    numberedKernelEdges program101 :=
  Realization.map_numbering_of_heq (n := 94) (t := table101) (p := 0)
    {
      numbering := (index program101).symm
      map_eq := numbered101
      point_eq := by decide +kernel } reference101 (kernelEdges_heq program101)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract101 : (cfcontract selected101).map realization101.numbering =
    darts101 := by
  unfold cfcontract
  erw [← listMask_map, enumeration101]
  decide +kernel
theorem contractTrace101 (et : List Color) :
    (cfmap selected101).map.CcRingTrace (cfcontract selected101)
      (cfring selected101).reverse et ↔
      ∃ k : faces101.ContractAssignment darts101,
        et = trace (boundary101.reverse.map k.val) := by
  rw [realization101.ccRingTrace, contract101, cfring, List.reverse_reverse,
    realization101.ring, cpring101, faces101.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid101 : (cfmap selected101).map.ValidContract
    (cfring selected101) (cfcontract selected101) := by
  have hs : (contractCtree selected101).isSome = true := by decide +kernel
  cases hc : contractCtree selected101 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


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
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015)\u0011\u001c\u0013\u0016\u001b\u001f\u0017:\u00190\u0014i\u001d\u0018" ++
    "%C!&#\u0010$G'\u0012/9+R-H5=163*4\\7,\u001a`;2 M?DA\"BQE(>WINK@L[OF._SXUJVgY" ++
    "P8c]T<da^bheZf\u001e"
  faces :=
    "\u0012%\u0014)\u0010\u001c\u0018\u0015\u001a\u001f\u0016:\u001e\u0013\u0017i" ++
    "\">$C &(#\u0011G,5.9*R2\u001b4=0683+\\<\u00191`@HBM!DFA'QJ/LW?NPKE[T-V_IXZUO" ++
    "g^7Scb;]dfaYh\u001de"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered360 : numbered program360 = table360.map := by
  apply table360.eq_of_tables
  decide +kernel
def vertex360 : Fin 90 → Fin 20 := lookup
  ("FEFQFGHGHPHIGQGPDCDTDEETEQLKLNLAJIJOJKKOKNIPIOCBCSCTTSTQBABRBSSRSQANAMARRMRQ" ++
  "NONMOPOMMPMQQP")
def representative360 : Fin 20 → Fin 90 := lookupBase 16
  ("/?! \u0011\u0010\u0015\u0016\u001b0+*U-3\u0019\u0013KA#")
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
def boundary360 : List (Fin 20) := [7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6]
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


def selected362 : Config := { cf362 with contract := [12, 13, 26] }
def program362 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 2,
  .join, .rotate 9, .fork, .rotate 7, .join, .rotate 8,
  .join, .rotate 8, .fork, .rotate 6, .fork, .fork,
  .rotate 5, .join, .rotate 5, .fork, .fork, .rotate 2,
  .fork, .fork]
theorem reference362 : evaluate program362 = cfmap selected362 := evaluate_eq _
def table362 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015)\u0011\u001c\u0013\u0016\u001b\u001f\u0017F\u0019@\u0014i\u001d\u0018" ++
    "%5!&#\u0010$M'\u0012/W+6-0 91J3\".N72?E;R=*:IAXC<\u001a\\GB4QK(8cOL>[S`U,D_Y" ++
    "THd]ZVgaP^hebf\u001e"
  faces :=
    "\u0012%\u0014)\u0010\u001c\u0018\u0015\u001a\u001f\u0016F\u001e\u0013\u0017i" ++
    "\"0$5 &(#\u0011M,?.W*62/49!J8-1N<@>E:RB\u001bDI;XH\u0019A\\L3'QP7KcT=V[+`ZCS" ++
    "_^GYdbUOgf]ah\u001de"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered362 : numbered program362 = table362.map := by
  apply table362.eq_of_tables
  decide +kernel
def vertex362 : Fin 90 → Fin 20 := lookup
  ("GFGQGHIHIPIJHQHPEDETEFFTFQBABRBCDCDSDTCRCSLKLNLAKJKOKNJPJOTSTQSRSQANAMARNONM" ++
  "OPOMRMRQMPMQQP")
def representative362 : Fin 20 → Fin 90 := lookupBase 16
  ("+*/! \u0011\u0010\u0015\u0016\u001b;:U=C\u0019\u0013-3#")
def graph362 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table362.map vertex362
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph362.Adj := by unfold graph362; infer_instance
def faces362 : ConfigurationFaceGraph.Presentation table362.map graph362 where
  vertex := vertex362
  representative := representative362
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization362 : Realization (cfmap selected362) table362 0 :=
  reference362 ▸
    ({
      numbering := (index program362).symm
      map_eq := numbered362
      point_eq := by decide +kernel } : Realization (evaluate program362) table362 0)
def ring362 : List (Fin 90) := [5, 0, 21, 16, 32, 31, 26, 47, 42, 48, 11, 6]
def boundary362 : List (Fin 20) := [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7]
theorem cpring362 : table362.map.cpring 0 = ring362 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace362 (et : List Color) :
    (cfmap selected362).map.RingTrace (cfring selected362).reverse et ↔
      KempeBoundarySplit.GraphTrace graph362 boundary362.reverse et := by
  rw [cfring, List.reverse_reverse, realization362.forwardRingTrace,
    cpring362, faces362.ringTrace_iff]
  rfl
def darts362 : List (Fin 90) := [38, 71, 83]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration362 : (ctrenum selected362.prog).map realization362.numbering =
    numberedKernelEdges program362 :=
  Realization.map_numbering_of_heq (n := 90) (t := table362) (p := 0)
    {
      numbering := (index program362).symm
      map_eq := numbered362
      point_eq := by decide +kernel } reference362 (kernelEdges_heq program362)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract362 : (cfcontract selected362).map realization362.numbering =
    darts362 := by
  unfold cfcontract
  erw [← listMask_map, enumeration362]
  decide +kernel
theorem contractTrace362 (et : List Color) :
    (cfmap selected362).map.CcRingTrace (cfcontract selected362)
      (cfring selected362).reverse et ↔
      ∃ k : faces362.ContractAssignment darts362,
        et = trace (boundary362.reverse.map k.val) := by
  rw [realization362.ccRingTrace, contract362, cfring, List.reverse_reverse,
    realization362.ring, cpring362, faces362.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid362 : (cfmap selected362).map.ValidContract
    (cfring selected362) (cfcontract selected362) := by
  have hs : (contractCtree selected362).isSome = true := by decide +kernel
  cases hc : contractCtree selected362 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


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
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u0015)\u0011\u001c\u0013\u0016\u001b\u001f\u0017J\u0019@\u0014m\u001d\u0018" ++
    "%5!&#\u0010$Q'\u0012/[+6-0 91N3\".R72?I;V=*EMAFC:D\\G<\u001adKB4UO(8cSP>_W`Y" ++
    ",Hg]XZkaTLhe^flibj\u001e"
  faces :=
    "\u0012%\u0014)\u0010\u001c\u0018\u0015\u001a\u001f\u0016J\u001e\u0013\u0017m" ++
    "\"0$5 &(#\u0011Q,?.[*62/49!N8-1R<E>I:VB\u001bDM@FHC;\\L\u0019AdP3'UT7OcX=Z_+" ++
    "`^GWgbYSkfK]hjeal\u001di"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered377 : numbered program377 = table377.map := by
  apply table377.eq_of_tables
  decide +kernel
def vertex377 : Fin 94 → Fin 21 := lookup
  ("GFGRGHIHIQIJHRHQEDEUEFFUFRBABSBCDCDTDUCSCTMLMOMAKJKPKLLPLOJQJPUTURTSTRAOANAS" ++
  "OPONSNSRPQPNNQNRRQ")
def representative377 : Fin 21 → Fin 94 := lookupBase 16
  ("+*/! \u0011\u0010\u0015\u0016\u001b@;:Y=C\u0019\u0013-3#")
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
def boundary377 : List (Fin 21) := [8, 9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7]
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


def selected394 : Config := { cf394 with contract := [16, 17, 32] }
def program394 : List Step := [
  .join, .rotate 2, .join, .rotate 13, .fork, .rotate 11,
  .join, .rotate 1, .fork, .rotate 10, .join, .rotate 1,
  .fork, .rotate 9, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 8, .join, .rotate 1, .fork, .rotate 8,
  .fork, .rotate 6, .fork, .rotate 5, .join, .rotate 6,
  .fork, .rotate 3, .fork, .fork, .rotate 3, .fork,
  .rotate 1, .fork]
theorem reference394 : evaluate program394 = cfmap selected394 := evaluate_eq _
def table394 : Data 98 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjmlonqp"
  nodes :=
    "\u0015)\u0011\u001c\u0013\u0016\u001b\u001f\u0017N\u0019D\u0014q\u001d\u0018" ++
    "%3!&#\u0010$U'\u0012/=+0- .R1\"9[5:7*8`;,CM?VA4IQEJG>H\\K@\u001ahOF2cS(B_WdY" ++
    "6Lk]X<gaTZoebPli^jpmfn\u001e"
  faces :=
    "\u0012%\u0014)\u0010\u001c\u0018\u0015\u001a\u001f\u0016N\u001e\u0013\u0017q" ++
    "\"/$3 &(#\u0011U,9.=*02-!R6C8[4:<7+`@IBM>VF\u001bHQDJLG?\\P\u0019EhT1'cXAZ_5" ++
    "d^KWkb;SgfYaojO]lniep\u001dm"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered394 : numbered program394 = table394.map := by
  apply table394.eq_of_tables
  decide +kernel
def vertex394 : Fin 98 → Fin 22 := lookup
  ("HGHSHIJIJRJKISIRFEFVFGGVGSDCDUDEEUEVBABTBCCTCUNMNPNALKLQLMMQMPKRKQVUVSAPAOAT" ++
  "PQPOUTUSTOTSQRQOOROSSR")
def representative394 : Fin 22 → Fin 98 := lookupBase 16
  ("54+*! \u0011\u0010\u0015\u0016\u001bD?>YAG\u0019\u00137-#")
def graph394 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table394.map vertex394
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph394.Adj := by unfold graph394; infer_instance
def faces394 : ConfigurationFaceGraph.Presentation table394.map graph394 where
  vertex := vertex394
  representative := representative394
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization394 : Realization (cfmap selected394) table394 0 :=
  reference394 ▸
    ({
      numbering := (index program394).symm
      map_eq := numbered394
      point_eq := by decide +kernel } : Realization (evaluate program394) table394 0)
def ring394 : List (Fin 98) := [5, 0, 21, 16, 31, 26, 41, 36, 51, 46, 57, 52, 11, 6]
def boundary394 : List (Fin 22) := [9, 10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8]
theorem cpring394 : table394.map.cpring 0 = ring394 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace394 (et : List Color) :
    (cfmap selected394).map.RingTrace (cfring selected394).reverse et ↔
      KempeBoundarySplit.GraphTrace graph394 boundary394.reverse et := by
  rw [cfring, List.reverse_reverse, realization394.forwardRingTrace,
    cpring394, faces394.ringTrace_iff]
  rfl
def darts394 : List (Fin 98) := [42, 75, 87]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration394 : (ctrenum selected394.prog).map realization394.numbering =
    numberedKernelEdges program394 :=
  Realization.map_numbering_of_heq (n := 98) (t := table394) (p := 0)
    {
      numbering := (index program394).symm
      map_eq := numbered394
      point_eq := by decide +kernel } reference394 (kernelEdges_heq program394)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract394 : (cfcontract selected394).map realization394.numbering =
    darts394 := by
  unfold cfcontract
  erw [← listMask_map, enumeration394]
  decide +kernel
theorem contractTrace394 (et : List Color) :
    (cfmap selected394).map.CcRingTrace (cfcontract selected394)
      (cfring selected394).reverse et ↔
      ∃ k : faces394.ContractAssignment darts394,
        et = trace (boundary394.reverse.map k.val) := by
  rw [realization394.ccRingTrace, contract394, cfring, List.reverse_reverse,
    realization394.ring, cpring394, faces394.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid394 : (cfmap selected394).map.ValidContract
    (cfring selected394) (cfcontract selected394) := by
  have hs : (contractCtree selected394).isSome = true := by decide +kernel
  cases hc : contractCtree selected394 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected413 : Config := { cf413 with contract := [25] }
def program413 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 6,
  .join, .rotate 7, .join, .rotate 1, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 3, .join, .rotate 9,
  .fork, .rotate 3, .join, .rotate 8, .fork, .rotate 3,
  .fork, .rotate 1, .fork, .rotate 1, .fork, .rotate 2,
  .fork, .rotate 1, .fork, .rotate 1, .fork]
theorem reference413 : evaluate program413 = cfmap selected413 := evaluate_eq _
def table413 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015K\u0011\u001c\u0013\u0016\u001b\u001f\u0017&\u0019+\u0014P\u001d\u0018" ++
    "%;!B#<\u001aS',)1*W-2/70[385 6\\9\"AE=L?F$_C>\u0010OGgI\u0012@cMH\u001eTQ(RX" ++
    "U.ViY4:`]D^daNbheJfZ"
  faces :=
    "\u0012F\u0014K\u0010\u001c\u0018\u0015\u001a\u001f\u0016&\u001e\u0013\u0017P" ++
    "\"7$; B(\u0019*S\u001b,.)0W+24/6[18:5!\\>%@E<LD#=_HAJO\u0011gN?GcR\u001d'TVQ" ++
    "-XZU3i^9C`b]MdfaIhYe"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered413 : numbered program413 = table413.map := by
  apply table413.eq_of_tables
  decide +kernel
def vertex413 : Fin 90 → Fin 20 := lookup
  ("FGFQFEDEDTDCEQETKLKNKJCTCSCBBSBRBAARAMALLMLNIJIOIHJNJOGHGPGQHOHPTQTSSQSRRQRM" ++
  "NMNOOMOPPMPQQM")
def representative413 : Fin 20 → Fin 90 := lookupBase 16
  ("1+\u001b\u0016\u0015\u0010\u0011A<% !5#?I\u0013/)\u0019")
def graph413 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table413.map vertex413
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph413.Adj := by unfold graph413; infer_instance
def faces413 : ConfigurationFaceGraph.Presentation table413.map graph413 where
  vertex := vertex413
  representative := representative413
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization413 : Realization (cfmap selected413) table413 0 :=
  reference413 ▸
    ({
      numbering := (index program413).symm
      map_eq := numbered413
      point_eq := by decide +kernel } : Realization (evaluate program413) table413 0)
def ring413 : List (Fin 90) := [5, 0, 54, 49, 44, 21, 16, 39, 33, 27, 11, 6]
def boundary413 : List (Fin 20) := [3, 2, 1, 0, 11, 10, 9, 8, 7, 6, 5, 4]
theorem cpring413 : table413.map.cpring 0 = ring413 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace413 (et : List Color) :
    (cfmap selected413).map.RingTrace (cfring selected413).reverse et ↔
      KempeBoundarySplit.GraphTrace graph413 boundary413.reverse et := by
  rw [cfring, List.reverse_reverse, realization413.forwardRingTrace,
    cpring413, faces413.ringTrace_iff]
  rfl
def darts413 : List (Fin 90) := [87]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration413 : (ctrenum selected413.prog).map realization413.numbering =
    numberedKernelEdges program413 :=
  Realization.map_numbering_of_heq (n := 90) (t := table413) (p := 0)
    {
      numbering := (index program413).symm
      map_eq := numbered413
      point_eq := by decide +kernel } reference413 (kernelEdges_heq program413)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract413 : (cfcontract selected413).map realization413.numbering =
    darts413 := by
  unfold cfcontract
  erw [← listMask_map, enumeration413]
  decide +kernel
theorem contractTrace413 (et : List Color) :
    (cfmap selected413).map.CcRingTrace (cfcontract selected413)
      (cfring selected413).reverse et ↔
      ∃ k : faces413.ContractAssignment darts413,
        et = trace (boundary413.reverse.map k.val) := by
  rw [realization413.ccRingTrace, contract413, cfring, List.reverse_reverse,
    realization413.ring, cpring413, faces413.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid413 : (cfmap selected413).map.ValidContract
    (cfring selected413) (cfcontract selected413) := by
  have hs : (contractCtree selected413).isSome = true := by decide +kernel
  cases hc : contractCtree selected413 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected420 : Config := { cf420 with contract := [8, 9, 29, 31] }
def program420 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 7,
  .join, .rotate 2, .join, .rotate 9, .fork, .rotate 6,
  .join, .rotate 2, .join, .rotate 8, .fork, .rotate 6,
  .fork, .fork, .rotate 4, .fork, .fork, .fork,
  .rotate 2, .fork]
theorem reference420 : evaluate program420 = cfmap selected420 := evaluate_eq _
def table420 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015\u001f\u0011@\u0013E\u001b+\u0017\u001c\u0019\u0010\u001aS\u001d\u0012" ++
    "%;!,#&\u0016/'P)\u0018$T-(5K1<36 ?7d9\"4[=8\u0014`ALCF0OGXI2D\\MH*WQ\u001e.g" ++
    "URJ_Y>Nc]ZBia^:heVfb"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010@\u0018&\u001a+\u0016\u001c\u001e\u0019\u0011S" ++
    "\"6$; ,(%*/\u0017P.#'T2F4K0<85:?!d>37[B\u0013D`\u0015LHEJO1XNCG\\R)\u001dWV-" ++
    "QgZI=_^MYcbA]if9Uhae"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered420 : numbered program420 = table420.map := by
  apply table420.eq_of_tables
  decide +kernel
def vertex420 : Fin 90 → Fin 20 := lookup
  ("GFGQGHEDETEFFTFQBABRBCDCDSDTCRCSKJKNKLALAMARLNLMHQHPHIJIJOJNIPIOTSTQSRSQNONM" ++
  "OPOMPQPMRMRQQM")
def representative420 : Fin 20 → Fin 90 := lookupBase 16
  ("! %\u0017\u0016\u0011\u0010\u0015E10593IC\u0013#)\u0019")
def graph420 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table420.map vertex420
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph420.Adj := by unfold graph420; infer_instance
def faces420 : ConfigurationFaceGraph.Presentation table420.map graph420 where
  vertex := vertex420
  representative := representative420
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization420 : Realization (cfmap selected420) table420 0 :=
  reference420 ▸
    ({
      numbering := (index program420).symm
      map_eq := numbered420
      point_eq := by decide +kernel } : Realization (evaluate program420) table420 0)
def ring420 : List (Fin 90) := [5, 0, 11, 6, 22, 21, 16, 38, 37, 32, 54, 53]
def boundary420 : List (Fin 20) := [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7]
theorem cpring420 : table420.map.cpring 0 = ring420 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace420 (et : List Color) :
    (cfmap selected420).map.RingTrace (cfring selected420).reverse et ↔
      KempeBoundarySplit.GraphTrace graph420 boundary420.reverse et := by
  rw [cfring, List.reverse_reverse, realization420.forwardRingTrace,
    cpring420, faces420.ringTrace_iff]
  rfl
def darts420 : List (Fin 90) := [28, 43, 87, 83]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration420 : (ctrenum selected420.prog).map realization420.numbering =
    numberedKernelEdges program420 :=
  Realization.map_numbering_of_heq (n := 90) (t := table420) (p := 0)
    {
      numbering := (index program420).symm
      map_eq := numbered420
      point_eq := by decide +kernel } reference420 (kernelEdges_heq program420)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract420 : (cfcontract selected420).map realization420.numbering =
    darts420 := by
  unfold cfcontract
  erw [← listMask_map, enumeration420]
  decide +kernel
theorem contractTrace420 (et : List Color) :
    (cfmap selected420).map.CcRingTrace (cfcontract selected420)
      (cfring selected420).reverse et ↔
      ∃ k : faces420.ContractAssignment darts420,
        et = trace (boundary420.reverse.map k.val) := by
  rw [realization420.ccRingTrace, contract420, cfring, List.reverse_reverse,
    realization420.ring, cpring420, faces420.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid420 : (cfmap selected420).map.ValidContract
    (cfring selected420) (cfcontract selected420) := by
  have hs : (contractCtree selected420).isSome = true := by decide +kernel
  cases hc : contractCtree selected420 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected447 : Config := { cf447 with contract := [8, 9, 30, 32] }
def program447 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 8,
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 1,
  .fork, .rotate 6, .fork, .fork, .rotate 4, .fork,
  .fork, .fork, .rotate 2, .fork]
theorem reference447 : evaluate program447 = cfmap selected447 := evaluate_eq _
def table447 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u0015\u001f\u0011J\u0013O\u001b+\u0017\u001c\u0019\u0010\u001aW\u001d\u0012" ++
    "%;!,#&\u0016/'T)\u0018$X-(5I1<36 ?7h9\"4_=8ESAFC0D\\G2\u0014dKPM@N`QB*[U" ++
    "\u001e.kYVHc]>Rga^Lmeb:liZjf"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010J\u0018&\u001a+\u0016\u001c\u001e\u0019\u0011W" ++
    "\"6$; ,(%*/\u0017T.#'X2E4I0<85:?!h>37_BODS@FHC1\\L\u0013Nd\u0015PRMA`V)" ++
    "\u001d[Z-Uk^G=cbQ]gfKamj9Ylei"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered447 : numbered program447 = table447.map := by
  apply table447.eq_of_tables
  decide +kernel
def vertex447 : Fin 94 → Fin 21 := lookup
  ("GFGRGHEDEUEFFUFRBABSBCDCDTDUCSCTLKLOLMAMANASMOMNJIJPJKKPKOHRHQHIIQIPUTURTSTR" ++
  "OPONPQPNQRQNSNSRRN")
def representative447 : Fin 21 → Fin 94 := lookupBase 16
  ("! %\u0017\u0016\u0011\u0010\u0015A@10593CM\u0013#)\u0019")
def graph447 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table447.map vertex447
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph447.Adj := by unfold graph447; infer_instance
def faces447 : ConfigurationFaceGraph.Presentation table447.map graph447 where
  vertex := vertex447
  representative := representative447
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization447 : Realization (cfmap selected447) table447 0 :=
  reference447 ▸
    ({
      numbering := (index program447).symm
      map_eq := numbered447
      point_eq := by decide +kernel } : Realization (evaluate program447) table447 0)
def ring447 : List (Fin 94) := [5, 0, 11, 6, 22, 21, 16, 38, 37, 32, 53, 48, 63]
def boundary447 : List (Fin 21) := [8, 9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7]
theorem cpring447 : table447.map.cpring 0 = ring447 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace447 (et : List Color) :
    (cfmap selected447).map.RingTrace (cfring selected447).reverse et ↔
      KempeBoundarySplit.GraphTrace graph447 boundary447.reverse et := by
  rw [cfring, List.reverse_reverse, realization447.forwardRingTrace,
    cpring447, faces447.ringTrace_iff]
  rfl
def darts447 : List (Fin 94) := [28, 43, 91, 87]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration447 : (ctrenum selected447.prog).map realization447.numbering =
    numberedKernelEdges program447 :=
  Realization.map_numbering_of_heq (n := 94) (t := table447) (p := 0)
    {
      numbering := (index program447).symm
      map_eq := numbered447
      point_eq := by decide +kernel } reference447 (kernelEdges_heq program447)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract447 : (cfcontract selected447).map realization447.numbering =
    darts447 := by
  unfold cfcontract
  erw [← listMask_map, enumeration447]
  decide +kernel
theorem contractTrace447 (et : List Color) :
    (cfmap selected447).map.CcRingTrace (cfcontract selected447)
      (cfring selected447).reverse et ↔
      ∃ k : faces447.ContractAssignment darts447,
        et = trace (boundary447.reverse.map k.val) := by
  rw [realization447.ccRingTrace, contract447, cfring, List.reverse_reverse,
    realization447.ring, cpring447, faces447.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid447 : (cfmap selected447).map.ValidContract
    (cfring selected447) (cfcontract selected447) := by
  have hs : (contractCtree selected447).isSome = true := by decide +kernel
  cases hc : contractCtree selected447 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected556 : Config := { cf556 with contract := [16] }
def program556 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 3, .join, .rotate 10, .join, .rotate 10,
  .fork, .rotate 8, .join, .rotate 1, .fork, .rotate 6,
  .join, .rotate 2, .join, .rotate 8, .fork, .rotate 6,
  .fork, .fork, .fork, .rotate 4, .fork, .fork,
  .fork]
theorem reference556 : evaluate program556 = cfmap selected556 := evaluate_eq _
def table556 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015\u001f\u0011@\u0013E\u001b+\u0017\u001c\u0019\u0010\u001aS\u001d\u0012" ++
    "%?!2#,\u00161'P)\u0018&5-T/($X3.;K7<9 :_=\"\u0014dALCF6OG\\I8D`MH*WQ\u001e0[" ++
    "UR4iYVJc]>Nga^BhebfZ"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010@\u0018&\u001a+\u0016\u001c\u001e\u0019\u0011S" ++
    "\";$? 2(,*1\u0017P.%05'T4#-X8F:K6<>9!_B\u0013Dd\u0015LHEJO7\\NCG`R)\u001dWV/" ++
    "Q[Z3Ui^I=cbM]gfAahYe"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered556 : numbered program556 = table556.map := by
  apply table556.eq_of_tables
  decide +kernel
def vertex556 : Fin 90 → Fin 20 := lookup
  ("FEFQFGDCDTDEETEQLKLMLACBCSCTBABRBSAMARJIJNJKKNKMGQGPGHIHIOINHPHOTSTQSRSQRMRQ" ++
  "NONMOPOMPQPMMQ")
def representative556 : Fin 20 → Fin 90 := lookupBase 16
  ("%'\u0017\u0016\u0011\u0010\u0015E76! #9IC\u0013/)\u0019")
def graph556 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table556.map vertex556
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph556.Adj := by unfold graph556; infer_instance
def faces556 : ConfigurationFaceGraph.Presentation table556.map graph556 where
  vertex := vertex556
  representative := representative556
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization556 : Realization (cfmap selected556) table556 0 :=
  reference556 ▸
    ({
      numbering := (index program556).symm
      map_eq := numbered556
      point_eq := by decide +kernel } : Realization (evaluate program556) table556 0)
def ring556 : List (Fin 90) := [5, 0, 11, 6, 22, 28, 21, 16, 43, 38, 54, 53]
def boundary556 : List (Fin 20) := [7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6]
theorem cpring556 : table556.map.cpring 0 = ring556 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace556 (et : List Color) :
    (cfmap selected556).map.RingTrace (cfring selected556).reverse et ↔
      KempeBoundarySplit.GraphTrace graph556 boundary556.reverse et := by
  rw [cfring, List.reverse_reverse, realization556.forwardRingTrace,
    cpring556, faces556.ringTrace_iff]
  rfl
def darts556 : List (Fin 90) := [72]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration556 : (ctrenum selected556.prog).map realization556.numbering =
    numberedKernelEdges program556 :=
  Realization.map_numbering_of_heq (n := 90) (t := table556) (p := 0)
    {
      numbering := (index program556).symm
      map_eq := numbered556
      point_eq := by decide +kernel } reference556 (kernelEdges_heq program556)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract556 : (cfcontract selected556).map realization556.numbering =
    darts556 := by
  unfold cfcontract
  erw [← listMask_map, enumeration556]
  decide +kernel
theorem contractTrace556 (et : List Color) :
    (cfmap selected556).map.CcRingTrace (cfcontract selected556)
      (cfring selected556).reverse et ↔
      ∃ k : faces556.ContractAssignment darts556,
        et = trace (boundary556.reverse.map k.val) := by
  rw [realization556.ccRingTrace, contract556, cfring, List.reverse_reverse,
    realization556.ring, cpring556, faces556.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid556 : (cfmap selected556).map.ValidContract
    (cfring selected556) (cfcontract selected556) := by
  have hs : (contractCtree selected556).isSome = true := by decide +kernel
  cases hc : contractCtree selected556 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected558 : Config := { cf558 with contract := [27] }
def program558 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 3, .join, .rotate 11, .join, .rotate 11,
  .fork, .rotate 9, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 1,
  .fork, .rotate 6, .fork, .fork, .fork, .rotate 4,
  .fork, .fork, .fork]
theorem reference558 : evaluate program558 = cfmap selected558 := evaluate_eq _
def table558 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u0015\u001f\u0011J\u0013O\u001b+\u0017\u001c\u0019\u0010\u001aW\u001d\u0012" ++
    "%?!2#,\u00161'T)\u0018&5-X/($\\3.;I7<9 :c=\"ESAFC6D`G8\u0014hKPM@NdQB*[U" ++
    "\u001e0_YV4m]ZHga>RkebLlifj^"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010J\u0018&\u001a+\u0016\u001c\u001e\u0019\u0011W" ++
    "\";$? 2(,*1\u0017T.%05'X4#-\\8E:I6<>9!cBODS@FHC7`L\u0013Nh\u0015PRMAdV)" ++
    "\u001d[Z/U_^3YmbG=gfQakjKel]i"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered558 : numbered program558 = table558.map := by
  apply table558.eq_of_tables
  decide +kernel
def vertex558 : Fin 94 → Fin 21 := lookup
  ("MLMNMAKJKOKLLOLNGFGRGHJIJPJOIHIQIPHRHQEDEUEFFUFRCBCTCDDTDUANASABBSBTOPONPQPN" ++
  "QRQNUTURTSTRSNSRRN")
def representative558 : Fin 21 → Fin 94 := lookupBase 16
  ("\u0015A@76! %'\u0017\u0016\u0011\u0010\u0013\u0019)/#MC9")
def graph558 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table558.map vertex558
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph558.Adj := by unfold graph558; infer_instance
def faces558 : ConfigurationFaceGraph.Presentation table558.map graph558 where
  vertex := vertex558
  representative := representative558
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization558 : Realization (cfmap selected558) table558 0 :=
  reference558 ▸
    ({
      numbering := (index program558).symm
      map_eq := numbered558
      point_eq := by decide +kernel } : Realization (evaluate program558) table558 0)
def ring558 : List (Fin 94) := [5, 0, 11, 6, 22, 28, 21, 16, 43, 38, 53, 48, 63]
def boundary558 : List (Fin 21) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0]
theorem cpring558 : table558.map.cpring 0 = ring558 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace558 (et : List Color) :
    (cfmap selected558).map.RingTrace (cfring selected558).reverse et ↔
      KempeBoundarySplit.GraphTrace graph558 boundary558.reverse et := by
  rw [cfring, List.reverse_reverse, realization558.forwardRingTrace,
    cpring558, faces558.ringTrace_iff]
  rfl
def darts558 : List (Fin 94) := [88]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration558 : (ctrenum selected558.prog).map realization558.numbering =
    numberedKernelEdges program558 :=
  Realization.map_numbering_of_heq (n := 94) (t := table558) (p := 0)
    {
      numbering := (index program558).symm
      map_eq := numbered558
      point_eq := by decide +kernel } reference558 (kernelEdges_heq program558)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract558 : (cfcontract selected558).map realization558.numbering =
    darts558 := by
  unfold cfcontract
  erw [← listMask_map, enumeration558]
  decide +kernel
theorem contractTrace558 (et : List Color) :
    (cfmap selected558).map.CcRingTrace (cfcontract selected558)
      (cfring selected558).reverse et ↔
      ∃ k : faces558.ContractAssignment darts558,
        et = trace (boundary558.reverse.map k.val) := by
  rw [realization558.ccRingTrace, contract558, cfring, List.reverse_reverse,
    realization558.ring, cpring558, faces558.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid558 : (cfmap selected558).map.ValidContract
    (cfring selected558) (cfcontract selected558) := by
  have hs : (contractCtree selected558).isSome = true := by decide +kernel
  cases hc : contractCtree selected558 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.R101DegreeInputs
