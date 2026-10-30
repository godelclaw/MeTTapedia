import MettapediaFourColor.ConfigurationContract
import MettapediaFourColor.ExecutableContract
import MettapediaFourColor.BoundaryTriangleContractRepair
import FourColor.Configurations

/-!
# Native geometry for boundary-triangle repair extensions

Complete permutation tables, ring orders and selected edges are checked
against the reference constructors. The tables contain geometry only.
Alternative lower contracts retain all selected parent edges.

The reference mathematics is due to Robertson, Sanders, Seymour and
Thomas, Gonthier and Werner, and Chris Emery.
-/

namespace FourColor.TriangleChainAInputs

open ExecutableConfiguration ConfigurationTable
set_option maxRecDepth 32768


def selected029 : Config := { cf029 with contract := [4, 5, 21, 25] }
def program029 : List Step := [
  .join, .rotate 8, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 1, .fork, .rotate 5, .join, .rotate 1,
  .join, .rotate 6, .join, .rotate 1, .fork, .rotate 6,
  .join, .rotate 1, .fork, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 1, .fork, .rotate 2, .fork]
theorem reference029 : evaluate program029 = cfmap selected029 := evaluate_eq _
def table029 : Data 76 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJ"
  nodes := "\u0005\u000f\u00010\u0003&\u000b\u0019\u0007\u000c\t\u0000\nF\r\u0002\u0015A" ++
    "\u0011\u0016\u0013\u0006\u0014E\u0017\u0008\u001f+\u001b \u001d%\u001e/!=#\u0010" ++
    "\u001a5',)\u001c*9-\"\u0004I163(4:7.8>;$<B?\u0012@KC\u0018\u000eJG2HD"
  faces := "\u0002\u000b\u0004\u000f\u00000\u0008\u0015\n\u0019\u0006\u000c\u000e\t\u0001F" ++
    "\u0012%\u0014A\u0010\u0016\u0018\u0013\u0007E\u001c&\u001e+\u001a \"\u001d$/\u001f=(" ++
    "\u0005*5\u001b,.)!92\u00034I'683-:<7#>@;\u0011BD?\u0017KH\r1JCG"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered029 : numbered program029 = table029.map := by
  apply table029.eq_of_tables
  decide +kernel
def vertex029 : Fin 76 → Fin 17 := lookup ("BCBLBADEDMDCCMCLFGFNFEENEMIJIQIHHQHOHGJAJPJQQPQOAL" ++
    "AKAPPKPOOKOGGKGNNKNMLMLKKM")
def representative029 : Fin 17 → Fin 76 := lookupBase 0 ("\u0005\u0000\u0001\u0006\u0007\u0010" ++
    "\u0011\u001f\u001a\u001b3\u0003\t\u0013#)\u001d")
def graph029 : SimpleGraph (Fin 17) :=
  ConfigurationFaceGraph.graph table029.map vertex029
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph029.Adj := by unfold graph029; infer_instance
def faces029 : ConfigurationFaceGraph.Presentation table029.map graph029 where
  vertex := vertex029
  representative := representative029
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization029 : Realization (cfmap selected029) table029 0 :=
  reference029 ▸
    ({
      numbering := (index program029).symm
      map_eq := numbered029
      point_eq := by decide +kernel } : Realization (evaluate program029) table029 0)
def ring029 : List (Fin 76) := [5, 0, 11, 6, 21, 16, 37, 31, 26, 38]
def boundary029 : List (Fin 17) := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring029 : table029.map.cpring 0 = ring029 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace029 (et : List Color) :
    (cfmap selected029).map.RingTrace (cfring selected029).reverse et ↔
      KempeBoundarySplit.GraphTrace graph029 boundary029.reverse et := by
  rw [cfring, List.reverse_reverse, realization029.forwardRingTrace,
    cpring029, faces029.ringTrace_iff]
  rfl
def darts029 : List (Fin 76) := [12, 25, 50, 62]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration029 : (ctrenum selected029.prog).map realization029.numbering =
    numberedKernelEdges program029 :=
  Realization.map_numbering_of_heq (n := 76) (t := table029) (p := 0)
    {
      numbering := (index program029).symm
      map_eq := numbered029
      point_eq := by decide +kernel } reference029 (kernelEdges_heq program029)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract029 : (cfcontract selected029).map realization029.numbering =
    darts029 := by
  unfold cfcontract
  erw [← listMask_map, enumeration029]
  decide +kernel
theorem contractTrace029 (et : List Color) :
    (cfmap selected029).map.CcRingTrace (cfcontract selected029)
      (cfring selected029).reverse et ↔
      ∃ k : faces029.ContractAssignment darts029,
        et = trace (boundary029.reverse.map k.val) := by
  rw [realization029.ccRingTrace, contract029, cfring, List.reverse_reverse,
    realization029.ring, cpring029, faces029.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid029 : (cfmap selected029).map.ValidContract
    (cfring selected029) (cfcontract selected029) := by
  have hs : (contractCtree selected029).isSome = true := by decide +kernel
  cases hc : contractCtree selected029 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected040 : Config := { cf040 with contract := [11, 12, 21, 26] }
def program040 : List Step := [
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 4,
  .join, .rotate 2, .join, .rotate 9, .fork, .rotate 3,
  .join, .rotate 8, .fork, .rotate 5, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 1, .fork, .rotate 2, .fork, .rotate 1,
  .fork]
theorem reference040 : evaluate program040 = cfmap selected040 := evaluate_eq _
def table040 : Data 80 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON"
  nodes := "\u0005E\u0001\u000c\u0003\u0006\u000b\u000f\u0007*\t/\u0004F\r\u0008\u00155\u0011" ++
    "\u001c\u0013\u0016\u001b\u001f\u0017&\u0019 \u00149\u001d\u0018%)!A#\u0000\u001a='\"" ++
    "\nI+0-\u0010.M163\u00124:7\u001e8>;(<B?$@OC\u0002\u000eJG,HNK2LD"
  faces := "\u0002%\u0004E\u0000\u000c\u0008\u0005\n\u000f\u0006*\u000e\u0003\u0007F\u0012/" ++
    "\u00145\u0010\u001c\u0018\u0015\u001a\u001f\u0016&\u001e\u0013\u00179\"\u001b$) A(" ++
    "\u0019!=,\t.I\u000b02-4M\u0011683\u001d:<7'>@;#BD?\u0001OH\r+JLG1NCK"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered040 : numbered program040 = table040.map := by
  apply table040.eq_of_tables
  decide +kernel
def vertex040 : Fin 80 → Fin 18 := lookup ("KAKQKJIJIRIHJQJRFGFOFEDEDNDCEOENBCBMBACNCMHRHPHGGP" ++
    "GLGOOLONNLNMMLMAALAQRQRPPQPLLQ")
def representative040 : Fin 18 → Fin 80 := lookupBase 0 ("\u0001 \u001b\u0016\u0015\u0010" ++
    "\u0011\u000b\u0006\u0005\u00003#\u0019\u0013-\u0003\t")
def graph040 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table040.map vertex040
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph040.Adj := by unfold graph040; infer_instance
def faces040 : ConfigurationFaceGraph.Presentation table040.map graph040 where
  vertex := vertex040
  representative := representative040
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization040 : Realization (cfmap selected040) table040 0 :=
  reference040 ▸
    ({
      numbering := (index program040).symm
      map_eq := numbered040
      point_eq := by decide +kernel } : Realization (evaluate program040) table040 0)
def ring040 : List (Fin 80) := [5, 0, 37, 32, 27, 22, 21, 16, 47, 11, 6]
def boundary040 : List (Fin 18) := [8, 7, 6, 5, 4, 3, 2, 1, 0, 10, 9]
theorem cpring040 : table040.map.cpring 0 = ring040 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace040 (et : List Color) :
    (cfmap selected040).map.RingTrace (cfring selected040).reverse et ↔
      KempeBoundarySplit.GraphTrace graph040 boundary040.reverse et := by
  rw [cfring, List.reverse_reverse, realization040.forwardRingTrace,
    cpring040, faces040.ringTrace_iff]
  rfl
def darts040 : List (Fin 80) := [38, 31, 50, 66]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration040 : (ctrenum selected040.prog).map realization040.numbering =
    numberedKernelEdges program040 :=
  Realization.map_numbering_of_heq (n := 80) (t := table040) (p := 0)
    {
      numbering := (index program040).symm
      map_eq := numbered040
      point_eq := by decide +kernel } reference040 (kernelEdges_heq program040)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract040 : (cfcontract selected040).map realization040.numbering =
    darts040 := by
  unfold cfcontract
  erw [← listMask_map, enumeration040]
  decide +kernel
theorem contractTrace040 (et : List Color) :
    (cfmap selected040).map.CcRingTrace (cfcontract selected040)
      (cfring selected040).reverse et ↔
      ∃ k : faces040.ContractAssignment darts040,
        et = trace (boundary040.reverse.map k.val) := by
  rw [realization040.ccRingTrace, contract040, cfring, List.reverse_reverse,
    realization040.ring, cpring040, faces040.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid040 : (cfmap selected040).map.ValidContract
    (cfring selected040) (cfcontract selected040) := by
  have hs : (contractCtree selected040).isSome = true := by decide +kernel
  cases hc : contractCtree selected040 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected097 : Config := { cf097 with contract := [32] }
def program097 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 3,
  .join, .rotate 10, .fork, .rotate 3, .join, .rotate 9,
  .fork, .rotate 3, .join, .rotate 8, .fork, .rotate 4,
  .join, .rotate 7, .join, .rotate 7, .fork, .fork,
  .rotate 2, .join, .rotate 1, .fork, .rotate 1, .fork,
  .rotate 1, .fork, .fork]
theorem reference097 : evaluate program097 = cfmap selected097 := evaluate_eq _
def table097 : Data 90 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX"
  nodes := "\u00053\u0001\u000c\u0003\u0006\u000b\u000f\u0007\u0016\t\u0010\u0004K\r\u0008" ++
    "\u0015\u0019\u0011 \u0013\u001a\nO\u0017\u0012\u001f#\u001b*\u001d$\u0014S!\u001c)-%" ++
    ":'4\u001e>+&\u00009/G1\u0002.=5B70(A;6,Y?<8TCHE2FLI\u000eJPM\u0018NWQ\"DXURV@"
  faces := "\u0002.\u00043\u0000\u000c\u0008\u0005\n\u000f\u0006\u0016\u000e\u0003\u0007K" ++
    "\u0012\u000b\u0014\u0019\u0010 \u0018\t\u0011O\u001c\u0015\u001e#\u001a*\"\u0013" ++
    "\u001bS&\u001f(-$:,\u001d%>0429\u0001G6)8=/B<'5A@+;YD7FT1HJE\rLNI\u0017PRM!WVCQX?U"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered097 : numbered program097 = table097.map := by
  apply table097.eq_of_tables
  decide +kernel
def vertex097 : Fin 90 → Fin 20 := lookup ("CBCOCDEDEPEFDODPGFGQGHFPFQIHIRIJHQHRKJKTKLJRJTBABN" ++
    "BOALASANLTLSTRTSNSNMNOOMOPPMPQQMQRMSMRRS")
def representative097 : Fin 20 → Fin 90 := lookupBase 0 ("/\u0001\u0000\u0005\u0006\u000b" ++
    "\u0010\u0015\u001a\u001f$)E1\u0003\t\u0013\u001d7'")
def graph097 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table097.map vertex097
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph097.Adj := by unfold graph097; infer_instance
def faces097 : ConfigurationFaceGraph.Presentation table097.map graph097 where
  vertex := vertex097
  representative := representative097
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization097 : Realization (cfmap selected097) table097 0 :=
  reference097 ▸
    ({
      numbering := (index program097).symm
      map_eq := numbered097
      point_eq := by decide +kernel } : Realization (evaluate program097) table097 0)
def ring097 : List (Fin 90) := [5, 0, 46, 52, 41, 36, 31, 26, 21, 16, 11, 6]
def boundary097 : List (Fin 20) := [4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 3]
theorem cpring097 : table097.map.cpring 0 = ring097 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace097 (et : List Color) :
    (cfmap selected097).map.RingTrace (cfring selected097).reverse et ↔
      KempeBoundarySplit.GraphTrace graph097 boundary097.reverse et := by
  rw [cfring, List.reverse_reverse, realization097.forwardRingTrace,
    cpring097, faces097.ringTrace_iff]
  rfl
def darts097 : List (Fin 90) := [87]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration097 : (ctrenum selected097.prog).map realization097.numbering =
    numberedKernelEdges program097 :=
  Realization.map_numbering_of_heq (n := 90) (t := table097) (p := 0)
    {
      numbering := (index program097).symm
      map_eq := numbered097
      point_eq := by decide +kernel } reference097 (kernelEdges_heq program097)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract097 : (cfcontract selected097).map realization097.numbering =
    darts097 := by
  unfold cfcontract
  erw [← listMask_map, enumeration097]
  decide +kernel
theorem contractTrace097 (et : List Color) :
    (cfmap selected097).map.CcRingTrace (cfcontract selected097)
      (cfring selected097).reverse et ↔
      ∃ k : faces097.ContractAssignment darts097,
        et = trace (boundary097.reverse.map k.val) := by
  rw [realization097.ccRingTrace, contract097, cfring, List.reverse_reverse,
    realization097.ring, cpring097, faces097.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid097 : (cfmap selected097).map.ValidContract
    (cfring selected097) (cfcontract selected097) := by
  have hs : (contractCtree selected097).isSome = true := by decide +kernel
  cases hc : contractCtree selected097 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected098 : Config := { cf098 with contract := [32] }
def program098 : List Step := [
  .join, .rotate 3, .join, .rotate 11, .join, .rotate 11,
  .fork, .rotate 9, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 6, .join, .rotate 2,
  .join, .rotate 8, .fork, .rotate 7, .fork, .rotate 1,
  .fork, .rotate 5, .join, .rotate 5, .fork, .fork,
  .fork, .rotate 1, .fork]
theorem reference098 : evaluate program098 = cfmap selected098 := evaluate_eq _
def table098 : Data 90 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX"
  nodes := "\u0005\u001f\u0001\u0012\u0003\u000c\u000b\u0011\u0007:\t*\u0006\u0015\rG\u000f" ++
    "\u0008\u0004B\u0013\u000e\u001b)\u0017\u001c\u0019\u0000\u001aH\u001d\u0002%5!&#" ++
    "\u0016$L'\u0018/=+6-0 91P3\".A72\n>;,<Y?8\u0014KCWE\u0010\u001eOID(SMJ4TQNRXUFV@"
  faces := "\u0002\u001b\u0004\u001f\u0000\u0012\u0008\u000c\n\u0011\u0006:\u000e\u0005\u0010" ++
    "\u0015\u0007G\u0014\u0003\rB\u0018%\u001a)\u0016\u001c\u001e\u0019\u0001H\"0$5 &(#" ++
    "\u0017L,\u000b.=*62/49!P8-1A<\t+>@;7YD\u0013FK\u000fWJ\u001dCON'ISR3MTVQEX?U"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered098 : numbered program098 = table098.map := by
  apply table098.eq_of_tables
  decide +kernel
def vertex098 : Fin 90 → Fin 20 := lookup ("CDCOCBLALSLKABANASBOBNEFEPEDDPDOGHGQGFFQFPJKJTJIHI" ++
    "HRHQITIRKSKTTSTRNONMNSOPOMPQPMQRQMMRMSSR")
def representative098 : Fin 20 → Fin 90 := lookupBase 0 ("\u0007\u0005\u0000\u0001\u0016\u0017" ++
    " !/*\u000b\u0006E\u000f\u0003\u0019#3\t-")
def graph098 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table098.map vertex098
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph098.Adj := by unfold graph098; infer_instance
def faces098 : ConfigurationFaceGraph.Presentation table098.map graph098 where
  vertex := vertex098
  representative := representative098
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization098 : Realization (cfmap selected098) table098 0 :=
  reference098 ▸
    ({
      numbering := (index program098).symm
      map_eq := numbered098
      point_eq := by decide +kernel } : Realization (evaluate program098) table098 0)
def ring098 : List (Fin 90) := [5, 0, 27, 22, 37, 32, 48, 47, 42, 11, 6, 12]
def boundary098 : List (Fin 20) := [0, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]
theorem cpring098 : table098.map.cpring 0 = ring098 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace098 (et : List Color) :
    (cfmap selected098).map.RingTrace (cfring selected098).reverse et ↔
      KempeBoundarySplit.GraphTrace graph098 boundary098.reverse et := by
  rw [cfring, List.reverse_reverse, realization098.forwardRingTrace,
    cpring098, faces098.ringTrace_iff]
  rfl
def darts098 : List (Fin 90) := [84]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration098 : (ctrenum selected098.prog).map realization098.numbering =
    numberedKernelEdges program098 :=
  Realization.map_numbering_of_heq (n := 90) (t := table098) (p := 0)
    {
      numbering := (index program098).symm
      map_eq := numbered098
      point_eq := by decide +kernel } reference098 (kernelEdges_heq program098)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract098 : (cfcontract selected098).map realization098.numbering =
    darts098 := by
  unfold cfcontract
  erw [← listMask_map, enumeration098]
  decide +kernel
theorem contractTrace098 (et : List Color) :
    (cfmap selected098).map.CcRingTrace (cfcontract selected098)
      (cfring selected098).reverse et ↔
      ∃ k : faces098.ContractAssignment darts098,
        et = trace (boundary098.reverse.map k.val) := by
  rw [realization098.ccRingTrace, contract098, cfring, List.reverse_reverse,
    realization098.ring, cpring098, faces098.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid098 : (cfmap selected098).map.ValidContract
    (cfring selected098) (cfcontract selected098) := by
  have hs : (contractCtree selected098).isSome = true := by decide +kernel
  cases hc : contractCtree selected098 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected117 : Config := { cf117 with contract := [14] }
def program117 : List Step := [
  .join, .rotate 8, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 1, .fork, .rotate 6, .join, .rotate 1,
  .fork, .rotate 6, .join, .rotate 6, .join, .rotate 6,
  .fork, .rotate 1, .join, .rotate 1, .fork, .rotate 1,
  .fork, .fork, .rotate 2, .fork]
theorem reference117 : evaluate program117 = cfmap selected117 := evaluate_eq _
def table117 : Data 76 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJ"
  nodes := "\u0005\u000f\u00010\u0003*\u000b\u0019\u0007\u000c\t\u0000\nI\r\u0002\u0015#" ++
    "\u0011\u0016\u0013\u0006\u0014F\u0017\u0008\u001f)\u001b \u001d\u0010\u001eA!\u0012" ++
    "\u001a/%='\u001c$3+9-&\u000441,2B5:7.8>;(<E?\"6KC@\u0018JG\u000eHD"
  faces := "\u0002\u000b\u0004\u000f\u00000\u0008\u0015\n\u0019\u0006\u000c\u000e\t\u0001I" ++
    "\u0012\u001f\u0014#\u0010\u0016\u0018\u0013\u0007F\u001c$\u001e)\u001a \"\u001d" ++
    "\u0011A&*(/\u001b=,\u0005.3%92\u0003+4618B-:<7'>@;!ED5?KH\u0017\rJCG"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered117 : numbered program117 = table117.map := by
  apply table117.eq_of_tables
  decide +kernel
def vertex117 : Fin 76 → Fin 17 := lookup ("JIJPJAHGHQHIIQIPFEFOFGGOGQDCDNDEENEOCBCMCNBABLBMAP" ++
    "ALLPLKLMMKMNNKNOKPKOQOQPPO")
def representative117 : Fin 17 → Fin 76 := lookupBase 0 ("\u0005%\u001b\u001a\u0011\u0010" ++
    "\u0007\u0006\u0001\u00007-'\u001d\u0013\u0003\t")
def graph117 : SimpleGraph (Fin 17) :=
  ConfigurationFaceGraph.graph table117.map vertex117
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph117.Adj := by unfold graph117; infer_instance
def faces117 : ConfigurationFaceGraph.Presentation table117.map graph117 where
  vertex := vertex117
  representative := representative117
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization117 : Realization (cfmap selected117) table117 0 :=
  reference117 ▸
    ({
      numbering := (index program117).symm
      map_eq := numbered117
      point_eq := by decide +kernel } : Realization (evaluate program117) table117 0)
def ring117 : List (Fin 76) := [5, 0, 11, 6, 21, 16, 31, 26, 36, 42]
def boundary117 : List (Fin 17) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 0]
theorem cpring117 : table117.map.cpring 0 = ring117 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace117 (et : List Color) :
    (cfmap selected117).map.RingTrace (cfring selected117).reverse et ↔
      KempeBoundarySplit.GraphTrace graph117 boundary117.reverse et := by
  rw [cfring, List.reverse_reverse, realization117.forwardRingTrace,
    cpring117, faces117.ringTrace_iff]
  rfl
def darts117 : List (Fin 76) := [65]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration117 : (ctrenum selected117.prog).map realization117.numbering =
    numberedKernelEdges program117 :=
  Realization.map_numbering_of_heq (n := 76) (t := table117) (p := 0)
    {
      numbering := (index program117).symm
      map_eq := numbered117
      point_eq := by decide +kernel } reference117 (kernelEdges_heq program117)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract117 : (cfcontract selected117).map realization117.numbering =
    darts117 := by
  unfold cfcontract
  erw [← listMask_map, enumeration117]
  decide +kernel
theorem contractTrace117 (et : List Color) :
    (cfmap selected117).map.CcRingTrace (cfcontract selected117)
      (cfring selected117).reverse et ↔
      ∃ k : faces117.ContractAssignment darts117,
        et = trace (boundary117.reverse.map k.val) := by
  rw [realization117.ccRingTrace, contract117, cfring, List.reverse_reverse,
    realization117.ring, cpring117, faces117.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid117 : (cfmap selected117).map.ValidContract
    (cfring selected117) (cfcontract selected117) := by
  have hs : (contractCtree selected117).isSome = true := by decide +kernel
  cases hc : contractCtree selected117 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected135 : Config := { cf135 with contract := [13] }
def program135 : List Step := [
  .join, .rotate 8, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 3, .join, .rotate 9, .fork, .rotate 3,
  .join, .rotate 8, .fork, .rotate 3, .join, .rotate 7,
  .fork, .rotate 2, .fork, .rotate 2, .join, .rotate 1,
  .fork, .rotate 4, .fork, .rotate 1, .fork, .rotate 2,
  .fork]
theorem reference135 : evaluate program135 = cfmap selected135 := evaluate_eq _
def table135 : Data 80 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON"
  nodes := "\u0005\u0015\u0001\u001c\u0003\u0016\u000b7\u0007\u000c\t\u0011\n8\r\u0012\u000f" ++
    "\u0000\u0010=\u0013\u0002\u001b\u001f\u0017&\u0019 \u0004A\u001d\u0018%)!0#*\u001aJ'" ++
    "\"/3+4-\u0006$M1,.B5\u0008\u000eE9>;\u0014<I?\u001e6FC:DOG@(NK2LH"
  faces := "\u0002\u0011\u0004\u0015\u0000\u001c\u0008/\n7\u0006\u000c\u000e\t\u00108\u000b" ++
    "\u0012\u0014\u000f\u0001=\u0018\u0005\u001a\u001f\u0016&\u001e\u0003\u0017A\"\u001b$" ++
    ") 0(\u0019!J,%.3*42#+M6-\u0007B:\r<E\u0013>@;\u001dID59FHC?OL'1NGK"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered135 : numbered program135 = table135.map := by
  apply table135.eq_of_tables
  decide +kernel
def vertex135 : Fin 80 → Fin 18 := lookup ("CBCNCDKJKQKAAQAMABBMBNEDEOEFDNDOGFGRGHFOFRIHIPIJHR" ++
    "HPJPJQMQMLMNNLNOQPQLLPLORORPPO")
def representative135 : Fin 18 → Fin 80 := lookupBase 0 ("\u000b\u0001\u0000\u0005\u0016\u001b" ++
    " %*\u0007\u0006;\u000f\u0003\u0019-\t#")
def graph135 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table135.map vertex135
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph135.Adj := by unfold graph135; infer_instance
def faces135 : ConfigurationFaceGraph.Presentation table135.map graph135 where
  vertex := vertex135
  representative := representative135
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization135 : Realization (cfmap selected135) table135 0 :=
  reference135 ▸
    ({
      numbering := (index program135).symm
      map_eq := numbered135
      point_eq := by decide +kernel } : Realization (evaluate program135) table135 0)
def ring135 : List (Fin 80) := [5, 0, 17, 11, 6, 47, 42, 37, 32, 27, 22]
def boundary135 : List (Fin 18) := [4, 5, 6, 7, 8, 9, 10, 0, 1, 2, 3]
theorem cpring135 : table135.map.cpring 0 = ring135 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace135 (et : List Color) :
    (cfmap selected135).map.RingTrace (cfring selected135).reverse et ↔
      KempeBoundarySplit.GraphTrace graph135 boundary135.reverse et := by
  rw [cfring, List.reverse_reverse, realization135.forwardRingTrace,
    cpring135, faces135.ringTrace_iff]
  rfl
def darts135 : List (Fin 80) := [65]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration135 : (ctrenum selected135.prog).map realization135.numbering =
    numberedKernelEdges program135 :=
  Realization.map_numbering_of_heq (n := 80) (t := table135) (p := 0)
    {
      numbering := (index program135).symm
      map_eq := numbered135
      point_eq := by decide +kernel } reference135 (kernelEdges_heq program135)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract135 : (cfcontract selected135).map realization135.numbering =
    darts135 := by
  unfold cfcontract
  erw [← listMask_map, enumeration135]
  decide +kernel
theorem contractTrace135 (et : List Color) :
    (cfmap selected135).map.CcRingTrace (cfcontract selected135)
      (cfring selected135).reverse et ↔
      ∃ k : faces135.ContractAssignment darts135,
        et = trace (boundary135.reverse.map k.val) := by
  rw [realization135.ccRingTrace, contract135, cfring, List.reverse_reverse,
    realization135.ring, cpring135, faces135.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid135 : (cfmap selected135).map.ValidContract
    (cfring selected135) (cfcontract selected135) := by
  have hs : (contractCtree selected135).isSome = true := by decide +kernel
  cases hc : contractCtree selected135 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected179 : Config := { cf179 with contract := [32] }
def program179 : List Step := [
  .join, .rotate 4, .join, .rotate 11, .join, .rotate 11,
  .join, .rotate 11, .fork, .rotate 9, .join, .rotate 1,
  .fork, .rotate 8, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 1, .fork, .rotate 7, .fork, .rotate 6,
  .join, .rotate 6, .fork, .rotate 3, .fork, .rotate 3,
  .fork, .fork, .rotate 1, .fork]
theorem reference179 : evaluate program179 = cfmap selected179 := evaluate_eq _
def table179 : Data 90 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX"
  nodes := "\u0005%\u0001\u0018\u0003\u0012\u000b\u0011\u0007:\t0\u0006\u0017\rC\u000f\u0008" ++
    "\u000c\u001b\u0013>\u0015\u000e\u0004D\u0019\u0014!/\u001d\"\u001f\u0000 L#\u0002+9'" ++
    ",)\u001c*P-\u001e5=163&4K7(\nH;2\u0016G?WA\u0010\u001aOE@<YI8$SMF.TQNRXUBVJ"
  faces := "\u0002!\u0004%\u0000\u0018\u0008\u000c\n\u0011\u0006:\u000e\u0012\u0010\u0017" ++
    "\u0007C\u0014\u0005\u0016\u001b\r>\u001a\u0003\u0013D\u001e+ /\u001c\"$\u001f\u0001L" ++
    "(5*9&,.)\u001dP2\u000b4=0683'K<\t1H@\u0015BG\u000fWF\u0019?OJ;7YN#ESR-MTVQAXIU"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered179 : numbered program179 = table179.map := by
  apply table179.eq_of_tables
  decide +kernel
def vertex179 : Fin 90 → Fin 20 := lookup ("DEDPDCLALSLKABANASBCBOBNCPCOFGFQFEEQEPHIHRHGGRGQJK" ++
    "JTJIITIRKSKTNONMNSOPOMTSTRPQPMQRQMMRMSSR")
def representative179 : Fin 20 → Fin 90 := lookupBase 0 ("\u0007\r\u0005\u0000\u0001\u001c" ++
    "\u001d&'0\u000b\u0006A\u000f\u0015\u0003\u001f)\t3")
def graph179 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table179.map vertex179
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph179.Adj := by unfold graph179; infer_instance
def faces179 : ConfigurationFaceGraph.Presentation table179.map graph179 where
  vertex := vertex179
  representative := representative179
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization179 : Realization (cfmap selected179) table179 0 :=
  reference179 ▸
    ({
      numbering := (index program179).symm
      map_eq := numbered179
      point_eq := by decide +kernel } : Realization (evaluate program179) table179 0)
def ring179 : List (Fin 90) := [5, 0, 33, 28, 43, 38, 53, 48, 11, 6, 12, 18]
def boundary179 : List (Fin 20) := [1, 0, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2]
theorem cpring179 : table179.map.cpring 0 = ring179 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace179 (et : List Color) :
    (cfmap selected179).map.RingTrace (cfring selected179).reverse et ↔
      KempeBoundarySplit.GraphTrace graph179 boundary179.reverse et := by
  rw [cfring, List.reverse_reverse, realization179.forwardRingTrace,
    cpring179, faces179.ringTrace_iff]
  rfl
def darts179 : List (Fin 90) := [84]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration179 : (ctrenum selected179.prog).map realization179.numbering =
    numberedKernelEdges program179 :=
  Realization.map_numbering_of_heq (n := 90) (t := table179) (p := 0)
    {
      numbering := (index program179).symm
      map_eq := numbered179
      point_eq := by decide +kernel } reference179 (kernelEdges_heq program179)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract179 : (cfcontract selected179).map realization179.numbering =
    darts179 := by
  unfold cfcontract
  erw [← listMask_map, enumeration179]
  decide +kernel
theorem contractTrace179 (et : List Color) :
    (cfmap selected179).map.CcRingTrace (cfcontract selected179)
      (cfring selected179).reverse et ↔
      ∃ k : faces179.ContractAssignment darts179,
        et = trace (boundary179.reverse.map k.val) := by
  rw [realization179.ccRingTrace, contract179, cfring, List.reverse_reverse,
    realization179.ring, cpring179, faces179.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid179 : (cfmap selected179).map.ValidContract
    (cfring selected179) (cfcontract selected179) := by
  have hs : (contractCtree selected179).isSome = true := by decide +kernel
  cases hc : contractCtree selected179 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected218 : Config := { cf218 with contract := [33] }
def program218 : List Step := [
  .join, .rotate 3, .join, .rotate 12, .join, .rotate 12,
  .fork, .rotate 10, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 1,
  .fork, .rotate 7, .join, .rotate 1, .fork, .rotate 7,
  .fork, .rotate 1, .fork, .rotate 5, .join, .rotate 5,
  .fork, .fork, .fork, .rotate 1, .fork]
theorem reference218 : evaluate program218 = cfmap selected218 := evaluate_eq _
def table218 : Data 94 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\"
  nodes := "\u0005\u001f\u0001\u0012\u0003\u000c\u000b\u0011\u0007>\t4\u0006\u0015\rK\u000f" ++
    "\u0008\u0004F\u0013\u000e\u001b)\u0017\u001c\u0019\u0000\u001aL\u001d\u0002%3!&#" ++
    "\u0016$P'\u0018/=+0- .T1\"9A5:7*8E;,\nB?6@]C<\u0014OG[I\u0010\u001eSMH(WQN2XURV\\YJZ" ++
    "D"
  faces := "\u0002\u001b\u0004\u001f\u0000\u0012\u0008\u000c\n\u0011\u0006>\u000e\u0005\u0010" ++
    "\u0015\u0007K\u0014\u0003\rF\u0018%\u001a)\u0016\u001c\u001e\u0019\u0001L\"/$3 &(#" ++
    "\u0017P,9.=*02-!T6\u000b8A4:<7+E@\t5BD?;]H\u0013JO\u000f[N\u001dGSR'MWV1QXZUI\\CY"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered218 : numbered program218 = table218.map := by
  apply table218.eq_of_tables
  decide +kernel
def vertex218 : Fin 94 → Fin 21 := lookup ("CDCPCBMAMTMLABAOATBPBOEFEQEDDQDPGHGRGFFRFQIJISIHHS" ++
    "HRKLKUKJJUJSLTLUUTUSOPONOTPQPNQRQNRSRNNSNTTS")
def representative218 : Fin 21 → Fin 94 := lookupBase 0 ("\u0007\u0005\u0000\u0001\u0016\u0017" ++
    " !*+4\u000b\u0006I\u000f\u0003\u0019#-\t7")
def graph218 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table218.map vertex218
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph218.Adj := by unfold graph218; infer_instance
def faces218 : ConfigurationFaceGraph.Presentation table218.map graph218 where
  vertex := vertex218
  representative := representative218
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization218 : Realization (cfmap selected218) table218 0 :=
  reference218 ▸
    ({
      numbering := (index program218).symm
      map_eq := numbered218
      point_eq := by decide +kernel } : Realization (evaluate program218) table218 0)
def ring218 : List (Fin 94) := [5, 0, 27, 22, 37, 32, 47, 42, 57, 52, 11, 6, 12]
def boundary218 : List (Fin 21) := [0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]
theorem cpring218 : table218.map.cpring 0 = ring218 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace218 (et : List Color) :
    (cfmap selected218).map.RingTrace (cfring selected218).reverse et ↔
      KempeBoundarySplit.GraphTrace graph218 boundary218.reverse et := by
  rw [cfring, List.reverse_reverse, realization218.forwardRingTrace,
    cpring218, faces218.ringTrace_iff]
  rfl
def darts218 : List (Fin 94) := [88]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration218 : (ctrenum selected218.prog).map realization218.numbering =
    numberedKernelEdges program218 :=
  Realization.map_numbering_of_heq (n := 94) (t := table218) (p := 0)
    {
      numbering := (index program218).symm
      map_eq := numbered218
      point_eq := by decide +kernel } reference218 (kernelEdges_heq program218)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract218 : (cfcontract selected218).map realization218.numbering =
    darts218 := by
  unfold cfcontract
  erw [← listMask_map, enumeration218]
  decide +kernel
theorem contractTrace218 (et : List Color) :
    (cfmap selected218).map.CcRingTrace (cfcontract selected218)
      (cfring selected218).reverse et ↔
      ∃ k : faces218.ContractAssignment darts218,
        et = trace (boundary218.reverse.map k.val) := by
  rw [realization218.ccRingTrace, contract218, cfring, List.reverse_reverse,
    realization218.ring, cpring218, faces218.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid218 : (cfmap selected218).map.ValidContract
    (cfring selected218) (cfcontract selected218) := by
  have hs : (contractCtree selected218).isSome = true := by decide +kernel
  cases hc : contractCtree selected218 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected267 : Config := { cf267 with contract := [35] }
def program267 : List Step := [
  .join, .rotate 9, .join, .rotate 3, .join, .rotate 12,
  .join, .rotate 12, .fork, .rotate 9, .join, .rotate 2,
  .join, .rotate 11, .fork, .rotate 9, .join, .rotate 1,
  .fork, .rotate 7, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 7, .fork, .fork, .fork, .rotate 3,
  .fork, .rotate 1, .fork, .rotate 1, .fork, .rotate 2,
  .fork]
theorem reference267 : evaluate program267 = cfmap selected267 := evaluate_eq _
def table267 : Data 100 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cb"
  nodes := "\u0005\u0011\u00016\u0003;\u000b'\u0007\u0018\t\u0012\u0000\u0017\rF\u000f\u0002" ++
    "\u000c\u001b\u0013J\u0015\u000e\nN\u0019\u0014!5\u001d(\u001f\"\u0006+#]%\u0008 Y)$1" ++
    "E-2/\u001c0U3\u001e\u0004I7<9A:a=B?,@RC.\u0010MG8\u0016QKH\u001a^OLDVS4TZW*Xc[&Pb_>`" ++
    "\\"
  faces := "\u0002\u000c\u0004\u0011\u00006\u0008\"\n'\u0006\u0018\u000e\u0012\u0010\u0017" ++
    "\u0001F\u0014\u000b\u0016\u001b\rJ\u001a\t\u0013N\u001e1 5\u001c($!&+\u0007]*\u001f#" ++
    "Y.A0E,24/\u001dU8\u0003:I\u0005<>9@a;BD?-RH\u000f7ML\u0015GQP\u0019K^TC3VXS)Z\\W%c`O" ++
    "=b[_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered267 : numbered program267 = table267.map := by
  apply table267.eq_of_tables
  decide +kernel
def vertex267 : Fin 100 → Fin 22 := lookup ("CDCOCBGHGRGFDEDPDOEFEQEPFRFQJKJUJIHIHTHRIUITLMLVL" ++
    "KKVKUBOBNBAANASAMMSMVOPONPQPNQRQNVSVUUSUTTSTRNRNSSR")
def representative267 : Fin 22 → Fin 100 := lookupBase 0 (";\u0005\u0000\u0001\r\u000b\u0006" ++
    "\u0007!\u001c\u001d,-9\u0003\u000f\u0015\t?%\u001f/")
def graph267 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table267.map vertex267
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph267.Adj := by unfold graph267; infer_instance
def faces267 : ConfigurationFaceGraph.Presentation table267.map graph267 where
  vertex := vertex267
  representative := representative267
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization267 : Realization (cfmap selected267) table267 0 :=
  reference267 ▸
    ({
      numbering := (index program267).symm
      map_eq := numbered267
      point_eq := by decide +kernel } : Realization (evaluate program267) table267 0)
def ring267 : List (Fin 100) := [5, 0, 12, 18, 11, 6, 34, 33, 28, 49, 44, 65, 59]
def boundary267 : List (Fin 22) := [0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]
theorem cpring267 : table267.map.cpring 0 = ring267 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace267 (et : List Color) :
    (cfmap selected267).map.RingTrace (cfring selected267).reverse et ↔
      KempeBoundarySplit.GraphTrace graph267 boundary267.reverse et := by
  rw [cfring, List.reverse_reverse, realization267.forwardRingTrace,
    cpring267, faces267.ringTrace_iff]
  rfl
def darts267 : List (Fin 100) := [90]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration267 : (ctrenum selected267.prog).map realization267.numbering =
    numberedKernelEdges program267 :=
  Realization.map_numbering_of_heq (n := 100) (t := table267) (p := 0)
    {
      numbering := (index program267).symm
      map_eq := numbered267
      point_eq := by decide +kernel } reference267 (kernelEdges_heq program267)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract267 : (cfcontract selected267).map realization267.numbering =
    darts267 := by
  unfold cfcontract
  erw [← listMask_map, enumeration267]
  decide +kernel
theorem contractTrace267 (et : List Color) :
    (cfmap selected267).map.CcRingTrace (cfcontract selected267)
      (cfring selected267).reverse et ↔
      ∃ k : faces267.ContractAssignment darts267,
        et = trace (boundary267.reverse.map k.val) := by
  rw [realization267.ccRingTrace, contract267, cfring, List.reverse_reverse,
    realization267.ring, cpring267, faces267.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid267 : (cfmap selected267).map.ValidContract
    (cfring selected267) (cfcontract selected267) := by
  have hs : (contractCtree selected267).isSome = true := by decide +kernel
  cases hc : contractCtree selected267 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected284 : Config := { cf284 with contract := [36] }
def program284 : List Step := [
  .join, .rotate 10, .join, .rotate 3, .join, .rotate 13,
  .join, .rotate 13, .fork, .rotate 11, .join, .rotate 1,
  .fork, .rotate 10, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 7, .fork, .fork,
  .fork, .rotate 3, .fork, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 2, .fork]
theorem reference284 : evaluate program284 = cfmap selected284 := evaluate_eq _
def table284 : Data 104 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cbedgf"
  nodes := "\u0005\u0011\u0001:\u0003?\u000b%\u0007\u0018\t\u0012\u0000\u0017\rJ\u000f\u0002" ++
    "\u000c\u001b\u0013N\u0015\u000e\nR\u0019\u0014!/\u001d\"\u001f\u0006 a#\u0008+9',)" ++
    "\u001c*]-\u001e5I163&4Y7(\u0004M;@=E>eAFC0DVG2\u0010QK<\u0016UOL\u001abSPHZW8X^[.\\g" ++
    "_$TfcBd`"
  faces := "\u0002\u000c\u0004\u0011\u0000:\u0008!\n%\u0006\u0018\u000e\u0012\u0010\u0017" ++
    "\u0001J\u0014\u000b\u0016\u001b\rN\u001a\t\u0013R\u001e+ /\u001c\"$\u001f\u0007a(5*9" ++
    "&,.)\u001d]2E4I0683'Y<\u0003>M\u0005@B=De?FHC1VL\u000f;QP\u0015KUT\u0019ObXG7Z\\W-^`" ++
    "[#gdSAf_c"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered284 : numbered program284 = table284.map := by
  apply table284.eq_of_tables
  decide +kernel
def vertex284 : Fin 104 → Fin 23 := lookup ("CDCPCBGHGSGFDEDQDPEFEREQFSFRIJIUIHHUHSKLKVKJJVJUM" ++
    "NMWMLLWLVBPBOBAAOATANNTNWPQPOQRQORSROWTWVVTVUUTUSOSOTTS")
def representative284 : Fin 23 → Fin 104 := lookupBase 0 ("?\u0005\u0000\u0001\r\u000b\u0006" ++
    "\u0007\u001c\u001d&'01=\u0003\u000f\u0015\tC\u001f)3")
def graph284 : SimpleGraph (Fin 23) :=
  ConfigurationFaceGraph.graph table284.map vertex284
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph284.Adj := by unfold graph284; infer_instance
def faces284 : ConfigurationFaceGraph.Presentation table284.map graph284 where
  vertex := vertex284
  representative := representative284
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization284 : Realization (cfmap selected284) table284 0 :=
  reference284 ▸
    ({
      numbering := (index program284).symm
      map_eq := numbered284
      point_eq := by decide +kernel } : Realization (evaluate program284) table284 0)
def ring284 : List (Fin 104) := [5, 0, 12, 18, 11, 6, 33, 28, 43, 38, 53, 48, 69, 63]
def boundary284 : List (Fin 23) := [0, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]
theorem cpring284 : table284.map.cpring 0 = ring284 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace284 (et : List Color) :
    (cfmap selected284).map.RingTrace (cfring selected284).reverse et ↔
      KempeBoundarySplit.GraphTrace graph284 boundary284.reverse et := by
  rw [cfring, List.reverse_reverse, realization284.forwardRingTrace,
    cpring284, faces284.ringTrace_iff]
  rfl
def darts284 : List (Fin 104) := [94]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration284 : (ctrenum selected284.prog).map realization284.numbering =
    numberedKernelEdges program284 :=
  Realization.map_numbering_of_heq (n := 104) (t := table284) (p := 0)
    {
      numbering := (index program284).symm
      map_eq := numbered284
      point_eq := by decide +kernel } reference284 (kernelEdges_heq program284)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract284 : (cfcontract selected284).map realization284.numbering =
    darts284 := by
  unfold cfcontract
  erw [← listMask_map, enumeration284]
  decide +kernel
theorem contractTrace284 (et : List Color) :
    (cfmap selected284).map.CcRingTrace (cfcontract selected284)
      (cfring selected284).reverse et ↔
      ∃ k : faces284.ContractAssignment darts284,
        et = trace (boundary284.reverse.map k.val) := by
  rw [realization284.ccRingTrace, contract284, cfring, List.reverse_reverse,
    realization284.ring, cpring284, faces284.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid284 : (cfmap selected284).map.ValidContract
    (cfring selected284) (cfcontract selected284) := by
  have hs : (contractCtree selected284).isSome = true := by decide +kernel
  cases hc : contractCtree selected284 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected406 : Config := { cf406 with contract := [24] }
def program406 : List Step := [
  .join, .rotate 8, .join, .rotate 3, .join, .rotate 11,
  .join, .rotate 11, .fork, .rotate 7, .join, .rotate 9,
  .join, .rotate 1, .fork, .rotate 9, .join, .rotate 9,
  .fork, .fork, .fork, .fork, .rotate 4, .join,
  .rotate 1, .join, .rotate 1, .fork, .rotate 3, .fork,
  .rotate 1, .fork, .rotate 1, .fork]
theorem reference406 : evaluate program406 = cfmap selected406 := evaluate_eq _
def table406 : Data 96 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^"
  nodes := "\u0005\u0011\u0001,\u0003\"\u000b>\u0007\u0018\t\u0012\u0000\u0017\r2\u000f\u0002" ++
    "\u000c\u001b\u00136\u0015\u000e\n:\u0019\u0014!+\u001dB\u001fG'1#(%\u001c&R)\u001e" ++
    "\u00045-_/$\u001093.\u0016=74\u001aA;8\u0008Q?< UCHEMFYINK\u0006L]O@*VSDTZWJX^[P\\0"
  faces := "\u0002\u000c\u0004\u0011\u0000,\u0008M\n>\u0006\u0018\u000e\u0012\u0010\u0017" ++
    "\u00012\u0014\u000b\u0016\u001b\r6\u001a\t\u0013:\u001e' +\u001cB$\u0005&1\"(*%" ++
    "\u001dR.\u000305#_4\u000f-98\u00153=<\u00197A@\u0007;QD\u001fFU!HJELYGNPK?]T)CVXSIZ" ++
    "\\WO^/["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered406 : numbered program406 = table406.map := by
  apply table406.eq_of_tables
  decide +kernel
def vertex406 : Fin 96 → Fin 21 := lookup ("BCBNBAFGFQFECDCOCNDEDPDOEQEPJKJUJILALSLKKSKUANAMAS" ++
    "NONMOPOMPQPMQGQMIUITIHHTHRHGGRGMUSUTTSTRRSRMMS")
def representative406 : Fin 21 → Fin 96 := lookupBase 0 ("\u0005\u0000\u0001\r\u000b\u0006" ++
    "\u0007G!\u001c\u001d\"/\u0003\u000f\u0015\tK%E\u001f")
def graph406 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table406.map vertex406
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph406.Adj := by unfold graph406; infer_instance
def faces406 : ConfigurationFaceGraph.Presentation table406.map graph406 where
  vertex := vertex406
  representative := representative406
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization406 : Realization (cfmap selected406) table406 0 :=
  reference406 ▸
    ({
      numbering := (index program406).symm
      map_eq := numbered406
      point_eq := by decide +kernel } : Realization (evaluate program406) table406 0)
def ring406 : List (Fin 96) := [5, 0, 12, 18, 11, 6, 77, 71, 33, 28, 39, 34]
def boundary406 : List (Fin 21) := [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring406 : table406.map.cpring 0 = ring406 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace406 (et : List Color) :
    (cfmap selected406).map.RingTrace (cfring selected406).reverse et ↔
      KempeBoundarySplit.GraphTrace graph406 boundary406.reverse et := by
  rw [cfring, List.reverse_reverse, realization406.forwardRingTrace,
    cpring406, faces406.ringTrace_iff]
  rfl
def darts406 : List (Fin 96) := [61]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration406 : (ctrenum selected406.prog).map realization406.numbering =
    numberedKernelEdges program406 :=
  Realization.map_numbering_of_heq (n := 96) (t := table406) (p := 0)
    {
      numbering := (index program406).symm
      map_eq := numbered406
      point_eq := by decide +kernel } reference406 (kernelEdges_heq program406)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract406 : (cfcontract selected406).map realization406.numbering =
    darts406 := by
  unfold cfcontract
  erw [← listMask_map, enumeration406]
  decide +kernel
theorem contractTrace406 (et : List Color) :
    (cfmap selected406).map.CcRingTrace (cfcontract selected406)
      (cfring selected406).reverse et ↔
      ∃ k : faces406.ContractAssignment darts406,
        et = trace (boundary406.reverse.map k.val) := by
  rw [realization406.ccRingTrace, contract406, cfring, List.reverse_reverse,
    realization406.ring, cpring406, faces406.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid406 : (cfmap selected406).map.ValidContract
    (cfring selected406) (cfcontract selected406) := by
  have hs : (contractCtree selected406).isSome = true := by decide +kernel
  cases hc : contractCtree selected406 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected438 : Config := { cf438 with contract := [25] }
def program438 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 10,
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 4,
  .join, .rotate 9, .fork, .fork, .fork, .fork,
  .rotate 4, .join, .rotate 1, .join, .rotate 1, .fork,
  .rotate 3, .fork, .rotate 1, .fork, .rotate 1, .fork]
theorem reference438 : evaluate program438 = cfmap selected438 := evaluate_eq _
def table438 : Data 100 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cb"
  nodes := "\u0005\u000f\u0001F\u0003K\u000b5\u0007\u000c\t\u0000\nV\r\u0002\u0015\u001f" ++
    "\u00110\u0013\u0006\u001b+\u0017\u001c\u0019\u0010\u001a6\u001d\u0012%B!,#&\u0016/':" ++
    ")\u0018$>-(\u001491c3\u0008\u001e=72*A;8.E?<\"UC@\u0004YGLIQJ]MRO PaSD\u000eZWHX^[N" ++
    "\\b_T`4"
  faces := "\u0002\u000b\u0004\u000f\u0000F\u0008\u0015\n5\u0006\u000c\u000e\t\u0001V\u0012" ++
    "\u001b\u0014\u001f\u00100\u0018&\u001a+\u0016\u001c\u001e\u0019\u00116\"Q$B ,(%*/" ++
    "\u0017:.#'>2\u001349\u0007c8\u001d1=<)7A@-;ED!?UH\u0003JY\u0005LNIP]KRTOCaX\rGZ\\WM^" ++
    "`[Sb3_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered438 : numbered program438 = table438.map := by
  apply table438.eq_of_tables
  decide +kernel
def vertex438 : Fin 100 → Fin 22 := lookup ("KJKVKLIHISIJJSJVGFGRGHEDEQEFFQFRBABOBCDCDPDQCOCPH" ++
    "RHNHSRQRNQPQNPOPNOAONLVLULMMUMTMAATANVSVUUSUTTSTNNS")
def representative438 : Fin 22 → Fin 100 := lookupBase 0 ("! %\u0017\u0016\u0011\u0010\u0007" ++
    "\u0006\u0001\u0000\u0005K3#)\u0019\u0013\tOI\u0003")
def graph438 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table438.map vertex438
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph438.Adj := by unfold graph438; infer_instance
def faces438 : ConfigurationFaceGraph.Presentation table438.map graph438 where
  vertex := vertex438
  representative := representative438
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization438 : Realization (cfmap selected438) table438 0 :=
  reference438 ▸
    ({
      numbering := (index program438).symm
      map_eq := numbered438
      point_eq := by decide +kernel } : Realization (evaluate program438) table438 0)
def ring438 : List (Fin 100) := [5, 0, 11, 6, 21, 16, 27, 22, 38, 37, 32, 81, 75]
def boundary438 : List (Fin 22) := [12, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
theorem cpring438 : table438.map.cpring 0 = ring438 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace438 (et : List Color) :
    (cfmap selected438).map.RingTrace (cfring selected438).reverse et ↔
      KempeBoundarySplit.GraphTrace graph438 boundary438.reverse et := by
  rw [cfring, List.reverse_reverse, realization438.forwardRingTrace,
    cpring438, faces438.ringTrace_iff]
  rfl
def darts438 : List (Fin 100) := [65]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration438 : (ctrenum selected438.prog).map realization438.numbering =
    numberedKernelEdges program438 :=
  Realization.map_numbering_of_heq (n := 100) (t := table438) (p := 0)
    {
      numbering := (index program438).symm
      map_eq := numbered438
      point_eq := by decide +kernel } reference438 (kernelEdges_heq program438)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract438 : (cfcontract selected438).map realization438.numbering =
    darts438 := by
  unfold cfcontract
  erw [← listMask_map, enumeration438]
  decide +kernel
theorem contractTrace438 (et : List Color) :
    (cfmap selected438).map.CcRingTrace (cfcontract selected438)
      (cfring selected438).reverse et ↔
      ∃ k : faces438.ContractAssignment darts438,
        et = trace (boundary438.reverse.map k.val) := by
  rw [realization438.ccRingTrace, contract438, cfring, List.reverse_reverse,
    realization438.ring, cpring438, faces438.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid438 : (cfmap selected438).map.ValidContract
    (cfring selected438) (cfcontract selected438) := by
  have hs : (contractCtree selected438).isSome = true := by decide +kernel
  cases hc : contractCtree selected438 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected624 : Config := { cf624 with contract := [12, 13, 31] }
def program624 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 10, .fork, .rotate 6, .join, .rotate 6,
  .join, .rotate 1, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 2, .join, .rotate 1, .fork, .rotate 3,
  .fork, .rotate 1, .fork, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 3, .fork, .fork]
theorem reference624 : evaluate program624 = cfmap selected624 := evaluate_eq _
def table624 : Data 90 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX"
  nodes := "\u0005\u000f\u0001\u0016\u0003\u0010\u000b?\u0007\u000c\t\u0000\nS\r\u0002\u0015" ++
    "\u0019\u0011 \u0013%\u0004@\u0017\u0012\u001f5\u001b6\u001d;\u0014C!&#+$G',)1*K-2/" ++
    "\u001a0O3\u001c\u001eT7<9\u0006:P=\u0008\u0018DA\"BHE(FLI.JYM4>WQ\u000e8XURVN"
  faces := "\u0002\u000b\u0004\u000f\u0000\u0016\u0008;\n?\u0006\u000c\u000e\t\u0001S\u0012" ++
    "\u0005\u0014\u0019\u0010 \u0018\u0003\u0011@\u001c1\u001e5\u001a6\"\u0013$C\u0015&(#" ++
    "*G%,.)0K+24/\u001bO8\u001d:T\u001f<>9\u0007PB\u0017!DFA'HJE-LNI3YR=\rWV7QXMU"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered624 : numbered program624 = table624.map := by
  apply table624.eq_of_tables
  decide +kernel
def vertex624 : Fin 90 → Fin 20 := lookup ("BABMBCLKLTLAATAMDCDNDECMCNIHIRIJENEOEFFOFPFGGPGQGH" ++
    "HQHRJRJSJKKSKTNMNOOMOPPMPQQMQRTSTMSRSMMR")
def representative624 : Fin 20 → Fin 90 := lookupBase 0 ("\u0001\u0000\u0005\u0010\u0015%+" ++
    "\u001b\u001a\u001f\u0007\u0006\u0003\u0013#)/\u001d9\t")
def graph624 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table624.map vertex624
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph624.Adj := by unfold graph624; infer_instance
def faces624 : ConfigurationFaceGraph.Presentation table624.map graph624 where
  vertex := vertex624
  representative := representative624
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 10) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization624 : Realization (cfmap selected624) table624 0 :=
  reference624 ▸
    ({
      numbering := (index program624).symm
      map_eq := numbered624
      point_eq := by decide +kernel } : Realization (evaluate program624) table624 0)
def ring624 : List (Fin 90) := [5, 0, 11, 6, 59, 31, 26, 49, 43, 37, 21, 16]
def boundary624 : List (Fin 20) := [3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2]
theorem cpring624 : table624.map.cpring 0 = ring624 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace624 (et : List Color) :
    (cfmap selected624).map.RingTrace (cfring selected624).reverse et ↔
      KempeBoundarySplit.GraphTrace graph624 boundary624.reverse et := by
  rw [cfring, List.reverse_reverse, realization624.forwardRingTrace,
    cpring624, faces624.ringTrace_iff]
  rfl
def darts624 : List (Fin 90) := [54, 53, 89]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration624 : (ctrenum selected624.prog).map realization624.numbering =
    numberedKernelEdges program624 :=
  Realization.map_numbering_of_heq (n := 90) (t := table624) (p := 0)
    {
      numbering := (index program624).symm
      map_eq := numbered624
      point_eq := by decide +kernel } reference624 (kernelEdges_heq program624)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract624 : (cfcontract selected624).map realization624.numbering =
    darts624 := by
  unfold cfcontract
  erw [← listMask_map, enumeration624]
  decide +kernel
theorem contractTrace624 (et : List Color) :
    (cfmap selected624).map.CcRingTrace (cfcontract selected624)
      (cfring selected624).reverse et ↔
      ∃ k : faces624.ContractAssignment darts624,
        et = trace (boundary624.reverse.map k.val) := by
  rw [realization624.ccRingTrace, contract624, cfring, List.reverse_reverse,
    realization624.ring, cpring624, faces624.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid624 : (cfmap selected624).map.ValidContract
    (cfring selected624) (cfcontract selected624) := by
  have hs : (contractCtree selected624).isSome = true := by decide +kernel
  cases hc : contractCtree selected624 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected625 : Config := { cf625 with contract := [12, 13, 32] }
def program625 : List Step := [
  .join, .rotate 2, .join, .rotate 12, .fork, .rotate 10,
  .join, .rotate 1, .fork, .rotate 6, .join, .rotate 4,
  .join, .rotate 10, .join, .rotate 10, .join, .rotate 10,
  .fork, .rotate 8, .join, .rotate 1, .fork, .rotate 8,
  .fork, .rotate 6, .fork, .fork, .fork, .fork,
  .rotate 2, .fork, .rotate 2, .fork]
theorem reference625 : evaluate program625 = cfmap selected625 := evaluate_eq _
def table625 : Data 94 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\"
  nodes := "\u0005\u0019\u0001\u000c\u0003\u0006\u000b\u000f\u0007@\t6\u0004T\r\u0008\u0015%" ++
    "\u0011\u0016\u0013\u0000\u0014G\u0017\u0002\u001f?\u001b2\u001d,\u0010+!D#\u0012 1'H" ++
    ")\"&5-L/(\u001eP3.;C7<9\u001a:X=\u001c\nWA8$KE\u0018*OIF0SMJ4[QN\u000e]UB>\\YRZV"
  faces := "\u0002\u0015\u0004\u0019\u0000\u000c\u0008\u0005\n\u000f\u0006@\u000e\u0003\u0007" ++
    "T\u0012 \u0014%\u0010\u0016\u0018\u0013\u0001G\u001c;\u001e?\u001a2\"&$+\u0011D(,*1!" ++
    "H.\u001f05'L4\u001d-P8\u000b:C6<>9\u001bXB\t7WF#\u0017KJ)EON/ISR3M[V\rA]Z=Q\\UY"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered625 : numbered program625 = table625.map := by
  apply table625.eq_of_tables
  decide +kernel
def vertex625 : Fin 94 → Fin 21 := lookup ("BCBNBAMAMUMLANAUDEDODCCOCNIJISIHEFEPEOFGFQFPGHGRGQ" ++
    "HSHRKLKTKJJTJSLULTOPONPQPNQRQNRSRNUNUTSTSNNT")
def representative625 : Fin 21 → Fin 94 := lookupBase 0 ("\u0005\u0000\u0001\u0010\u0011!'" ++
    "\u001f\u001a\u001b6\u000b\u0006\u0003\u0013#)/\u001d9\t")
def graph625 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table625.map vertex625
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph625.Adj := by unfold graph625; infer_instance
def faces625 : ConfigurationFaceGraph.Presentation table625.map graph625 where
  vertex := vertex625
  representative := representative625
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 10) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization625 : Realization (cfmap selected625) table625 0 :=
  reference625 ▸
    ({
      numbering := (index program625).symm
      map_eq := numbered625
      point_eq := by decide +kernel } : Realization (evaluate program625) table625 0)
def ring625 : List (Fin 94) := [5, 0, 21, 16, 32, 38, 44, 31, 26, 59, 54, 11, 6]
def boundary625 : List (Fin 21) := [12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring625 : table625.map.cpring 0 = ring625 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace625 (et : List Color) :
    (cfmap selected625).map.RingTrace (cfring selected625).reverse et ↔
      KempeBoundarySplit.GraphTrace graph625 boundary625.reverse et := by
  rw [cfring, List.reverse_reverse, realization625.forwardRingTrace,
    cpring625, faces625.ringTrace_iff]
  rfl
def darts625 : List (Fin 94) := [50, 63, 91]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration625 : (ctrenum selected625.prog).map realization625.numbering =
    numberedKernelEdges program625 :=
  Realization.map_numbering_of_heq (n := 94) (t := table625) (p := 0)
    {
      numbering := (index program625).symm
      map_eq := numbered625
      point_eq := by decide +kernel } reference625 (kernelEdges_heq program625)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract625 : (cfcontract selected625).map realization625.numbering =
    darts625 := by
  unfold cfcontract
  erw [← listMask_map, enumeration625]
  decide +kernel
theorem contractTrace625 (et : List Color) :
    (cfmap selected625).map.CcRingTrace (cfcontract selected625)
      (cfring selected625).reverse et ↔
      ∃ k : faces625.ContractAssignment darts625,
        et = trace (boundary625.reverse.map k.val) := by
  rw [realization625.ccRingTrace, contract625, cfring, List.reverse_reverse,
    realization625.ring, cpring625, faces625.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid625 : (cfmap selected625).map.ValidContract
    (cfring selected625) (cfcontract selected625) := by
  have hs : (contractCtree selected625).isSome = true := by decide +kernel
  cases hc : contractCtree selected625 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.TriangleChainAInputs
