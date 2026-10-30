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

namespace FourColor.TriangleChainCInputs

open ExecutableConfiguration ConfigurationTable
set_option maxRecDepth 32768


def selected037 : Config := { cf037 with contract := [1, 2, 14, 22] }
def program037 : List Step := [
  .join, .rotate 2, .join, .rotate 9, .fork, .rotate 7,
  .join, .rotate 1, .fork, .rotate 5, .join, .rotate 2,
  .join, .rotate 7, .fork, .rotate 6, .join, .rotate 6,
  .fork, .rotate 4, .fork, .rotate 2, .fork, .rotate 2,
  .fork, .rotate 1, .fork]
theorem reference037 : evaluate program037 = cfmap selected037 := evaluate_eq _
def table037 : Data 70 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBED"
  nodes := "\u0005\u0019\u0001\u000c\u0003\u0006\u000b\u000f\u00070\t*\u00048\r\u0008\u0015%" ++
    "\u0011\u0016\u0013\u0000\u00147\u0017\u0002\u001f/\u001b&\u001d \u0010)!4#\u0012" ++
    "\u001e?'\"\u001a3+<-\u001c\n;1,$C5\u0018\u000eE92.@=(>DA6B:"
  faces := "\u0002\u0015\u0004\u0019\u0000\u000c\u0008\u0005\n\u000f\u00060\u000e\u0003\u0007" ++
    "8\u0012 \u0014%\u0010\u0016\u0018\u0013\u00017\u001c*\u001e/\u001a&\"\u001f$)\u00114" ++
    "(\u001d!?,\u000b.3\u001b<2\t+;6#\u0017C:\r1E>-'@B=5D9A"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered037 : numbered program037 = table037.map := by
  apply table037.eq_of_tables
  decide +kernel
def vertex037 : Fin 70 → Fin 16 := lookup ("BCBKBAJAJOJIAKAODEDLDCCLCKGHGPGFEFEMELFPFMHIHNHPIO" ++
    "INLMLKOKONPNPMMNMKKN")
def representative037 : Fin 16 → Fin 70 := lookupBase 0 ("\u0005\u0000\u0001\u0010\u0011\u001f" ++
    "\u001a\u001b\u000b\u0006\u0003\u0013#-\t\u001d")
def graph037 : SimpleGraph (Fin 16) :=
  ConfigurationFaceGraph.graph table037.map vertex037
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph037.Adj := by unfold graph037; infer_instance
def faces037 : ConfigurationFaceGraph.Presentation table037.map graph037 where
  vertex := vertex037
  representative := representative037
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization037 : Realization (cfmap selected037) table037 0 :=
  reference037 ▸
    ({
      numbering := (index program037).symm
      map_eq := numbered037
      point_eq := by decide +kernel } : Realization (evaluate program037) table037 0)
def ring037 : List (Fin 70) := [5, 0, 21, 16, 32, 31, 26, 42, 11, 6]
def boundary037 : List (Fin 16) := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring037 : table037.map.cpring 0 = ring037 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace037 (et : List Color) :
    (cfmap selected037).map.RingTrace (cfring selected037).reverse et ↔
      KempeBoundarySplit.GraphTrace graph037 boundary037.reverse et := by
  rw [cfring, List.reverse_reverse, realization037.forwardRingTrace,
    cpring037, faces037.ringTrace_iff]
  rfl
def darts037 : List (Fin 70) := [12, 25, 34, 67]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration037 : (ctrenum selected037.prog).map realization037.numbering =
    numberedKernelEdges program037 :=
  Realization.map_numbering_of_heq (n := 70) (t := table037) (p := 0)
    {
      numbering := (index program037).symm
      map_eq := numbered037
      point_eq := by decide +kernel } reference037 (kernelEdges_heq program037)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract037 : (cfcontract selected037).map realization037.numbering =
    darts037 := by
  unfold cfcontract
  erw [← listMask_map, enumeration037]
  decide +kernel
theorem contractTrace037 (et : List Color) :
    (cfmap selected037).map.CcRingTrace (cfcontract selected037)
      (cfring selected037).reverse et ↔
      ∃ k : faces037.ContractAssignment darts037,
        et = trace (boundary037.reverse.map k.val) := by
  rw [realization037.ccRingTrace, contract037, cfring, List.reverse_reverse,
    realization037.ring, cpring037, faces037.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid037 : (cfmap selected037).map.ValidContract
    (cfring selected037) (cfcontract selected037) := by
  have hs : (contractCtree selected037).isSome = true := by decide +kernel
  cases hc : contractCtree selected037 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected116 : Config := { cf116 with contract := [1, 2, 19, 24] }
def program116 : List Step := [
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 9, .fork, .rotate 4, .join, .rotate 7,
  .join, .rotate 1, .fork, .rotate 3, .join, .rotate 7,
  .fork, .rotate 2, .fork, .rotate 3, .fork, .rotate 4,
  .fork, .rotate 3, .fork, .fork]
theorem reference116 : evaluate program116 = cfmap selected116 := evaluate_eq _
def table116 : Data 74 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIH"
  nodes := "\u0005\u000f\u0001\u0016\u0003\u0010\u000b7\u0007\u000c\t\u0000\n?\r\u0002\u0015" ++
    "\u0019\u0011 \u0013%\u00048\u0017\u0012\u001f)\u001b0\u001d*\u0014;!&#\u001a$@'" ++
    "\u001c/3+4-\u0006\u001eC1,.<5\u0008\u0018D9\"6I=\u000e(GA2:HEBF>"
  faces := "\u0002\u000b\u0004\u000f\u0000\u0016\u0008/\n7\u0006\u000c\u000e\t\u0001?\u0012" ++
    "\u0005\u0014\u0019\u0010 \u0018\u0003\u00118\u001c%\u001e)\u001a0\"\u0013$;\u0015&(#" ++
    "\u001b@,\u001f.3*42\u001d+C6-\u0007<:\u0017!D>5\rIB'1GF9AH=E"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered116 : numbered program116 = table116.map := by
  apply table116.eq_of_tables
  decide +kernel
def vertex116 : Fin 74 → Fin 17 := lookup ("BABLBCKJKPKAAPALDCDMDECLCMGFGQGHEMENEFFNFQIHIOIJHQ" ++
    "HOJOJPMLMNPOPLQNQONLNOOL")
def representative116 : Fin 17 → Fin 74 := lookupBase 0 ("\u0001\u0000\u0005\u0010\u0015\u001b" ++
    "\u001a\u001f*\u0007\u0006\u0003\u0013#-\t\u001d")
def graph116 : SimpleGraph (Fin 17) :=
  ConfigurationFaceGraph.graph table116.map vertex116
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph116.Adj := by unfold graph116; infer_instance
def faces116 : ConfigurationFaceGraph.Presentation table116.map graph116 where
  vertex := vertex116
  representative := representative116
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization116 : Realization (cfmap selected116) table116 0 :=
  reference116 ▸
    ({
      numbering := (index program116).symm
      map_eq := numbered116
      point_eq := by decide +kernel } : Realization (evaluate program116) table116 0)
def ring116 : List (Fin 74) := [5, 0, 11, 6, 47, 42, 31, 26, 37, 21, 16]
def boundary116 : List (Fin 17) := [3, 4, 5, 6, 7, 8, 9, 10, 0, 1, 2]
theorem cpring116 : table116.map.cpring 0 = ring116 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace116 (et : List Color) :
    (cfmap selected116).map.RingTrace (cfring selected116).reverse et ↔
      KempeBoundarySplit.GraphTrace graph116 boundary116.reverse et := by
  rw [cfring, List.reverse_reverse, realization116.forwardRingTrace,
    cpring116, faces116.ringTrace_iff]
  rfl
def darts116 : List (Fin 74) := [22, 15, 52, 73]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration116 : (ctrenum selected116.prog).map realization116.numbering =
    numberedKernelEdges program116 :=
  Realization.map_numbering_of_heq (n := 74) (t := table116) (p := 0)
    {
      numbering := (index program116).symm
      map_eq := numbered116
      point_eq := by decide +kernel } reference116 (kernelEdges_heq program116)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract116 : (cfcontract selected116).map realization116.numbering =
    darts116 := by
  unfold cfcontract
  erw [← listMask_map, enumeration116]
  decide +kernel
theorem contractTrace116 (et : List Color) :
    (cfmap selected116).map.CcRingTrace (cfcontract selected116)
      (cfring selected116).reverse et ↔
      ∃ k : faces116.ContractAssignment darts116,
        et = trace (boundary116.reverse.map k.val) := by
  rw [realization116.ccRingTrace, contract116, cfring, List.reverse_reverse,
    realization116.ring, cpring116, faces116.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid116 : (cfmap selected116).map.ValidContract
    (cfring selected116) (cfcontract selected116) := by
  have hs : (contractCtree selected116).isSome = true := by decide +kernel
  cases hc : contractCtree selected116 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected128 : Config := { cf128 with contract := [4, 5, 18, 23] }
def program128 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 3,
  .join, .rotate 10, .fork, .rotate 5, .join, .rotate 2,
  .join, .rotate 9, .fork, .rotate 2, .join, .rotate 1,
  .fork, .rotate 1, .fork, .rotate 1, .fork, .rotate 3,
  .join, .rotate 5, .join, .rotate 5, .fork, .rotate 3,
  .fork, .fork, .fork]
theorem reference128 : evaluate program128 = cfmap selected128 := evaluate_eq _
def table128 : Data 90 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX"
  nodes := "\u0005/\u0001\u000c\u0003\u0006\u000b\u000f\u0007\u0016\t\u0010\u00043\r\u0008" ++
    "\u0015\u0019\u0011;\u0013B\n7\u0017\u0012\u001fA\u001b&\u001d %)!*#\u0000\u001eO'\"$" ++
    "Y+0-\u0002.41\u000e285\u00186H9\u0014\u001aG=L?\u001c<KCPE>:TID@SM(FWQNJXURV,"
  faces := "\u0002%\u0004/\u0000\u000c\u0008\u0005\n\u000f\u0006\u0016\u000e\u0003\u00073" ++
    "\u0012\u000b\u0014\u0019\u0010;\u0018\t\u00117\u001c<\u001eA\u001a&\"\u001f$) *(" ++
    "\u001d!O,#.Y\u000102-\r461\u00178:5\u0013H>B@G\u001bLD\u0015FK=PJ9CTN?'SREMWVIQX+U"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered128 : numbered program128 = table128.map := by
  apply table128.eq_of_tables
  decide +kernel
def vertex128 : Fin 90 → Fin 20 := lookup ("BABNBCDCDODECNCOFEFPFGEOEPJIJTJKLKLRLAKTKRARAMANNM" ++
    "NOOMOPPMPGIHISITHGHQHSGMGQTSTRSQSRQMQRRM")
def representative128 : Fin 20 → Fin 90 := lookupBase 0 ("\u0001\u0000\u0005\u0006\u000b\u0010" ++
    "\u0015=\u001b\u001a\u001f -\u0003\t\u0013E#?\u001d")
def graph128 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table128.map vertex128
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph128.Adj := by unfold graph128; infer_instance
def faces128 : ConfigurationFaceGraph.Presentation table128.map graph128 where
  vertex := vertex128
  representative := representative128
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization128 : Realization (cfmap selected128) table128 0 :=
  reference128 ▸
    ({
      numbering := (index program128).symm
      map_eq := numbered128
      point_eq := by decide +kernel } : Realization (evaluate program128) table128 0)
def ring128 : List (Fin 90) := [5, 0, 37, 32, 31, 26, 60, 66, 21, 16, 11, 6]
def boundary128 : List (Fin 20) := [3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2]
theorem cpring128 : table128.map.cpring 0 = ring128 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace128 (et : List Color) :
    (cfmap selected128).map.RingTrace (cfring selected128).reverse et ↔
      KempeBoundarySplit.GraphTrace graph128 boundary128.reverse et := by
  rw [cfring, List.reverse_reverse, realization128.forwardRingTrace,
    cpring128, faces128.ringTrace_iff]
  rfl
def darts128 : List (Fin 90) := [22, 15, 44, 72]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration128 : (ctrenum selected128.prog).map realization128.numbering =
    numberedKernelEdges program128 :=
  Realization.map_numbering_of_heq (n := 90) (t := table128) (p := 0)
    {
      numbering := (index program128).symm
      map_eq := numbered128
      point_eq := by decide +kernel } reference128 (kernelEdges_heq program128)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract128 : (cfcontract selected128).map realization128.numbering =
    darts128 := by
  unfold cfcontract
  erw [← listMask_map, enumeration128]
  decide +kernel
theorem contractTrace128 (et : List Color) :
    (cfmap selected128).map.CcRingTrace (cfcontract selected128)
      (cfring selected128).reverse et ↔
      ∃ k : faces128.ContractAssignment darts128,
        et = trace (boundary128.reverse.map k.val) := by
  rw [realization128.ccRingTrace, contract128, cfring, List.reverse_reverse,
    realization128.ring, cpring128, faces128.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid128 : (cfmap selected128).map.ValidContract
    (cfring selected128) (cfcontract selected128) := by
  have hs : (contractCtree selected128).isSome = true := by decide +kernel
  cases hc : contractCtree selected128 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected152 : Config := { cf152 with contract := [4, 5, 22, 27] }
def program152 : List Step := [
  .join, .rotate 2, .join, .rotate 12, .fork, .rotate 3,
  .join, .rotate 11, .fork, .rotate 4, .join, .rotate 2,
  .join, .rotate 10, .fork, .rotate 3, .join, .rotate 9,
  .fork, .rotate 2, .join, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 1, .fork, .rotate 2, .join, .rotate 5,
  .fork, .rotate 3, .fork, .fork, .fork]
theorem reference152 : evaluate program152 = cfmap selected152 := evaluate_eq _
def table152 : Data 94 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\"
  nodes := "\u00059\u0001\u000c\u0003\u0006\u000b\u000f\u0007\u0016\t\u0010\u0004=\r\u0008" ++
    "\u0015\u0019\u0011E\u0013F\nA\u0017\u0012\u001fK\u001b&\u001d %)!0#*\u001eP'\"/3+4-" ++
    "\u0000$S1,.]5:7\u00028>;\u000e<B?\u0018@LC\u0014\u001aOGTI\u001cDXMH(WQ2J[URN\\YVZ6"
  faces := "\u0002/\u00049\u0000\u000c\u0008\u0005\n\u000f\u0006\u0016\u000e\u0003\u0007=" ++
    "\u0012\u000b\u0014\u0019\u0010E\u0018\t\u0011A\u001cF\u001eK\u001a&\"\u001f$) 0(" ++
    "\u001d!P,%.3*42#+S6-8]\u0001:<7\r>@;\u0017BD?\u0013LH\u0015JO\u001bTNCGXR'1WVIQ[ZMU" ++
    "\\5Y"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered152 : numbered program152 = table152.map := by
  apply table152.eq_of_tables
  decide +kernel
def vertex152 : Fin 94 → Fin 21 := lookup ("BABOBCDCDPDECOCPFEFQFGEPEQIHITIJKJKUKLJTJUMLMSMALU" ++
    "LSASANAOONOPPNPQQNQGHGHRHTGNGRUTUSTRTSRNRSSN")
def representative152 : Fin 21 → Fin 94 := lookupBase 0 ("\u0001\u0000\u0005\u0006\u000b\u0010" ++
    "\u0015\u001b\u001a\u001f %*7\u0003\t\u0013I-\u001d#")
def graph152 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table152.map vertex152
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph152.Adj := by unfold graph152; infer_instance
def faces152 : ConfigurationFaceGraph.Presentation table152.map graph152 where
  vertex := vertex152
  representative := representative152
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization152 : Realization (cfmap selected152) table152 0 :=
  reference152 ▸
    ({
      numbering := (index program152).symm
      map_eq := numbered152
      point_eq := by decide +kernel } : Realization (evaluate program152) table152 0)
def ring152 : List (Fin 94) := [5, 0, 47, 42, 37, 32, 31, 26, 70, 21, 16, 11, 6]
def boundary152 : List (Fin 21) := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 1, 2]
theorem cpring152 : table152.map.cpring 0 = ring152 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace152 (et : List Color) :
    (cfmap selected152).map.RingTrace (cfring selected152).reverse et ↔
      KempeBoundarySplit.GraphTrace graph152 boundary152.reverse et := by
  rw [cfring, List.reverse_reverse, realization152.forwardRingTrace,
    cpring152, faces152.ringTrace_iff]
  rfl
def darts152 : List (Fin 94) := [22, 15, 54, 76]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration152 : (ctrenum selected152.prog).map realization152.numbering =
    numberedKernelEdges program152 :=
  Realization.map_numbering_of_heq (n := 94) (t := table152) (p := 0)
    {
      numbering := (index program152).symm
      map_eq := numbered152
      point_eq := by decide +kernel } reference152 (kernelEdges_heq program152)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract152 : (cfcontract selected152).map realization152.numbering =
    darts152 := by
  unfold cfcontract
  erw [← listMask_map, enumeration152]
  decide +kernel
theorem contractTrace152 (et : List Color) :
    (cfmap selected152).map.CcRingTrace (cfcontract selected152)
      (cfring selected152).reverse et ↔
      ∃ k : faces152.ContractAssignment darts152,
        et = trace (boundary152.reverse.map k.val) := by
  rw [realization152.ccRingTrace, contract152, cfring, List.reverse_reverse,
    realization152.ring, cpring152, faces152.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid152 : (cfmap selected152).map.ValidContract
    (cfring selected152) (cfcontract selected152) := by
  have hs : (contractCtree selected152).isSome = true := by decide +kernel
  cases hc : contractCtree selected152 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected276 : Config := { cf276 with contract := [1, 2, 34] }
def program276 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 11, .fork, .rotate 3, .join, .rotate 10,
  .fork, .rotate 6, .join, .rotate 1, .fork, .rotate 5,
  .join, .rotate 8, .fork, .rotate 4, .join, .rotate 7,
  .join, .rotate 7, .join, .rotate 7, .fork, .fork,
  .rotate 1, .fork, .rotate 3, .fork, .fork, .fork]
theorem reference276 : evaluate program276 = cfmap selected276 := evaluate_eq _
def table276 : Data 100 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cb"
  nodes := "\u0005\u000f\u0001\u0016\u0003\u0010\u000b-\u0007\u000c\t\u0000\nc\r\u0002\u0015" ++
    "\u0019\u0011 \u0013\u001a\u0004N\u0017\u0012\u001f#\u001b.\u001d3\u00144!\u001c)=%*'" ++
    "\u0006(Y+\u0008\u001e7/D1>\"J50$C9V;&8I?ZA:2MEUG@6QKF\u0018ROLP^SH<]W,Ba[XTb_\\`" ++
    "\u000e"
  faces := "\u0002\u000b\u0004\u000f\u0000\u0016\u0008)\n-\u0006\u000c\u000e\t\u0001c\u0012" ++
    "\u0005\u0014\u0019\u0010 \u0018\u0003\u0011N\u001c\u0015\u001e#\u001a.\"\u0013\u001b" ++
    "4&8(=$*,'\u0007Y0\u001d27\u001fD6!/J:><C%V@3BI9ZF1HM?UL5EQP\u0017KRTOG^X;+]\\AWa`S[b" ++
    "\r_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered276 : numbered program276 = table276.map := by
  apply table276.eq_of_tables
  decide +kernel
def vertex276 : Fin 100 → Fin 22 := lookup ("BABNBCMLMRMAARANDCDODECNCOFEFVFGEOEVKJKUKLLULRGVG" ++
    "SGHVOVSJIJTJUIHIQITHSHPHQSOSPONOPPNPQUTURTQTRQNQRRN")
def representative276 : Fin 22 → Fin 100 := lookupBase 0 ("\u0001\u0000\u0005\u0010\u0015" ++
    "\u001a\u001f39%$\u0007\u0006\u0003\u0013GA\t1;'\u001d")
def graph276 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table276.map vertex276
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph276.Adj := by unfold graph276; infer_instance
def faces276 : ConfigurationFaceGraph.Presentation table276.map graph276 where
  vertex := vertex276
  representative := representative276
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization276 : Realization (cfmap selected276) table276 0 :=
  reference276 ▸
    ({
      numbering := (index program276).symm
      map_eq := numbered276
      point_eq := by decide +kernel } : Realization (evaluate program276) table276 0)
def ring276 : List (Fin 100) := [5, 0, 11, 6, 41, 36, 56, 62, 51, 31, 26, 21, 16]
def boundary276 : List (Fin 22) := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 1, 2]
theorem cpring276 : table276.map.cpring 0 = ring276 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace276 (et : List Color) :
    (cfmap selected276).map.RingTrace (cfring selected276).reverse et ↔
      KempeBoundarySplit.GraphTrace graph276 boundary276.reverse et := by
  rw [cfring, List.reverse_reverse, realization276.forwardRingTrace,
    cpring276, faces276.ringTrace_iff]
  rfl
def darts276 : List (Fin 100) := [22, 15, 94]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration276 : (ctrenum selected276.prog).map realization276.numbering =
    numberedKernelEdges program276 :=
  Realization.map_numbering_of_heq (n := 100) (t := table276) (p := 0)
    {
      numbering := (index program276).symm
      map_eq := numbered276
      point_eq := by decide +kernel } reference276 (kernelEdges_heq program276)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract276 : (cfcontract selected276).map realization276.numbering =
    darts276 := by
  unfold cfcontract
  erw [← listMask_map, enumeration276]
  decide +kernel
theorem contractTrace276 (et : List Color) :
    (cfmap selected276).map.CcRingTrace (cfcontract selected276)
      (cfring selected276).reverse et ↔
      ∃ k : faces276.ContractAssignment darts276,
        et = trace (boundary276.reverse.map k.val) := by
  rw [realization276.ccRingTrace, contract276, cfring, List.reverse_reverse,
    realization276.ring, cpring276, faces276.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid276 : (cfmap selected276).map.ValidContract
    (cfring selected276) (cfcontract selected276) := by
  have hs : (contractCtree selected276).isSome = true := by decide +kernel
  cases hc : contractCtree selected276 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected321 : Config := { cf321 with contract := [1, 2, 35] }
def program321 : List Step := [
  .join, .rotate 2, .join, .rotate 13, .fork, .rotate 11,
  .join, .rotate 1, .fork, .rotate 10, .join, .rotate 1,
  .fork, .rotate 8, .join, .rotate 8, .join, .rotate 2,
  .join, .rotate 10, .fork, .rotate 9, .fork, .rotate 5,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 1,
  .fork, .rotate 1, .fork, .fork, .rotate 3, .fork,
  .rotate 1, .fork, .rotate 2, .fork]
theorem reference321 : evaluate program321 = cfmap selected321 := evaluate_eq _
def table321 : Data 104 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cbedgf"
  nodes := "\u0005\u0019\u0001\u000c\u0003\u0006\u000b\u000f\u0007:\t*\u0004e\r\u0008\u0015#" ++
    "\u0011\u0016\u0013\u0000\u0014U\u0017\u0002\u001fC\u001b \u001d\u0010\u001eG!\u0012)" ++
    "5%H'>/=+6-0$91a3&.]72\nZ;,\u001aM?DA\u001cBQE\"(VINK@LROFPYS\u0018JbWT<^[8\\g_4Xfc" ++
    "\u000ed`"
  faces := "\u0002\u0015\u0004\u0019\u0000\u000c\u0008\u0005\n\u000f\u0006:\u000e\u0003\u0007" ++
    "e\u0012\u001f\u0014#\u0010\u0016\u0018\u0013\u0001U\u001c>\u001eC\u001a \"\u001d" ++
    "\u0011G&0(5$H,\u000b.=*62/49%a8-1]<\t+Z@)BM\u001bDFA!QJ'LV?NPKERTO\u0017YXISb\\;7^`[" ++
    "3gdW\rf_c"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered321 : numbered program321 = table321.map := by
  apply table321.eq_of_tables
  decide +kernel
def vertex321 : Fin 104 → Fin 23 := lookup ("BCBOBANANSNMAOASDEDPDCCPCOFGFWFEEWEPIJIRIHLMLVLKJ" ++
    "KJUJRKVKUMSMVGHGTGWWTWPHRHQHTTQTPPQPOQRQOVSVUUSUROROSSR")
def representative321 : Fin 23 → Fin 104 := lookupBase 0 ("\u0005\u0000\u0001\u0010\u0011" ++
    "\u001a\u001b)$%/*\u000b\u0006\u0003\u0013K'\tA3-\u001d")
def graph321 : SimpleGraph (Fin 23) :=
  ConfigurationFaceGraph.graph table321.map vertex321
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph321.Adj := by unfold graph321; infer_instance
def faces321 : ConfigurationFaceGraph.Presentation table321.map graph321 where
  vertex := vertex321
  representative := representative321
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization321 : Realization (cfmap selected321) table321 0 :=
  reference321 ▸
    ({
      numbering := (index program321).symm
      map_eq := numbered321
      point_eq := by decide +kernel } : Realization (evaluate program321) table321 0)
def ring321 : List (Fin 104) := [5, 0, 21, 16, 31, 26, 62, 41, 36, 48, 47, 42, 11, 6]
def boundary321 : List (Fin 23) := [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring321 : table321.map.cpring 0 = ring321 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace321 (et : List Color) :
    (cfmap selected321).map.RingTrace (cfring selected321).reverse et ↔
      KempeBoundarySplit.GraphTrace graph321 boundary321.reverse et := by
  rw [cfring, List.reverse_reverse, realization321.forwardRingTrace,
    cpring321, faces321.ringTrace_iff]
  rfl
def darts321 : List (Fin 104) := [12, 25, 98]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration321 : (ctrenum selected321.prog).map realization321.numbering =
    numberedKernelEdges program321 :=
  Realization.map_numbering_of_heq (n := 104) (t := table321) (p := 0)
    {
      numbering := (index program321).symm
      map_eq := numbered321
      point_eq := by decide +kernel } reference321 (kernelEdges_heq program321)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract321 : (cfcontract selected321).map realization321.numbering =
    darts321 := by
  unfold cfcontract
  erw [← listMask_map, enumeration321]
  decide +kernel
theorem contractTrace321 (et : List Color) :
    (cfmap selected321).map.CcRingTrace (cfcontract selected321)
      (cfring selected321).reverse et ↔
      ∃ k : faces321.ContractAssignment darts321,
        et = trace (boundary321.reverse.map k.val) := by
  rw [realization321.ccRingTrace, contract321, cfring, List.reverse_reverse,
    realization321.ring, cpring321, faces321.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid321 : (cfmap selected321).map.ValidContract
    (cfring selected321) (cfcontract selected321) := by
  have hs : (contractCtree selected321).isSome = true := by decide +kernel
  cases hc : contractCtree selected321 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected333 : Config := { cf333 with contract := [25] }
def program333 : List Step := [
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 1, .join, .rotate 8, .join, .rotate 1,
  .fork, .rotate 7, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 1, .fork, .rotate 1, .fork, .rotate 4,
  .join, .rotate 1, .fork, .rotate 4, .join, .rotate 1,
  .fork, .rotate 3, .fork, .rotate 1, .fork]
theorem reference333 : evaluate program333 = cfmap selected333 := evaluate_eq _
def table333 : Data 92 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z"
  nodes := "\u0005\u000f\u0001H\u0003>\u000b=\u0007\u000c\t\u0000\nR\r\u0002\u0015!\u0011" ++
    "\u0016\u0013\u001b\u0014%\u00179\u0019\u0006\u00101\u001d\"\u001f\u0012 5#\u0018+C'," ++
    ")\u001c*G-2/\u001e063$4:7\u001a8[;\u0008&M?DA(BQE.\u0004UINK@LYOF\u000eVSJTZWPX<"
  faces := "\u0002\u000b\u0004\u000f\u0000H\u0008\u001b\n=\u0006\u000c\u000e\t\u0001R\u0012" ++
    "\u001c\u0014!\u0010\u0016\u0018\u0013\u001a%\u00159\u001e+ 1\u0011\"$\u001f\u00175(>" ++
    "*C&,.)0G\u001d24/#683\u0019:<7\u0007[@\u0005BM'DFA-QJ\u0003LU?NPKEYT\rIVXSOZ;W"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered333 : numbered program333 = table333.map := by
  apply table333.eq_of_tables
  decide +kernel
def vertex333 : Fin 92 → Fin 20 := lookup ("EFESEDGHGPGFFPFSJKJTJIITIQIHKAKRKTTRTQBCBMBAAMALAR" ++
    "RLRQQLQHHLHPCDCNCMMNMLDSDODNNONLSPSOOPOLLP")
def representative333 : Fin 20 → Fin 92 := lookupBase 0 ("\u001d&'\u0005\u0000\u0001\u0006" ++
    "\u0007\u0015\u0010\u0011/)AK\t\u0019\u001f\u0003\u0013")
def graph333 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table333.map vertex333
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph333.Adj := by unfold graph333; infer_instance
def faces333 : ConfigurationFaceGraph.Presentation table333.map graph333 where
  vertex := vertex333
  representative := representative333
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization333 : Realization (cfmap selected333) table333 0 :=
  reference333 ▸
    ({
      numbering := (index program333).symm
      map_eq := numbered333
      point_eq := by decide +kernel } : Realization (evaluate program333) table333 0)
def ring333 : List (Fin 92) := [5, 0, 11, 6, 27, 21, 16, 28, 43, 38, 62]
def boundary333 : List (Fin 20) := [2, 1, 0, 10, 9, 8, 7, 6, 5, 4, 3]
theorem cpring333 : table333.map.cpring 0 = ring333 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace333 (et : List Color) :
    (cfmap selected333).map.RingTrace (cfring selected333).reverse et ↔
      KempeBoundarySplit.GraphTrace graph333 boundary333.reverse et := by
  rw [cfring, List.reverse_reverse, realization333.forwardRingTrace,
    cpring333, faces333.ringTrace_iff]
  rfl
def darts333 : List (Fin 92) := [91]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration333 : (ctrenum selected333.prog).map realization333.numbering =
    numberedKernelEdges program333 :=
  Realization.map_numbering_of_heq (n := 92) (t := table333) (p := 0)
    {
      numbering := (index program333).symm
      map_eq := numbered333
      point_eq := by decide +kernel } reference333 (kernelEdges_heq program333)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract333 : (cfcontract selected333).map realization333.numbering =
    darts333 := by
  unfold cfcontract
  erw [← listMask_map, enumeration333]
  decide +kernel
theorem contractTrace333 (et : List Color) :
    (cfmap selected333).map.CcRingTrace (cfcontract selected333)
      (cfring selected333).reverse et ↔
      ∃ k : faces333.ContractAssignment darts333,
        et = trace (boundary333.reverse.map k.val) := by
  rw [realization333.ccRingTrace, contract333, cfring, List.reverse_reverse,
    realization333.ring, cpring333, faces333.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid333 : (cfmap selected333).map.ValidContract
    (cfring selected333) (cfcontract selected333) := by
  have hs : (contractCtree selected333).isSome = true := by decide +kernel
  cases hc : contractCtree selected333 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected351 : Config := { cf351 with contract := [32] }
def program351 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 3,
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 4,
  .join, .rotate 1, .join, .rotate 7, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 2, .join, .rotate 8,
  .fork, .rotate 2, .fork, .fork, .rotate 1, .fork,
  .rotate 1, .fork, .rotate 2, .fork, .rotate 1, .fork]
theorem reference351 : evaluate program351 = cfmap selected351 := evaluate_eq _
def table351 : Data 96 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^"
  nodes := "\u0005A\u0001\u000c\u0003\u0006\u000b\u000f\u0007Q\t\u0010\u0004I\r\u0008\u0015U" ++
    "\u0011\u001c\u0013\u0016\u001b\u001f\u0017,\u00191\u0014V\u001d\u0018%7!&#+$;'<)" ++
    "\u0000\u001aY-2/ 0]385\"6B9(*E=F?\u0002:JC>@MG\u000eDNKHLRO\nP_S\u0012\u001eZW.X^[4" ++
    "\\T"
  faces := "\u0002+\u0004A\u0000\u000c\u0008\u0005\n\u000f\u0006Q\u000e\u0003\u0007I\u0012" ++
    "\u000b\u0014U\u0010\u001c\u0018\u0015\u001a\u001f\u0016,\u001e\u0013\u0017V\"1$7 &(#" ++
    "*;%<.\u00190Y\u001b24/6]!8:5'B>)@E\u0001FD9=JH?\rMLCGNPK\tRTO\u0011_X\u001d-Z\\W3^S["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered351 : numbered program351 = table351.map := by
  apply table351.eq_of_tables
  decide +kernel
def vertex351 : Fin 96 → Fin 21 := lookup ("EDETEFGFGQGHFTFQIHIRIJKJKUKLJRJUBABNBCCNCOCDLULSLA" ++
    "ASAMANNMNODODPDTOMOPTPTQPMPQQMQHHMHRURUSSRSMMR")
def representative351 : Fin 21 → Fin 96 := lookupBase 0 ("! %\u0001\u0000\u0005\u0006\u000b" ++
    "\u0010\u0015\u0016\u001b5#)?\t\u0013/\u0003\u0019")
def graph351 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table351.map vertex351
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph351.Adj := by unfold graph351; infer_instance
def faces351 : ConfigurationFaceGraph.Presentation table351.map graph351 where
  vertex := vertex351
  representative := representative351
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization351 : Realization (cfmap selected351) table351 0 :=
  reference351 ▸
    ({
      numbering := (index program351).symm
      map_eq := numbered351
      point_eq := by decide +kernel } : Realization (evaluate program351) table351 0)
def ring351 : List (Fin 96) := [5, 0, 43, 37, 32, 49, 27, 22, 21, 16, 11, 6]
def boundary351 : List (Fin 21) := [6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5]
theorem cpring351 : table351.map.cpring 0 = ring351 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace351 (et : List Color) :
    (cfmap selected351).map.RingTrace (cfring selected351).reverse et ↔
      KempeBoundarySplit.GraphTrace graph351 boundary351.reverse et := by
  rw [cfring, List.reverse_reverse, realization351.forwardRingTrace,
    cpring351, faces351.ringTrace_iff]
  rfl
def darts351 : List (Fin 96) := [78]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration351 : (ctrenum selected351.prog).map realization351.numbering =
    numberedKernelEdges program351 :=
  Realization.map_numbering_of_heq (n := 96) (t := table351) (p := 0)
    {
      numbering := (index program351).symm
      map_eq := numbered351
      point_eq := by decide +kernel } reference351 (kernelEdges_heq program351)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract351 : (cfcontract selected351).map realization351.numbering =
    darts351 := by
  unfold cfcontract
  erw [← listMask_map, enumeration351]
  decide +kernel
theorem contractTrace351 (et : List Color) :
    (cfmap selected351).map.CcRingTrace (cfcontract selected351)
      (cfring selected351).reverse et ↔
      ∃ k : faces351.ContractAssignment darts351,
        et = trace (boundary351.reverse.map k.val) := by
  rw [realization351.ccRingTrace, contract351, cfring, List.reverse_reverse,
    realization351.ring, cpring351, faces351.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid351 : (cfmap selected351).map.ValidContract
    (cfring selected351) (cfcontract selected351) := by
  have hs : (contractCtree selected351).isSome = true := by decide +kernel
  cases hc : contractCtree selected351 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected353 : Config := { cf353 with contract := [29] }
def program353 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 1, .join, .rotate 8, .join, .rotate 1,
  .fork, .rotate 8, .join, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 1, .fork, .rotate 5, .fork, .rotate 4,
  .join, .rotate 4, .fork, .rotate 2, .fork, .fork]
theorem reference353 : evaluate program353 = cfmap selected353 := evaluate_eq _
def table353 : Data 96 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^"
  nodes := "\u0005\u000f\u00016\u0003,\u000bQ\u0007\u000c\t\u0000\nH\r\u0002\u0015\u001f" ++
    "\u0011L\u0013\u0006\u001bG\u0017\u001c\u0019\u0010\u001aR\u001d\u0012%1!&#+$5'C)" ++
    "\u0016 ;-2/\"0?3(\u0004K7<9.:@=4>DA*B_E\u0018\u000eYI8\u0014UMVO\u0008\u001eZSNP]WJT" ++
    "^[X\\F"
  faces := "\u0002\u000b\u0004\u000f\u00006\u0008\u0015\nQ\u0006\u000c\u000e\t\u0001H\u0012" ++
    "\u001b\u0014\u001f\u0010L\u0018+\u001aG\u0016\u001c\u001e\u0019\u0011R\",$1 &(#*5%C." ++
    "\u00050;!24/'?8\u0003:K-<>93@B=)DFA\u0017_J\r7YN\u0013PU\u0007VT\u001dMZXOI]\\SW^E["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered353 : numbered program353 = table353.map := by
  apply table353.eq_of_tables
  decide +kernel
def vertex353 : Fin 96 → Fin 21 := lookup ("BCBNBADEDODCCOCNFGFTFEHIHQHGGQGTKLKUKJJUJRJILALSLU" ++
    "USURANAMASSMSRRMRIIMIQNONMETEPEOTQTPOPOMPQPMMQ")
def representative353 : Fin 21 → Fin 96 := lookupBase 0 ("\u0005\u0000\u0001\u0006\u0007\u0010" ++
    "\u0011\u0016\u0017% !9\u0003\tO\u0019)/\u0013#")
def graph353 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table353.map vertex353
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph353.Adj := by unfold graph353; infer_instance
def faces353 : ConfigurationFaceGraph.Presentation table353.map graph353 where
  vertex := vertex353
  representative := representative353
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization353 : Realization (cfmap selected353) table353 0 :=
  reference353 ▸
    ({
      numbering := (index program353).symm
      map_eq := numbered353
      point_eq := by decide +kernel } : Realization (evaluate program353) table353 0)
def ring353 : List (Fin 96) := [5, 0, 11, 6, 21, 16, 27, 22, 43, 37, 32, 44]
def boundary353 : List (Fin 21) := [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring353 : table353.map.cpring 0 = ring353 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace353 (et : List Color) :
    (cfmap selected353).map.RingTrace (cfring selected353).reverse et ↔
      KempeBoundarySplit.GraphTrace graph353 boundary353.reverse et := by
  rw [cfring, List.reverse_reverse, realization353.forwardRingTrace,
    cpring353, faces353.ringTrace_iff]
  rfl
def darts353 : List (Fin 96) := [95]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration353 : (ctrenum selected353.prog).map realization353.numbering =
    numberedKernelEdges program353 :=
  Realization.map_numbering_of_heq (n := 96) (t := table353) (p := 0)
    {
      numbering := (index program353).symm
      map_eq := numbered353
      point_eq := by decide +kernel } reference353 (kernelEdges_heq program353)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract353 : (cfcontract selected353).map realization353.numbering =
    darts353 := by
  unfold cfcontract
  erw [← listMask_map, enumeration353]
  decide +kernel
theorem contractTrace353 (et : List Color) :
    (cfmap selected353).map.CcRingTrace (cfcontract selected353)
      (cfring selected353).reverse et ↔
      ∃ k : faces353.ContractAssignment darts353,
        et = trace (boundary353.reverse.map k.val) := by
  rw [realization353.ccRingTrace, contract353, cfring, List.reverse_reverse,
    realization353.ring, cpring353, faces353.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid353 : (cfmap selected353).map.ValidContract
    (cfring selected353) (cfcontract selected353) := by
  have hs : (contractCtree selected353).isSome = true := by decide +kernel
  cases hc : contractCtree selected353 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected373 : Config := { cf373 with contract := [33] }
def program373 : List Step := [
  .join, .rotate 2, .join, .rotate 12, .fork, .rotate 3,
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 3,
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 2,
  .join, .rotate 1, .join, .rotate 1, .fork, .rotate 2,
  .join, .rotate 1, .fork, .rotate 7, .fork, .rotate 1,
  .fork, .rotate 1, .fork, .rotate 1, .fork, .rotate 2,
  .fork, .rotate 1, .fork]
theorem reference373 : evaluate program373 = cfmap selected373 := evaluate_eq _
def table373 : Data 100 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cb"
  nodes := "\u0005;\u0001\u000c\u0003\u0006\u000b\u000f\u0007@\t\u0010\u0004?\r\u0008\u0015E" ++
    "\u0011\u001c\u0013\u0016\u001b\u001f\u0017U\u0019 \u0014I\u001d\u0018%Y!,#&+/'0)5$Z-" ++
    "(*]163\u00004a7<9\u0002:J=\u000e\nMAFC\u0012DQG\u001e>NKBLROHPVS\u001aTcW\".^[2\\b_8" ++
    "`X"
  faces := "\u00025\u0004;\u0000\u000c\u0008\u0005\n\u000f\u0006@\u000e\u0003\u0007?\u0012" ++
    "\u000b\u0014E\u0010\u001c\u0018\u0015\u001a\u001f\u0016U\u001e\u0013\u0017I\"\u001b$" ++
    "Y ,(%*/&0.#'Z2)4]+683:a\u0001<>9\rJB\tDM\u0011FHC\u001dQL=ANPKGRTO\u0019VXS!c\\-1^`[" ++
    "7bW_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered373 : numbered program373 = table373.map := by
  apply table373.eq_of_tables
  decide +kernel
def vertex373 : Fin 100 → Fin 22 := lookup ("BABOBCDCDPDECOCPFEFUFGHGHRHIGUGRJIJSJKLKLVLMKSKVM" ++
    "VMTMAATANAOONOPEPEQEUUQURPNPQQNQRRNRIINISVSVTTSTNNS")
def representative373 : Fin 22 → Fin 100 := lookupBase 0 ("\u0001\u0000\u0005\u0006\u000b" ++
    "\u0010\u0015\u0016\u001b %&+9\u0003\tC\u0019#3\u0013)")
def graph373 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table373.map vertex373
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph373.Adj := by unfold graph373; infer_instance
def faces373 : ConfigurationFaceGraph.Presentation table373.map graph373 where
  vertex := vertex373
  representative := representative373
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization373 : Realization (cfmap selected373) table373 0 :=
  reference373 ▸
    ({
      numbering := (index program373).symm
      map_eq := numbered373
      point_eq := by decide +kernel } : Realization (evaluate program373) table373 0)
def ring373 : List (Fin 100) := [5, 0, 53, 43, 38, 37, 32, 27, 22, 21, 16, 11, 6]
def boundary373 : List (Fin 22) := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 1, 2]
theorem cpring373 : table373.map.cpring 0 = ring373 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace373 (et : List Color) :
    (cfmap selected373).map.RingTrace (cfring selected373).reverse et ↔
      KempeBoundarySplit.GraphTrace graph373 boundary373.reverse et := by
  rw [cfring, List.reverse_reverse, realization373.forwardRingTrace,
    cpring373, faces373.ringTrace_iff]
  rfl
def darts373 : List (Fin 100) := [82]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration373 : (ctrenum selected373.prog).map realization373.numbering =
    numberedKernelEdges program373 :=
  Realization.map_numbering_of_heq (n := 100) (t := table373) (p := 0)
    {
      numbering := (index program373).symm
      map_eq := numbered373
      point_eq := by decide +kernel } reference373 (kernelEdges_heq program373)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract373 : (cfcontract selected373).map realization373.numbering =
    darts373 := by
  unfold cfcontract
  erw [← listMask_map, enumeration373]
  decide +kernel
theorem contractTrace373 (et : List Color) :
    (cfmap selected373).map.CcRingTrace (cfcontract selected373)
      (cfring selected373).reverse et ↔
      ∃ k : faces373.ContractAssignment darts373,
        et = trace (boundary373.reverse.map k.val) := by
  rw [realization373.ccRingTrace, contract373, cfring, List.reverse_reverse,
    realization373.ring, cpring373, faces373.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid373 : (cfmap selected373).map.ValidContract
    (cfring selected373) (cfcontract selected373) := by
  have hs : (contractCtree selected373).isSome = true := by decide +kernel
  cases hc : contractCtree selected373 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected525 : Config := { cf525 with contract := [3, 10, 35] }
def program525 : List Step := [
  .join, .rotate 2, .join, .rotate 12, .fork, .rotate 3,
  .join, .rotate 11, .fork, .rotate 3, .join, .rotate 2,
  .join, .rotate 10, .fork, .rotate 5, .join, .rotate 7,
  .join, .rotate 1, .join, .rotate 1, .fork, .rotate 7,
  .fork, .rotate 1, .fork, .rotate 6, .join, .rotate 6,
  .fork, .rotate 2, .fork, .fork, .rotate 3, .fork,
  .fork]
theorem reference525 : evaluate program525 = cfmap selected525 := evaluate_eq _
def table525 : Data 100 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cb"
  nodes := "\u0005/\u0001\u000c\u0003\u0006\u000b\u000f\u0007\u0016\t\u0010\u0004]\r\u0008" ++
    "\u0015\u0019\u0011H\u0013\u001a\nN\u0017\u0012\u001fM\u001b&\u001d %)!0#5\u001e@'\"" ++
    "\u0000?+Z-\u0002$C163;4G7<9*:^=,(DA2BUE8\u0014QIRK\u001c\u0018VOJLYSFPcWT.a[\u000e>b" ++
    "_\\`X"
  faces := "\u0002*\u0004/\u0000\u000c\u0008\u0005\n\u000f\u0006\u0016\u000e\u0003\u0007]" ++
    "\u0012\u000b\u0014\u0019\u0010H\u0018\t\u0011N\u001c\u0015\u001eM\u001a&\"\u001f$) 0" ++
    "(\u001d!@,;.?\u0001Z2#4C%683:G5<>9+^B'1DFA7UJ\u0013LQ\u001bRP\u0017IVTKEYXOSc\\-\ra`" ++
    "=[bW_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered525 : numbered program525 = table525.map := by
  apply table525.eq_of_tables
  decide +kernel
def vertex525 : Fin 100 → Fin 22 := lookup ("LMLVLKJKJRJIKVKRHIHUHGIRIUFGFPFEDEDTDCEPETMAMSMVC" ++
    "TCOCBBOBNBAANASTPTOOPONGUGQGPURUQPQPNQRQNVSVRSNSRRN")
def representative525 : Fin 22 → Fin 100 := lookupBase 0 ("+5% \u001f\u001a\u0015\u0010\u000b" ++
    "\u0006\u0005\u0000\u000193\u001dK\t-#\u0013\u0003")
def graph525 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table525.map vertex525
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph525.Adj := by unfold graph525; infer_instance
def faces525 : ConfigurationFaceGraph.Presentation table525.map graph525 where
  vertex := vertex525
  representative := representative525
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization525 : Realization (cfmap selected525) table525 0 :=
  reference525 ▸
    ({
      numbering := (index program525).symm
      map_eq := numbered525
      point_eq := by decide +kernel } : Realization (evaluate program525) table525 0)
def ring525 : List (Fin 100) := [5, 0, 42, 59, 53, 37, 32, 31, 26, 21, 16, 11, 6]
def boundary525 : List (Fin 22) := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 12, 11, 10]
theorem cpring525 : table525.map.cpring 0 = ring525 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace525 (et : List Color) :
    (cfmap selected525).map.RingTrace (cfring selected525).reverse et ↔
      KempeBoundarySplit.GraphTrace graph525 boundary525.reverse et := by
  rw [cfring, List.reverse_reverse, realization525.forwardRingTrace,
    cpring525, faces525.ringTrace_iff]
  rfl
def darts525 : List (Fin 100) := [8, 78, 99]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration525 : (ctrenum selected525.prog).map realization525.numbering =
    numberedKernelEdges program525 :=
  Realization.map_numbering_of_heq (n := 100) (t := table525) (p := 0)
    {
      numbering := (index program525).symm
      map_eq := numbered525
      point_eq := by decide +kernel } reference525 (kernelEdges_heq program525)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract525 : (cfcontract selected525).map realization525.numbering =
    darts525 := by
  unfold cfcontract
  erw [← listMask_map, enumeration525]
  decide +kernel
theorem contractTrace525 (et : List Color) :
    (cfmap selected525).map.CcRingTrace (cfcontract selected525)
      (cfring selected525).reverse et ↔
      ∃ k : faces525.ContractAssignment darts525,
        et = trace (boundary525.reverse.map k.val) := by
  rw [realization525.ccRingTrace, contract525, cfring, List.reverse_reverse,
    realization525.ring, cpring525, faces525.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid525 : (cfmap selected525).map.ValidContract
    (cfring selected525) (cfcontract selected525) := by
  have hs : (contractCtree selected525).isSome = true := by decide +kernel
  cases hc : contractCtree selected525 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected534 : Config := { cf534 with contract := [13, 20, 30] }
def program534 : List Step := [
  .join, .rotate 4, .join, .rotate 13, .join, .rotate 13,
  .join, .rotate 13, .fork, .rotate 11, .join, .rotate 1,
  .fork, .rotate 10, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 9,
  .fork, .rotate 6, .fork, .rotate 1, .fork, .rotate 5,
  .join, .rotate 1, .fork, .rotate 4, .fork, .fork,
  .rotate 1, .fork, .rotate 1, .fork]
theorem reference534 : evaluate program534 = cfmap selected534 := evaluate_eq _
def table534 : Data 104 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cbedgf"
  nodes := "\u0005%\u0001\u0018\u0003\u0012\u000b\u0011\u0007@\t6\u0006\u0017\rZ\u000f\u0008" ++
    "\u000c\u001b\u0013K\u0015\u000e\u0004G\u0019\u0014!/\u001d\"\u001f\u0000 D#\u0002+Q'" ++
    ",)\u001c*U-\u001e5?1L3&;C7<90:Y=2\nVA8$HE\u001aFgI\u00164aMRO(PeS.B]W>\u0010^[X\\b_N" ++
    "`fcTdJ"
  faces := "\u0002!\u0004%\u0000\u0018\u0008\u000c\n\u0011\u0006@\u000e\u0012\u0010\u0017" ++
    "\u0007Z\u0014\u0005\u0016\u001b\rK\u001a\u0003\u0013G\u001e+ /\u001c\"$\u001f\u0001D" ++
    "(5*Q&,.)\u001dU2;4?0L8\u000b:C6<>91YB\t7VF#\u0019HJE\u0015gN3Pa'RTO-eXA=]\\\u000fW^`" ++
    "[Mbd_SfIc"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered534 : numbered program534 = table534.map := by
  apply table534.eq_of_tables
  decide +kernel
def vertex534 : Fin 104 → Fin 23 := lookup ("DEDUDCNANTNMABAOATBCBPBOCUCPFGFQFEEQEUHIHVHGGVGQJ" ++
    "KJSJILMLWLKKWKSMTMWUQUPPQPOISIRIVVRVQWTWSTOTSSOSRRORQQO")
def representative534 : Fin 23 → Fin 104 := lookupBase 0 ("\u0007\r\u0005\u0000\u0001\u001c" ++
    "\u001d&'016\u000b\u0006\u000f\u0015\u001fO3\t\u0003)9")
def graph534 : SimpleGraph (Fin 23) :=
  ConfigurationFaceGraph.graph table534.map vertex534
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph534.Adj := by unfold graph534; infer_instance
def faces534 : ConfigurationFaceGraph.Presentation table534.map graph534 where
  vertex := vertex534
  representative := representative534
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization534 : Realization (cfmap selected534) table534 0 :=
  reference534 ▸
    ({
      numbering := (index program534).symm
      map_eq := numbered534
      point_eq := by decide +kernel } : Realization (evaluate program534) table534 0)
def ring534 : List (Fin 104) := [5, 0, 33, 28, 43, 38, 53, 48, 59, 54, 11, 6, 12, 18]
def boundary534 : List (Fin 23) := [1, 0, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2]
theorem cpring534 : table534.map.cpring 0 = ring534 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace534 (et : List Color) :
    (cfmap selected534).map.RingTrace (cfring selected534).reverse et ↔
      KempeBoundarySplit.GraphTrace graph534 boundary534.reverse et := by
  rw [cfring, List.reverse_reverse, realization534.forwardRingTrace,
    cpring534, faces534.ringTrace_iff]
  rfl
def darts534 : List (Fin 104) := [30, 85, 103]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration534 : (ctrenum selected534.prog).map realization534.numbering =
    numberedKernelEdges program534 :=
  Realization.map_numbering_of_heq (n := 104) (t := table534) (p := 0)
    {
      numbering := (index program534).symm
      map_eq := numbered534
      point_eq := by decide +kernel } reference534 (kernelEdges_heq program534)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract534 : (cfcontract selected534).map realization534.numbering =
    darts534 := by
  unfold cfcontract
  erw [← listMask_map, enumeration534]
  decide +kernel
theorem contractTrace534 (et : List Color) :
    (cfmap selected534).map.CcRingTrace (cfcontract selected534)
      (cfring selected534).reverse et ↔
      ∃ k : faces534.ContractAssignment darts534,
        et = trace (boundary534.reverse.map k.val) := by
  rw [realization534.ccRingTrace, contract534, cfring, List.reverse_reverse,
    realization534.ring, cpring534, faces534.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid534 : (cfmap selected534).map.ValidContract
    (cfring selected534) (cfcontract selected534) := by
  have hs : (contractCtree selected534).isSome = true := by decide +kernel
  cases hc : contractCtree selected534 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.TriangleChainCInputs
