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

namespace FourColor.TriangleChainGInputs

open ExecutableConfiguration ConfigurationTable
set_option maxRecDepth 32768


def selected020 : Config := { cf020 with contract := [1, 2, 8, 9] }
def program020 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 7,
  .join, .rotate 2, .join, .rotate 9, .fork, .rotate 5,
  .fork, .rotate 3, .join, .rotate 7, .join, .rotate 7,
  .fork, .fork, .fork, .rotate 3, .fork, .rotate 1,
  .fork, .rotate 2, .fork]
theorem reference020 : evaluate program020 = cfmap selected020 := evaluate_eq _
def table020 : Data 90 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX"
  nodes := "\u0005\u000f\u0001:\u00034\u000b\u0019\u0007\u000c\t\u0000\n3\r\u0002\u0015D" ++
    "\u0011\u0016\u0013\u0006\u00140\u0017\u0008\u001f+\u001bH\u001d\u0010%9!,#&\u001a/'S" ++
    ")\u001c$O-(\u0018@1\u000e ?5L7\"\u0004C;W=62GA<\u0012KEB\u001eTIF8PM.NYQ*JXU>VR"
  faces := "\u0002\u000b\u0004\u000f\u0000:\u0008\u0015\n\u0019\u0006\u000c\u000e\t\u00013" ++
    "\u0012\u001f\u0014D\u0010\u0016\u0018\u0013\u00070\u001c&\u001e+\u001aH\"4$9 ,(%*/" ++
    "\u001bS.#'O2\u0017\r@6\u00058?!L<\u0003>C5WB1;GF\u0011AKJ\u001dETN7-PRM)YVI=XQU"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered020 : numbered program020 = table020.map := by
  apply table020.eq_of_tables
  decide +kernel
def vertex020 : Fin 90 → Fin 20 := lookup ("BCBNBADEDRDCCRCNFGFOFEEOERHIHPHGKLKTKJIJISIPJTJSRO" ++
    "RNLALQLTANAMAQNONMOGOMGPGMTQTSSQSPMPMQQP")
def representative020 : Fin 20 → Fin 90 := lookupBase 0 ("\u0005\u0000\u0001\u0006\u0007\u0010" ++
    "\u0011\u001a\u001b% !=\u0003\u0013\u001d7\t)#")
def graph020 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table020.map vertex020
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph020.Adj := by unfold graph020; infer_instance
def faces020 : ConfigurationFaceGraph.Presentation table020.map graph020 where
  vertex := vertex020
  representative := representative020
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 6) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization020 : Realization (cfmap selected020) table020 0 :=
  reference020 ▸
    ({
      numbering := (index program020).symm
      map_eq := numbered020
      point_eq := by decide +kernel } : Realization (evaluate program020) table020 0)
def ring020 : List (Fin 90) := [5, 0, 11, 6, 21, 16, 31, 26, 38, 37, 32, 52]
def boundary020 : List (Fin 20) := [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring020 : table020.map.cpring 0 = ring020 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace020 (et : List Color) :
    (cfmap selected020).map.RingTrace (cfring selected020).reverse et ↔
      KempeBoundarySplit.GraphTrace graph020 boundary020.reverse et := by
  rw [cfring, List.reverse_reverse, realization020.forwardRingTrace,
    cpring020, faces020.ringTrace_iff]
  rfl
def darts020 : List (Fin 90) := [58, 15, 22, 68]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration020 : (ctrenum selected020.prog).map realization020.numbering =
    numberedKernelEdges program020 :=
  Realization.map_numbering_of_heq (n := 90) (t := table020) (p := 0)
    {
      numbering := (index program020).symm
      map_eq := numbered020
      point_eq := by decide +kernel } reference020 (kernelEdges_heq program020)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract020 : (cfcontract selected020).map realization020.numbering =
    darts020 := by
  unfold cfcontract
  erw [← listMask_map, enumeration020]
  decide +kernel
theorem contractTrace020 (et : List Color) :
    (cfmap selected020).map.CcRingTrace (cfcontract selected020)
      (cfring selected020).reverse et ↔
      ∃ k : faces020.ContractAssignment darts020,
        et = trace (boundary020.reverse.map k.val) := by
  rw [realization020.ccRingTrace, contract020, cfring, List.reverse_reverse,
    realization020.ring, cpring020, faces020.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid020 : (cfmap selected020).map.ValidContract
    (cfring selected020) (cfcontract selected020) := by
  have hs : (contractCtree selected020).isSome = true := by decide +kernel
  cases hc : contractCtree selected020 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected023 : Config := { cf023 with contract := [1, 2, 8, 9] }
def program023 : List Step := [
  .join, .rotate 2, .join, .rotate 12, .fork, .rotate 3,
  .join, .rotate 11, .fork, .rotate 3, .join, .rotate 2,
  .join, .rotate 10, .fork, .rotate 3, .join, .rotate 9,
  .fork, .rotate 5, .fork, .rotate 6, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 3, .fork, .rotate 2, .fork, .rotate 1,
  .fork]
theorem reference023 : evaluate program023 = cfmap selected023 := evaluate_eq _
def table023 : Data 94 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\"
  nodes := "\u0005C\u0001\u000c\u0003\u0006\u000b\u000f\u0007\u0016\t\u0010\u00044\r\u0008" ++
    "\u0015\u0019\u0011K\u0013\u001a\n7\u0017\u0012\u001fO\u001b&\u001d %)!0#*\u001e['\"/" ++
    "3+8-=$P1,\u000eG5\u0018.S9>;\u0000<T?DA\u0002BHE6FLI\u0014JWM\u001c2]Q:@XUNV\\Y(ZR"
  faces := "\u0002=\u0004C\u0000\u000c\u0008\u0005\n\u000f\u0006\u0016\u000e\u0003\u00074" ++
    "\u0012\u000b\u0014\u0019\u0010K\u0018\t\u00117\u001c\u0015\u001eO\u001a&\"\u001f$) 0" ++
    "(\u001d![,%.3*82#+P6\r\u0017G:-<S/>@;BT\u0001DFA5HJE\u0013LNI\u001bWR19]V?MXZU'\\QY"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered023 : numbered program023 = table023.map := by
  apply table023.eq_of_tables
  decide +kernel
def vertex023 : Fin 94 → Fin 21 := lookup ("BABOBCDCDSDECOCSFEFPFGESEPHGHQHIJIJTJKIQITLKLULMKT" ++
    "KUSOSPMUMRMAARANAOONOPPNPGGNGQUTURNRNQQRQTTR")
def representative023 : Fin 21 → Fin 94 := lookupBase 0 ("\u0001\u0000\u0005\u0006\u000b\u0010" ++
    "\u0015\u001a\u001f %*/A\u0003\u0013\u001d;\t#-")
def graph023 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table023.map vertex023
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph023.Adj := by unfold graph023; infer_instance
def faces023 : ConfigurationFaceGraph.Presentation table023.map graph023 where
  vertex := vertex023
  representative := representative023
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 6) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization023 : Realization (cfmap selected023) table023 0 :=
  reference023 ▸
    ({
      numbering := (index program023).symm
      map_eq := numbered023
      point_eq := by decide +kernel } : Realization (evaluate program023) table023 0)
def ring023 : List (Fin 94) := [5, 0, 61, 47, 42, 37, 32, 31, 26, 21, 16, 11, 6]
def boundary023 : List (Fin 21) := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 1, 2]
theorem cpring023 : table023.map.cpring 0 = ring023 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace023 (et : List Color) :
    (cfmap selected023).map.RingTrace (cfring selected023).reverse et ↔
      KempeBoundarySplit.GraphTrace graph023 boundary023.reverse et := by
  rw [cfring, List.reverse_reverse, realization023.forwardRingTrace,
    cpring023, faces023.ringTrace_iff]
  rfl
def darts023 : List (Fin 94) := [12, 67, 75, 25]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration023 : (ctrenum selected023.prog).map realization023.numbering =
    numberedKernelEdges program023 :=
  Realization.map_numbering_of_heq (n := 94) (t := table023) (p := 0)
    {
      numbering := (index program023).symm
      map_eq := numbered023
      point_eq := by decide +kernel } reference023 (kernelEdges_heq program023)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract023 : (cfcontract selected023).map realization023.numbering =
    darts023 := by
  unfold cfcontract
  erw [← listMask_map, enumeration023]
  decide +kernel
theorem contractTrace023 (et : List Color) :
    (cfmap selected023).map.CcRingTrace (cfcontract selected023)
      (cfring selected023).reverse et ↔
      ∃ k : faces023.ContractAssignment darts023,
        et = trace (boundary023.reverse.map k.val) := by
  rw [realization023.ccRingTrace, contract023, cfring, List.reverse_reverse,
    realization023.ring, cpring023, faces023.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid023 : (cfmap selected023).map.ValidContract
    (cfring selected023) (cfcontract selected023) := by
  have hs : (contractCtree selected023).isSome = true := by decide +kernel
  cases hc : contractCtree selected023 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected114 : Config := { cf114 with contract := [25] }
def program114 : List Step := [
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 3,
  .join, .rotate 9, .fork, .rotate 4, .join, .rotate 8,
  .join, .rotate 2, .join, .rotate 8, .fork, .rotate 3,
  .join, .rotate 7, .join, .rotate 7, .fork, .fork,
  .fork, .fork, .rotate 3, .fork, .fork]
theorem reference114 : evaluate program114 = cfmap selected114 := evaluate_eq _
def table114 : Data 86 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUT"
  nodes := "\u00055\u0001\u000c\u0003\u0006\u000b\u000f\u0007\u0016\t\u0010\u0004O\r\u0008" ++
    "\u0015\u0019\u0011D\u0013 \nH\u0017\u0012\u001f%\u001b&\u001d+\u001a@!,#\u001c\u001e" ++
    "/'6)0$<-(\u0000;1L3\u0002*?7P92.C=8\"GA>\u0014KEB\u0018UIF4SM\u000e:TQNRJ"
  faces := "\u00020\u00045\u0000\u000c\u0008\u0005\n\u000f\u0006\u0016\u000e\u0003\u0007O" ++
    "\u0012\u000b\u0014\u0019\u0010D\u0018\t\u0011H\u001c \u001e%\u001a&\"\u0015$@\u001b," ++
    "(\u001d*/\u001f6.#'<2+4;\u0001L8):?1P>-7CB!=GF\u0013AKJ\u0017EUN3\rSR9MTIQ"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered114 : numbered program114 = table114.map := by
  apply table114.eq_of_tables
  decide +kernel
def vertex114 : Fin 86 → Fin 19 := lookup ("FGFRFEDEDNDCERENBCBMBACNCMJKJSJIKAKQKSISIPIHSQSPGH" ++
    "GOGRHPHLHOPQPLQAQLAMALMNMLRORNOLONNL")
def representative114 : Fin 19 → Fin 86 := lookupBase 0 ("\u0015\u0010\u000b\u0006\u0005\u0000" ++
    "\u0001+\u001f\u001a\u001b9\u0013\t3)#\u0003\u001d")
def graph114 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table114.map vertex114
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph114.Adj := by unfold graph114; infer_instance
def faces114 : ConfigurationFaceGraph.Presentation table114.map graph114 where
  vertex := vertex114
  representative := representative114
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization114 : Realization (cfmap selected114) table114 0 :=
  reference114 ▸
    ({
      numbering := (index program114).symm
      map_eq := numbered114
      point_eq := by decide +kernel } : Realization (evaluate program114) table114 0)
def ring114 : List (Fin 86) := [5, 0, 48, 43, 31, 26, 32, 21, 16, 11, 6]
def boundary114 : List (Fin 19) := [3, 2, 1, 0, 10, 9, 8, 7, 6, 5, 4]
theorem cpring114 : table114.map.cpring 0 = ring114 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace114 (et : List Color) :
    (cfmap selected114).map.RingTrace (cfring selected114).reverse et ↔
      KempeBoundarySplit.GraphTrace graph114 boundary114.reverse et := by
  rw [cfring, List.reverse_reverse, realization114.forwardRingTrace,
    cpring114, faces114.ringTrace_iff]
  rfl
def darts114 : List (Fin 86) := [80]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration114 : (ctrenum selected114.prog).map realization114.numbering =
    numberedKernelEdges program114 :=
  Realization.map_numbering_of_heq (n := 86) (t := table114) (p := 0)
    {
      numbering := (index program114).symm
      map_eq := numbered114
      point_eq := by decide +kernel } reference114 (kernelEdges_heq program114)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract114 : (cfcontract selected114).map realization114.numbering =
    darts114 := by
  unfold cfcontract
  erw [← listMask_map, enumeration114]
  decide +kernel
theorem contractTrace114 (et : List Color) :
    (cfmap selected114).map.CcRingTrace (cfcontract selected114)
      (cfring selected114).reverse et ↔
      ∃ k : faces114.ContractAssignment darts114,
        et = trace (boundary114.reverse.map k.val) := by
  rw [realization114.ccRingTrace, contract114, cfring, List.reverse_reverse,
    realization114.ring, cpring114, faces114.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid114 : (cfmap selected114).map.ValidContract
    (cfring selected114) (cfcontract selected114) := by
  have hs : (contractCtree selected114).isSome = true := by decide +kernel
  cases hc : contractCtree selected114 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected129 : Config := { cf129 with contract := [26] }
def program129 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 5,
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 3,
  .join, .rotate 9, .fork, .rotate 5, .join, .rotate 8,
  .fork, .rotate 3, .join, .rotate 7, .join, .rotate 7,
  .fork, .fork, .fork, .fork, .rotate 3, .fork,
  .fork]
theorem reference129 : evaluate program129 = cfmap selected129 := evaluate_eq _
def table129 : Data 90 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX"
  nodes := "\u0005D\u0001\u000c\u0003\u0006\u000b\u000f\u0007*\t/\u00040\r\u0008\u00159\u0011" ++
    "\u001c\u0013\u0016\u001b\u001f\u0017&\u0019 \u0014S\u001d\u0018%)!H#\u0000\u001aL'\"" ++
    "\n3+:-4\u000e@1,\u0010?5P7\u0012.C;T=62GA<\u0002KEB$OIF(YMJ8WQ\u001e>XURVN"
  faces := "\u0002%\u0004D\u0000\u000c\u0008\u0005\n\u000f\u0006*\u000e\u0003\u00070\u00124" ++
    "\u00149\u0010\u001c\u0018\u0015\u001a\u001f\u0016&\u001e\u0013\u0017S\"\u001b$) H(" ++
    "\u0019!L,\t.3\u000b:2\r+@6/8?\u0011P<->C5TB1;GF\u0001AKJ#EON'IYR7\u001dWV=QXMU"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered129 : numbered program129 = table129.map := by
  apply table129.eq_of_tables
  decide +kernel
def vertex129 : Fin 90 → Fin 20 := lookup ("LALRLKJKJTJIKRKTFGFSFEDEDODCESEOBCBNBACOCNITIQIHTR" ++
    "TQGHGPGSHQHMHPQRQMRARMANAMNONMSPSOPMPOOM")
def representative129 : Fin 20 → Fin 90 := lookupBase 0 ("\u0001 \u001b\u0016\u0015\u0010" ++
    "\u0011/\u000b\u0006\u0005\u0000=#\u00197-\u0003\u0013\t")
def graph129 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table129.map vertex129
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph129.Adj := by unfold graph129; infer_instance
def faces129 : ConfigurationFaceGraph.Presentation table129.map graph129 where
  vertex := vertex129
  representative := representative129
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization129 : Realization (cfmap selected129) table129 0 :=
  reference129 ▸
    ({
      numbering := (index program129).symm
      map_eq := numbered129
      point_eq := by decide +kernel } : Realization (evaluate program129) table129 0)
def ring129 : List (Fin 90) := [5, 0, 37, 32, 27, 22, 21, 16, 52, 47, 11, 6]
def boundary129 : List (Fin 20) := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 10]
theorem cpring129 : table129.map.cpring 0 = ring129 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace129 (et : List Color) :
    (cfmap selected129).map.RingTrace (cfring selected129).reverse et ↔
      KempeBoundarySplit.GraphTrace graph129 boundary129.reverse et := by
  rw [cfring, List.reverse_reverse, realization129.forwardRingTrace,
    cpring129, faces129.ringTrace_iff]
  rfl
def darts129 : List (Fin 90) := [84]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration129 : (ctrenum selected129.prog).map realization129.numbering =
    numberedKernelEdges program129 :=
  Realization.map_numbering_of_heq (n := 90) (t := table129) (p := 0)
    {
      numbering := (index program129).symm
      map_eq := numbered129
      point_eq := by decide +kernel } reference129 (kernelEdges_heq program129)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract129 : (cfcontract selected129).map realization129.numbering =
    darts129 := by
  unfold cfcontract
  erw [← listMask_map, enumeration129]
  decide +kernel
theorem contractTrace129 (et : List Color) :
    (cfmap selected129).map.CcRingTrace (cfcontract selected129)
      (cfring selected129).reverse et ↔
      ∃ k : faces129.ContractAssignment darts129,
        et = trace (boundary129.reverse.map k.val) := by
  rw [realization129.ccRingTrace, contract129, cfring, List.reverse_reverse,
    realization129.ring, cpring129, faces129.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid129 : (cfmap selected129).map.ValidContract
    (cfring selected129) (cfcontract selected129) := by
  have hs : (contractCtree selected129).isSome = true := by decide +kernel
  cases hc : contractCtree selected129 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected206 : Config := { cf206 with contract := [36] }
def program206 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 10,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 9,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 7, .fork, .rotate 5,
  .join, .rotate 1, .join, .rotate 1, .fork, .rotate 4,
  .fork, .rotate 1, .fork, .fork, .rotate 1, .fork,
  .rotate 1, .fork]
theorem reference206 : evaluate program206 = cfmap selected206 := evaluate_eq _
def table206 : Data 100 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cb"
  nodes := "\u0005\u000f\u0001*\u0003/\u000b\u0019\u0007\u000c\t\u0000\n:\r\u0002\u0015I" ++
    "\u0011\u0016\u0013\u0006\u0014M\u0017\u0008\u001f)\u001b>\u001dC%9!&#\u001a$Q'\u001c" ++
    "\u0004=+0-5.V163 4N7\"\u000ec;,\u001eU?DA\u0010B]EJG\u0012HaK\u00188RO(PYS@2ZWTX^[F" ++
    "\\b_L`<"
  faces := "\u0002\u000b\u0004\u000f\u0000*\u0008\u0015\n\u0019\u0006\u000c\u000e\t\u0001:" ++
    "\u0012C\u0014I\u0010\u0016\u0018\u0013\u0007M\u001c%\u001e)\u001a>\"5$9 &(#\u001bQ," ++
    "\u0003.=\u000502-4V/683!N<\r+c@\u001dBU\u001fDFAH]\u0011JLG\u0017aP7'RTO?YX1SZ\\WE^`" ++
    "[Kb;_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered206 : numbered program206 = table206.map := by
  apply table206.eq_of_tables
  decide +kernel
def vertex206 : Fin 100 → Fin 22 := lookup ("CDCOCBEFEPEDDPDOGHGTGFFTFPJKJUJILMLVLKKVKUBOBNBAA" ++
    "NASAMMSMVOPONIUIRIHHRHQHTTQTPVSVUUSURSNSRRNRQQNQPPN")
def representative206 : Fin 22 → Fin 100 := lookupBase 0 ("/\u0005\u0000\u0001\u0006\u0007" ++
    "\u0010\u0011\u001f\u001a\u001b !-\u0003\tGA3\u0013\u001d#")
def graph206 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table206.map vertex206
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph206.Adj := by unfold graph206; infer_instance
def faces206 : ConfigurationFaceGraph.Presentation table206.map graph206 where
  vertex := vertex206
  representative := representative206
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization206 : Realization (cfmap selected206) table206 0 :=
  reference206 ▸
    ({
      numbering := (index program206).symm
      map_eq := numbered206
      point_eq := by decide +kernel } : Realization (evaluate program206) table206 0)
def ring206 : List (Fin 100) := [5, 0, 11, 6, 21, 16, 67, 31, 26, 37, 32, 53, 47]
def boundary206 : List (Fin 22) := [0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]
theorem cpring206 : table206.map.cpring 0 = ring206 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace206 (et : List Color) :
    (cfmap selected206).map.RingTrace (cfring selected206).reverse et ↔
      KempeBoundarySplit.GraphTrace graph206 boundary206.reverse et := by
  rw [cfring, List.reverse_reverse, realization206.forwardRingTrace,
    cpring206, faces206.ringTrace_iff]
  rfl
def darts206 : List (Fin 100) := [94]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration206 : (ctrenum selected206.prog).map realization206.numbering =
    numberedKernelEdges program206 :=
  Realization.map_numbering_of_heq (n := 100) (t := table206) (p := 0)
    {
      numbering := (index program206).symm
      map_eq := numbered206
      point_eq := by decide +kernel } reference206 (kernelEdges_heq program206)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract206 : (cfcontract selected206).map realization206.numbering =
    darts206 := by
  unfold cfcontract
  erw [← listMask_map, enumeration206]
  decide +kernel
theorem contractTrace206 (et : List Color) :
    (cfmap selected206).map.CcRingTrace (cfcontract selected206)
      (cfring selected206).reverse et ↔
      ∃ k : faces206.ContractAssignment darts206,
        et = trace (boundary206.reverse.map k.val) := by
  rw [realization206.ccRingTrace, contract206, cfring, List.reverse_reverse,
    realization206.ring, cpring206, faces206.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid206 : (cfmap selected206).map.ValidContract
    (cfring selected206) (cfcontract selected206) := by
  have hs : (contractCtree selected206).isSome = true := by decide +kernel
  cases hc : contractCtree selected206 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected242 : Config := { cf242 with contract := [14] }
def program242 : List Step := [
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 1,
  .fork, .rotate 6, .join, .rotate 1, .fork, .rotate 5,
  .join, .rotate 1, .join, .rotate 1, .fork, .join,
  .rotate 5, .fork, .rotate 4, .fork, .rotate 1, .fork,
  .rotate 1, .fork]
theorem reference242 : evaluate program242 = cfmap selected242 := evaluate_eq _
def table242 : Data 86 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUT"
  nodes := "\u0005\u000f\u0001.\u00033\u000b\u0019\u0007\u000c\t\u0000\nK\r\u0002\u0015#" ++
    "\u0011\u0016\u0013\u0006\u0014H\u0017\u0008\u001f-\u001b \u001d\u0010\u001eU!\u0012)" ++
    "9%*'\u001a(=+\u001c\u0004D/41$2>5:7&8C;,6G?SA<0OE@\u0018LI\u000eJPMFNTQBR\""
  faces := "\u0002\u000b\u0004\u000f\u0000.\u0008\u0015\n\u0019\u0006\u000c\u000e\t\u0001K" ++
    "\u0012\u001f\u0014#\u0010\u0016\u0018\u0013\u0007H\u001c)\u001e-\u001a \"\u001d" ++
    "\u0011U&3(9$*,'\u001b=0\u00032D\u00054618>%:<7+C@5BG;SF/?OJ\u0017\rLNIEPRMAT!Q"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered242 : numbered program242 = table242.map := by
  apply table242.eq_of_tables
  decide +kernel
def vertex242 : Fin 86 → Fin 19 := lookup ("CDCOCBEFEREDDRDOGHGPGFFPFRIJIQIHHQHPKAKSKJJSJQBOBN" ++
    "BAANAMASSMSQMNMLMQNONLRPROOPOLLPLQQP")
def representative242 : Fin 19 → Fin 86 := lookupBase 0 ("%\u0005\u0000\u0001\u0006\u0007" ++
    "\u0010\u0011\u001a\u001b$A71\u0003\u0013\u001d\t'")
def graph242 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table242.map vertex242
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph242.Adj := by unfold graph242; infer_instance
def faces242 : ConfigurationFaceGraph.Presentation table242.map graph242 where
  vertex := vertex242
  representative := representative242
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization242 : Realization (cfmap selected242) table242 0 :=
  reference242 ▸
    ({
      numbering := (index program242).symm
      map_eq := numbered242
      point_eq := by decide +kernel } : Realization (evaluate program242) table242 0)
def ring242 : List (Fin 86) := [5, 0, 11, 6, 21, 16, 31, 26, 41, 36, 51]
def boundary242 : List (Fin 19) := [0, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]
theorem cpring242 : table242.map.cpring 0 = ring242 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace242 (et : List Color) :
    (cfmap selected242).map.RingTrace (cfring selected242).reverse et ↔
      KempeBoundarySplit.GraphTrace graph242 boundary242.reverse et := by
  rw [cfring, List.reverse_reverse, realization242.forwardRingTrace,
    cpring242, faces242.ringTrace_iff]
  rfl
def darts242 : List (Fin 86) := [85]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration242 : (ctrenum selected242.prog).map realization242.numbering =
    numberedKernelEdges program242 :=
  Realization.map_numbering_of_heq (n := 86) (t := table242) (p := 0)
    {
      numbering := (index program242).symm
      map_eq := numbered242
      point_eq := by decide +kernel } reference242 (kernelEdges_heq program242)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract242 : (cfcontract selected242).map realization242.numbering =
    darts242 := by
  unfold cfcontract
  erw [← listMask_map, enumeration242]
  decide +kernel
theorem contractTrace242 (et : List Color) :
    (cfmap selected242).map.CcRingTrace (cfcontract selected242)
      (cfring selected242).reverse et ↔
      ∃ k : faces242.ContractAssignment darts242,
        et = trace (boundary242.reverse.map k.val) := by
  rw [realization242.ccRingTrace, contract242, cfring, List.reverse_reverse,
    realization242.ring, cpring242, faces242.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid242 : (cfmap selected242).map.ValidContract
    (cfring selected242) (cfcontract selected242) := by
  have hs : (contractCtree selected242).isSome = true := by decide +kernel
  cases hc : contractCtree selected242 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected251 : Config := { cf251 with contract := [18] }
def program251 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 1,
  .fork, .rotate 7, .join, .rotate 1, .fork, .rotate 6,
  .join, .rotate 1, .fork, .rotate 3, .fork, .rotate 3,
  .join, .rotate 1, .fork, .join, .rotate 4, .fork,
  .fork, .rotate 1, .fork]
theorem reference251 : evaluate program251 = cfmap selected251 := evaluate_eq _
def table251 : Data 90 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX"
  nodes := "\u0005\u000f\u0001<\u0003.\u000b\u0019\u0007\u000c\t\u0000\nL\r\u0002\u0015#" ++
    "\u0011\u0016\u0013\u0006\u0014;\u0017\u0008\u001f-\u001b \u001d\u0010\u001e8!\u0012)" ++
    "7%*'\u001a(Y+\u001c3A/41$2E5&\"P9\u0018\u0004F=B?0@KC6>OGWID\u000eSMH:TQNRXUJV,"
  faces := "\u0002\u000b\u0004\u000f\u0000<\u0008\u0015\n\u0019\u0006\u000c\u000e\t\u0001L" ++
    "\u0012\u001f\u0014#\u0010\u0016\u0018\u0013\u0007;\u001c)\u001e-\u001a \"\u001d" ++
    "\u00118&3(7$*,'\u001bY0\u00052A.461%E:!\u0017P>\u0003@F/BD?5KH=JOCWN\rGSR9MTVQIX+U"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered251 : numbered program251 = table251.map := by
  apply table251.eq_of_tables
  decide +kernel
def vertex251 : Fin 90 → Fin 20 := lookup ("BCBOBADEDPDCCPCOFGFSFEESEPHIHQHGGQGSJKJRJIIRIQLALT" ++
    "LKKTKRSQSPAOANATTNTRNONMNROPOMPQPMMQMRRQ")
def representative251 : Fin 20 → Fin 90 := lookupBase 0 ("\u0005\u0000\u0001\u0006\u0007\u0010" ++
    "\u0011\u001a\u001b$%.I?\u0003\t\u001d'\u00131")
def graph251 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table251.map vertex251
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph251.Adj := by unfold graph251; infer_instance
def faces251 : ConfigurationFaceGraph.Presentation table251.map graph251 where
  vertex := vertex251
  representative := representative251
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization251 : Realization (cfmap selected251) table251 0 :=
  reference251 ▸
    ({
      numbering := (index program251).symm
      map_eq := numbered251
      point_eq := by decide +kernel } : Realization (evaluate program251) table251 0)
def ring251 : List (Fin 90) := [5, 0, 11, 6, 21, 16, 31, 26, 41, 36, 51, 46]
def boundary251 : List (Fin 20) := [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring251 : table251.map.cpring 0 = ring251 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace251 (et : List Color) :
    (cfmap selected251).map.RingTrace (cfring selected251).reverse et ↔
      KempeBoundarySplit.GraphTrace graph251 boundary251.reverse et := by
  rw [cfring, List.reverse_reverse, realization251.forwardRingTrace,
    cpring251, faces251.ringTrace_iff]
  rfl
def darts251 : List (Fin 90) := [89]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration251 : (ctrenum selected251.prog).map realization251.numbering =
    numberedKernelEdges program251 :=
  Realization.map_numbering_of_heq (n := 90) (t := table251) (p := 0)
    {
      numbering := (index program251).symm
      map_eq := numbered251
      point_eq := by decide +kernel } reference251 (kernelEdges_heq program251)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract251 : (cfcontract selected251).map realization251.numbering =
    darts251 := by
  unfold cfcontract
  erw [← listMask_map, enumeration251]
  decide +kernel
theorem contractTrace251 (et : List Color) :
    (cfmap selected251).map.CcRingTrace (cfcontract selected251)
      (cfring selected251).reverse et ↔
      ∃ k : faces251.ContractAssignment darts251,
        et = trace (boundary251.reverse.map k.val) := by
  rw [realization251.ccRingTrace, contract251, cfring, List.reverse_reverse,
    realization251.ring, cpring251, faces251.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid251 : (cfmap selected251).map.ValidContract
    (cfring selected251) (cfcontract selected251) := by
  have hs : (contractCtree selected251).isSome = true := by decide +kernel
  cases hc : contractCtree selected251 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected269 : Config := { cf269 with contract := [33] }
def program269 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 3, .join, .rotate 11, .fork, .rotate 3,
  .join, .rotate 10, .fork, .rotate 5, .join, .rotate 1,
  .fork, .rotate 3, .fork, .rotate 5, .join, .rotate 7,
  .join, .rotate 7, .join, .rotate 7, .fork, .fork,
  .rotate 1, .fork, .rotate 3, .fork, .fork, .fork]
theorem reference269 : evaluate program269 = cfmap selected269 := evaluate_eq _
def table269 : Data 100 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cb"
  nodes := "\u0005\u0015\u0001\u001c\u0003\u0016\u000b3\u0007\u000c\t\u0011\nc\r\u0012\u000f" ++
    "\u0000\u00104\u0013\u0002\u001b\u001f\u0017&\u0019 \u00047\u001d\u0018%)!D#>\u001aJ'" ++
    "\"/=+0-\u0006.Y1\u0008\u0014N5\u001e*C9V;,8I?ZA:$MEUG@(QKF6ROLP^SH<]W2Ba[XTb_\\`" ++
    "\u000e"
  faces := "\u0002\u0011\u0004\u0015\u0000\u001c\u0008/\n3\u0006\u000c\u000e\t\u0010c\u000b" ++
    "\u0012\u0014\u000f\u00014\u0018\u0005\u001a\u001f\u0016&\u001e\u0003\u00177\"\u001b$" ++
    ") D(\u0019!J,8.=*02-\u0007Y6\u0013\u001dN:><C+V@%BI9ZF#HM?UL'EQP5KRTOG^X;1]\\AWa`S[b" ++
    "\r_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered269 : numbered program269 = table269.map := by
  apply table269.eq_of_tables
  decide +kernel
def vertex269 : Fin 100 → Fin 22 := lookup ("CBCOCDMLMSMAASANABBNBOEDEPEFDODPGFGTGHFPFTKJKVKLL" ++
    "VLSONOPJIJUJVIHIRIUHTHQHRTPTQPNPQQNQRVUVSURUSRNRSSN")
def representative269 : Fin 22 → Fin 100 := lookupBase 0 ("\u000b\u0001\u0000\u0005\u0016" ++
    "\u001b %9+*\u0007\u0006\u000f\u0003\u0019GA\t#;-")
def graph269 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table269.map vertex269
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph269.Adj := by unfold graph269; infer_instance
def faces269 : ConfigurationFaceGraph.Presentation table269.map graph269 where
  vertex := vertex269
  representative := representative269
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization269 : Realization (cfmap selected269) table269 0 :=
  reference269 ▸
    ({
      numbering := (index program269).symm
      map_eq := numbered269
      point_eq := by decide +kernel } : Realization (evaluate program269) table269 0)
def ring269 : List (Fin 100) := [5, 0, 17, 11, 6, 47, 42, 56, 62, 37, 32, 27, 22]
def boundary269 : List (Fin 22) := [4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 1, 2, 3]
theorem cpring269 : table269.map.cpring 0 = ring269 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace269 (et : List Color) :
    (cfmap selected269).map.RingTrace (cfring selected269).reverse et ↔
      KempeBoundarySplit.GraphTrace graph269 boundary269.reverse et := by
  rw [cfring, List.reverse_reverse, realization269.forwardRingTrace,
    cpring269, faces269.ringTrace_iff]
  rfl
def darts269 : List (Fin 100) := [82]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration269 : (ctrenum selected269.prog).map realization269.numbering =
    numberedKernelEdges program269 :=
  Realization.map_numbering_of_heq (n := 100) (t := table269) (p := 0)
    {
      numbering := (index program269).symm
      map_eq := numbered269
      point_eq := by decide +kernel } reference269 (kernelEdges_heq program269)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract269 : (cfcontract selected269).map realization269.numbering =
    darts269 := by
  unfold cfcontract
  erw [← listMask_map, enumeration269]
  decide +kernel
theorem contractTrace269 (et : List Color) :
    (cfmap selected269).map.CcRingTrace (cfcontract selected269)
      (cfring selected269).reverse et ↔
      ∃ k : faces269.ContractAssignment darts269,
        et = trace (boundary269.reverse.map k.val) := by
  rw [realization269.ccRingTrace, contract269, cfring, List.reverse_reverse,
    realization269.ring, cpring269, faces269.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid269 : (cfmap selected269).map.ValidContract
    (cfring selected269) (cfcontract selected269) := by
  have hs : (contractCtree selected269).isSome = true := by decide +kernel
  cases hc : contractCtree selected269 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected293 : Config := { cf293 with contract := [34] }
def program293 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 3, .join, .rotate 12, .fork, .rotate 3,
  .join, .rotate 11, .fork, .rotate 4, .join, .rotate 2,
  .join, .rotate 10, .fork, .rotate 2, .fork, .rotate 3,
  .fork, .rotate 4, .join, .rotate 7, .join, .rotate 7,
  .fork, .fork, .rotate 1, .fork, .rotate 3, .fork,
  .fork, .fork]
theorem reference293 : evaluate program293 = cfmap selected293 := evaluate_eq _
def table293 : Data 104 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cbedgf"
  nodes := "\u0005\u0015\u0001\u001c\u0003\u0016\u000b=\u0007\u000c\t\u0011\ng\r\u0012\u000f" ++
    "\u0000\u0010>\u0013\u0002\u001b\u001f\u0017&\u0019 \u0004A\u001d\u0018%)!H#B\u001aN'" ++
    "\"/G+6-0591:3\u0006.Z724];\u0008\u0014R?\u001e*MC^E,$QIYKD(UOJ@VSPTbWL8a[<Fe_\\Xfc`d" ++
    "\u000e"
  faces := "\u0002\u0011\u0004\u0015\u0000\u001c\u00085\n=\u0006\u000c\u000e\t\u0010g\u000b" ++
    "\u0012\u0014\u000f\u0001>\u0018\u0005\u001a\u001f\u0016&\u001e\u0003\u0017A\"\u001b$" ++
    ") H(\u0019!N,B.G*62/490:8-1Z<3\u0007]@\u0013\u001dRD%FM+^J#LQCYP'IUT?OVXSKb\\7;a`E[e" ++
    "dW_f\rc"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered293 : numbered program293 = table293.map := by
  apply table293.eq_of_tables
  decide +kernel
def vertex293 : Fin 104 → Fin 23 := lookup ("CBCPCDNMNTNAATAOABBOBPEDEQEFDPDQGFGUGHFQFUJIJVJKL" ++
    "KLWLMKVKWMWMTPOPQIHISIVHUHRHSUQURQOQRRORSWVWTVSVTSOSTTO")
def representative293 : Fin 23 → Fin 104 := lookupBase 0 ("\u000b\u0001\u0000\u0005\u0016" ++
    "\u001b %+*/0\u0007\u0006\u000f\u0003\u0019KE\t#-3")
def graph293 : SimpleGraph (Fin 23) :=
  ConfigurationFaceGraph.graph table293.map vertex293
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph293.Adj := by unfold graph293; infer_instance
def faces293 : ConfigurationFaceGraph.Presentation table293.map graph293 where
  vertex := vertex293
  representative := representative293
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization293 : Realization (cfmap selected293) table293 0 :=
  reference293 ▸
    ({
      numbering := (index program293).symm
      map_eq := numbered293
      point_eq := by decide +kernel } : Realization (evaluate program293) table293 0)
def ring293 : List (Fin 104) := [5, 0, 17, 11, 6, 53, 48, 47, 42, 66, 37, 32, 27, 22]
def boundary293 : List (Fin 23) := [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 1, 2, 3]
theorem cpring293 : table293.map.cpring 0 = ring293 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace293 (et : List Color) :
    (cfmap selected293).map.RingTrace (cfring selected293).reverse et ↔
      KempeBoundarySplit.GraphTrace graph293 boundary293.reverse et := by
  rw [cfring, List.reverse_reverse, realization293.forwardRingTrace,
    cpring293, faces293.ringTrace_iff]
  rfl
def darts293 : List (Fin 104) := [86]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration293 : (ctrenum selected293.prog).map realization293.numbering =
    numberedKernelEdges program293 :=
  Realization.map_numbering_of_heq (n := 104) (t := table293) (p := 0)
    {
      numbering := (index program293).symm
      map_eq := numbered293
      point_eq := by decide +kernel } reference293 (kernelEdges_heq program293)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract293 : (cfcontract selected293).map realization293.numbering =
    darts293 := by
  unfold cfcontract
  erw [← listMask_map, enumeration293]
  decide +kernel
theorem contractTrace293 (et : List Color) :
    (cfmap selected293).map.CcRingTrace (cfcontract selected293)
      (cfring selected293).reverse et ↔
      ∃ k : faces293.ContractAssignment darts293,
        et = trace (boundary293.reverse.map k.val) := by
  rw [realization293.ccRingTrace, contract293, cfring, List.reverse_reverse,
    realization293.ring, cpring293, faces293.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid293 : (cfmap selected293).map.ValidContract
    (cfring selected293) (cfcontract selected293) := by
  have hs : (contractCtree selected293).isSome = true := by decide +kernel
  cases hc : contractCtree selected293 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected407 : Config := { cf407 with contract := [18] }
def program407 : List Step := [
  .join, .rotate 9, .join, .rotate 2, .join, .rotate 11,
  .fork, .rotate 6, .join, .rotate 9, .join, .rotate 1,
  .fork, .rotate 9, .join, .rotate 9, .fork, .fork,
  .fork, .rotate 6, .join, .rotate 1, .fork, .rotate 4,
  .join, .rotate 1, .join, .rotate 1, .fork, .rotate 3,
  .fork, .rotate 1, .fork, .rotate 1, .fork]
theorem reference407 : evaluate program407 = cfmap selected407 := evaluate_eq _
def table407 : Data 96 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^"
  nodes := "\u0005\u0011\u0001&\u0003\u001c\u000b4\u0007\u0012\t\u000c\u0000\u0015\r,\u000f" ++
    "\u0002\n0\u0013\u000e\u001b%\u0017B\u0019G!+\u001d\"\u001f\u0016 R#\u0018\u0004/'_)" ++
    "\u001e\u00103-(\u001471.\u0008A52=M9>;\u0006<Q?6\u001aUCHE8FYINK:L]O@$VSDTZWJX^[P\\*"
  faces := "\u0002\u000c\u0004\u0011\u0000&\u0008=\n4\u0006\u0012\u000e\u000b\u0010\u0015" ++
    "\u0001,\u0014\t\r0\u0018!\u001a%\u0016B\u001e\u0005 +\u001c\"$\u001f\u0017R(\u0003*/" ++
    "\u001d_.\u000f'32\u0013-76\u00071A:G<M8>@;5QD\u0019FU\u001bHJELY9NPK?]T#CVXSIZ\\WO^)" ++
    "["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered407 : numbered program407 = table407.map := by
  apply table407.eq_of_tables
  decide +kernel
def vertex407 : Fin 96 → Fin 21 := lookup ("BCBNBAEFEPEDCDCOCNDPDOJKJUJILALSLKKSKUANAMASNONMOP" ++
    "OMPFPMGHGQGFFQFMIUITIHHTHRHQQRQMUSUTTSTRRSRMMS")
def representative407 : Fin 21 → Fin 96 := lookupBase 0 ("\u0005\u0000\u0001\u000b\u0006\u0007" ++
    "89\u001b\u0016\u0017\u001c)\u0003\u000f\t;K\u001fE\u0019")
def graph407 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table407.map vertex407
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph407.Adj := by unfold graph407; infer_instance
def faces407 : ConfigurationFaceGraph.Presentation table407.map graph407 where
  vertex := vertex407
  representative := representative407
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization407 : Realization (cfmap selected407) table407 0 :=
  reference407 ▸
    ({
      numbering := (index program407).symm
      map_eq := numbered407
      point_eq := by decide +kernel } : Realization (evaluate program407) table407 0)
def ring407 : List (Fin 96) := [5, 0, 12, 11, 6, 61, 56, 71, 27, 22, 33, 28]
def boundary407 : List (Fin 21) := [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring407 : table407.map.cpring 0 = ring407 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace407 (et : List Color) :
    (cfmap selected407).map.RingTrace (cfring selected407).reverse et ↔
      KempeBoundarySplit.GraphTrace graph407 boundary407.reverse et := by
  rw [cfring, List.reverse_reverse, realization407.forwardRingTrace,
    cpring407, faces407.ringTrace_iff]
  rfl
def darts407 : List (Fin 96) := [95]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration407 : (ctrenum selected407.prog).map realization407.numbering =
    numberedKernelEdges program407 :=
  Realization.map_numbering_of_heq (n := 96) (t := table407) (p := 0)
    {
      numbering := (index program407).symm
      map_eq := numbered407
      point_eq := by decide +kernel } reference407 (kernelEdges_heq program407)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract407 : (cfcontract selected407).map realization407.numbering =
    darts407 := by
  unfold cfcontract
  erw [← listMask_map, enumeration407]
  decide +kernel
theorem contractTrace407 (et : List Color) :
    (cfmap selected407).map.CcRingTrace (cfcontract selected407)
      (cfring selected407).reverse et ↔
      ∃ k : faces407.ContractAssignment darts407,
        et = trace (boundary407.reverse.map k.val) := by
  rw [realization407.ccRingTrace, contract407, cfring, List.reverse_reverse,
    realization407.ring, cpring407, faces407.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid407 : (cfmap selected407).map.ValidContract
    (cfring selected407) (cfcontract selected407) := by
  have hs : (contractCtree selected407).isSome = true := by decide +kernel
  cases hc : contractCtree selected407 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected436 : Config := { cf436 with contract := [22] }
def program436 : List Step := [
  .join, .rotate 10, .join, .rotate 2, .join, .rotate 12,
  .fork, .rotate 8, .join, .rotate 10, .join, .rotate 1,
  .fork, .rotate 9, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 9, .fork, .fork, .fork, .rotate 6,
  .join, .rotate 1, .fork, .rotate 5, .join, .rotate 1,
  .fork, .rotate 3, .fork, .rotate 1, .fork, .rotate 1,
  .fork]
theorem reference436 : evaluate program436 = cfmap selected436 := evaluate_eq _
def table436 : Data 100 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cb"
  nodes := "\u0005\u0011\u00010\u0003&\u000b>\u0007\u0012\t\u000c\u0000\u0015\r6\u000f\u0002" ++
    "\n:\u0013\u000e\u001b%\u0017L\u0019B!/\u001d\"\u001f\u0016 Y#\u0018+5',)\u001c*V-" ++
    "\u001e\u000491c3(\u0010=72\u0014A;8\u0008K?<GQCHE\u0006FUI@\u001a]MRODPaSJ.ZW$X^[N\\" ++
    "b_T`4"
  faces := "\u0002\u000c\u0004\u0011\u00000\u0008G\n>\u0006\u0012\u000e\u000b\u0010\u0015" ++
    "\u00016\u0014\t\r:\u0018!\u001a%\u0016L\u001e+ /\u001c\"$\u001f\u0017Y(\u0005*5&,.)" ++
    "\u001dV2\u000349'c8\u000f1=<\u00137A@\u0007;KD\u001bFQBHJE?UN\u0019P]CRTOIaX-#Z\\WM^" ++
    "`[Sb3_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered436 : numbered program436 = table436.map := by
  apply table436.eq_of_tables
  decide +kernel
def vertex436 : Fin 100 → Fin 22 := lookup ("BCBOBAEFEQEDCDCPCODQDPIJIUIHKLKVKJJVJUMAMTMLLTLVA" ++
    "OANATOPONPQPNQFQNGHGRGFFRFNHUHSHRRSRNVTVUUTUSSTSNNT")
def representative436 : Fin 22 → Fin 100 := lookupBase 0 ("\u0005\u0000\u0001\u000b\u0006" ++
    "\u0007B\u001b\u0016\u0017\u001c\u001d&3\u0003\u000f\tEO)\u0019\u001f")
def graph436 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table436.map vertex436
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph436.Adj := by unfold graph436; infer_instance
def faces436 : ConfigurationFaceGraph.Presentation table436.map graph436 where
  vertex := vertex436
  representative := representative436
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization436 : Realization (cfmap selected436) table436 0 :=
  reference436 ▸
    ({
      numbering := (index program436).symm
      map_eq := numbered436
      point_eq := by decide +kernel } : Realization (evaluate program436) table436 0)
def ring436 : List (Fin 100) := [5, 0, 12, 11, 6, 71, 66, 27, 22, 33, 28, 43, 38]
def boundary436 : List (Fin 22) := [12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring436 : table436.map.cpring 0 = ring436 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace436 (et : List Color) :
    (cfmap selected436).map.RingTrace (cfring selected436).reverse et ↔
      KempeBoundarySplit.GraphTrace graph436 boundary436.reverse et := by
  rw [cfring, List.reverse_reverse, realization436.forwardRingTrace,
    cpring436, faces436.ringTrace_iff]
  rfl
def darts436 : List (Fin 100) := [99]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration436 : (ctrenum selected436.prog).map realization436.numbering =
    numberedKernelEdges program436 :=
  Realization.map_numbering_of_heq (n := 100) (t := table436) (p := 0)
    {
      numbering := (index program436).symm
      map_eq := numbered436
      point_eq := by decide +kernel } reference436 (kernelEdges_heq program436)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract436 : (cfcontract selected436).map realization436.numbering =
    darts436 := by
  unfold cfcontract
  erw [← listMask_map, enumeration436]
  decide +kernel
theorem contractTrace436 (et : List Color) :
    (cfmap selected436).map.CcRingTrace (cfcontract selected436)
      (cfring selected436).reverse et ↔
      ∃ k : faces436.ContractAssignment darts436,
        et = trace (boundary436.reverse.map k.val) := by
  rw [realization436.ccRingTrace, contract436, cfring, List.reverse_reverse,
    realization436.ring, cpring436, faces436.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid436 : (cfmap selected436).map.ValidContract
    (cfring selected436) (cfcontract selected436) := by
  have hs : (contractCtree selected436).isSome = true := by decide +kernel
  cases hc : contractCtree selected436 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected606 : Config := { cf606 with contract := [29] }
def program606 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 5,
  .join, .rotate 8, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 3, .join, .rotate 9, .fork, .rotate 4,
  .join, .rotate 7, .join, .rotate 1, .fork, .rotate 3,
  .fork, .rotate 1, .fork, .rotate 1, .fork, .rotate 4,
  .join, .rotate 4, .fork, .fork, .rotate 1, .fork]
theorem reference606 : evaluate program606 = cfmap selected606 := evaluate_eq _
def table606 : Data 96 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^"
  nodes := "\u00055\u0001\u000c\u0003\u0006\u000b\u000f\u0007\u0016\t\u001b\u0004@\r\u0008" ++
    "\u0015%\u0011,\u0013&\nC\u0017\u001c\u0019!\u001aG\u001d\"\u001f\u0010 K#\u0012+/'6)" ++
    ";\u0014V-(\u0000?1Q3\u0002*R7<90:L=2\u000eDA\u0018BHE\u001eF_I$>UM]O48YSN.ZWTX^[P\\J"
  faces := "\u00020\u00045\u0000\u000c\u0008\u0005\n\u000f\u0006\u0016\u000e\u0003\u0007@" ++
    "\u0012!\u0014%\u0010,\u0018\t\u001aC\u000b\u001c\u001e\u0019 G\u001b\"$\u001f\u0011K" ++
    "(\u0015*/&6.\u0013'V2;4?\u0001Q8):R+<>91LB\r\u0017DFA\u001dHJE#_N=PU3]T7MYX-SZ\\WO^I" ++
    "["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered606 : numbered program606 = table606.map := by
  apply table606.eq_of_tables
  decide +kernel
def vertex606 : Fin 96 → Fin 21 := lookup ("BABMBCDCDNDECMCNHGHQHIENEOEFFOFPFGGPGQJIJTJKIQITAL" ++
    "ASAMKTKUKLLULSNMNOOMOPPMPQSUSRSMUTURTQTRRQRMMQ")
def representative606 : Fin 21 → Fin 96 := lookupBase 0 ("\u0001\u0000\u0005\u0006\u000b\u001b" ++
    "\u0011\u0010\u0015&+1\u0003\t\u0019\u001f\u0013O3)9")
def graph606 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table606.map vertex606
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph606.Adj := by unfold graph606; infer_instance
def faces606 : ConfigurationFaceGraph.Presentation table606.map graph606 where
  vertex := vertex606
  representative := representative606
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 9) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization606 : Realization (cfmap selected606) table606 0 :=
  reference606 ▸
    ({
      numbering := (index program606).symm
      map_eq := numbered606
      point_eq := by decide +kernel } : Realization (evaluate program606) table606 0)
def ring606 : List (Fin 96) := [5, 0, 48, 59, 43, 38, 21, 16, 33, 27, 11, 6]
def boundary606 : List (Fin 21) := [3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2]
theorem cpring606 : table606.map.cpring 0 = ring606 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace606 (et : List Color) :
    (cfmap selected606).map.RingTrace (cfring selected606).reverse et ↔
      KempeBoundarySplit.GraphTrace graph606 boundary606.reverse et := by
  rw [cfring, List.reverse_reverse, realization606.forwardRingTrace,
    cpring606, faces606.ringTrace_iff]
  rfl
def darts606 : List (Fin 96) := [72]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration606 : (ctrenum selected606.prog).map realization606.numbering =
    numberedKernelEdges program606 :=
  Realization.map_numbering_of_heq (n := 96) (t := table606) (p := 0)
    {
      numbering := (index program606).symm
      map_eq := numbered606
      point_eq := by decide +kernel } reference606 (kernelEdges_heq program606)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract606 : (cfcontract selected606).map realization606.numbering =
    darts606 := by
  unfold cfcontract
  erw [← listMask_map, enumeration606]
  decide +kernel
theorem contractTrace606 (et : List Color) :
    (cfmap selected606).map.CcRingTrace (cfcontract selected606)
      (cfring selected606).reverse et ↔
      ∃ k : faces606.ContractAssignment darts606,
        et = trace (boundary606.reverse.map k.val) := by
  rw [realization606.ccRingTrace, contract606, cfring, List.reverse_reverse,
    realization606.ring, cpring606, faces606.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid606 : (cfmap selected606).map.ValidContract
    (cfring selected606) (cfcontract selected606) := by
  have hs : (contractCtree selected606).isSome = true := by decide +kernel
  cases hc : contractCtree selected606 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected617 : Config := { cf617 with contract := [30] }
def program617 : List Step := [
  .join, .rotate 2, .join, .rotate 12, .fork, .rotate 3,
  .join, .rotate 11, .fork, .rotate 4, .join, .rotate 9,
  .join, .rotate 1, .fork, .rotate 3, .join, .rotate 9,
  .fork, .rotate 4, .join, .rotate 7, .join, .rotate 1,
  .fork, .rotate 3, .fork, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 4, .join, .rotate 4, .fork, .fork,
  .rotate 1, .fork]
theorem reference617 : evaluate program617 = cfmap selected617 := evaluate_eq _
def table617 : Data 100 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cb"
  nodes := "\u00059\u0001\u000c\u0003\u0006\u000b\u000f\u0007\u0016\t\u0010\u0004D\r\u0008" ++
    "\u0015\u0019\u0011 \u0013%\nG\u0017\u0012\u001f)\u001b0\u001d*\u0014K!&#\u001a$O'" ++
    "\u001c/3+:-?\u001eZ1,\u0000C5U7\u0002.V;@=4>PA6\u000eHE\u0018FLI\"JcM(BYQaS8<]WR2^[X" ++
    "\\b_T`N"
  faces := "\u00024\u00049\u0000\u000c\u0008\u0005\n\u000f\u0006\u0016\u000e\u0003\u0007D" ++
    "\u0012\u000b\u0014\u0019\u0010 \u0018\t\u0011G\u001c%\u001e)\u001a0\"\u0013$K\u0015&" ++
    "(#\u001bO,\u001f.3*:2\u001d+Z6?8C\u0001U<->V/@B=5PF\r\u0017HJE!LNI'cRATY7aX;Q]\\1W^`" ++
    "[SbM_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered617 : numbered program617 = table617.map := by
  apply table617.eq_of_tables
  decide +kernel
def vertex617 : Fin 100 → Fin 22 := lookup ("BABNBCDCDODECNCOFEFPFGEOEPIHIRIJGPGQGHHQHRKJKUKLJ" ++
    "RJUAMATANLULVLMMVMTONOPPNPQQNQRTVTSTNVUVSURUSSRSNNR")
def representative617 : Fin 22 → Fin 100 := lookupBase 0 ("\u0001\u0000\u0005\u0006\u000b" ++
    "\u0010\u0015\u001b\u001a\u001f*/5\u0003\t\u0013#\u001dS7-=")
def graph617 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table617.map vertex617
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph617.Adj := by unfold graph617; infer_instance
def faces617 : ConfigurationFaceGraph.Presentation table617.map graph617 where
  vertex := vertex617
  representative := representative617
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 9) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization617 : Realization (cfmap selected617) table617 0 :=
  reference617 ▸
    ({
      numbering := (index program617).symm
      map_eq := numbered617
      point_eq := by decide +kernel } : Realization (evaluate program617) table617 0)
def ring617 : List (Fin 100) := [5, 0, 52, 63, 47, 42, 31, 26, 37, 21, 16, 11, 6]
def boundary617 : List (Fin 22) := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 1, 2]
theorem cpring617 : table617.map.cpring 0 = ring617 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace617 (et : List Color) :
    (cfmap selected617).map.RingTrace (cfring selected617).reverse et ↔
      KempeBoundarySplit.GraphTrace graph617 boundary617.reverse et := by
  rw [cfring, List.reverse_reverse, realization617.forwardRingTrace,
    cpring617, faces617.ringTrace_iff]
  rfl
def darts617 : List (Fin 100) := [76]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration617 : (ctrenum selected617.prog).map realization617.numbering =
    numberedKernelEdges program617 :=
  Realization.map_numbering_of_heq (n := 100) (t := table617) (p := 0)
    {
      numbering := (index program617).symm
      map_eq := numbered617
      point_eq := by decide +kernel } reference617 (kernelEdges_heq program617)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract617 : (cfcontract selected617).map realization617.numbering =
    darts617 := by
  unfold cfcontract
  erw [← listMask_map, enumeration617]
  decide +kernel
theorem contractTrace617 (et : List Color) :
    (cfmap selected617).map.CcRingTrace (cfcontract selected617)
      (cfring selected617).reverse et ↔
      ∃ k : faces617.ContractAssignment darts617,
        et = trace (boundary617.reverse.map k.val) := by
  rw [realization617.ccRingTrace, contract617, cfring, List.reverse_reverse,
    realization617.ring, cpring617, faces617.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid617 : (cfmap selected617).map.ValidContract
    (cfring selected617) (cfcontract selected617) := by
  have hs : (contractCtree selected617).isSome = true := by decide +kernel
  cases hc : contractCtree selected617 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.TriangleChainGInputs
