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

namespace FourColor.TriangleChainEInputs

open ExecutableConfiguration ConfigurationTable
set_option maxRecDepth 32768


def selected041 : Config := { cf041 with contract := [30] }
def program041 : List Step := [
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 5,
  .join, .rotate 2, .join, .rotate 9, .fork, .rotate 3,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 1,
  .fork, .rotate 1, .fork, .rotate 3, .join, .rotate 5,
  .join, .rotate 5, .fork, .rotate 3, .fork, .fork,
  .fork]
theorem reference041 : evaluate program041 = cfmap selected041 := evaluate_eq _
def table041 : Data 86 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUT"
  nodes := "\u0005%\u0001\u000c\u0003\u0006\u000b\u000f\u00077\t>\u0004)\r\u0008\u0015=\u0011" ++
    "\u001c\u0013\u0016\u001b\u001f\u0017*\u0019 \u0014K\u001d\u0018\u0000/!&#\u0002$3'" ++
    "\u000e\u001aU+0-\".41(2D5\n\u0010C9H;\u00128G?LA:6PE@<OI\u001eBSMJFTQNR,"
  faces := "\u0002 \u0004%\u0000\u000c\u0008\u0005\n\u000f\u00067\u000e\u0003\u0007)\u00128" ++
    "\u0014=\u0010\u001c\u0018\u0015\u001a\u001f\u0016*\u001e\u0013\u0017K\"\u001b$/" ++
    "\u0001&(#\r3,\u0019.U!02-'461\tD:><C\u0011H@\u000bBG9LF5?PJ;\u001dONAISREMT+Q"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered041 : numbered program041 = table041.map := by
  apply table041.eq_of_tables
  decide +kernel
def vertex041 : Fin 86 → Fin 19 := lookup ("CBCQCDEDENEFDQDNIHISIJKJKPKAJSJPBABMBQQMQNAPALAMML" ++
    "MNNLNFHGHRHSGFGOGRFLFOSRSPRORPOLOPPL")
def representative041 : Fin 19 → Fin 86 := lookupBase 0 ("\u001b\u0001\u0000\u0005\u0006\u000b" ++
    "9\u0011\u0010\u0015\u0016-#\tA\u0019\u0003;\u0013")
def graph041 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table041.map vertex041
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph041.Adj := by unfold graph041; infer_instance
def faces041 : ConfigurationFaceGraph.Presentation table041.map graph041 where
  vertex := vertex041
  representative := representative041
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization041 : Realization (cfmap selected041) table041 0 :=
  reference041 ▸
    ({
      numbering := (index program041).symm
      map_eq := numbered041
      point_eq := by decide +kernel } : Realization (evaluate program041) table041 0)
def ring041 : List (Fin 86) := [5, 0, 32, 27, 22, 21, 16, 56, 62, 11, 6]
def boundary041 : List (Fin 19) := [4, 5, 6, 7, 8, 9, 10, 0, 1, 2, 3]
theorem cpring041 : table041.map.cpring 0 = ring041 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace041 (et : List Color) :
    (cfmap selected041).map.RingTrace (cfring selected041).reverse et ↔
      KempeBoundarySplit.GraphTrace graph041 boundary041.reverse et := by
  rw [cfring, List.reverse_reverse, realization041.forwardRingTrace,
    cpring041, faces041.ringTrace_iff]
  rfl
def darts041 : List (Fin 86) := [79]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration041 : (ctrenum selected041.prog).map realization041.numbering =
    numberedKernelEdges program041 :=
  Realization.map_numbering_of_heq (n := 86) (t := table041) (p := 0)
    {
      numbering := (index program041).symm
      map_eq := numbered041
      point_eq := by decide +kernel } reference041 (kernelEdges_heq program041)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract041 : (cfcontract selected041).map realization041.numbering =
    darts041 := by
  unfold cfcontract
  erw [← listMask_map, enumeration041]
  decide +kernel
theorem contractTrace041 (et : List Color) :
    (cfmap selected041).map.CcRingTrace (cfcontract selected041)
      (cfring selected041).reverse et ↔
      ∃ k : faces041.ContractAssignment darts041,
        et = trace (boundary041.reverse.map k.val) := by
  rw [realization041.ccRingTrace, contract041, cfring, List.reverse_reverse,
    realization041.ring, cpring041, faces041.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid041 : (cfmap selected041).map.ValidContract
    (cfring selected041) (cfcontract selected041) := by
  have hs : (contractCtree selected041).isSome = true := by decide +kernel
  cases hc : contractCtree selected041 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected043 : Config := { cf043 with contract := [30] }
def program043 : List Step := [
  .join, .rotate 8, .join, .rotate 2, .join, .rotate 10,
  .fork, .rotate 8, .join, .rotate 1, .fork, .rotate 6,
  .join, .rotate 1, .join, .rotate 7, .join, .rotate 1,
  .fork, .rotate 2, .join, .rotate 7, .fork, .fork,
  .fork, .rotate 3, .fork, .rotate 1, .fork, .rotate 2,
  .fork]
theorem reference043 : evaluate program043 = cfmap selected043 := evaluate_eq _
def table043 : Data 86 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUT"
  nodes := "\u0005\u0011\u0001D\u0003,\u000b\u001f\u0007\u0012\t\u000c\u0000\u0015\rO\u000f" ++
    "\u0002\nK\u0013\u000e\u001b;\u0017\u001c\u0019\u0006\u001aH\u001d\u0008%1!&#+$5'6)" ++
    "\u0016 @-2/\"0<3(*?7S9\u00184C=8.GA>\u0004PEB\u001eLI\u0014JUM\u0010FTQ:RN"
  faces := "\u0002\u000c\u0004\u0011\u0000D\u0008\u001b\n\u001f\u0006\u0012\u000e\u000b\u0010" ++
    "\u0015\u0001O\u0014\t\rK\u0018+\u001a;\u0016\u001c\u001e\u0019\u0007H\",$1 &(#*5%6." ++
    "\u00050@!24/'<8):?\u0017S>37CB-=GF\u0003APJ\u001d\u0013LNI\u000fURE9TMQ"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered043 : numbered program043 = table043.map := by
  apply table043.eq_of_tables
  decide +kernel
def vertex043 : Fin 86 → Fin 19 := lookup ("FGFOFEIJISIHGHGRGOHSHRKAKPKJJPJSCDCQCBBQBMBADEDNDQ" ++
    "QNQMAMALAPMNMLNENLEOELSPSRRPROLOLPPO")
def representative043 : Fin 19 → Fin 86 := lookupBase 0 ("\u0017% !\u0005\u0000\u0001\u000b" ++
    "\u0006\u0007\u00169)/\u0003\u0019#\u000f\t")
def graph043 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table043.map vertex043
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph043.Adj := by unfold graph043; infer_instance
def faces043 : ConfigurationFaceGraph.Presentation table043.map graph043 where
  vertex := vertex043
  representative := representative043
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization043 : Realization (cfmap selected043) table043 0 :=
  reference043 ▸
    ({
      numbering := (index program043).symm
      map_eq := numbered043
      point_eq := by decide +kernel } : Realization (evaluate program043) table043 0)
def ring043 : List (Fin 86) := [5, 0, 12, 11, 6, 27, 22, 43, 37, 32, 44]
def boundary043 : List (Fin 19) := [3, 2, 1, 0, 10, 9, 8, 7, 6, 5, 4]
theorem cpring043 : table043.map.cpring 0 = ring043 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace043 (et : List Color) :
    (cfmap selected043).map.RingTrace (cfring selected043).reverse et ↔
      KempeBoundarySplit.GraphTrace graph043 boundary043.reverse et := by
  rw [cfring, List.reverse_reverse, realization043.forwardRingTrace,
    cpring043, faces043.ringTrace_iff]
  rfl
def darts043 : List (Fin 86) := [76]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration043 : (ctrenum selected043.prog).map realization043.numbering =
    numberedKernelEdges program043 :=
  Realization.map_numbering_of_heq (n := 86) (t := table043) (p := 0)
    {
      numbering := (index program043).symm
      map_eq := numbered043
      point_eq := by decide +kernel } reference043 (kernelEdges_heq program043)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract043 : (cfcontract selected043).map realization043.numbering =
    darts043 := by
  unfold cfcontract
  erw [← listMask_map, enumeration043]
  decide +kernel
theorem contractTrace043 (et : List Color) :
    (cfmap selected043).map.CcRingTrace (cfcontract selected043)
      (cfring selected043).reverse et ↔
      ∃ k : faces043.ContractAssignment darts043,
        et = trace (boundary043.reverse.map k.val) := by
  rw [realization043.ccRingTrace, contract043, cfring, List.reverse_reverse,
    realization043.ring, cpring043, faces043.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid043 : (cfmap selected043).map.ValidContract
    (cfring selected043) (cfcontract selected043) := by
  have hs : (contractCtree selected043).isSome = true := by decide +kernel
  cases hc : contractCtree selected043 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected063 : Config := { cf063 with contract := [31] }
def program063 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 8, .join, .rotate 2, .join, .rotate 10,
  .fork, .rotate 8, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 8, .fork, .rotate 2, .join, .rotate 7,
  .fork, .fork, .fork, .rotate 3, .fork, .rotate 1,
  .fork, .rotate 2, .fork]
theorem reference063 : evaluate program063 = cfmap selected063 := evaluate_eq _
def table063 : Data 90 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX"
  nodes := "\u0005\u000f\u00010\u00035\u000bD\u0007\u000c\t\u0000\n6\r\u0002\u0015!\u0011H" ++
    "\u0013\u0006\u001b/\u0017\"\u0019\u001c\u0010%\u001dS\u001f\u0012\u001aO#\u001e+?',)" ++
    "\u0016*L-\u0018\u000491:3&\u000e@724C;W=(8GA<\u0008KEB\u0014TIF.PM$NYQ JXU>VR"
  faces := "\u0002\u000b\u0004\u000f\u00000\u0008\u0015\nD\u0006\u000c\u000e\t\u00016\u0012" ++
    "\u001c\u0014!\u0010H\u0018+\u001a/\u0016\"\u001e\u001b %\u0011S$\u0019\u001dO(5*?&,." ++
    ")\u0017L2\u000349\u0005:8\r1@<3>C'WB7;GF\u0007AKJ\u0013ETN-#PRM\u001fYVI=XQU"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered063 : numbered program063 = table063.map := by
  apply table063.eq_of_tables
  decide +kernel
def vertex063 : Fin 90 → Fin 20 := lookup ("CDCRCBEFEOEDDODRGHGPGFJKJTJIHIHSHPITISLALQLKKQKTBR" ++
    "BNBARORNANAMAQNONMOFOMFPFMTQTSSQSPMPMQQP")
def representative063 : Fin 20 → Fin 90 := lookupBase 0 ("'\u0005\u0000\u0001\u0006\u0007" ++
    "\u0010\u0011\u001b\u0016\u0017&=3\t\u0013)\u0003\u001f\u0019")
def graph063 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table063.map vertex063
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph063.Adj := by unfold graph063; infer_instance
def faces063 : ConfigurationFaceGraph.Presentation table063.map graph063 where
  vertex := vertex063
  representative := representative063
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization063 : Realization (cfmap selected063) table063 0 :=
  reference063 ▸
    ({
      numbering := (index program063).symm
      map_eq := numbered063
      point_eq := by decide +kernel } : Realization (evaluate program063) table063 0)
def ring063 : List (Fin 90) := [5, 0, 11, 6, 21, 16, 28, 27, 22, 43, 38, 53]
def boundary063 : List (Fin 20) := [0, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]
theorem cpring063 : table063.map.cpring 0 = ring063 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace063 (et : List Color) :
    (cfmap selected063).map.RingTrace (cfring selected063).reverse et ↔
      KempeBoundarySplit.GraphTrace graph063 boundary063.reverse et := by
  rw [cfring, List.reverse_reverse, realization063.forwardRingTrace,
    cpring063, faces063.ringTrace_iff]
  rfl
def darts063 : List (Fin 90) := [80]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration063 : (ctrenum selected063.prog).map realization063.numbering =
    numberedKernelEdges program063 :=
  Realization.map_numbering_of_heq (n := 90) (t := table063) (p := 0)
    {
      numbering := (index program063).symm
      map_eq := numbered063
      point_eq := by decide +kernel } reference063 (kernelEdges_heq program063)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract063 : (cfcontract selected063).map realization063.numbering =
    darts063 := by
  unfold cfcontract
  erw [← listMask_map, enumeration063]
  decide +kernel
theorem contractTrace063 (et : List Color) :
    (cfmap selected063).map.CcRingTrace (cfcontract selected063)
      (cfring selected063).reverse et ↔
      ∃ k : faces063.ContractAssignment darts063,
        et = trace (boundary063.reverse.map k.val) := by
  rw [realization063.ccRingTrace, contract063, cfring, List.reverse_reverse,
    realization063.ring, cpring063, faces063.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid063 : (cfmap selected063).map.ValidContract
    (cfring selected063) (cfcontract selected063) := by
  have hs : (contractCtree selected063).isSome = true := by decide +kernel
  cases hc : contractCtree selected063 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected166 : Config := { cf166 with contract := [11, 12, 18, 19] }
def program166 : List Step := [
  .join, .rotate 10, .join, .rotate 2, .join, .rotate 12,
  .fork, .rotate 8, .join, .rotate 10, .join, .rotate 1,
  .fork, .rotate 9, .join, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 8, .join, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 3, .join, .rotate 6, .join, .rotate 6,
  .fork, .rotate 5, .fork, .rotate 4, .fork, .fork,
  .fork]
theorem reference166 : evaluate program166 = cfmap selected166 := evaluate_eq _
def table166 : Data 100 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cb"
  nodes := "\u0005\u0011\u00014\u0003&\u000bG\u0007\u0012\t\u000c\u0000\u0015\rR\u000f\u0002" ++
    "\nY\u0013\u000e\u001b%\u0017A\u0019H!/\u001d\"\u001f\u0016 3#\u0018+9',)\u001c*0-" ++
    "\u001e.=1$\u0004U5:7(8>;2<N?\u001a\u0006MCVE\u0008BQIZKD@^OJ\u0010cS6F]W\u0014La[XPb" ++
    "_\\`T"
  faces := "\u0002\u000c\u0004\u0011\u00004\u0008B\nG\u0006\u0012\u000e\u000b\u0010\u0015" ++
    "\u0001R\u0014\t\rY\u0018!\u001a%\u0016A\u001e+ /\u001c\"$\u001f\u00173(\u0005*9&,.)" ++
    "\u001d02-#=6\u00038U':<71>@;\u0019NDHFM\u0007VJ\u001bLQCZP?I^T\u000f5cXE\u0013]\\KWa" ++
    "`O[bS_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered166 : numbered program166 = table166.map := by
  apply table166.eq_of_tables
  decide +kernel
def vertex166 : Fin 100 → Fin 22 := lookup ("BCBOBAEFEVEDCDCPCODVDPIJIRIHKLKUKJJUJRMAMSMLLSLUU" ++
    "SURAOANASSNSRRNRHFGFTFVGHGQGTHNHQOPONVTVPTQTPQNQPPN")
def representative166 : Fin 22 → Fin 100 := lookupBase 0 ("\u0005\u0000\u0001\u000b\u0006" ++
    "\u0007C\u001b\u0016\u0017\u001c\u001d&7\u0003\u000fK\u0019)E\u001f\t")
def graph166 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table166.map vertex166
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph166.Adj := by unfold graph166; infer_instance
def faces166 : ConfigurationFaceGraph.Presentation table166.map graph166 where
  vertex := vertex166
  representative := representative166
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization166 : Realization (cfmap selected166) table166 0 :=
  reference166 ▸
    ({
      numbering := (index program166).symm
      map_eq := numbered166
      point_eq := by decide +kernel } : Realization (evaluate program166) table166 0)
def ring166 : List (Fin 100) := [5, 0, 12, 11, 6, 66, 72, 27, 22, 33, 28, 43, 38]
def boundary166 : List (Fin 22) := [12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring166 : table166.map.cpring 0 = ring166 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace166 (et : List Color) :
    (cfmap selected166).map.RingTrace (cfring selected166).reverse et ↔
      KempeBoundarySplit.GraphTrace graph166 boundary166.reverse et := by
  rw [cfring, List.reverse_reverse, realization166.forwardRingTrace,
    cpring166, faces166.ringTrace_iff]
  rfl
def darts166 : List (Fin 100) := [65, 37, 44, 57]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration166 : (ctrenum selected166.prog).map realization166.numbering =
    numberedKernelEdges program166 :=
  Realization.map_numbering_of_heq (n := 100) (t := table166) (p := 0)
    {
      numbering := (index program166).symm
      map_eq := numbered166
      point_eq := by decide +kernel } reference166 (kernelEdges_heq program166)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract166 : (cfcontract selected166).map realization166.numbering =
    darts166 := by
  unfold cfcontract
  erw [← listMask_map, enumeration166]
  decide +kernel
theorem contractTrace166 (et : List Color) :
    (cfmap selected166).map.CcRingTrace (cfcontract selected166)
      (cfring selected166).reverse et ↔
      ∃ k : faces166.ContractAssignment darts166,
        et = trace (boundary166.reverse.map k.val) := by
  rw [realization166.ccRingTrace, contract166, cfring, List.reverse_reverse,
    realization166.ring, cpring166, faces166.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid166 : (cfmap selected166).map.ValidContract
    (cfring selected166) (cfcontract selected166) := by
  have hs : (contractCtree selected166).isSome = true := by decide +kernel
  cases hc : contractCtree selected166 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected207 : Config := { cf207 with contract := [18, 19, 25, 26] }
def program207 : List Step := [
  .join, .rotate 11, .join, .rotate 2, .join, .rotate 13,
  .fork, .rotate 10, .join, .rotate 2, .join, .rotate 12,
  .fork, .rotate 10, .join, .rotate 10, .join, .rotate 1,
  .fork, .rotate 9, .join, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 8, .join, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 1, .fork, .rotate 5, .fork, .rotate 4,
  .fork, .fork, .fork]
theorem reference207 : evaluate program207 = cfmap selected207 := evaluate_eq _
def table207 : Data 104 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cbedgf"
  nodes := "\u0005\u0011\u0001D\u00036\u000b!\u0007\u0012\t\u000c\u0000\u0015\rV\u000f\u0002" ++
    "\n]\u0013\u000e\u001bU\u0017\"\u0019\u001c\u0006%\u001dZ\u001f\u0008\u001a^#\u001e+5" ++
    "'Q)\u00161?-2/&0C3(;I7<9,:@=.>MA4\u0004YEJG8HNKBLRO*PbS\u0018\u0010gWF a[\u0014$e_\\" ++
    "Tfc`dX"
  faces := "\u0002\u000c\u0004\u0011\u0000D\u0008\u001c\n!\u0006\u0012\u000e\u000b\u0010" ++
    "\u0015\u0001V\u0014\t\r]\u0018+\u001aU\u0016\"\u001e\u001b %\u0007Z$\u0019\u001d^(1*" ++
    "5&Q.;0?,24/'C8\u0005:I6<>9-@B=3MF\u0003HY7JLGANPK)RTO\u0017bX\u000fEg\\\u001f\u0013a" ++
    "`#[edS_fWc"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered207 : numbered program207 = table207.map := by
  apply table207.eq_of_tables
  decide +kernel
def vertex207 : Fin 104 → Fin 23 := lookup ("BCBPBAEFEWEDCDCQCPDWDQHIHRHGFGFUFWGRGUJKJSJILMLVL" ++
    "KKVKSNANTNMMTMVVTVSAPAOATTOTSSOSIIOIRPQPOWUWQURUQRORQQO")
def representative207 : Fin 23 → Fin 104 := lookupBase 0 ("\u0005\u0000\u0001\u000b\u0006" ++
    "\u0007\u001b\u0016\u0017&',-6G\u0003\u000f\u0019)9\u001f/\t")
def graph207 : SimpleGraph (Fin 23) :=
  ConfigurationFaceGraph.graph table207.map vertex207
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph207.Adj := by unfold graph207; infer_instance
def faces207 : ConfigurationFaceGraph.Presentation table207.map graph207 where
  vertex := vertex207
  representative := representative207
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization207 : Realization (cfmap selected207) table207 0 :=
  reference207 ▸
    ({
      numbering := (index program207).symm
      map_eq := numbered207
      point_eq := by decide +kernel } : Realization (evaluate program207) table207 0)
def ring207 : List (Fin 104) := [5, 0, 12, 11, 6, 28, 27, 22, 43, 38, 49, 44, 59, 54]
def boundary207 : List (Fin 23) := [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring207 : table207.map.cpring 0 = ring207 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace207 (et : List Color) :
    (cfmap selected207).map.RingTrace (cfring selected207).reverse et ↔
      KempeBoundarySplit.GraphTrace graph207 boundary207.reverse et := by
  rw [cfring, List.reverse_reverse, realization207.forwardRingTrace,
    cpring207, faces207.ringTrace_iff]
  rfl
def darts207 : List (Fin 104) := [81, 53, 60, 73]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration207 : (ctrenum selected207.prog).map realization207.numbering =
    numberedKernelEdges program207 :=
  Realization.map_numbering_of_heq (n := 104) (t := table207) (p := 0)
    {
      numbering := (index program207).symm
      map_eq := numbered207
      point_eq := by decide +kernel } reference207 (kernelEdges_heq program207)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract207 : (cfcontract selected207).map realization207.numbering =
    darts207 := by
  unfold cfcontract
  erw [← listMask_map, enumeration207]
  decide +kernel
theorem contractTrace207 (et : List Color) :
    (cfmap selected207).map.CcRingTrace (cfcontract selected207)
      (cfring selected207).reverse et ↔
      ∃ k : faces207.ContractAssignment darts207,
        et = trace (boundary207.reverse.map k.val) := by
  rw [realization207.ccRingTrace, contract207, cfring, List.reverse_reverse,
    realization207.ring, cpring207, faces207.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid207 : (cfmap selected207).map.ValidContract
    (cfring selected207) (cfcontract selected207) := by
  have hs : (contractCtree selected207).isSome = true := by decide +kernel
  cases hc : contractCtree selected207 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected352 : Config := { cf352 with contract := [29] }
def program352 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 9, .join, .rotate 2, .join, .rotate 9,
  .fork, .rotate 8, .join, .rotate 1, .fork, .rotate 7,
  .fork, .rotate 1, .fork, .fork, .rotate 4, .join,
  .rotate 1, .fork, .rotate 3, .fork, .rotate 1, .fork]
theorem reference352 : evaluate program352 = cfmap selected352 := evaluate_eq _
def table352 : Data 96 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^"
  nodes := "\u0005\u000f\u00016\u0003&\u000bH\u0007\u000c\t\u0000\n@\r\u0002\u0015\u001f" ++
    "\u0011L\u0013Q\u001b1\u0017\u001c\u0019\u0010\u001aV\u001d\u0012%+!,#\u0016 ;'2)\"$5" ++
    "-_/\u0018*?3.\u0004C7<9(:G=4\u000eDA8BKE>\u0008UIF\u0014YMRO\u0006P]SJ\u001eZWNX^[T" ++
    "\\0"
  faces := "\u0002\u000b\u0004\u000f\u00006\u0008Q\nH\u0006\u000c\u000e\t\u0001@\u0012\u001b" ++
    "\u0014\u001f\u0010L\u0018%\u001a1\u0016\u001c\u001e\u0019\u0011V\"&$+ ,(\u0005*;!2.#" ++
    "05\u0017_4)-?8\u0003:C'<>93GB\r7DFA=KJ\u0007EUN\u0013PY\u0015RTOI]X\u001dMZ\\WS^/["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered352 : numbered program352 = table352.map := by
  apply table352.eq_of_tables
  decide +kernel
def vertex352 : Fin 96 → Fin 21 := lookup ("EFETEDGHGQGFFQFTJKJUJILALSLKKSKUBCBNBACDCOCNANAMAS" ++
    "NONMDTDPDOOPOMTQTPPQPMQHQMIUIRIHHRHMUSURRSRMMS")
def representative352 : Fin 21 → Fin 96 := lookupBase 0 ("\u0017 !\u0005\u0000\u0001\u0006" ++
    "\u0007\u0015\u0010\u0011\u0016/#)9\tO\u0019\u0003\u0013")
def graph352 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table352.map vertex352
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph352.Adj := by unfold graph352; infer_instance
def faces352 : ConfigurationFaceGraph.Presentation table352.map graph352 where
  vertex := vertex352
  representative := representative352
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization352 : Realization (cfmap selected352) table352 0 :=
  reference352 ▸
    ({
      numbering := (index program352).symm
      map_eq := numbered352
      point_eq := by decide +kernel } : Realization (evaluate program352) table352 0)
def ring352 : List (Fin 96) := [5, 0, 11, 6, 81, 21, 16, 27, 22, 37, 32, 38]
def boundary352 : List (Fin 21) := [2, 1, 0, 11, 10, 9, 8, 7, 6, 5, 4, 3]
theorem cpring352 : table352.map.cpring 0 = ring352 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace352 (et : List Color) :
    (cfmap selected352).map.RingTrace (cfring selected352).reverse et ↔
      KempeBoundarySplit.GraphTrace graph352 boundary352.reverse et := by
  rw [cfring, List.reverse_reverse, realization352.forwardRingTrace,
    cpring352, faces352.ringTrace_iff]
  rfl
def darts352 : List (Fin 96) := [75]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration352 : (ctrenum selected352.prog).map realization352.numbering =
    numberedKernelEdges program352 :=
  Realization.map_numbering_of_heq (n := 96) (t := table352) (p := 0)
    {
      numbering := (index program352).symm
      map_eq := numbered352
      point_eq := by decide +kernel } reference352 (kernelEdges_heq program352)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract352 : (cfcontract selected352).map realization352.numbering =
    darts352 := by
  unfold cfcontract
  erw [← listMask_map, enumeration352]
  decide +kernel
theorem contractTrace352 (et : List Color) :
    (cfmap selected352).map.CcRingTrace (cfcontract selected352)
      (cfring selected352).reverse et ↔
      ∃ k : faces352.ContractAssignment darts352,
        et = trace (boundary352.reverse.map k.val) := by
  rw [realization352.ccRingTrace, contract352, cfring, List.reverse_reverse,
    realization352.ring, cpring352, faces352.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid352 : (cfmap selected352).map.ValidContract
    (cfring selected352) (cfcontract selected352) := by
  have hs : (contractCtree selected352).isSome = true := by decide +kernel
  cases hc : contractCtree selected352 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected374 : Config := { cf374 with contract := [30] }
def program374 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 10,
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 9, .fork, .rotate 8, .join, .rotate 8,
  .fork, .rotate 2, .fork, .fork, .fork, .rotate 4,
  .join, .rotate 1, .fork, .rotate 3, .fork, .rotate 1,
  .fork]
theorem reference374 : evaluate program374 = cfmap selected374 := evaluate_eq _
def table374 : Data 100 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cb"
  nodes := "\u0005\u000f\u00010\u0003&\u000b?\u0007\u000c\t\u0000\n6\r\u0002\u0015\u001f" ++
    "\u0011:\u0013\u0006\u001bL\u0017\u001c\u0019\u0010\u001a@\u001d\u0012%/!P#U+5',) *Z-" ++
    "\"\u000491c3(\u000eG72\u0014C;D=\u0008\u001eHA<>KE8BOIF\u0018YMJ$]QVS\u0016TaWN.^[R" ++
    "\\b_X`4"
  faces := "\u0002\u000b\u0004\u000f\u00000\u0008\u0015\n?\u0006\u000c\u000e\t\u00016\u0012" ++
    "\u001b\u0014\u001f\u0010:\u0018U\u001aL\u0016\u001c\u001e\u0019\u0011@\"+$/ P(\u0005" ++
    "*5&,.)!Z2\u000349'c8\r1G<\u0013>C\u0007DB\u001d;HF=7KJAEON\u0017IYR#T]%VXSMa\\-Q^`[W" ++
    "b3_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered374 : numbered program374 = table374.map := by
  apply table374.eq_of_tables
  decide +kernel
def vertex374 : Fin 100 → Fin 22 := lookup ("BCBOBADEDPDCCPCOFGFUFEHIHRHGGRGUKLKVKJMAMTMLLTLVA" ++
    "OANATOPONEUEQEPURUQPQPNQRQNRIRNJVJSJIISINVTVSSTSNNT")
def representative374 : Fin 22 → Fin 100 := lookupBase 0 ("\u0005\u0000\u0001\u0006\u0007" ++
    "\u0010\u0011\u0016\u0017% !&3\u0003\t=\u0019S)\u0013#")
def graph374 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table374.map vertex374
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph374.Adj := by unfold graph374; infer_instance
def faces374 : ConfigurationFaceGraph.Presentation table374.map graph374 where
  vertex := vertex374
  representative := representative374
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization374 : Realization (cfmap selected374) table374 0 :=
  reference374 ▸
    ({
      numbering := (index program374).symm
      map_eq := numbered374
      point_eq := by decide +kernel } : Realization (evaluate program374) table374 0)
def ring374 : List (Fin 100) := [5, 0, 11, 6, 21, 16, 27, 22, 85, 37, 32, 43, 38]
def boundary374 : List (Fin 22) := [12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring374 : table374.map.cpring 0 = ring374 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace374 (et : List Color) :
    (cfmap selected374).map.RingTrace (cfring selected374).reverse et ↔
      KempeBoundarySplit.GraphTrace graph374 boundary374.reverse et := by
  rw [cfring, List.reverse_reverse, realization374.forwardRingTrace,
    cpring374, faces374.ringTrace_iff]
  rfl
def darts374 : List (Fin 100) := [79]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration374 : (ctrenum selected374.prog).map realization374.numbering =
    numberedKernelEdges program374 :=
  Realization.map_numbering_of_heq (n := 100) (t := table374) (p := 0)
    {
      numbering := (index program374).symm
      map_eq := numbered374
      point_eq := by decide +kernel } reference374 (kernelEdges_heq program374)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract374 : (cfcontract selected374).map realization374.numbering =
    darts374 := by
  unfold cfcontract
  erw [← listMask_map, enumeration374]
  decide +kernel
theorem contractTrace374 (et : List Color) :
    (cfmap selected374).map.CcRingTrace (cfcontract selected374)
      (cfring selected374).reverse et ↔
      ∃ k : faces374.ContractAssignment darts374,
        et = trace (boundary374.reverse.map k.val) := by
  rw [realization374.ccRingTrace, contract374, cfring, List.reverse_reverse,
    realization374.ring, cpring374, faces374.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid374 : (cfmap selected374).map.ValidContract
    (cfring selected374) (cfcontract selected374) := by
  have hs : (contractCtree selected374).isSome = true := by decide +kernel
  cases hc : contractCtree selected374 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected483 : Config := { cf483 with contract := [36] }
def program483 : List Step := [
  .join, .rotate 9, .join, .rotate 1, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 3, .join, .rotate 11,
  .fork, .rotate 6, .join, .rotate 7, .join, .rotate 1,
  .join, .rotate 1, .join, .rotate 1, .fork, .rotate 2,
  .fork, .rotate 4, .fork, .fork, .rotate 5, .fork,
  .rotate 1, .fork, .fork, .fork, .fork]
theorem reference483 : evaluate program483 = cfmap selected483 := evaluate_eq _
def table483 : Data 100 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cb"
  nodes := "\u0005\u001b\u0001\"\u0003\u001c\u000bE\u0007\u000c\t\u0011\nU\r\u0012\u000f" ++
    "\u0017\u0010J\u0013\u0018\u0015\u0000\u0016F\u0019\u0002!%\u001d,\u001f1\u0004I#" ++
    "\u001e+A'B)\u0006 ^-2/70Z385=6V9>;&<N?(*QC\u0008\u001aMG$\u0014cKH@RODPYS\u000e:]WT4" ++
    "a[X.b_\\`L"
  faces := "\u0002\u0017\u0004\u001b\u0000\"\u0008+\nE\u0006\u000c\u000e\t\u0010U\u000b\u0012" ++
    "\u0014\u000f\u0016J\u0011\u0018\u001a\u0015\u0001F\u001e\u0005 %\u001c,$\u0003\u001d" ++
    "I(=*A&B.\u001f0^!24/6Z18:5<V7>@;'ND)\u0007QH\u0019#ML\u0013GcP?CRTO\rYX9S]\\3Wa`-[bK" ++
    "_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered483 : numbered program483 = table483.map := by
  apply table483.eq_of_tables
  decide +kernel
def vertex483 : Fin 100 → Fin 22 := lookup ("DCDUDEMLMTMAATANABBNBOBCCOCUFEFPFGEUEPKJKVKLGPGQG" ++
    "HHQHRHIIRISIJJSJVLVLTUOUPONOPVSVTTSTNSRSNRQRNQPQNNP")
def representative483 : Fin 22 → Fin 100 := lookupBase 0 ("\u000b\u0011\u0001\u0000\u0005" ++
    "\u001c!17'&\u0007\u0006\u000f\u0015\u001f/5;\t\u0003)")
def graph483 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table483.map vertex483
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph483.Adj := by unfold graph483; infer_instance
def faces483 : ConfigurationFaceGraph.Presentation table483.map graph483 where
  vertex := vertex483
  representative := representative483
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization483 : Realization (cfmap selected483) table483 0 :=
  reference483 ▸
    ({
      numbering := (index program483).symm
      map_eq := numbered483
      point_eq := by decide +kernel } : Realization (evaluate program483) table483 0)
def ring483 : List (Fin 100) := [5, 0, 23, 17, 11, 6, 43, 38, 61, 55, 49, 33, 28]
def boundary483 : List (Fin 22) := [5, 6, 7, 8, 9, 10, 11, 12, 0, 1, 2, 3, 4]
theorem cpring483 : table483.map.cpring 0 = ring483 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace483 (et : List Color) :
    (cfmap selected483).map.RingTrace (cfring selected483).reverse et ↔
      KempeBoundarySplit.GraphTrace graph483 boundary483.reverse et := by
  rw [cfring, List.reverse_reverse, realization483.forwardRingTrace,
    cpring483, faces483.ringTrace_iff]
  rfl
def darts483 : List (Fin 100) := [97]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration483 : (ctrenum selected483.prog).map realization483.numbering =
    numberedKernelEdges program483 :=
  Realization.map_numbering_of_heq (n := 100) (t := table483) (p := 0)
    {
      numbering := (index program483).symm
      map_eq := numbered483
      point_eq := by decide +kernel } reference483 (kernelEdges_heq program483)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract483 : (cfcontract selected483).map realization483.numbering =
    darts483 := by
  unfold cfcontract
  erw [← listMask_map, enumeration483]
  decide +kernel
theorem contractTrace483 (et : List Color) :
    (cfmap selected483).map.CcRingTrace (cfcontract selected483)
      (cfring selected483).reverse et ↔
      ∃ k : faces483.ContractAssignment darts483,
        et = trace (boundary483.reverse.map k.val) := by
  rw [realization483.ccRingTrace, contract483, cfring, List.reverse_reverse,
    realization483.ring, cpring483, faces483.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid483 : (cfmap selected483).map.ValidContract
    (cfring selected483) (cfcontract selected483) := by
  have hs : (contractCtree selected483).isSome = true := by decide +kernel
  cases hc : contractCtree selected483 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected529 : Config := { cf529 with contract := [33] }
def program529 : List Step := [
  .join, .rotate 2, .join, .rotate 12, .fork, .rotate 5,
  .join, .rotate 9, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 3, .join, .rotate 10, .fork, .rotate 5,
  .join, .rotate 9, .join, .rotate 9, .join, .rotate 9,
  .fork, .rotate 4, .fork, .fork, .rotate 1, .fork,
  .rotate 1, .fork, .rotate 1, .fork, .rotate 2, .fork,
  .rotate 1, .fork]
theorem reference529 : evaluate program529 = cfmap selected529 := evaluate_eq _
def table529 : Data 100 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cb"
  nodes := "\u00055\u0001\u000c\u0003\u0006\u000b\u000f\u0007\u0016\t\u001b\u0004I\r\u0008" ++
    "\u0015%\u0011,\u0013&\nQ\u0017\u001c\u0019!\u001aU\u001d\"\u001f\u0010 Y#\u0012+/'B)" ++
    "<\u0014Z-(\u0000;1F3\u00020A7J926E=a?8*]C>4MG\u000e:NKHLRO\u0018PVS\u001eTcW$.^[D\\b" ++
    "_@`X"
  faces := "\u00020\u00045\u0000\u000c\u0008\u0005\n\u000f\u0006\u0016\u000e\u0003\u0007I" ++
    "\u0012!\u0014%\u0010,\u0018\t\u001aQ\u000b\u001c\u001e\u0019 U\u001b\"$\u001f\u0011Y" ++
    "(\u0015*/&B.\u0013'Z264;\u0001F8<:A1J>+@E7aD)=]H3\rML9GNPK\u0017RTO\u001dVXS#c\\-C^`" ++
    "[?bW_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered529 : numbered program529 = table529.map := by
  apply table529.eq_of_tables
  decide +kernel
def vertex529 : Fin 100 → Fin 22 := lookup ("LMLVLKJKJSJIKVKSFGFPFEISIRIHHRHQHGGQGPDEDUDCEPEUM" ++
    "AMTMVABANATBCBOBNCUCOVTVSTNTSSNSRRNRQQNQPUPUOOPONNP")
def representative529 : Fin 22 → Fin 100 := lookupBase 0 ("17+&\u0015\u0010\u0011\u001b\u000b" ++
    "\u0006\u0005\u0000\u00019?\u0013\u001f\u0019\t3)\u0003")
def graph529 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table529.map vertex529
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph529.Adj := by unfold graph529; infer_instance
def faces529 : ConfigurationFaceGraph.Presentation table529.map graph529 where
  vertex := vertex529
  representative := representative529
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization529 : Realization (cfmap selected529) table529 0 :=
  reference529 ▸
    ({
      numbering := (index program529).symm
      map_eq := numbered529
      point_eq := by decide +kernel } : Realization (evaluate program529) table529 0)
def ring529 : List (Fin 100) := [5, 0, 48, 54, 60, 43, 38, 21, 16, 33, 27, 11, 6]
def boundary529 : List (Fin 22) := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 12, 11, 10]
theorem cpring529 : table529.map.cpring 0 = ring529 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace529 (et : List Color) :
    (cfmap selected529).map.RingTrace (cfring selected529).reverse et ↔
      KempeBoundarySplit.GraphTrace graph529 boundary529.reverse et := by
  rw [cfring, List.reverse_reverse, realization529.forwardRingTrace,
    cpring529, faces529.ringTrace_iff]
  rfl
def darts529 : List (Fin 100) := [82]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration529 : (ctrenum selected529.prog).map realization529.numbering =
    numberedKernelEdges program529 :=
  Realization.map_numbering_of_heq (n := 100) (t := table529) (p := 0)
    {
      numbering := (index program529).symm
      map_eq := numbered529
      point_eq := by decide +kernel } reference529 (kernelEdges_heq program529)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract529 : (cfcontract selected529).map realization529.numbering =
    darts529 := by
  unfold cfcontract
  erw [← listMask_map, enumeration529]
  decide +kernel
theorem contractTrace529 (et : List Color) :
    (cfmap selected529).map.CcRingTrace (cfcontract selected529)
      (cfring selected529).reverse et ↔
      ∃ k : faces529.ContractAssignment darts529,
        et = trace (boundary529.reverse.map k.val) := by
  rw [realization529.ccRingTrace, contract529, cfring, List.reverse_reverse,
    realization529.ring, cpring529, faces529.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid529 : (cfmap selected529).map.ValidContract
    (cfring selected529) (cfcontract selected529) := by
  have hs : (contractCtree selected529).isSome = true := by decide +kernel
  cases hc : contractCtree selected529 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected544 : Config := { cf544 with contract := [34] }
def program544 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 3, .join, .rotate 12,
  .fork, .rotate 5, .join, .rotate 9, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 3, .join, .rotate 10,
  .fork, .rotate 2, .fork, .rotate 4, .fork, .fork,
  .rotate 1, .fork, .rotate 1, .fork, .rotate 1, .fork,
  .rotate 2, .fork, .rotate 1, .fork]
theorem reference544 : evaluate program544 = cfmap selected544 := evaluate_eq _
def table544 : Data 104 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cbedgf"
  nodes := "\u0005\u001b\u0001\"\u0003\u001c\u000bI\u0007\u000c\t\u0011\ne\r\u0012\u000f" ++
    "\u0017\u0010N\u0013\u0018\u0015\u0000\u0016J\u0019\u0002!%\u001d,\u001f1\u0004M#" ++
    "\u001e+;'B)< U-2/70Y385&6]9(AE=F?\u0006*^C>@aG\u0008\u001aQK$\u0014ROLPVS.TZW4Xg[:Db" ++
    "_H`fc\u000ed\\"
  faces := "\u0002\u0017\u0004\u001b\u0000\"\u0008A\nI\u0006\u000c\u000e\t\u0010e\u000b\u0012" ++
    "\u0014\u000f\u0016N\u0011\u0018\u001a\u0015\u0001J\u001e\u0005 %\u001c,$\u0003\u001d" ++
    "M(7*;&B.\u001f0U!24/6Y18:5']>+@E<FD)=^H?\u0007aL\u0019#QP\u0013KRTO-VXS3Z\\W9g`CGbd_" ++
    "\rf[c"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered544 : numbered program544 = table544.map := by
  apply table544.eq_of_tables
  decide +kernel
def vertex544 : Fin 104 → Fin 23 := lookup ("DCDVDENMNUNAAUAOABBOBPBCCPCVFEFQFGEVEQJIJTJKGQGRG" ++
    "HHRHSHIISITLKLWLMKTKWMWMUVPVQPOPQQOQRRORSSOSTWTWUUTUOOT")
def representative544 : Fin 23 → Fin 104 := lookupBase 0 ("\u000b\u0011\u0001\u0000\u0005" ++
    "\u001c!1'&+<\u0007\u0006\u000f\u0015\u001f/5)\t\u0003?")
def graph544 : SimpleGraph (Fin 23) :=
  ConfigurationFaceGraph.graph table544.map vertex544
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph544.Adj := by unfold graph544; infer_instance
def faces544 : ConfigurationFaceGraph.Presentation table544.map graph544 where
  vertex := vertex544
  representative := representative544
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization544 : Realization (cfmap selected544) table544 0 :=
  reference544 ▸
    ({
      numbering := (index program544).symm
      map_eq := numbered544
      point_eq := by decide +kernel } : Realization (evaluate program544) table544 0)
def ring544 : List (Fin 104) := [5, 0, 23, 17, 11, 6, 65, 60, 43, 38, 55, 49, 33, 28]
def boundary544 : List (Fin 23) := [5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 1, 2, 3, 4]
theorem cpring544 : table544.map.cpring 0 = ring544 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace544 (et : List Color) :
    (cfmap selected544).map.RingTrace (cfring selected544).reverse et ↔
      KempeBoundarySplit.GraphTrace graph544 boundary544.reverse et := by
  rw [cfring, List.reverse_reverse, realization544.forwardRingTrace,
    cpring544, faces544.ringTrace_iff]
  rfl
def darts544 : List (Fin 104) := [86]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration544 : (ctrenum selected544.prog).map realization544.numbering =
    numberedKernelEdges program544 :=
  Realization.map_numbering_of_heq (n := 104) (t := table544) (p := 0)
    {
      numbering := (index program544).symm
      map_eq := numbered544
      point_eq := by decide +kernel } reference544 (kernelEdges_heq program544)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract544 : (cfcontract selected544).map realization544.numbering =
    darts544 := by
  unfold cfcontract
  erw [← listMask_map, enumeration544]
  decide +kernel
theorem contractTrace544 (et : List Color) :
    (cfmap selected544).map.CcRingTrace (cfcontract selected544)
      (cfring selected544).reverse et ↔
      ∃ k : faces544.ContractAssignment darts544,
        et = trace (boundary544.reverse.map k.val) := by
  rw [realization544.ccRingTrace, contract544, cfring, List.reverse_reverse,
    realization544.ring, cpring544, faces544.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid544 : (cfmap selected544).map.ValidContract
    (cfring selected544) (cfcontract selected544) := by
  have hs : (contractCtree selected544).isSome = true := by decide +kernel
  cases hc : contractCtree selected544 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected583 : Config := { cf583 with contract := [6] }
def program583 : List Step := [
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 4, .join, .rotate 8,
  .fork, .rotate 5, .join, .rotate 1, .fork, .rotate 6,
  .join, .rotate 1, .fork, .rotate 4, .join, .rotate 1,
  .join, .rotate 1, .fork, .join, .rotate 4, .fork,
  .fork, .rotate 1, .fork]
theorem reference583 : evaluate program583 = cfmap selected583 := evaluate_eq _
def table583 : Data 92 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z"
  nodes := "\u0005\u0019\u0001\u000c\u0003\u0006\u000b\u000f\u0007 \t\u001a\u0004[\r\u0008" ++
    "\u0015)\u0011\u0016\u0013\u0000\u0014-\u0017\u0002\u001f#\u001b8\u001d=\nR!\u001c" ++
    "\u00103%*'\u0012(7+\u0018$C/41&2G5,\u001eN9>;.<H?DA0BME6@QIYKF:UOJ\"VSPTZWLX\u000e"
  faces := "\u0002\u0015\u0004\u0019\u0000\u000c\u0008\u0005\n\u000f\u0006 \u000e\u0003\u0007" ++
    "[\u0012$\u0014)\u0010\u0016\u0018\u0013\u0001-\u001c\u000b\u001e#\u001a8\"\t\u001bR&" ++
    ".(3\u0011*,'\u001770=2C%461+G:\u001d<N\u001f>@;BH/DFA5MJ?LQEYP9IUT!OVXSKZ\rW"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered583 : numbered program583 = table583.map := by
  apply table583.eq_of_tables
  decide +kernel
def vertex583 : Fin 92 → Fin 20 := lookup ("BCBLBAKAKRKJALARDEDMDCCMCLIJITIHJRJTEFENEMMNMLFGFO" ++
    "FNNONLHTHSHGGSGPGOOPOLPSPQPLSTSQTRTQQRQLLR")
def representative583 : Fin 20 → Fin 92 := lookupBase 0 ("\u0005\u0000\u0001\u0010\u0011%/" ++
    "\u001f\u001a\u000b\u0006\u0003\u0013'1AK\t;\u001d")
def graph583 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table583.map vertex583
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph583.Adj := by unfold graph583; infer_instance
def faces583 : ConfigurationFaceGraph.Presentation table583.map graph583 where
  vertex := vertex583
  representative := representative583
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 9) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization583 : Realization (cfmap selected583) table583 0 :=
  reference583 ▸
    ({
      numbering := (index program583).symm
      map_eq := numbered583
      point_eq := by decide +kernel } : Realization (evaluate program583) table583 0)
def ring583 : List (Fin 92) := [5, 0, 21, 16, 36, 46, 61, 31, 26, 11, 6]
def boundary583 : List (Fin 20) := [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring583 : table583.map.cpring 0 = ring583 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace583 (et : List Color) :
    (cfmap selected583).map.RingTrace (cfring selected583).reverse et ↔
      KempeBoundarySplit.GraphTrace graph583 boundary583.reverse et := by
  rw [cfring, List.reverse_reverse, realization583.forwardRingTrace,
    cpring583, faces583.ringTrace_iff]
  rfl
def darts583 : List (Fin 92) := [91]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration583 : (ctrenum selected583.prog).map realization583.numbering =
    numberedKernelEdges program583 :=
  Realization.map_numbering_of_heq (n := 92) (t := table583) (p := 0)
    {
      numbering := (index program583).symm
      map_eq := numbered583
      point_eq := by decide +kernel } reference583 (kernelEdges_heq program583)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract583 : (cfcontract selected583).map realization583.numbering =
    darts583 := by
  unfold cfcontract
  erw [← listMask_map, enumeration583]
  decide +kernel
theorem contractTrace583 (et : List Color) :
    (cfmap selected583).map.CcRingTrace (cfcontract selected583)
      (cfring selected583).reverse et ↔
      ∃ k : faces583.ContractAssignment darts583,
        et = trace (boundary583.reverse.map k.val) := by
  rw [realization583.ccRingTrace, contract583, cfring, List.reverse_reverse,
    realization583.ring, cpring583, faces583.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid583 : (cfmap selected583).map.ValidContract
    (cfring selected583) (cfcontract selected583) := by
  have hs : (contractCtree selected583).isSome = true := by decide +kernel
  cases hc : contractCtree selected583 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected592 : Config := { cf592 with contract := [6] }
def program592 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 1,
  .fork, .rotate 5, .join, .rotate 8, .fork, .rotate 6,
  .fork, .rotate 6, .join, .rotate 1, .fork, .rotate 4,
  .join, .rotate 1, .join, .rotate 1, .fork, .join,
  .rotate 4, .fork, .fork, .rotate 1, .fork]
theorem reference592 : evaluate program592 = cfmap selected592 := evaluate_eq _
def table592 : Data 96 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^"
  nodes := "\u0005\u0019\u0001\u000c\u0003\u0006\u000b\u000f\u0007*\t$\u0004_\r\u0008\u0015#" ++
    "\u0011\u0016\u0013\u0000\u00141\u0017\u0002\u001f7\u001b \u001d\u0010\u001e.!\u0012)" ++
    "-%<'A\nV+&\";/\u0018\u001aG385\u001c6K90(R=B?2@LCHE4FQI:DUM]OJ>YSN,ZWTX^[P\\\u000e"
  faces := "\u0002\u0015\u0004\u0019\u0000\u000c\u0008\u0005\n\u000f\u0006*\u000e\u0003\u0007" ++
    "_\u0012\u001f\u0014#\u0010\u0016\u0018\u0013\u00011\u001c2\u001e7\u001a \"\u001d" ++
    "\u0011.&\u000b(-$<,\t%V0!\u0017;4A6G\u001b8:5/K>'@R)BD?FL3HJE9QNCPUI]T=MYX+SZ\\WO^\r" ++
    "["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered592 : numbered program592 = table592.map := by
  apply table592.eq_of_tables
  decide +kernel
def vertex592 : Fin 96 → Fin 21 := lookup ("BCBMBALALSLKAMASDEDNDCCNCMFGFOFEEOENJKJUJIKSKUNONM" ++
    "GHGPGOOPOMIUITIHHTHQHPPQPMQTQRQMTUTRUSURRSRMMS")
def representative592 : Fin 21 → Fin 96 := lookupBase 0 ("\u0005\u0000\u0001\u0010\u0011\u001a" ++
    "\u001b3)$\u000b\u0006\u0003\u0013\u001d5EO\t?'")
def graph592 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table592.map vertex592
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph592.Adj := by unfold graph592; infer_instance
def faces592 : ConfigurationFaceGraph.Presentation table592.map graph592 where
  vertex := vertex592
  representative := representative592
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 9) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization592 : Realization (cfmap selected592) table592 0 :=
  reference592 ▸
    ({
      numbering := (index program592).symm
      map_eq := numbered592
      point_eq := by decide +kernel } : Realization (evaluate program592) table592 0)
def ring592 : List (Fin 96) := [5, 0, 21, 16, 31, 26, 50, 65, 41, 36, 11, 6]
def boundary592 : List (Fin 21) := [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring592 : table592.map.cpring 0 = ring592 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace592 (et : List Color) :
    (cfmap selected592).map.RingTrace (cfring selected592).reverse et ↔
      KempeBoundarySplit.GraphTrace graph592 boundary592.reverse et := by
  rw [cfring, List.reverse_reverse, realization592.forwardRingTrace,
    cpring592, faces592.ringTrace_iff]
  rfl
def darts592 : List (Fin 96) := [95]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration592 : (ctrenum selected592.prog).map realization592.numbering =
    numberedKernelEdges program592 :=
  Realization.map_numbering_of_heq (n := 96) (t := table592) (p := 0)
    {
      numbering := (index program592).symm
      map_eq := numbered592
      point_eq := by decide +kernel } reference592 (kernelEdges_heq program592)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract592 : (cfcontract selected592).map realization592.numbering =
    darts592 := by
  unfold cfcontract
  erw [← listMask_map, enumeration592]
  decide +kernel
theorem contractTrace592 (et : List Color) :
    (cfmap selected592).map.CcRingTrace (cfcontract selected592)
      (cfring selected592).reverse et ↔
      ∃ k : faces592.ContractAssignment darts592,
        et = trace (boundary592.reverse.map k.val) := by
  rw [realization592.ccRingTrace, contract592, cfring, List.reverse_reverse,
    realization592.ring, cpring592, faces592.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid592 : (cfmap selected592).map.ValidContract
    (cfring selected592) (cfcontract selected592) := by
  have hs : (contractCtree selected592).isSome = true := by decide +kernel
  cases hc : contractCtree selected592 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.TriangleChainEInputs
