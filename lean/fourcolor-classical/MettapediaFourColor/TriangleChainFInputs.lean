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

namespace FourColor.TriangleChainFInputs

open ExecutableConfiguration ConfigurationTable
set_option maxRecDepth 32768


def selected115 : Config := { cf115 with contract := [25] }
def program115 : List Step := [
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 4,
  .join, .rotate 9, .join, .rotate 2, .join, .rotate 9,
  .fork, .rotate 3, .join, .rotate 8, .join, .rotate 8,
  .fork, .fork, .fork, .rotate 4, .join, .rotate 5,
  .join, .rotate 5, .fork, .rotate 3, .fork, .fork,
  .fork]
theorem reference115 : evaluate program115 = cfmap selected115 := evaluate_eq _
def table115 : Data 92 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z"
  nodes := "\u0005C\u0001\u000c\u0003\u0006\u000b\u000f\u0007:\t\u0016\u0004Q\r\u0008\u0015" ++
    "\u001b\u0011\u001c\u0013!\u00106\u0017\"\u0019\u0012\u0014%\u001d,\u001f&\u001a2#" ++
    "\u001e+1'D)> 5-J/($93.\u0018=74\n[;8\u0000I?NA\u0002*MERG@0VKFBUO\u000eHYSPLZWTX<"
  faces := "\u0002>\u0004C\u0000\u000c\u0008\u0005\n\u000f\u0006:\u000e\u0003\u0007Q\u0012" ++
    "\u0016\u0014\u001b\u0010\u001c\u0018\u000b\u001a6\u0011\"\u001e\u0013 %\u0015,$" ++
    "\u0019\u001d2(!*1&D.\u001f05'J4#-98\u00173=<\t7[@+BI\u0001NF)HM?RL/EVPA\rUTGOYXKSZ;W"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered115 : numbered program115 = table115.map := by
  apply table115.eq_of_tables
  decide +kernel
def vertex115 : Fin 92 → Fin 20 := lookup ("EDETEFGFGOGHFTFOJIJSJKIHIPISKSKQKASPSQBABMBCAQALAM" ++
    "QPQLPHPLHOHLDCDRDTCMCNCRMLMNTRTORNRONLNOOL")
def representative115 : Fin 20 → Fin 92 := lookupBase 0 ("!&+\u0001\u0000\u0005\u0006\u000b" ++
    "\u0011\u0010\u0015/)G\t\u0019\u001fA\u0013\u0003")
def graph115 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table115.map vertex115
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph115.Adj := by unfold graph115; infer_instance
def faces115 : ConfigurationFaceGraph.Presentation table115.map graph115 where
  vertex := vertex115
  representative := representative115
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization115 : Realization (cfmap selected115) table115 0 :=
  reference115 ▸
    ({
      numbering := (index program115).symm
      map_eq := numbered115
      point_eq := by decide +kernel } : Realization (evaluate program115) table115 0)
def ring115 : List (Fin 92) := [5, 0, 62, 43, 38, 33, 21, 16, 22, 11, 6]
def boundary115 : List (Fin 20) := [6, 7, 8, 9, 10, 0, 1, 2, 3, 4, 5]
theorem cpring115 : table115.map.cpring 0 = ring115 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace115 (et : List Color) :
    (cfmap selected115).map.RingTrace (cfring selected115).reverse et ↔
      KempeBoundarySplit.GraphTrace graph115 boundary115.reverse et := by
  rw [cfring, List.reverse_reverse, realization115.forwardRingTrace,
    cpring115, faces115.ringTrace_iff]
  rfl
def darts115 : List (Fin 92) := [91]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration115 : (ctrenum selected115.prog).map realization115.numbering =
    numberedKernelEdges program115 :=
  Realization.map_numbering_of_heq (n := 92) (t := table115) (p := 0)
    {
      numbering := (index program115).symm
      map_eq := numbered115
      point_eq := by decide +kernel } reference115 (kernelEdges_heq program115)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract115 : (cfcontract selected115).map realization115.numbering =
    darts115 := by
  unfold cfcontract
  erw [← listMask_map, enumeration115]
  decide +kernel
theorem contractTrace115 (et : List Color) :
    (cfmap selected115).map.CcRingTrace (cfcontract selected115)
      (cfring selected115).reverse et ↔
      ∃ k : faces115.ContractAssignment darts115,
        et = trace (boundary115.reverse.map k.val) := by
  rw [realization115.ccRingTrace, contract115, cfring, List.reverse_reverse,
    realization115.ring, cpring115, faces115.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid115 : (cfmap selected115).map.ValidContract
    (cfring selected115) (cfcontract selected115) := by
  have hs : (contractCtree selected115).isSome = true := by decide +kernel
  cases hc : contractCtree selected115 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected131 : Config := { cf131 with contract := [29] }
def program131 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 3,
  .join, .rotate 10, .fork, .rotate 4, .join, .rotate 9,
  .join, .rotate 2, .join, .rotate 9, .fork, .rotate 3,
  .join, .rotate 8, .join, .rotate 8, .fork, .fork,
  .fork, .rotate 3, .join, .rotate 5, .fork, .rotate 3,
  .fork, .fork, .fork]
theorem reference131 : evaluate program131 = cfmap selected131 := evaluate_eq _
def table131 : Data 96 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^"
  nodes := "\u0005M\u0001\u000c\u0003\u0006\u000b\u000f\u0007\u0016\t\u0010\u0004R\r\u0008" ++
    "\u0015\u0019\u0011D\u0013 \nU\u0017\u0012\u001f%\u001b&\u001d+\u001a@!,#\u001c\u001e" ++
    "/'6)0$<-(5;1H3\u0000*?7N92.C=8\"GA>\u0014_EB4QIVK\u0002:ZOJ\u000eYS\u0018L]WTP^[X\\F"
  faces := "\u00025\u0004M\u0000\u000c\u0008\u0005\n\u000f\u0006\u0016\u000e\u0003\u0007R" ++
    "\u0012\u000b\u0014\u0019\u0010D\u0018\t\u0011U\u001c \u001e%\u001a&\"\u0015$@\u001b," ++
    "(\u001d*/\u001f6.#'<2+4;0H8):?1N>-7CB!=GF\u0013A_J3LQ\u0001VP9IZT\r\u0017YXKS]\\OW^E" ++
    "["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered131 : numbered program131 = table131.map := by
  apply table131.eq_of_tables
  decide +kernel
def vertex131 : Fin 96 → Fin 21 := lookup ("DCDSDEFEFUFGESEUHGHPHIGUGPKJKTKLJIJQJTLTLRLATQTRBA" ++
    "BNBCARAMANRQRMQIQMIPIMCNCOCSNMNOUSUPSOSPOMOPPM")
def representative131 : Fin 21 → Fin 96 := lookupBase 0 ("+0\u0001\u0000\u0005\u0006\u000b" ++
    "\u0010\u0015\u001b\u001a\u001f93K\u0013#)\u0003\u001d\t")
def graph131 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table131.map vertex131
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph131.Adj := by unfold graph131; infer_instance
def faces131 : ConfigurationFaceGraph.Presentation table131.map graph131 where
  vertex := vertex131
  representative := representative131
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization131 : Realization (cfmap selected131) table131 0 :=
  reference131 ▸
    ({
      numbering := (index program131).symm
      map_eq := numbered131
      point_eq := by decide +kernel } : Realization (evaluate program131) table131 0)
def ring131 : List (Fin 96) := [5, 0, 53, 48, 43, 31, 26, 32, 21, 16, 11, 6]
def boundary131 : List (Fin 21) := [5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4]
theorem cpring131 : table131.map.cpring 0 = ring131 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace131 (et : List Color) :
    (cfmap selected131).map.RingTrace (cfring selected131).reverse et ↔
      KempeBoundarySplit.GraphTrace graph131 boundary131.reverse et := by
  rw [cfring, List.reverse_reverse, realization131.forwardRingTrace,
    cpring131, faces131.ringTrace_iff]
  rfl
def darts131 : List (Fin 96) := [95]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration131 : (ctrenum selected131.prog).map realization131.numbering =
    numberedKernelEdges program131 :=
  Realization.map_numbering_of_heq (n := 96) (t := table131) (p := 0)
    {
      numbering := (index program131).symm
      map_eq := numbered131
      point_eq := by decide +kernel } reference131 (kernelEdges_heq program131)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract131 : (cfcontract selected131).map realization131.numbering =
    darts131 := by
  unfold cfcontract
  erw [← listMask_map, enumeration131]
  decide +kernel
theorem contractTrace131 (et : List Color) :
    (cfmap selected131).map.CcRingTrace (cfcontract selected131)
      (cfring selected131).reverse et ↔
      ∃ k : faces131.ContractAssignment darts131,
        et = trace (boundary131.reverse.map k.val) := by
  rw [realization131.ccRingTrace, contract131, cfring, List.reverse_reverse,
    realization131.ring, cpring131, faces131.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid131 : (cfmap selected131).map.ValidContract
    (cfring selected131) (cfcontract selected131) := by
  have hs : (contractCtree selected131).isSome = true := by decide +kernel
  cases hc : contractCtree selected131 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected160 : Config := { cf160 with contract := [30] }
def program160 : List Step := [
  .join, .rotate 2, .join, .rotate 12, .fork, .rotate 3,
  .join, .rotate 11, .fork, .rotate 3, .join, .rotate 2,
  .join, .rotate 10, .fork, .rotate 2, .join, .rotate 9,
  .fork, .rotate 3, .join, .rotate 8, .join, .rotate 8,
  .fork, .fork, .fork, .rotate 3, .join, .rotate 5,
  .fork, .rotate 3, .fork, .fork, .fork]
theorem reference160 : evaluate program160 = cfmap selected160 := evaluate_eq _
def table160 : Data 100 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cb"
  nodes := "\u0005Q\u0001\u000c\u0003\u0006\u000b\u000f\u0007\u0016\t\u0010\u0004V\r\u0008" ++
    "\u0015\u0019\u0011H\u0013\u001a\nY\u0017\u0012\u001fD\u001b&\u001d %)!*#/\u001e0'\"$" ++
    "3+:-4(@1,9?5L7\u0000.C;R=62GA<\u001cKEB\u0014cIF8UMZO\u0002>^SN\u000e]W\u0018Pa[XTb_" ++
    "\\`J"
  faces := "\u00029\u0004Q\u0000\u000c\u0008\u0005\n\u000f\u0006\u0016\u000e\u0003\u0007V" ++
    "\u0012\u000b\u0014\u0019\u0010H\u0018\t\u0011Y\u001c\u0015\u001eD\u001a&\"\u001f$) *" ++
    "(\u001d!0,#.3%:2'+@6/8?4L<->C5RB1;GF\u001bAKJ\u0013EcN7PU\u0001ZT=M^X\r\u0017]\\OWa`" ++
    "S[bI_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered160 : numbered program160 = table160.map := by
  apply table160.eq_of_tables
  decide +kernel
def vertex160 : Fin 100 → Fin 22 := lookup ("DCDTDEFEFVFGETEVHGHQHIGVGQJIJRJKLKLULMKRKUMUMSMAU" ++
    "RUSBABOBCASANAOSRSNRIRNIQINCOCPCTONOPVTVQTPTQPNPQQN")
def representative160 : Fin 22 → Fin 100 := lookupBase 0 ("/4\u0001\u0000\u0005\u0006\u000b" ++
    "\u0010\u0015\u001a\u001f %=7O\u0013\u001d-\u0003#\t")
def graph160 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table160.map vertex160
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph160.Adj := by unfold graph160; infer_instance
def faces160 : ConfigurationFaceGraph.Presentation table160.map graph160 where
  vertex := vertex160
  representative := representative160
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization160 : Realization (cfmap selected160) table160 0 :=
  reference160 ▸
    ({
      numbering := (index program160).symm
      map_eq := numbered160
      point_eq := by decide +kernel } : Realization (evaluate program160) table160 0)
def ring160 : List (Fin 100) := [5, 0, 57, 52, 47, 37, 32, 31, 26, 21, 16, 11, 6]
def boundary160 : List (Fin 22) := [5, 6, 7, 8, 9, 10, 11, 12, 0, 1, 2, 3, 4]
theorem cpring160 : table160.map.cpring 0 = ring160 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace160 (et : List Color) :
    (cfmap selected160).map.RingTrace (cfring selected160).reverse et ↔
      KempeBoundarySplit.GraphTrace graph160 boundary160.reverse et := by
  rw [cfring, List.reverse_reverse, realization160.forwardRingTrace,
    cpring160, faces160.ringTrace_iff]
  rfl
def darts160 : List (Fin 100) := [99]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration160 : (ctrenum selected160.prog).map realization160.numbering =
    numberedKernelEdges program160 :=
  Realization.map_numbering_of_heq (n := 100) (t := table160) (p := 0)
    {
      numbering := (index program160).symm
      map_eq := numbered160
      point_eq := by decide +kernel } reference160 (kernelEdges_heq program160)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract160 : (cfcontract selected160).map realization160.numbering =
    darts160 := by
  unfold cfcontract
  erw [← listMask_map, enumeration160]
  decide +kernel
theorem contractTrace160 (et : List Color) :
    (cfmap selected160).map.CcRingTrace (cfcontract selected160)
      (cfring selected160).reverse et ↔
      ∃ k : faces160.ContractAssignment darts160,
        et = trace (boundary160.reverse.map k.val) := by
  rw [realization160.ccRingTrace, contract160, cfring, List.reverse_reverse,
    realization160.ring, cpring160, faces160.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid160 : (cfmap selected160).map.ValidContract
    (cfring selected160) (cfcontract selected160) := by
  have hs : (contractCtree selected160).isSome = true := by decide +kernel
  cases hc : contractCtree selected160 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected174 : Config := { cf174 with contract := [36] }
def program174 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 9, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 4, .join, .rotate 8, .join, .rotate 8,
  .join, .rotate 8, .fork, .fork, .fork, .fork,
  .rotate 4, .fork, .fork, .fork]
theorem reference174 : evaluate program174 = cfmap selected174 := evaluate_eq _
def table174 : Data 102 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cbed"
  nodes := "\u0005\u000f\u0001T\u0003&\u000b;\u0007\u000c\t\u0000\n[\r\u0002\u0015\u001f" ++
    "\u0011B\u0013<\u001b%\u0017\u001c\u0019\u0010\u001a5\u001d\u0012\u0016+!1#\u0018 P'," ++
    ")\"*L-2/$0H3\u001e\u0006A7X9\u00086G=\\?8\u0014KC`E>4OID.SMJ(WQN\u0004eUR:_Y\u000e@c" ++
    "]ZFda^bV"
  faces := "\u0002\u000b\u0004\u000f\u0000T\u00086\n;\u0006\u000c\u000e\t\u0001[\u0012\u001b" ++
    "\u0014\u001f\u0010B\u0018 \u001a%\u0016\u001c\u001e\u0019\u00115\"&$+\u00171(\u0005*" ++
    "P!,.)0L#24/\u001dH8<:A\u0007X>\u0015@G7\\D\u0013FK=`J3CON-ISR'MWV\u0003QeZ9\r_^?YcbE" ++
    "]dUa"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered174 : numbered program174 = table174.map := by
  apply table174.eq_of_tables
  decide +kernel
def vertex174 : Fin 102 → Fin 22 := lookup ("LKLRLAJIJVJKKVKRFEFPFGDCDTDEETEPCBCSCTBABNBSSNSOS" ++
    "TTOTPIHIUIVHGHQHUGPGMGQPOPMONOMNANMARAMVUVRUQURQMQRRM")
def representative174 : Fin 22 → Fin 102 := lookupBase 0 ("\u0005!\u0017\u0016\u0011\u0010" ++
    "\u00157\u0007\u0006\u0001\u0000E)/\u0013?\u0003#\u00199\t")
def graph174 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table174.map vertex174
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph174.Adj := by unfold graph174; infer_instance
def faces174 : ConfigurationFaceGraph.Presentation table174.map graph174 where
  vertex := vertex174
  representative := representative174
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization174 : Realization (cfmap selected174) table174 0 :=
  reference174 ▸
    ({
      numbering := (index program174).symm
      map_eq := numbered174
      point_eq := by decide +kernel } : Realization (evaluate program174) table174 0)
def ring174 : List (Fin 102) := [5, 0, 11, 6, 54, 60, 21, 16, 27, 22, 32, 38]
def boundary174 : List (Fin 22) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]
theorem cpring174 : table174.map.cpring 0 = ring174 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace174 (et : List Color) :
    (cfmap selected174).map.RingTrace (cfring selected174).reverse et ↔
      KempeBoundarySplit.GraphTrace graph174 boundary174.reverse et := by
  rw [cfring, List.reverse_reverse, realization174.forwardRingTrace,
    cpring174, faces174.ringTrace_iff]
  rfl
def darts174 : List (Fin 102) := [101]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration174 : (ctrenum selected174.prog).map realization174.numbering =
    numberedKernelEdges program174 :=
  Realization.map_numbering_of_heq (n := 102) (t := table174) (p := 0)
    {
      numbering := (index program174).symm
      map_eq := numbered174
      point_eq := by decide +kernel } reference174 (kernelEdges_heq program174)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract174 : (cfcontract selected174).map realization174.numbering =
    darts174 := by
  unfold cfcontract
  erw [← listMask_map, enumeration174]
  decide +kernel
theorem contractTrace174 (et : List Color) :
    (cfmap selected174).map.CcRingTrace (cfcontract selected174)
      (cfring selected174).reverse et ↔
      ∃ k : faces174.ContractAssignment darts174,
        et = trace (boundary174.reverse.map k.val) := by
  rw [realization174.ccRingTrace, contract174, cfring, List.reverse_reverse,
    realization174.ring, cpring174, faces174.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid174 : (cfmap selected174).map.ValidContract
    (cfring selected174) (cfcontract selected174) := by
  have hs : (contractCtree selected174).isSome = true := by decide +kernel
  cases hc : contractCtree selected174 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected214 : Config := { cf214 with contract := [37] }
def program214 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 10,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 9,
  .join, .rotate 1, .fork, .rotate 9, .join, .rotate 9,
  .join, .rotate 1, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 8, .join, .rotate 8, .fork, .fork,
  .fork, .fork, .rotate 4, .fork, .fork, .fork]
theorem reference214 : evaluate program214 = cfmap selected214 := evaluate_eq _
def table214 : Data 106 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cbedgfih"
  nodes := "\u0005\u000f\u0001X\u00030\u000b\u0019\u0007\u000c\t\u0000\n_\r\u0002\u0015E" ++
    "\u0011\u0016\u0013\u0006\u0014\\\u0017\u0008\u001f)\u001bF\u001d@%/!&#\u001a$?'" ++
    "\u001c 5+;-\"*T163,4P7<9.:L=(\u0010KA`C\u0012\u001eOGdIB>SMH8WQN2[UR\u0004iYV\u0018c" ++
    "]\u000eDga^JhebfZ"
  faces := "\u0002\u000b\u0004\u000f\u0000X\u0008\u0015\n\u0019\u0006\u000c\u000e\t\u0001_" ++
    "\u0012@\u0014E\u0010\u0016\u0018\u0013\u0007\\\u001c%\u001e)\u001aF\"*$/ &(#\u001b?," ++
    "0.5!;2\u00054T+683:P-<>9'LB\u001fDK\u0011`H\u001dJOAdN=GSR7MWV1Q[Z\u0003Ui^\u0017\rc" ++
    "bC]gfIahYe"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered214 : numbered program214 = table214.map := by
  apply table214.eq_of_tables
  decide +kernel
def vertex214 : Fin 106 → Fin 23 := lookup ("MLMSMAKJKWKLLWLSIHIVIJJVJWFEFQFGDCDUDEEUEQCBCTCUB" ++
    "ABOBTTOTPTUUPUQHGHRHVGQGNGRQPQNPOPNOAONASANWVWSVRVSRNRSSN")
def representative214 : Fin 23 → Fin 106 := lookupBase 0 ("\u0005+! \u001b\u001a\u001f\u0011" ++
    "\u0010\u0007\u0006\u0001\u0000I39\u001dC\u0003-#\u0013\t")
def graph214 : SimpleGraph (Fin 23) :=
  ConfigurationFaceGraph.graph table214.map vertex214
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph214.Adj := by unfold graph214; infer_instance
def faces214 : ConfigurationFaceGraph.Presentation table214.map graph214 where
  vertex := vertex214
  representative := representative214
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization214 : Realization (cfmap selected214) table214 0 :=
  reference214 ▸
    ({
      numbering := (index program214).symm
      map_eq := numbered214
      point_eq := by decide +kernel } : Realization (evaluate program214) table214 0)
def ring214 : List (Fin 106) := [5, 0, 11, 6, 21, 16, 64, 31, 26, 37, 32, 42, 48]
def boundary214 : List (Fin 23) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0]
theorem cpring214 : table214.map.cpring 0 = ring214 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace214 (et : List Color) :
    (cfmap selected214).map.RingTrace (cfring selected214).reverse et ↔
      KempeBoundarySplit.GraphTrace graph214 boundary214.reverse et := by
  rw [cfring, List.reverse_reverse, realization214.forwardRingTrace,
    cpring214, faces214.ringTrace_iff]
  rfl
def darts214 : List (Fin 106) := [105]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration214 : (ctrenum selected214.prog).map realization214.numbering =
    numberedKernelEdges program214 :=
  Realization.map_numbering_of_heq (n := 106) (t := table214) (p := 0)
    {
      numbering := (index program214).symm
      map_eq := numbered214
      point_eq := by decide +kernel } reference214 (kernelEdges_heq program214)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract214 : (cfcontract selected214).map realization214.numbering =
    darts214 := by
  unfold cfcontract
  erw [← listMask_map, enumeration214]
  decide +kernel
theorem contractTrace214 (et : List Color) :
    (cfmap selected214).map.CcRingTrace (cfcontract selected214)
      (cfring selected214).reverse et ↔
      ∃ k : faces214.ContractAssignment darts214,
        et = trace (boundary214.reverse.map k.val) := by
  rw [realization214.ccRingTrace, contract214, cfring, List.reverse_reverse,
    realization214.ring, cpring214, faces214.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid214 : (cfmap selected214).map.ValidContract
    (cfring selected214) (cfcontract selected214) := by
  have hs : (contractCtree selected214).isSome = true := by decide +kernel
  cases hc : contractCtree selected214 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected383 : Config := { cf383 with contract := [31] }
def program383 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 1,
  .fork, .rotate 7, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 1, .fork, .rotate 5, .join, .rotate 1,
  .join, .rotate 1, .fork, .join, .rotate 5, .fork,
  .fork, .fork, .rotate 1, .fork]
theorem reference383 : evaluate program383 = cfmap selected383 := evaluate_eq _
def table383 : Data 96 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^"
  nodes := "\u0005\u000f\u00018\u0003=\u000b\u0019\u0007\u000c\t\u0000\nR\r\u0002\u0015#" ++
    "\u0011\u0016\u0013\u0006\u0014V\u0017\u0008\u001f-\u001b \u001d\u0010\u001e_!\u0012)" ++
    "3%*'\u001a(7+\u001c$C/41&2G5,\u0004N9>;.<H?DA0BME6@QI]KF:UOJ\u000eYSP\u0018ZWTX^[L\\" ++
    "\""
  faces := "\u0002\u000b\u0004\u000f\u00008\u0008\u0015\n\u0019\u0006\u000c\u000e\t\u0001R" ++
    "\u0012\u001f\u0014#\u0010\u0016\u0018\u0013\u0007V\u001c)\u001e-\u001a \"\u001d" ++
    "\u0011_&.(3$*,'\u001b70=2C%461+G:\u0003<N\u0005>@;BH/DFA5MJ?LQE]P9IUT\rOYX\u0017SZ\\" ++
    "WK^!["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered383 : numbered program383 = table383.map := by
  apply table383.eq_of_tables
  decide +kernel
def vertex383 : Fin 96 → Fin 21 := lookup ("CDCPCBEFEQEDDQDPGHGRGFFRFQIJISIHHSHRKLKUKJJUJSLALT" ++
    "LUUTUSBPBOBAAOANATTNTSNONMNSOPOMPQPMQRQMMRMSSR")
def representative383 : Fin 21 → Fin 96 := lookupBase 0 ("/\u0005\u0000\u0001\u0006\u0007" ++
    "\u0010\u0011\u001a\u001b$%KA;\u0003\t\u0013\u001d1'")
def graph383 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table383.map vertex383
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph383.Adj := by unfold graph383; infer_instance
def faces383 : ConfigurationFaceGraph.Presentation table383.map graph383 where
  vertex := vertex383
  representative := representative383
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization383 : Realization (cfmap selected383) table383 0 :=
  reference383 ▸
    ({
      numbering := (index program383).symm
      map_eq := numbered383
      point_eq := by decide +kernel } : Realization (evaluate program383) table383 0)
def ring383 : List (Fin 96) := [5, 0, 11, 6, 21, 16, 31, 26, 41, 36, 46, 61]
def boundary383 : List (Fin 21) := [0, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]
theorem cpring383 : table383.map.cpring 0 = ring383 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace383 (et : List Color) :
    (cfmap selected383).map.RingTrace (cfring selected383).reverse et ↔
      KempeBoundarySplit.GraphTrace graph383 boundary383.reverse et := by
  rw [cfring, List.reverse_reverse, realization383.forwardRingTrace,
    cpring383, faces383.ringTrace_iff]
  rfl
def darts383 : List (Fin 96) := [93]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration383 : (ctrenum selected383.prog).map realization383.numbering =
    numberedKernelEdges program383 :=
  Realization.map_numbering_of_heq (n := 96) (t := table383) (p := 0)
    {
      numbering := (index program383).symm
      map_eq := numbered383
      point_eq := by decide +kernel } reference383 (kernelEdges_heq program383)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract383 : (cfcontract selected383).map realization383.numbering =
    darts383 := by
  unfold cfcontract
  erw [← listMask_map, enumeration383]
  decide +kernel
theorem contractTrace383 (et : List Color) :
    (cfmap selected383).map.CcRingTrace (cfcontract selected383)
      (cfring selected383).reverse et ↔
      ∃ k : faces383.ContractAssignment darts383,
        et = trace (boundary383.reverse.map k.val) := by
  rw [realization383.ccRingTrace, contract383, cfring, List.reverse_reverse,
    realization383.ring, cpring383, faces383.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid383 : (cfmap selected383).map.ValidContract
    (cfring selected383) (cfcontract selected383) := by
  have hs : (contractCtree selected383).isSome = true := by decide +kernel
  cases hc : contractCtree selected383 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected397 : Config := { cf397 with contract := [34] }
def program397 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 10,
  .join, .rotate 1, .fork, .rotate 9, .join, .rotate 1,
  .fork, .rotate 8, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 1, .fork, .rotate 6, .join, .rotate 1,
  .join, .rotate 7, .join, .rotate 7, .fork, .fork,
  .fork, .rotate 1, .fork, .rotate 1, .fork, .rotate 2,
  .fork]
theorem reference397 : evaluate program397 = cfmap selected397 := evaluate_eq _
def table397 : Data 100 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cb"
  nodes := "\u0005\u000f\u00018\u0003=\u000b\u0019\u0007\u000c\t\u0000\nJ\r\u0002\u0015#" ++
    "\u0011\u0016\u0013\u0006\u0014N\u0017\u0008\u001f-\u001b \u001d\u0010\u001eR!\u0012)" ++
    "7%*'\u001a(a+\u001c3C/41$2^5&\u0004D9>;.<I?]A0:MEYG@\u000eQKF\u0018UOL\"VSPTZWHXc[B6" ++
    "b_,`\\"
  faces := "\u0002\u000b\u0004\u000f\u00008\u0008\u0015\n\u0019\u0006\u000c\u000e\t\u0001J" ++
    "\u0012\u001f\u0014#\u0010\u0016\u0018\u0013\u0007N\u001c)\u001e-\u001a \"\u001d" ++
    "\u0011R&3(7$*,'\u001ba0=2C.461%^:\u0003<D\u0005>@;BI/]F9HM?YL\rEQP\u0017KUT!OVXSGZ\\" ++
    "WAc`5+b[_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered397 : numbered program397 = table397.map := by
  apply table397.eq_of_tables
  decide +kernel
def vertex397 : Fin 100 → Fin 22 := lookup ("CDCQCBEFEREDDRDQGHGSGFFSFRIJITIHHTHSKLKVKJJVJTMAM" ++
    "UMLLULVBQBPBAAPAOAUPQPNPOQRQNRSRNSTSNNTNOOTOUVUVTTU")
def representative397 : Fin 22 → Fin 100 := lookupBase 0 ("/\u0005\u0000\u0001\u0006\u0007" ++
    "\u0010\u0011\u001a\u001b$%.GA;\u0003\t\u0013\u001d1'")
def graph397 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table397.map vertex397
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph397.Adj := by unfold graph397; infer_instance
def faces397 : ConfigurationFaceGraph.Presentation table397.map graph397 where
  vertex := vertex397
  representative := representative397
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization397 : Realization (cfmap selected397) table397 0 :=
  reference397 ▸
    ({
      numbering := (index program397).symm
      map_eq := numbered397
      point_eq := by decide +kernel } : Realization (evaluate program397) table397 0)
def ring397 : List (Fin 100) := [5, 0, 11, 6, 21, 16, 31, 26, 41, 36, 51, 46, 61]
def boundary397 : List (Fin 22) := [0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]
theorem cpring397 : table397.map.cpring 0 = ring397 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace397 (et : List Color) :
    (cfmap selected397).map.RingTrace (cfring selected397).reverse et ↔
      KempeBoundarySplit.GraphTrace graph397 boundary397.reverse et := by
  rw [cfring, List.reverse_reverse, realization397.forwardRingTrace,
    cpring397, faces397.ringTrace_iff]
  rfl
def darts397 : List (Fin 100) := [86]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration397 : (ctrenum selected397.prog).map realization397.numbering =
    numberedKernelEdges program397 :=
  Realization.map_numbering_of_heq (n := 100) (t := table397) (p := 0)
    {
      numbering := (index program397).symm
      map_eq := numbered397
      point_eq := by decide +kernel } reference397 (kernelEdges_heq program397)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract397 : (cfcontract selected397).map realization397.numbering =
    darts397 := by
  unfold cfcontract
  erw [← listMask_map, enumeration397]
  decide +kernel
theorem contractTrace397 (et : List Color) :
    (cfmap selected397).map.CcRingTrace (cfcontract selected397)
      (cfring selected397).reverse et ↔
      ∃ k : faces397.ContractAssignment darts397,
        et = trace (boundary397.reverse.map k.val) := by
  rw [realization397.ccRingTrace, contract397, cfring, List.reverse_reverse,
    realization397.ring, cpring397, faces397.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid397 : (cfmap selected397).map.ValidContract
    (cfring selected397) (cfcontract selected397) := by
  have hs : (contractCtree selected397).isSome = true := by decide +kernel
  cases hc : contractCtree selected397 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected419 : Config := { cf419 with contract := [29] }
def program419 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 10, .fork, .rotate 4, .join, .rotate 2,
  .join, .rotate 9, .fork, .rotate 2, .join, .rotate 1,
  .fork, .rotate 4, .join, .rotate 7, .fork, .rotate 2,
  .join, .rotate 6, .fork, .rotate 3, .fork, .fork,
  .fork, .rotate 2, .fork]
theorem reference419 : evaluate program419 = cfmap selected419 := evaluate_eq _
def table419 : Data 90 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX"
  nodes := "\u0005\u000f\u0001\u0016\u0003\u0010\u000b3\u0007\u000c\t\u0000\nW\r\u0002\u0015" ++
    "\u0019\u00114\u00139\u0004:\u0017\u0012\u001fC\u001b&\u001d %)!*#/\u001eH'\"$K+0-" ++
    "\u0006.T1\u0008\u0014=5>7\u001a\u0018D;68G?LA\u001c<PE@(OI,BSMJFYQN2XU\u000eVR"
  faces := "\u0002\u000b\u0004\u000f\u0000\u0016\u0008/\n3\u0006\u000c\u000e\t\u0001W\u0012" ++
    "\u0005\u0014\u0019\u00104\u0018\u0003\u0011:\u001c9\u001eC\u001a&\"\u001f$) *(\u001d" ++
    "!H,#.K%02-\u0007T6\u00138=\u0015><\u00175D@7BG\u001bLF;?PJ'+ONAISREMYV1\rXQU"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered419 : numbered program419 = table419.map := by
  apply table419.eq_of_tables
  decide +kernel
def vertex419 : Fin 90 → Fin 20 := lookup ("BABMBCLKLRLAARAMDCDNDECMCNGFGSGHIHITIJHSHTJTJQJKKQ" ++
    "KRENEOEFNMNOFOFPFSOMOPTSTQSPSQPMPQRQRMMQ")
def representative419 : Fin 20 → Fin 90 := lookupBase 0 ("\u0001\u0000\u0005\u0010\u0015\u001b" ++
    "\u001a\u001f %\u0007\u0006\u0003\u00137A-\t\u001d#")
def graph419 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table419.map vertex419
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph419.Adj := by unfold graph419; infer_instance
def faces419 : ConfigurationFaceGraph.Presentation table419.map graph419 where
  vertex := vertex419
  representative := representative419
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization419 : Realization (cfmap selected419) table419 0 :=
  reference419 ▸
    ({
      numbering := (index program419).symm
      map_eq := numbered419
      point_eq := by decide +kernel } : Realization (evaluate program419) table419 0)
def ring419 : List (Fin 90) := [5, 0, 11, 6, 47, 37, 32, 31, 26, 57, 21, 16]
def boundary419 : List (Fin 20) := [3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2]
theorem cpring419 : table419.map.cpring 0 = ring419 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace419 (et : List Color) :
    (cfmap selected419).map.RingTrace (cfring selected419).reverse et ↔
      KempeBoundarySplit.GraphTrace graph419 boundary419.reverse et := by
  rw [cfring, List.reverse_reverse, realization419.forwardRingTrace,
    cpring419, faces419.ringTrace_iff]
  rfl
def darts419 : List (Fin 90) := [80]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration419 : (ctrenum selected419.prog).map realization419.numbering =
    numberedKernelEdges program419 :=
  Realization.map_numbering_of_heq (n := 90) (t := table419) (p := 0)
    {
      numbering := (index program419).symm
      map_eq := numbered419
      point_eq := by decide +kernel } reference419 (kernelEdges_heq program419)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract419 : (cfcontract selected419).map realization419.numbering =
    darts419 := by
  unfold cfcontract
  erw [← listMask_map, enumeration419]
  decide +kernel
theorem contractTrace419 (et : List Color) :
    (cfmap selected419).map.CcRingTrace (cfcontract selected419)
      (cfring selected419).reverse et ↔
      ∃ k : faces419.ContractAssignment darts419,
        et = trace (boundary419.reverse.map k.val) := by
  rw [realization419.ccRingTrace, contract419, cfring, List.reverse_reverse,
    realization419.ring, cpring419, faces419.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid419 : (cfmap selected419).map.ValidContract
    (cfring selected419) (cfcontract selected419) := by
  have hs : (contractCtree selected419).isSome = true := by decide +kernel
  cases hc : contractCtree selected419 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected559 : Config := { cf559 with contract := [30] }
def program559 : List Step := [
  .join, .rotate 2, .join, .rotate 12, .fork, .rotate 10,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 9,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 1,
  .fork, .rotate 8, .fork, .rotate 5, .join, .rotate 1,
  .fork, .rotate 6, .join, .rotate 1, .fork, .rotate 4,
  .fork, .rotate 1, .fork, .rotate 1, .fork, .rotate 2,
  .fork]
theorem reference559 : evaluate program559 = cfmap selected559 := evaluate_eq _
def table559 : Data 94 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\"
  nodes := "\u0005\u0019\u0001\u000c\u0003\u0006\u000b\u000f\u00074\t*\u0004X\r\u0008\u0015=" ++
    "\u0011\u0016\u0013\u0000\u0014A\u0017\u0002\u001f)\u001bB\u001d8%3!&#\u001a$O'\u001c" ++
    "/7+0- .L1\"\n[5,\u0010G9>;\u0012<K?\u0018\u001eSCHE:FWI@2PM(NTQDR]UJ\u000e\\Y6ZV"
  faces := "\u0002\u0015\u0004\u0019\u0000\u000c\u0008\u0005\n\u000f\u00064\u000e\u0003\u0007" ++
    "X\u00128\u0014=\u0010\u0016\u0018\u0013\u0001A\u001c%\u001e)\u001aB\"/$3 &(#\u001bO," ++
    "\u000b.7*02-!L6\t+[:\u001f<G\u0011>@;\u0017KD\u001dFS9HJE?WN1'PRMCTVQI]Z\r5\\UY"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered559 : numbered program559 = table559.map := by
  apply table559.eq_of_tables
  decide +kernel
def vertex559 : Fin 94 → Fin 21 := lookup ("BCBNBAMAMSMLANASDEDODCCOCNGHGTGFIJIUIHHUHTKLKRKJJR" ++
    "JULSLREFEPEOOPONFTFQFPPQPNURUTTRTQQRQNSNSRRN")
def representative559 : Fin 21 → Fin 94 := lookupBase 0 ("\u0005\u0000\u0001\u0010\u0011\u001f" ++
    "\u001a\u001b !*\u000b\u0006\u0003\u0013;E-\t\u001d#")
def graph559 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table559.map vertex559
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph559.Adj := by unfold graph559; infer_instance
def faces559 : ConfigurationFaceGraph.Presentation table559.map graph559 where
  vertex := vertex559
  representative := representative559
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization559 : Realization (cfmap selected559) table559 0 :=
  reference559 ▸
    ({
      numbering := (index program559).symm
      map_eq := numbered559
      point_eq := by decide +kernel } : Realization (evaluate program559) table559 0)
def ring559 : List (Fin 94) := [5, 0, 21, 16, 56, 31, 26, 37, 32, 47, 42, 11, 6]
def boundary559 : List (Fin 21) := [12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring559 : table559.map.cpring 0 = ring559 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace559 (et : List Color) :
    (cfmap selected559).map.RingTrace (cfring selected559).reverse et ↔
      KempeBoundarySplit.GraphTrace graph559 boundary559.reverse et := by
  rw [cfring, List.reverse_reverse, realization559.forwardRingTrace,
    cpring559, faces559.ringTrace_iff]
  rfl
def darts559 : List (Fin 94) := [87]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration559 : (ctrenum selected559.prog).map realization559.numbering =
    numberedKernelEdges program559 :=
  Realization.map_numbering_of_heq (n := 94) (t := table559) (p := 0)
    {
      numbering := (index program559).symm
      map_eq := numbered559
      point_eq := by decide +kernel } reference559 (kernelEdges_heq program559)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract559 : (cfcontract selected559).map realization559.numbering =
    darts559 := by
  unfold cfcontract
  erw [← listMask_map, enumeration559]
  decide +kernel
theorem contractTrace559 (et : List Color) :
    (cfmap selected559).map.CcRingTrace (cfcontract selected559)
      (cfring selected559).reverse et ↔
      ∃ k : faces559.ContractAssignment darts559,
        et = trace (boundary559.reverse.map k.val) := by
  rw [realization559.ccRingTrace, contract559, cfring, List.reverse_reverse,
    realization559.ring, cpring559, faces559.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid559 : (cfmap selected559).map.ValidContract
    (cfring selected559) (cfcontract selected559) := by
  have hs : (contractCtree selected559).isSome = true := by decide +kernel
  cases hc : contractCtree selected559 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected562 : Config := { cf562 with contract := [33] }
def program562 : List Step := [
  .join, .rotate 2, .join, .rotate 13, .fork, .rotate 11,
  .join, .rotate 1, .fork, .rotate 10, .join, .rotate 1,
  .fork, .rotate 9, .join, .rotate 9, .join, .rotate 1,
  .fork, .rotate 8, .join, .rotate 1, .fork, .rotate 8,
  .fork, .rotate 6, .fork, .rotate 4, .fork, .rotate 2,
  .join, .rotate 1, .fork, .rotate 4, .fork, .rotate 1,
  .fork, .rotate 2, .fork]
theorem reference562 : evaluate program562 = cfmap selected562 := evaluate_eq _
def table562 : Data 98 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`"
  nodes := "\u0005\u0019\u0001\u000c\u0003\u0006\u000b\u000f\u0007>\t4\u0004\\\r\u0008\u0015#" ++
    "\u0011\u0016\u0013\u0000\u0014E\u0017\u0002\u001fO\u001b \u001d\u0010\u001eB!\u0012)" ++
    "3%J'\u001a/=+0-$.I1&9A5:7*8F;,\n_?6\"SC\u0018<TG2(WKPM\u001cN[QDHXULVaYR\u000e`]@^Z"
  faces := "\u0002\u0015\u0004\u0019\u0000\u000c\u0008\u0005\n\u000f\u0006>\u000e\u0003\u0007" ++
    "\\\u0012\u001f\u0014#\u0010\u0016\u0018\u0013\u0001E\u001c)\u001eO\u001a \"\u001d" ++
    "\u0011B&/(3$J,9.=*02-%I6\u000b8A4:<7+F@\t5_D!\u0017SH;1TL'NW\u001bPRMC[VGKXZUQa^\r?`" ++
    "Y]"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered562 : numbered program562 = table562.map := by
  apply table562.eq_of_tables
  decide +kernel
def vertex562 : Fin 98 → Fin 22 := lookup ("BCBOBANANTNMAOATDEDPDCCPCOFGFQFEEQEPHIHUHGJKJVJIIV" ++
    "IULMLSLKKSKVMTMSPQPOVSVUGUGRGQQRQOUSURRSROTOTSSO")
def representative562 : Fin 22 → Fin 98 := lookupBase 0 ("\u0005\u0000\u0001\u0010\u0011\u001a" ++
    "\u001b$%*+4\u000b\u0006\u0003\u0013\u001dM7\t'-")
def graph562 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table562.map vertex562
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph562.Adj := by unfold graph562; infer_instance
def faces562 : ConfigurationFaceGraph.Presentation table562.map graph562 where
  vertex := vertex562
  representative := representative562
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization562 : Realization (cfmap selected562) table562 0 :=
  reference562 ▸
    ({
      numbering := (index program562).symm
      map_eq := numbered562
      point_eq := by decide +kernel } : Realization (evaluate program562) table562 0)
def ring562 : List (Fin 98) := [5, 0, 21, 16, 31, 26, 41, 36, 47, 42, 57, 52, 11, 6]
def boundary562 : List (Fin 22) := [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring562 : table562.map.cpring 0 = ring562 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace562 (et : List Color) :
    (cfmap selected562).map.RingTrace (cfring selected562).reverse et ↔
      KempeBoundarySplit.GraphTrace graph562 boundary562.reverse et := by
  rw [cfring, List.reverse_reverse, realization562.forwardRingTrace,
    cpring562, faces562.ringTrace_iff]
  rfl
def darts562 : List (Fin 98) := [88]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration562 : (ctrenum selected562.prog).map realization562.numbering =
    numberedKernelEdges program562 :=
  Realization.map_numbering_of_heq (n := 98) (t := table562) (p := 0)
    {
      numbering := (index program562).symm
      map_eq := numbered562
      point_eq := by decide +kernel } reference562 (kernelEdges_heq program562)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract562 : (cfcontract selected562).map realization562.numbering =
    darts562 := by
  unfold cfcontract
  erw [← listMask_map, enumeration562]
  decide +kernel
theorem contractTrace562 (et : List Color) :
    (cfmap selected562).map.CcRingTrace (cfcontract selected562)
      (cfring selected562).reverse et ↔
      ∃ k : faces562.ContractAssignment darts562,
        et = trace (boundary562.reverse.map k.val) := by
  rw [realization562.ccRingTrace, contract562, cfring, List.reverse_reverse,
    realization562.ring, cpring562, faces562.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid562 : (cfmap selected562).map.ValidContract
    (cfring selected562) (cfcontract selected562) := by
  have hs : (contractCtree selected562).isSome = true := by decide +kernel
  cases hc : contractCtree selected562 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected594 : Config := { cf594 with contract := [20, 21, 31] }
def program594 : List Step := [
  .join, .rotate 2, .join, .rotate 12, .fork, .rotate 10,
  .join, .rotate 1, .fork, .rotate 9, .join, .rotate 1,
  .fork, .rotate 5, .join, .rotate 9, .fork, .rotate 3,
  .join, .rotate 1, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 1, .fork, .fork, .fork, .rotate 4,
  .join, .rotate 4, .fork, .rotate 2, .fork, .fork]
theorem reference594 : evaluate program594 = cfmap selected594 := evaluate_eq _
def table594 : Data 100 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cb"
  nodes := "\u0005\u0019\u0001\u000c\u0003\u0006\u000b\u000f\u0007*\t$\u0004c\r\u0008\u0015#" ++
    "\u0011\u0016\u0013\u0000\u0014G\u0017\u0002\u001f?\u001b \u001d\u0010\u001eC!\u0012)" ++
    "-%P'.\nV+&3U/4192L5:7\u001a8H;@=\u001c>DA\"BKE\u0018<OIF6]MJ(YQZS0,^WRTa[NXb_\\`" ++
    "\u000e"
  faces := "\u0002\u0015\u0004\u0019\u0000\u000c\u0008\u0005\n\u000f\u0006*\u000e\u0003\u0007" ++
    "c\u0012\u001f\u0014#\u0010\u0016\u0018\u0013\u0001G\u001c9\u001e?\u001a \"\u001d" ++
    "\u0011C&\u000b(-$P,\t%V0)2U.4618L3:<7>H\u001b@B=!DFA\u0017KJ;EON5I]R'TY/ZX+Q^\\SMa`W" ++
    "[b\r_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered594 : numbered program594 = table594.map := by
  apply table594.eq_of_tables
  decide +kernel
def vertex594 : Fin 100 → Fin 22 := lookup ("BCBNBAMAMTMLANATDEDODCCOCNFGFUFEEUEOKLKVKJLTLVIJI" ++
    "RIHHRHQHGGQGPGUUPUOOPONPQPNQRQNJVJSJRVTVSRSRNSTSNNT")
def representative594 : Fin 22 → Fin 100 := lookupBase 0 ("\u0005\u0000\u0001\u0010\u0011" ++
    "\u001a\u001b3.)$\u000b\u0006\u0003\u0013=71S\t\u001d'")
def graph594 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table594.map vertex594
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph594.Adj := by unfold graph594; infer_instance
def faces594 : ConfigurationFaceGraph.Presentation table594.map graph594 where
  vertex := vertex594
  representative := representative594
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 9) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization594 : Realization (cfmap selected594) table594 0 :=
  reference594 ▸
    ({
      numbering := (index program594).symm
      map_eq := numbered594
      point_eq := by decide +kernel } : Realization (evaluate program594) table594 0)
def ring594 : List (Fin 100) := [5, 0, 21, 16, 31, 26, 57, 51, 46, 41, 36, 11, 6]
def boundary594 : List (Fin 22) := [12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring594 : table594.map.cpring 0 = ring594 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace594 (et : List Color) :
    (cfmap selected594).map.RingTrace (cfring selected594).reverse et ↔
      KempeBoundarySplit.GraphTrace graph594 boundary594.reverse et := by
  rw [cfring, List.reverse_reverse, realization594.forwardRingTrace,
    cpring594, faces594.ringTrace_iff]
  rfl
def darts594 : List (Fin 100) := [52, 85, 93]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration594 : (ctrenum selected594.prog).map realization594.numbering =
    numberedKernelEdges program594 :=
  Realization.map_numbering_of_heq (n := 100) (t := table594) (p := 0)
    {
      numbering := (index program594).symm
      map_eq := numbered594
      point_eq := by decide +kernel } reference594 (kernelEdges_heq program594)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract594 : (cfcontract selected594).map realization594.numbering =
    darts594 := by
  unfold cfcontract
  erw [← listMask_map, enumeration594]
  decide +kernel
theorem contractTrace594 (et : List Color) :
    (cfmap selected594).map.CcRingTrace (cfcontract selected594)
      (cfring selected594).reverse et ↔
      ∃ k : faces594.ContractAssignment darts594,
        et = trace (boundary594.reverse.map k.val) := by
  rw [realization594.ccRingTrace, contract594, cfring, List.reverse_reverse,
    realization594.ring, cpring594, faces594.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid594 : (cfmap selected594).map.ValidContract
    (cfring selected594) (cfcontract selected594) := by
  have hs : (contractCtree selected594).isSome = true := by decide +kernel
  cases hc : contractCtree selected594 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected597 : Config := { cf597 with contract := [19, 20, 36] }
def program597 : List Step := [
  .join, .rotate 2, .join, .rotate 13, .fork, .rotate 11,
  .join, .rotate 1, .fork, .rotate 10, .join, .rotate 1,
  .fork, .rotate 9, .join, .rotate 9, .join, .rotate 1,
  .fork, .rotate 8, .join, .rotate 9, .fork, .rotate 5,
  .join, .rotate 1, .fork, .rotate 1, .fork, .fork,
  .rotate 4, .join, .rotate 5, .fork, .rotate 3, .fork,
  .fork, .fork]
theorem reference597 : evaluate program597 = cfmap selected597 := evaluate_eq _
def table597 : Data 104 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cbedgf"
  nodes := "\u0005\u0019\u0001\u000c\u0003\u0006\u000b\u000f\u0007:\t4\u0004g\r\u0008\u0015#" ++
    "\u0011\u0016\u0013\u0000\u0014K\u0017\u0002\u001fC\u001b \u001d\u0010\u001eG!\u0012)" ++
    "3%>'\u001a/U+0-$.Z1&9=5P7*\nV;6(L?DA\u001cBHE\"FOI\u0018@]MJ8YQ^S,<bWR2a[NTe_\\Xfc`d" ++
    "\u000e"
  faces := "\u0002\u0015\u0004\u0019\u0000\u000c\u0008\u0005\n\u000f\u0006:\u000e\u0003\u0007" ++
    "g\u0012\u001f\u0014#\u0010\u0016\u0018\u0013\u0001K\u001c)\u001eC\u001a \"\u001d" ++
    "\u0011G&/(3$>,9.U*02-%Z6\u000b8=4P<\t5V@'BL\u001bDFA!HJE\u0017ON?I]R7TY+^X;Qb\\1Ma`S" ++
    "[edW_f\rc"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered597 : numbered program597 = table597.map := by
  apply table597.eq_of_tables
  decide +kernel
def vertex597 : Fin 104 → Fin 23 := lookup ("BCBOBANANUNMAOAUDEDPDCCPCOFGFVFEEVEPHIHRHGJKJSJII" ++
    "SIRLMLWLKMUMWGRGQGVVQVPPQPOQRQOKWKTKSWUWTRSROSTSOTUTOOU")
def representative597 : Fin 23 → Fin 104 := lookupBase 0 ("\u0005\u0000\u0001\u0010\u0011" ++
    "\u001a\u001b$%*+4\u000b\u0006\u0003\u0013A'-S\t\u001d7")
def graph597 : SimpleGraph (Fin 23) :=
  ConfigurationFaceGraph.graph table597.map vertex597
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph597.Adj := by unfold graph597; infer_instance
def faces597 : ConfigurationFaceGraph.Presentation table597.map graph597 where
  vertex := vertex597
  representative := representative597
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 9) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization597 : Realization (cfmap selected597) table597 0 :=
  reference597 ▸
    ({
      numbering := (index program597).symm
      map_eq := numbered597
      point_eq := by decide +kernel } : Realization (evaluate program597) table597 0)
def ring597 : List (Fin 104) := [5, 0, 21, 16, 31, 26, 41, 36, 47, 42, 57, 52, 11, 6]
def boundary597 : List (Fin 23) := [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring597 : table597.map.cpring 0 = ring597 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace597 (et : List Color) :
    (cfmap selected597).map.RingTrace (cfring selected597).reverse et ↔
      KempeBoundarySplit.GraphTrace graph597 boundary597.reverse et := by
  rw [cfring, List.reverse_reverse, realization597.forwardRingTrace,
    cpring597, faces597.ringTrace_iff]
  rfl
def darts597 : List (Fin 104) := [48, 85, 97]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration597 : (ctrenum selected597.prog).map realization597.numbering =
    numberedKernelEdges program597 :=
  Realization.map_numbering_of_heq (n := 104) (t := table597) (p := 0)
    {
      numbering := (index program597).symm
      map_eq := numbered597
      point_eq := by decide +kernel } reference597 (kernelEdges_heq program597)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract597 : (cfcontract selected597).map realization597.numbering =
    darts597 := by
  unfold cfcontract
  erw [← listMask_map, enumeration597]
  decide +kernel
theorem contractTrace597 (et : List Color) :
    (cfmap selected597).map.CcRingTrace (cfcontract selected597)
      (cfring selected597).reverse et ↔
      ∃ k : faces597.ContractAssignment darts597,
        et = trace (boundary597.reverse.map k.val) := by
  rw [realization597.ccRingTrace, contract597, cfring, List.reverse_reverse,
    realization597.ring, cpring597, faces597.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid597 : (cfmap selected597).map.ValidContract
    (cfring selected597) (cfcontract selected597) := by
  have hs : (contractCtree selected597).isSome = true := by decide +kernel
  cases hc : contractCtree selected597 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.TriangleChainFInputs
