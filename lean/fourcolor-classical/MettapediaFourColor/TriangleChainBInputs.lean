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

namespace FourColor.TriangleChainBInputs

open ExecutableConfiguration ConfigurationTable
set_option maxRecDepth 32768


def selected030 : Config := { cf030 with contract := [19] }
def program030 : List Step := [
  .join, .rotate 2, .join, .rotate 9, .fork, .rotate 4,
  .join, .rotate 8, .join, .rotate 2, .join, .rotate 8,
  .fork, .rotate 7, .join, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 3, .join, .rotate 5, .join, .rotate 5,
  .fork, .rotate 3, .fork, .fork, .fork]
theorem reference030 : evaluate program030 = cfmap selected030 := evaluate_eq _
def table030 : Data 82 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQP"
  nodes := "\u00059\u0001\u000c\u0003\u0006\u000b\u000f\u0007&\t\u0016\u0004G\r\u0008\u0015" ++
    "\u001b\u0011\u001c\u0013!\u0010+\u0017\"\u0019\u0012\u0014%\u001d3\u001f:\u001a/#" ++
    "\u001e\nQ',)\u0018*0-$.@1 \u0000?5D7\u00024C;H=62LA<8KE\u000e>OIFBPMJN("
  faces := "\u00024\u00049\u0000\u000c\u0008\u0005\n\u000f\u0006&\u000e\u0003\u0007G\u0012" ++
    "\u0016\u0014\u001b\u0010\u001c\u0018\u000b\u001a+\u0011\"\u001e\u0013 %\u00153$" ++
    "\u0019\u001d/(\t*Q\u0017,.)#02-\u001f@6:8?\u0001D<!>C5HB1;LF7\rKJ=EONAIP'M"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered030 : numbered program030 = table030.map := by
  apply table030.eq_of_tables
  decide +kernel
def vertex030 : Fin 82 → Fin 18 := lookup ("HGHRHIJIJOJAIRIOCBCPCDBABLBPDPDMDEPLPMAOAKALLKLMMK" ++
    "MEGFGQGRFEFNFQEKENRQROQNQONKNOOK")
def representative030 : Fin 18 → Fin 82 := lookupBase 0 ("\u000b\u0011\u0010\u0015!5\u0001" ++
    "\u0000\u0005\u0006)\u0019\u001f=\t\u00137\u0003")
def graph030 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table030.map vertex030
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph030.Adj := by unfold graph030; infer_instance
def faces030 : ConfigurationFaceGraph.Presentation table030.map graph030 where
  vertex := vertex030
  representative := representative030
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization030 : Realization (cfmap selected030) table030 0 :=
  reference030 ▸
    ({
      numbering := (index program030).symm
      map_eq := numbered030
      point_eq := by decide +kernel } : Realization (evaluate program030) table030 0)
def ring030 : List (Fin 82) := [5, 0, 52, 58, 33, 21, 16, 22, 11, 6]
def boundary030 : List (Fin 18) := [9, 0, 1, 2, 3, 4, 5, 6, 7, 8]
theorem cpring030 : table030.map.cpring 0 = ring030 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace030 (et : List Color) :
    (cfmap selected030).map.RingTrace (cfring selected030).reverse et ↔
      KempeBoundarySplit.GraphTrace graph030 boundary030.reverse et := by
  rw [cfring, List.reverse_reverse, realization030.forwardRingTrace,
    cpring030, faces030.ringTrace_iff]
  rfl
def darts030 : List (Fin 82) := [81]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration030 : (ctrenum selected030.prog).map realization030.numbering =
    numberedKernelEdges program030 :=
  Realization.map_numbering_of_heq (n := 82) (t := table030) (p := 0)
    {
      numbering := (index program030).symm
      map_eq := numbered030
      point_eq := by decide +kernel } reference030 (kernelEdges_heq program030)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract030 : (cfcontract selected030).map realization030.numbering =
    darts030 := by
  unfold cfcontract
  erw [← listMask_map, enumeration030]
  decide +kernel
theorem contractTrace030 (et : List Color) :
    (cfmap selected030).map.CcRingTrace (cfcontract selected030)
      (cfring selected030).reverse et ↔
      ∃ k : faces030.ContractAssignment darts030,
        et = trace (boundary030.reverse.map k.val) := by
  rw [realization030.ccRingTrace, contract030, cfring, List.reverse_reverse,
    realization030.ring, cpring030, faces030.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid030 : (cfmap selected030).map.ValidContract
    (cfring selected030) (cfcontract selected030) := by
  have hs : (contractCtree selected030).isSome = true := by decide +kernel
  cases hc : contractCtree selected030 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected042 : Config := { cf042 with contract := [23] }
def program042 : List Step := [
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 3,
  .join, .rotate 9, .fork, .rotate 4, .join, .rotate 8,
  .join, .rotate 2, .join, .rotate 8, .fork, .rotate 7,
  .join, .rotate 1, .fork, .rotate 1, .fork, .rotate 2,
  .join, .rotate 5, .fork, .fork, .rotate 1, .fork,
  .rotate 2, .fork]
theorem reference042 : evaluate program042 = cfmap selected042 := evaluate_eq _
def table042 : Data 86 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUT"
  nodes := "\u0005C\u0001\u000c\u0003\u0006\u000b\u000f\u0007\u0016\t\u0010\u0004P\r\u0008" ++
    "\u0015\u0019\u00110\u0013 \nS\u0017\u0012\u001f%\u001b&\u001d+\u001a5!,#\u001c\u001e" ++
    "/'=)>$9-(\u0014H163\"4:7.8D;*\u0000G?OA\u0002<KE@2LIFJUMB\u000eTQ\u0018RN"
  faces := "\u0002>\u0004C\u0000\u000c\u0008\u0005\n\u000f\u0006\u0016\u000e\u0003\u0007P" ++
    "\u0012\u000b\u0014\u0019\u00100\u0018\t\u0011S\u001c \u001e%\u001a&\"\u0015$5\u001b," ++
    "(\u001d*/\u001f=.#'92\u00134H!683-:<7)D@+BG\u0001OF;?KJ1ELNIAUR\r\u0017TMQ"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered042 : numbered program042 = table042.map := by
  apply table042.eq_of_tables
  decide +kernel
def vertex042 : Fin 86 → Fin 19 := lookup ("GFGRGHIHISIJHRHSKJKPKAJSJPCBCQCDBABMBQDQDNDEQMQNAP" ++
    "ALAMMLMNNLNEFEFOFRELEOLPLOOPORSRSPPR")
def representative042 : Fin 19 → Fin 86 := lookupBase 0 ("\u0015\u001b\u001a\u001f+\u0001" ++
    "\u0000\u0005\u0006\u000b\u00103#)A\u0013\u001d\u0003\t")
def graph042 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table042.map vertex042
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph042.Adj := by unfold graph042; infer_instance
def faces042 : ConfigurationFaceGraph.Presentation table042.map graph042 where
  vertex := vertex042
  representative := representative042
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization042 : Realization (cfmap selected042) table042 0 :=
  reference042 ▸
    ({
      numbering := (index program042).symm
      map_eq := numbered042
      point_eq := by decide +kernel } : Realization (evaluate program042) table042 0)
def ring042 : List (Fin 86) := [5, 0, 62, 43, 31, 26, 32, 21, 16, 11, 6]
def boundary042 : List (Fin 19) := [8, 9, 10, 0, 1, 2, 3, 4, 5, 6, 7]
theorem cpring042 : table042.map.cpring 0 = ring042 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace042 (et : List Color) :
    (cfmap selected042).map.RingTrace (cfring selected042).reverse et ↔
      KempeBoundarySplit.GraphTrace graph042 boundary042.reverse et := by
  rw [cfring, List.reverse_reverse, realization042.forwardRingTrace,
    cpring042, faces042.ringTrace_iff]
  rfl
def darts042 : List (Fin 86) := [72]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration042 : (ctrenum selected042.prog).map realization042.numbering =
    numberedKernelEdges program042 :=
  Realization.map_numbering_of_heq (n := 86) (t := table042) (p := 0)
    {
      numbering := (index program042).symm
      map_eq := numbered042
      point_eq := by decide +kernel } reference042 (kernelEdges_heq program042)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract042 : (cfcontract selected042).map realization042.numbering =
    darts042 := by
  unfold cfcontract
  erw [← listMask_map, enumeration042]
  decide +kernel
theorem contractTrace042 (et : List Color) :
    (cfmap selected042).map.CcRingTrace (cfcontract selected042)
      (cfring selected042).reverse et ↔
      ∃ k : faces042.ContractAssignment darts042,
        et = trace (boundary042.reverse.map k.val) := by
  rw [realization042.ccRingTrace, contract042, cfring, List.reverse_reverse,
    realization042.ring, cpring042, faces042.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid042 : (cfmap selected042).map.ValidContract
    (cfring selected042) (cfcontract selected042) := by
  have hs : (contractCtree selected042).isSome = true := by decide +kernel
  cases hc : contractCtree selected042 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected048 : Config := { cf048 with contract := [10] }
def program048 : List Step := [
  .join, .rotate 2, .join, .rotate 9, .fork, .rotate 3,
  .join, .rotate 8, .fork, .rotate 3, .join, .rotate 7,
  .fork, .rotate 4, .join, .rotate 5, .join, .rotate 1,
  .fork, .join, .rotate 5, .fork, .fork, .rotate 1,
  .fork, .rotate 2, .fork]
theorem reference048 : evaluate program048 = cfmap selected048 := evaluate_eq _
def table048 : Data 76 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJ"
  nodes := "\u0005)\u0001\u000c\u0003\u0006\u000b\u000f\u0007\u0016\t\u0010\u0004I\r\u0008" ++
    "\u0015\u0019\u0011 \u0013\u001a\n>\u0017\u0012\u001f#\u001b*\u001d/\u0014:!\u001c" ++
    "\u00003%F'\u0002\u001e4+0-$.91&,=5E72\"A;6\u0018B?<@KC8(JG\u000eHD"
  faces := "\u0002$\u0004)\u0000\u000c\u0008\u0005\n\u000f\u0006\u0016\u000e\u0003\u0007I" ++
    "\u0012\u000b\u0014\u0019\u0010 \u0018\t\u0011>\u001c\u0015\u001e#\u001a*\"\u0013" ++
    "\u001b:&/(3\u0001F,\u001d.4\u001f02-%96+8=1E<!5A@\u0017;BD?7KH'\rJCG"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered048 : numbered program048 = table048.map := by
  apply table048.eq_of_tables
  decide +kernel
def vertex048 : Fin 76 → Fin 17 := lookup ("IJIQIHGHGOGFHQHOEFENEDFOFNCDCMCBDNDMJAJPJQBMBLBAAL" ++
    "APLMLKLPMNMKNONKKOKPQPQOOP")
def representative048 : Fin 17 → Fin 76 := lookupBase 0 ("%\u001f\u001a\u0015\u0010\u000b" ++
    "\u0006\u0005\u0000\u00017-\u001d\u0013\t'\u0003")
def graph048 : SimpleGraph (Fin 17) :=
  ConfigurationFaceGraph.graph table048.map vertex048
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph048.Adj := by unfold graph048; infer_instance
def faces048 : ConfigurationFaceGraph.Presentation table048.map graph048 where
  vertex := vertex048
  representative := representative048
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization048 : Realization (cfmap selected048) table048 0 :=
  reference048 ▸
    ({
      numbering := (index program048).symm
      map_eq := numbered048
      point_eq := by decide +kernel } : Realization (evaluate program048) table048 0)
def ring048 : List (Fin 76) := [5, 0, 36, 47, 31, 26, 21, 16, 11, 6]
def boundary048 : List (Fin 17) := [6, 5, 4, 3, 2, 1, 0, 9, 8, 7]
theorem cpring048 : table048.map.cpring 0 = ring048 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace048 (et : List Color) :
    (cfmap selected048).map.RingTrace (cfring selected048).reverse et ↔
      KempeBoundarySplit.GraphTrace graph048 boundary048.reverse et := by
  rw [cfring, List.reverse_reverse, realization048.forwardRingTrace,
    cpring048, faces048.ringTrace_iff]
  rfl
def darts048 : List (Fin 76) := [62]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration048 : (ctrenum selected048.prog).map realization048.numbering =
    numberedKernelEdges program048 :=
  Realization.map_numbering_of_heq (n := 76) (t := table048) (p := 0)
    {
      numbering := (index program048).symm
      map_eq := numbered048
      point_eq := by decide +kernel } reference048 (kernelEdges_heq program048)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract048 : (cfcontract selected048).map realization048.numbering =
    darts048 := by
  unfold cfcontract
  erw [← listMask_map, enumeration048]
  decide +kernel
theorem contractTrace048 (et : List Color) :
    (cfmap selected048).map.CcRingTrace (cfcontract selected048)
      (cfring selected048).reverse et ↔
      ∃ k : faces048.ContractAssignment darts048,
        et = trace (boundary048.reverse.map k.val) := by
  rw [realization048.ccRingTrace, contract048, cfring, List.reverse_reverse,
    realization048.ring, cpring048, faces048.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid048 : (cfmap selected048).map.ValidContract
    (cfring selected048) (cfcontract selected048) := by
  have hs : (contractCtree selected048).isSome = true := by decide +kernel
  cases hc : contractCtree selected048 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected136 : Config := { cf136 with contract := [14] }
def program136 : List Step := [
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 1,
  .fork, .rotate 6, .join, .rotate 1, .fork, .rotate 6,
  .join, .rotate 6, .fork, .rotate 1, .join, .rotate 1,
  .fork, .rotate 1, .fork, .fork, .rotate 2, .fork]
theorem reference136 : evaluate program136 = cfmap selected136 := evaluate_eq _
def table136 : Data 80 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON"
  nodes := "\u0005\u000f\u00014\u0003.\u000b\u0019\u0007\u000c\t\u0000\nM\r\u0002\u0015#" ++
    "\u0011\u0016\u0013\u0006\u0014J\u0017\u0008\u001f-\u001b \u001d\u0010\u001eE!\u0012)" ++
    "3%*'\u001a(A+\u001c$7/=1&\u00048506F9>;2<B?,@IC\":OGD\u0018NK\u000eLH"
  faces := "\u0002\u000b\u0004\u000f\u00004\u0008\u0015\n\u0019\u0006\u000c\u000e\t\u0001M" ++
    "\u0012\u001f\u0014#\u0010\u0016\u0018\u0013\u0007J\u001c)\u001e-\u001a \"\u001d" ++
    "\u0011E&.(3$*,'\u001bA0\u000527%=6\u0003/8:5<F1>@;+BD?!IH9COL\u0017\rNGK"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered136 : numbered program136 = table136.map := by
  apply table136.eq_of_tables
  decide +kernel
def vertex136 : Fin 80 → Fin 18 := lookup ("KJKQKAIHIRIJJRJQGFGPGHHPHREDEOEFFOFPCBCNCDDNDOBABM" ++
    "BNAQAMMQMLMNNLNOOLOPLQLPRPRQQP")
def representative136 : Fin 18 → Fin 80 := lookupBase 0 ("\u0005%$\u001b\u001a\u0011\u0010" ++
    "\u0007\u0006\u0001\u0000;1'\u001d\u0013\u0003\t")
def graph136 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table136.map vertex136
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph136.Adj := by unfold graph136; infer_instance
def faces136 : ConfigurationFaceGraph.Presentation table136.map graph136 where
  vertex := vertex136
  representative := representative136
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization136 : Realization (cfmap selected136) table136 0 :=
  reference136 ▸
    ({
      numbering := (index program136).symm
      map_eq := numbered136
      point_eq := by decide +kernel } : Realization (evaluate program136) table136 0)
def ring136 : List (Fin 80) := [5, 0, 11, 6, 21, 16, 31, 26, 41, 36, 46]
def boundary136 : List (Fin 18) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]
theorem cpring136 : table136.map.cpring 0 = ring136 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace136 (et : List Color) :
    (cfmap selected136).map.RingTrace (cfring selected136).reverse et ↔
      KempeBoundarySplit.GraphTrace graph136 boundary136.reverse et := by
  rw [cfring, List.reverse_reverse, realization136.forwardRingTrace,
    cpring136, faces136.ringTrace_iff]
  rfl
def darts136 : List (Fin 80) := [69]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration136 : (ctrenum selected136.prog).map realization136.numbering =
    numberedKernelEdges program136 :=
  Realization.map_numbering_of_heq (n := 80) (t := table136) (p := 0)
    {
      numbering := (index program136).symm
      map_eq := numbered136
      point_eq := by decide +kernel } reference136 (kernelEdges_heq program136)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract136 : (cfcontract selected136).map realization136.numbering =
    darts136 := by
  unfold cfcontract
  erw [← listMask_map, enumeration136]
  decide +kernel
theorem contractTrace136 (et : List Color) :
    (cfmap selected136).map.CcRingTrace (cfcontract selected136)
      (cfring selected136).reverse et ↔
      ∃ k : faces136.ContractAssignment darts136,
        et = trace (boundary136.reverse.map k.val) := by
  rw [realization136.ccRingTrace, contract136, cfring, List.reverse_reverse,
    realization136.ring, cpring136, faces136.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid136 : (cfmap selected136).map.ValidContract
    (cfring selected136) (cfcontract selected136) := by
  have hs : (contractCtree selected136).isSome = true := by decide +kernel
  cases hc : contractCtree selected136 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected268 : Config := { cf268 with contract := [32] }
def program268 : List Step := [
  .join, .rotate 2, .join, .rotate 12, .fork, .rotate 5,
  .join, .rotate 9, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 3, .join, .rotate 10, .fork, .rotate 3,
  .join, .rotate 9, .fork, .rotate 3, .join, .rotate 1,
  .fork, .rotate 1, .fork, .rotate 1, .fork, .rotate 5,
  .join, .rotate 5, .fork, .rotate 2, .fork, .fork,
  .rotate 2, .fork]
theorem reference268 : evaluate program268 = cfmap selected268 := evaluate_eq _
def table268 : Data 100 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cb"
  nodes := "\u0005?\u0001\u000c\u0003\u0006\u000b\u000f\u0007\u0016\t\u001b\u0004C\r\u0008" ++
    "\u0015%\u0011,\u0013&\nG\u0017\u001c\u0019!\u001aK\u001d\"\u001f\u0010 ^#\u0012+/'6)" ++
    "0\u0014a-(591L3:*R72\u0000Q;@=\u0002>DA\u000eBHE\u0018FYI\u001e4UMVO<8ZSNP]WJTc[X$b_" ++
    ".`\\"
  faces := "\u0002:\u0004?\u0000\u000c\u0008\u0005\n\u000f\u0006\u0016\u000e\u0003\u0007C" ++
    "\u0012!\u0014%\u0010,\u0018\t\u001aG\u000b\u001c\u001e\u0019 K\u001b\"$\u001f\u0011^" ++
    "(\u0015*/&6.\u0013'a2+490L8)1R<5>Q\u0001@B=\rDFA\u0017HJE\u001dYN3PU;VT7MZXOI]\\SWc`" ++
    "#-b[_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered268 : numbered program268 = table268.map := by
  apply table268.eq_of_tables
  decide +kernel
def vertex268 : Fin 100 → Fin 22 := lookup ("CBCOCDEDEPEFDODPIHIVIJFPFQFGGQGRGHHRHVKJKTKLJVJTM" ++
    "LMUMALTLUBABNBOONOPPNPQQNQRAUASANUTUSNSNRSTSRVRVTTR")
def representative268 : Fin 22 → Fin 100 := lookupBase 0 ("5\u0001\u0000\u0005\u0006\u000b" ++
    "\u001b\u0011\u0010\u0015&+0=\u0003\t\u0019\u001fO)3\u0013")
def graph268 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table268.map vertex268
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph268.Adj := by unfold graph268; infer_instance
def faces268 : ConfigurationFaceGraph.Presentation table268.map graph268 where
  vertex := vertex268
  representative := representative268
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization268 : Realization (cfmap selected268) table268 0 :=
  reference268 ▸
    ({
      numbering := (index program268).symm
      map_eq := numbered268
      point_eq := by decide +kernel } : Realization (evaluate program268) table268 0)
def ring268 : List (Fin 100) := [5, 0, 58, 53, 48, 43, 38, 21, 16, 33, 27, 11, 6]
def boundary268 : List (Fin 22) := [4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 1, 2, 3]
theorem cpring268 : table268.map.cpring 0 = ring268 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace268 (et : List Color) :
    (cfmap selected268).map.RingTrace (cfring selected268).reverse et ↔
      KempeBoundarySplit.GraphTrace graph268 boundary268.reverse et := by
  rw [cfring, List.reverse_reverse, realization268.forwardRingTrace,
    cpring268, faces268.ringTrace_iff]
  rfl
def darts268 : List (Fin 100) := [86]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration268 : (ctrenum selected268.prog).map realization268.numbering =
    numberedKernelEdges program268 :=
  Realization.map_numbering_of_heq (n := 100) (t := table268) (p := 0)
    {
      numbering := (index program268).symm
      map_eq := numbered268
      point_eq := by decide +kernel } reference268 (kernelEdges_heq program268)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract268 : (cfcontract selected268).map realization268.numbering =
    darts268 := by
  unfold cfcontract
  erw [← listMask_map, enumeration268]
  decide +kernel
theorem contractTrace268 (et : List Color) :
    (cfmap selected268).map.CcRingTrace (cfcontract selected268)
      (cfring selected268).reverse et ↔
      ∃ k : faces268.ContractAssignment darts268,
        et = trace (boundary268.reverse.map k.val) := by
  rw [realization268.ccRingTrace, contract268, cfring, List.reverse_reverse,
    realization268.ring, cpring268, faces268.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid268 : (cfmap selected268).map.ValidContract
    (cfring selected268) (cfcontract selected268) := by
  have hs : (contractCtree selected268).isSome = true := by decide +kernel
  cases hc : contractCtree selected268 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected286 : Config := { cf286 with contract := [31] }
def program286 : List Step := [
  .join, .rotate 2, .join, .rotate 13, .fork, .rotate 3,
  .join, .rotate 12, .fork, .rotate 4, .join, .rotate 10,
  .join, .rotate 1, .fork, .rotate 3, .join, .rotate 10,
  .fork, .rotate 3, .join, .rotate 9, .fork, .rotate 3,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 7,
  .fork, .rotate 3, .fork, .rotate 1, .fork, .fork,
  .fork, .rotate 2, .fork]
theorem reference286 : evaluate program286 = cfmap selected286 := evaluate_eq _
def table286 : Data 104 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cbedgf"
  nodes := "\u0005C\u0001\u000c\u0003\u0006\u000b\u000f\u0007\u0016\t\u0010\u0004G\r\u0008" ++
    "\u0015\u0019\u0011 \u0013%\nU\u0017\u0012\u001f)\u001b0\u001d*\u0014Y!&#\u001a$b'" ++
    "\u001c/3+:-4\u001ee1,9=5H7>.N;6\u0000M?DA\u0002BRE\u000e8QIZK@<^OJFVS\u0018T]W\"La[X" ++
    "Pg_\\(fc2d`"
  faces := "\u0002>\u0004C\u0000\u000c\u0008\u0005\n\u000f\u0006\u0016\u000e\u0003\u0007G" ++
    "\u0012\u000b\u0014\u0019\u0010 \u0018\t\u0011U\u001c%\u001e)\u001a0\"\u0013$Y\u0015&" ++
    "(#\u001bb,\u001f.3*:2\u001d+e6/8=4H<-5N@9BM\u0001DFA\rRJ7LQ?ZP;I^TE\u0017VXS!]\\KWa`" ++
    "O[gd'1f_c"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered286 : numbered program286 = table286.map := by
  apply table286.eq_of_tables
  decide +kernel
def vertex286 : Fin 104 → Fin 23 := lookup ("CBCPCDEDEQEFDPDQGFGRGHFQFRJIJWJKHRHSHIISIWLKLULMK" ++
    "WKUNMNVNAMUMVBABOBPPOPQAVATAOVUVTQOQRRORSOTOSTUTSWSWUUS")
def representative286 : Fin 23 → Fin 104 := lookupBase 0 ("9\u0001\u0000\u0005\u0006\u000b" ++
    "\u0010\u0015\u001b\u001a\u001f*/4A\u0003\t\u0013#K-7\u001d")
def graph286 : SimpleGraph (Fin 23) :=
  ConfigurationFaceGraph.graph table286.map vertex286
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph286.Adj := by unfold graph286; infer_instance
def faces286 : ConfigurationFaceGraph.Presentation table286.map graph286 where
  vertex := vertex286
  representative := representative286
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization286 : Realization (cfmap selected286) table286 0 :=
  reference286 ▸
    ({
      numbering := (index program286).symm
      map_eq := numbered286
      point_eq := by decide +kernel } : Realization (evaluate program286) table286 0)
def ring286 : List (Fin 104) := [5, 0, 62, 57, 52, 47, 42, 31, 26, 37, 21, 16, 11, 6]
def boundary286 : List (Fin 23) := [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 1, 2, 3]
theorem cpring286 : table286.map.cpring 0 = ring286 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace286 (et : List Color) :
    (cfmap selected286).map.RingTrace (cfring selected286).reverse et ↔
      KempeBoundarySplit.GraphTrace graph286 boundary286.reverse et := by
  rw [cfring, List.reverse_reverse, realization286.forwardRingTrace,
    cpring286, faces286.ringTrace_iff]
  rfl
def darts286 : List (Fin 104) := [90]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration286 : (ctrenum selected286.prog).map realization286.numbering =
    numberedKernelEdges program286 :=
  Realization.map_numbering_of_heq (n := 104) (t := table286) (p := 0)
    {
      numbering := (index program286).symm
      map_eq := numbered286
      point_eq := by decide +kernel } reference286 (kernelEdges_heq program286)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract286 : (cfcontract selected286).map realization286.numbering =
    darts286 := by
  unfold cfcontract
  erw [← listMask_map, enumeration286]
  decide +kernel
theorem contractTrace286 (et : List Color) :
    (cfmap selected286).map.CcRingTrace (cfcontract selected286)
      (cfring selected286).reverse et ↔
      ∃ k : faces286.ContractAssignment darts286,
        et = trace (boundary286.reverse.map k.val) := by
  rw [realization286.ccRingTrace, contract286, cfring, List.reverse_reverse,
    realization286.ring, cpring286, faces286.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid286 : (cfmap selected286).map.ValidContract
    (cfring selected286) (cfcontract selected286) := by
  have hs : (contractCtree selected286).isSome = true := by decide +kernel
  cases hc : contractCtree selected286 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected326 : Config := { cf326 with contract := [22] }
def program326 : List Step := [
  .join, .rotate 4, .join, .rotate 7, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 4, .join, .rotate 1,
  .join, .rotate 1, .join, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 1, .fork, .rotate 1, .fork, .rotate 2,
  .join, .rotate 4, .fork, .rotate 2, .fork, .rotate 1,
  .fork]
theorem reference326 : evaluate program326 = cfmap selected326 := evaluate_eq _
def table326 : Data 82 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQP"
  nodes := "\u0005-\u0001\u000c\u0003\u0011\u000b\u001b\u0007=\t>\u00041\r\u0012\u000f\u0017" ++
    "\u00105\u0013\u0018\u0015\u0006\u00169\u0019\u0008!C\u001d\"\u001f' K#(%\u0000&O).+" ++
    "\u0002,2/\u000e063\u00144:7\u001a8D;\n\u001cG?HA\u001e<QE@BLI$JPM*NF"
  faces := "\u0002'\u0004-\u0000\u000c\u0008\u0017\n\u001b\u0006=\u000e\u0003\u00101\u0005" ++
    "\u0012\u0014\u000f\u00165\u0011\u0018\u001a\u0015\u00079\u001e> C\u001c\"$\u001f&K!(" ++
    "*%,O\u0001.0+\r24/\u0013683\u0019:<7\tD@\u000bBG\u001dHF;?QJA#LNI)PEM"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered326 : numbered program326 = table326.map := by
  apply table326.eq_of_tables
  decide +kernel
def vertex326 : Fin 82 → Fin 18 := lookup ("FGFOFEBCBLBAEOENEDDNDMDCCMCLIJIRIHHRHPHGGPGKGOOKON" ++
    "NKNMMKMLLKLAJAJQJRAKAQRQRPPQPKKQ")
def representative326 : Fin 18 → Fin 82 := lookupBase 0 ("\u000b\u0006\u0007\u0011\u0005\u0000" ++
    "\u0001!\u001c\u001d+\t\u0015\u000f\u0003%A\u001f")
def graph326 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table326.map vertex326
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph326.Adj := by unfold graph326; infer_instance
def faces326 : ConfigurationFaceGraph.Presentation table326.map graph326 where
  vertex := vertex326
  representative := representative326
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization326 : Realization (cfmap selected326) table326 0 :=
  reference326 ▸
    ({
      numbering := (index program326).symm
      map_eq := numbered326
      point_eq := by decide +kernel } : Realization (evaluate program326) table326 0)
def ring326 : List (Fin 82) := [5, 0, 39, 33, 28, 62, 11, 6, 23, 17]
def boundary326 : List (Fin 18) := [3, 2, 1, 0, 9, 8, 7, 6, 5, 4]
theorem cpring326 : table326.map.cpring 0 = ring326 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace326 (et : List Color) :
    (cfmap selected326).map.RingTrace (cfring selected326).reverse et ↔
      KempeBoundarySplit.GraphTrace graph326 boundary326.reverse et := by
  rw [cfring, List.reverse_reverse, realization326.forwardRingTrace,
    cpring326, faces326.ringTrace_iff]
  rfl
def darts326 : List (Fin 82) := [50]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration326 : (ctrenum selected326.prog).map realization326.numbering =
    numberedKernelEdges program326 :=
  Realization.map_numbering_of_heq (n := 82) (t := table326) (p := 0)
    {
      numbering := (index program326).symm
      map_eq := numbered326
      point_eq := by decide +kernel } reference326 (kernelEdges_heq program326)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract326 : (cfcontract selected326).map realization326.numbering =
    darts326 := by
  unfold cfcontract
  erw [← listMask_map, enumeration326]
  decide +kernel
theorem contractTrace326 (et : List Color) :
    (cfmap selected326).map.CcRingTrace (cfcontract selected326)
      (cfring selected326).reverse et ↔
      ∃ k : faces326.ContractAssignment darts326,
        et = trace (boundary326.reverse.map k.val) := by
  rw [realization326.ccRingTrace, contract326, cfring, List.reverse_reverse,
    realization326.ring, cpring326, faces326.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid326 : (cfmap selected326).map.ValidContract
    (cfring selected326) (cfcontract selected326) := by
  have hs : (contractCtree selected326).isSome = true := by decide +kernel
  cases hc : contractCtree selected326 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected331 : Config := { cf331 with contract := [26] }
def program331 : List Step := [
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 4,
  .join, .rotate 4, .join, .rotate 7, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 5, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 1, .fork, .rotate 1, .fork, .rotate 2,
  .fork, .rotate 1, .fork]
theorem reference331 : evaluate program331 = cfmap selected331 := evaluate_eq _
def table331 : Data 86 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUT"
  nodes := "\u0005K\u0001\u000c\u0003\u0006\u000b\u000f\u0007,\t1\u0004L\r\u0008\u00157\u0011" ++
    "\u001c\u0013!\u001b+\u0017G\u0019\u0000\u0014;\u001d\"\u001f' ?#(%\u0016&C)\u0018\nO" ++
    "-2/\u00100S385\u00126<9\u001e:@=$>DA*BHE\u001aFUI\u0002\u000ePM.NTQ4RJ"
  faces := "\u0002\u001b\u0004K\u0000\u000c\u0008\u0005\n\u000f\u0006,\u000e\u0003\u0007L" ++
    "\u00121\u00147\u0010\u001c\u0018'\u001a+\u0016G\u001e\u0013 ;\u0015\"$\u001f&?!(*%" ++
    "\u0017C.\t0O\u000b24/6S\u00118:5\u001d<>9#@B=)DFA\u0019HJE\u0001UN\r-PRM3TIQ"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered331 : numbered program331 = table331.map := by
  apply table331.eq_of_tables
  decide +kernel
def vertex331 : Fin 86 → Fin 19 := lookup ("KAKRKJIJISIHJRJSFGFPFEBCBMBAEPEOEDDODNDCCNCMHSHQHG" ++
    "GQGLGPPLPOOLONNLNMMLMAALARSRSQQRQLLR")
def representative331 : Fin 19 → Fin 86 := lookupBase 0 ("\u0001\u0016\u0017!\u0015\u0010" ++
    "\u0011\u000b\u0006\u0005\u00005\u0019%\u001f\u0013/\u0003\t")
def graph331 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table331.map vertex331
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph331.Adj := by unfold graph331; infer_instance
def faces331 : ConfigurationFaceGraph.Presentation table331.map graph331 where
  vertex := vertex331
  representative := representative331
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization331 : Realization (cfmap selected331) table331 0 :=
  reference331 ▸
    ({
      numbering := (index program331).symm
      map_eq := numbered331
      point_eq := by decide +kernel } : Realization (evaluate program331) table331 0)
def ring331 : List (Fin 86) := [5, 0, 27, 22, 39, 33, 21, 16, 49, 11, 6]
def boundary331 : List (Fin 19) := [8, 7, 6, 5, 4, 3, 2, 1, 0, 10, 9]
theorem cpring331 : table331.map.cpring 0 = ring331 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace331 (et : List Color) :
    (cfmap selected331).map.RingTrace (cfring selected331).reverse et ↔
      KempeBoundarySplit.GraphTrace graph331 boundary331.reverse et := by
  rw [cfring, List.reverse_reverse, realization331.forwardRingTrace,
    cpring331, faces331.ringTrace_iff]
  rfl
def darts331 : List (Fin 86) := [60]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration331 : (ctrenum selected331.prog).map realization331.numbering =
    numberedKernelEdges program331 :=
  Realization.map_numbering_of_heq (n := 86) (t := table331) (p := 0)
    {
      numbering := (index program331).symm
      map_eq := numbered331
      point_eq := by decide +kernel } reference331 (kernelEdges_heq program331)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract331 : (cfcontract selected331).map realization331.numbering =
    darts331 := by
  unfold cfcontract
  erw [← listMask_map, enumeration331]
  decide +kernel
theorem contractTrace331 (et : List Color) :
    (cfmap selected331).map.CcRingTrace (cfcontract selected331)
      (cfring selected331).reverse et ↔
      ∃ k : faces331.ContractAssignment darts331,
        et = trace (boundary331.reverse.map k.val) := by
  rw [realization331.ccRingTrace, contract331, cfring, List.reverse_reverse,
    realization331.ring, cpring331, faces331.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid331 : (cfmap selected331).map.ValidContract
    (cfring selected331) (cfcontract selected331) := by
  have hs : (contractCtree selected331).isSome = true := by decide +kernel
  cases hc : contractCtree selected331 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected332 : Config := { cf332 with contract := [30] }
def program332 : List Step := [
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 2, .join, .rotate 9, .fork, .rotate 6,
  .join, .rotate 1, .join, .rotate 7, .join, .rotate 1,
  .fork, .rotate 7, .join, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 1, .fork, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 2, .fork]
theorem reference332 : evaluate program332 = cfmap selected332 := evaluate_eq _
def table332 : Data 86 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUT"
  nodes := "\u0005\u000f\u00016\u0003,\u000b\u001b\u0007\u000c\t\u0000\nP\r\u0002\u0015G" ++
    "\u0011\u001c\u0013\u0016\u0006\u001f\u0017O\u0019\u0008\u0014K\u001d\u0018%1!&#+$5'C" ++
    ")\u0010 ;-2/\"0?3(\u0004S7<9.:@=4>DA*BHE\u0012FLI\u001eJUM\u001a\u000eTQ8RN"
  faces := "\u0002\u000b\u0004\u000f\u00006\u0008\u0016\n\u001b\u0006\u000c\u000e\t\u0001P" ++
    "\u0012+\u0014G\u0010\u001c\u0018\u0015\u001a\u001f\u0007O\u001e\u0013\u0017K\",$1 &(" ++
    "#*5%C.\u00050;!24/'?8\u0003:S-<>93@B=)DFA\u0011HJE\u001dLNI\u0019UR\r7TMQ"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered332 : numbered program332 = table332.map := by
  apply table332.eq_of_tables
  decide +kernel
def vertex332 : Fin 86 → Fin 19 := lookup ("GFGPGHEDEOEFFOFPBABMBCDCDNDOCMCNJIJSJKKSKRKAIHIQIS" ++
    "SQSRHPHLHQQLQRRLRAALAMMLMNNLNOPOPLLO")
def representative332 : Fin 19 → Fin 86 := lookupBase 0 ("\u0011\u0010\u0015\u0007\u0006\u0001" ++
    "\u0000\u0005! %9\u0013\u0019\t\u0003/)#")
def graph332 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table332.map vertex332
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph332.Adj := by unfold graph332; infer_instance
def faces332 : ConfigurationFaceGraph.Presentation table332.map graph332 where
  vertex := vertex332
  representative := representative332
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization332 : Realization (cfmap selected332) table332 0 :=
  reference332 ▸
    ({
      numbering := (index program332).symm
      map_eq := numbered332
      point_eq := by decide +kernel } : Realization (evaluate program332) table332 0)
def ring332 : List (Fin 86) := [5, 0, 11, 6, 22, 21, 16, 43, 37, 32, 44]
def boundary332 : List (Fin 19) := [8, 9, 10, 0, 1, 2, 3, 4, 5, 6, 7]
theorem cpring332 : table332.map.cpring 0 = ring332 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace332 (et : List Color) :
    (cfmap selected332).map.RingTrace (cfring selected332).reverse et ↔
      KempeBoundarySplit.GraphTrace graph332 boundary332.reverse et := by
  rw [cfring, List.reverse_reverse, realization332.forwardRingTrace,
    cpring332, faces332.ringTrace_iff]
  rfl
def darts332 : List (Fin 86) := [76]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration332 : (ctrenum selected332.prog).map realization332.numbering =
    numberedKernelEdges program332 :=
  Realization.map_numbering_of_heq (n := 86) (t := table332) (p := 0)
    {
      numbering := (index program332).symm
      map_eq := numbered332
      point_eq := by decide +kernel } reference332 (kernelEdges_heq program332)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract332 : (cfcontract selected332).map realization332.numbering =
    darts332 := by
  unfold cfcontract
  erw [← listMask_map, enumeration332]
  decide +kernel
theorem contractTrace332 (et : List Color) :
    (cfmap selected332).map.CcRingTrace (cfcontract selected332)
      (cfring selected332).reverse et ↔
      ∃ k : faces332.ContractAssignment darts332,
        et = trace (boundary332.reverse.map k.val) := by
  rw [realization332.ccRingTrace, contract332, cfring, List.reverse_reverse,
    realization332.ring, cpring332, faces332.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid332 : (cfmap selected332).map.ValidContract
    (cfring selected332) (cfcontract selected332) := by
  have hs : (contractCtree selected332).isSome = true := by decide +kernel
  cases hc : contractCtree selected332 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected345 : Config := { cf345 with contract := [25] }
def program345 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 2, .join, .rotate 9, .fork, .rotate 4,
  .join, .rotate 8, .fork, .fork, .fork, .fork,
  .rotate 4, .join, .rotate 1, .fork, .rotate 3, .fork,
  .rotate 1, .fork]
theorem reference345 : evaluate program345 = cfmap selected345 := evaluate_eq _
def table345 : Data 90 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX"
  nodes := "\u0005\u000f\u0001F\u0003K\u000b5\u0007\u000c\t\u0000\nP\r\u0002\u0015\u001f" ++
    "\u00110\u0013\u0006\u001b+\u0017\u001c\u0019\u0010\u001a6\u001d\u0012%B!,#&\u0016/':" ++
    ")\u0018$>-(\u001491Y3\u0008\u001e=72*A;8.E?<\"OC@\u0004SGLI JWMD\u000eTQHRXUNV4"
  faces := "\u0002\u000b\u0004\u000f\u0000F\u0008\u0015\n5\u0006\u000c\u000e\t\u0001P\u0012" ++
    "\u001b\u0014\u001f\u00100\u0018&\u001a+\u0016\u001c\u001e\u0019\u00116\"K$B ,(%*/" ++
    "\u0017:.#'>2\u001349\u0007Y8\u001d1=<)7A@-;ED!?OH\u0003JS\u0005LNICWR\rGTVQMX3U"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered345 : numbered program345 = table345.map := by
  apply table345.eq_of_tables
  decide +kernel
def vertex345 : Fin 90 → Fin 20 := lookup ("KJKTKLIHIRIJJRJTGFGQGHEDEPEFFPFQBABNBCDCDODPCNCOHQ" ++
    "HMHRQPQMPOPMONOMNANMLTLSLAASAMTRTSSRSMMR")
def representative345 : Fin 20 → Fin 90 := lookupBase 0 ("! %\u0017\u0016\u0011\u0010\u0007" ++
    "\u0006\u0001\u0000\u00053#)\u0019\u0013\tI\u0003")
def graph345 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table345.map vertex345
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph345.Adj := by unfold graph345; infer_instance
def faces345 : ConfigurationFaceGraph.Presentation table345.map graph345 where
  vertex := vertex345
  representative := representative345
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization345 : Realization (cfmap selected345) table345 0 :=
  reference345 ▸
    ({
      numbering := (index program345).symm
      map_eq := numbered345
      point_eq := by decide +kernel } : Realization (evaluate program345) table345 0)
def ring345 : List (Fin 90) := [5, 0, 11, 6, 21, 16, 27, 22, 38, 37, 32, 75]
def boundary345 : List (Fin 20) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
theorem cpring345 : table345.map.cpring 0 = ring345 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace345 (et : List Color) :
    (cfmap selected345).map.RingTrace (cfring selected345).reverse et ↔
      KempeBoundarySplit.GraphTrace graph345 boundary345.reverse et := by
  rw [cfring, List.reverse_reverse, realization345.forwardRingTrace,
    cpring345, faces345.ringTrace_iff]
  rfl
def darts345 : List (Fin 90) := [65]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration345 : (ctrenum selected345.prog).map realization345.numbering =
    numberedKernelEdges program345 :=
  Realization.map_numbering_of_heq (n := 90) (t := table345) (p := 0)
    {
      numbering := (index program345).symm
      map_eq := numbered345
      point_eq := by decide +kernel } reference345 (kernelEdges_heq program345)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract345 : (cfcontract selected345).map realization345.numbering =
    darts345 := by
  unfold cfcontract
  erw [← listMask_map, enumeration345]
  decide +kernel
theorem contractTrace345 (et : List Color) :
    (cfmap selected345).map.CcRingTrace (cfcontract selected345)
      (cfring selected345).reverse et ↔
      ∃ k : faces345.ContractAssignment darts345,
        et = trace (boundary345.reverse.map k.val) := by
  rw [realization345.ccRingTrace, contract345, cfring, List.reverse_reverse,
    realization345.ring, cpring345, faces345.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid345 : (cfmap selected345).map.ValidContract
    (cfring selected345) (cfcontract selected345) := by
  have hs : (contractCtree selected345).isSome = true := by decide +kernel
  cases hc : contractCtree selected345 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected409 : Config := { cf409 with contract := [25] }
def program409 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 1, .join, .rotate 9, .join, .rotate 1,
  .fork, .rotate 8, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 1, .fork, .rotate 1, .fork, .rotate 5,
  .join, .rotate 1, .fork, .rotate 4, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 3, .fork, .rotate 1,
  .fork, .rotate 1, .fork]
theorem reference409 : evaluate program409 = cfmap selected409 := evaluate_eq _
def table409 : Data 102 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cbed"
  nodes := "\u0005\u000f\u0001H\u0003M\u000b=\u0007\u000c\t\u0000\nX\r\u0002\u0015!\u0011" ++
    "\u0016\u0013\u001b\u0014%\u00179\u0019\u0006\u00101\u001d\"\u001f\u0012 5#\u0018+C'," ++
    ")\u001c*G-2/\u001e063$4:7\u001a8e;\u0008&S?DA(BWE.\u0004[INK>L_OTQ@RcUF\u000e\\YJZ`]" ++
    "P^daVb<"
  faces := "\u0002\u000b\u0004\u000f\u0000H\u0008\u001b\n=\u0006\u000c\u000e\t\u0001X\u0012" ++
    "\u001c\u0014!\u0010\u0016\u0018\u0013\u001a%\u00159\u001e+ 1\u0011\"$\u001f\u00175(>" ++
    "*C&,.)0G\u001d24/#683\u0019:<7\u0007e@MBS'DFA-WJ\u0003L[\u0005NPKR_?TVQEcZ\rI\\^YO`b" ++
    "]Ud;a"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered409 : numbered program409 = table409.map := by
  apply table409.eq_of_tables
  decide +kernel
def vertex409 : Fin 102 → Fin 22 := lookup ("FGFVFEHIHQHGGQGVKLKUKJJUJRJILALSLUUSURBCBNBAANAMA" ++
    "SSMSRRMRIIMIQCDCOCNNONMEVETEDDTDPDOOPOMVQVTTQTPPQPMMQ")
def representative409 : Fin 22 → Fin 102 := lookupBase 0 ("\u001d&'?\u0005\u0000\u0001\u0006" ++
    "\u0007\u0015\u0010\u0011/)AQ\t\u0019\u001fK\u0013\u0003")
def graph409 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table409.map vertex409
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph409.Adj := by unfold graph409; infer_instance
def faces409 : ConfigurationFaceGraph.Presentation table409.map graph409 where
  vertex := vertex409
  representative := representative409
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization409 : Realization (cfmap selected409) table409 0 :=
  reference409 ▸
    ({
      numbering := (index program409).symm
      map_eq := numbered409
      point_eq := by decide +kernel } : Realization (evaluate program409) table409 0)
def ring409 : List (Fin 102) := [5, 0, 11, 6, 27, 21, 16, 28, 43, 38, 62, 77]
def boundary409 : List (Fin 22) := [3, 2, 1, 0, 11, 10, 9, 8, 7, 6, 5, 4]
theorem cpring409 : table409.map.cpring 0 = ring409 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace409 (et : List Color) :
    (cfmap selected409).map.RingTrace (cfring selected409).reverse et ↔
      KempeBoundarySplit.GraphTrace graph409 boundary409.reverse et := by
  rw [cfring, List.reverse_reverse, realization409.forwardRingTrace,
    cpring409, faces409.ringTrace_iff]
  rfl
def darts409 : List (Fin 102) := [101]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration409 : (ctrenum selected409.prog).map realization409.numbering =
    numberedKernelEdges program409 :=
  Realization.map_numbering_of_heq (n := 102) (t := table409) (p := 0)
    {
      numbering := (index program409).symm
      map_eq := numbered409
      point_eq := by decide +kernel } reference409 (kernelEdges_heq program409)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract409 : (cfcontract selected409).map realization409.numbering =
    darts409 := by
  unfold cfcontract
  erw [← listMask_map, enumeration409]
  decide +kernel
theorem contractTrace409 (et : List Color) :
    (cfmap selected409).map.CcRingTrace (cfcontract selected409)
      (cfring selected409).reverse et ↔
      ∃ k : faces409.ContractAssignment darts409,
        et = trace (boundary409.reverse.map k.val) := by
  rw [realization409.ccRingTrace, contract409, cfring, List.reverse_reverse,
    realization409.ring, cpring409, faces409.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid409 : (cfmap selected409).map.ValidContract
    (cfring selected409) (cfcontract selected409) := by
  have hs : (contractCtree selected409).isSome = true := by decide +kernel
  cases hc : contractCtree selected409 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected441 : Config := { cf441 with contract := [29] }
def program441 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 10,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 1,
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 1, .join, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 1, .fork, .rotate 5, .join, .rotate 1,
  .fork, .rotate 5, .join, .rotate 1, .fork, .rotate 3,
  .fork, .rotate 1, .fork, .rotate 1, .fork]
theorem reference441 : evaluate program441 = cfmap selected441 := evaluate_eq _
def table441 : Data 106 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cbedgfih"
  nodes := "\u0005\u000f\u0001R\u0003H\u000b\u0019\u0007\u000c\t\u0000\n_\r\u0002\u0015G" ++
    "\u0011\u0016\u0013\u0006\u0014\\\u0017\u0008\u001f+\u001b \u001d%\u001e/!C#\u0010" ++
    "\u001a;',)\u001c*?-\"5M163&4Q7<9(:@=.>DA$BiE\u00120WINK2L[O8\u0004cSXUJVgYP\u0018`]" ++
    "\u000e^daTbheZfF"
  faces := "\u0002\u000b\u0004\u000f\u0000R\u0008\u0015\n\u0019\u0006\u000c\u000e\t\u0001_" ++
    "\u0012%\u0014G\u0010\u0016\u0018\u0013\u0007\\\u001c&\u001e+\u001a \"\u001d$/\u001fC" ++
    "(5*;\u001b,.)!?2H4M0683:Q'<>9-@B=#DFA\u0011iJ\u0005LW1NPK7[T\u0003VcIXZUOg^\u0017\r`" ++
    "b]SdfaYhEe"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered441 : numbered program441 = table441.map := by
  apply table441.eq_of_tables
  decide +kernel
def vertex441 : Fin 106 → Fin 23 := lookup ("EFEUEDGHGWGFFWFUIJIRIHHRHWLMLVLKKVKSKJMAMTMVVTVSB" ++
    "CBOBAAOANATTNTSSNSJJNJRCDCPCOOPONDUDQDPPQPNWRWUURUQQRQNNR")
def representative441 : Fin 23 → Fin 106 := lookupBase 0 ("'01\u0005\u0000\u0001\u0006\u0007" ++
    "\u0010\u0011\u001f\u001a\u001b93KU\u0013#)\u0003\u001d\t")
def graph441 : SimpleGraph (Fin 23) :=
  ConfigurationFaceGraph.graph table441.map vertex441
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph441.Adj := by unfold graph441; infer_instance
def faces441 : ConfigurationFaceGraph.Presentation table441.map graph441 where
  vertex := vertex441
  representative := representative441
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization441 : Realization (cfmap selected441) table441 0 :=
  reference441 ▸
    ({
      numbering := (index program441).symm
      map_eq := numbered441
      point_eq := by decide +kernel } : Realization (evaluate program441) table441 0)
def ring441 : List (Fin 106) := [5, 0, 11, 6, 21, 16, 37, 31, 26, 38, 53, 48, 72]
def boundary441 : List (Fin 23) := [2, 1, 0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3]
theorem cpring441 : table441.map.cpring 0 = ring441 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace441 (et : List Color) :
    (cfmap selected441).map.RingTrace (cfring selected441).reverse et ↔
      KempeBoundarySplit.GraphTrace graph441 boundary441.reverse et := by
  rw [cfring, List.reverse_reverse, realization441.forwardRingTrace,
    cpring441, faces441.ringTrace_iff]
  rfl
def darts441 : List (Fin 106) := [105]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration441 : (ctrenum selected441.prog).map realization441.numbering =
    numberedKernelEdges program441 :=
  Realization.map_numbering_of_heq (n := 106) (t := table441) (p := 0)
    {
      numbering := (index program441).symm
      map_eq := numbered441
      point_eq := by decide +kernel } reference441 (kernelEdges_heq program441)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract441 : (cfcontract selected441).map realization441.numbering =
    darts441 := by
  unfold cfcontract
  erw [← listMask_map, enumeration441]
  decide +kernel
theorem contractTrace441 (et : List Color) :
    (cfmap selected441).map.CcRingTrace (cfcontract selected441)
      (cfring selected441).reverse et ↔
      ∃ k : faces441.ContractAssignment darts441,
        et = trace (boundary441.reverse.map k.val) := by
  rw [realization441.ccRingTrace, contract441, cfring, List.reverse_reverse,
    realization441.ring, cpring441, faces441.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid441 : (cfmap selected441).map.ValidContract
    (cfring selected441) (cfcontract selected441) := by
  have hs : (contractCtree selected441).isSome = true := by decide +kernel
  cases hc : contractCtree selected441 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected629 : Config := { cf629 with contract := [26] }
def program629 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 11, .fork, .rotate 4, .join, .rotate 9,
  .join, .rotate 1, .fork, .rotate 3, .join, .rotate 1,
  .join, .rotate 1, .join, .rotate 1, .fork, .rotate 3,
  .fork, .rotate 1, .fork, .rotate 2, .join, .rotate 1,
  .fork, .rotate 5, .fork, .rotate 1, .fork, .rotate 3,
  .fork, .fork]
theorem reference629 : evaluate program629 = cfmap selected629 := evaluate_eq _
def table629 : Data 100 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cb"
  nodes := "\u0005\u000f\u0001\u0016\u0003\u0010\u000b?\u0007\u000c\t\u0000\n]\r\u0002\u0015" ++
    "\u0019\u0011 \u0013%\u0004@\u0017\u0012\u001f)\u001bH\u001d*\u0014C!&#\u001a$G'" ++
    "\u001c/M+0-5.Q163;4^7<9\u0006:Z=\u0008\u0018DA\"BRE(\u001eUINK,LYO2FVSJTcWP>a[\u000e" ++
    "8b_\\`X"
  faces := "\u0002\u000b\u0004\u000f\u0000\u0016\u0008;\n?\u0006\u000c\u000e\t\u0001]\u0012" ++
    "\u0005\u0014\u0019\u0010 \u0018\u0003\u0011@\u001c%\u001e)\u001aH\"\u0013$C\u0015&(#" ++
    "\u001bG,\u001f.M*02-4Q/683:^5<>9\u0007ZB\u0017!DFA'RJ\u001dLU+NPK1YTEIVXSOc\\=\ra`7[" ++
    "bW_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered629 : numbered program629 = table629.map := by
  apply table629.eq_of_tables
  decide +kernel
def vertex629 : Fin 100 → Fin 22 := lookup ("BABNBCMLMUMAAUANDCDODECNCOGFGQGHEOEPEFFPFQIHIVIJJ" ++
    "VJSJKKSKTKLLTLUONOPPNPQHQHRHVVRVSQNQRRNRSUTUNTSTNNS")
def representative629 : Fin 22 → Fin 100 := lookupBase 0 ("\u0001\u0000\u0005\u0010\u0015" ++
    "\u001b\u001a\u001f*/5\u0007\u0006\u0003\u0013#\u001dK39\t-")
def graph629 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table629.map vertex629
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph629.Adj := by unfold graph629; infer_instance
def faces629 : ConfigurationFaceGraph.Presentation table629.map graph629 where
  vertex := vertex629
  representative := representative629
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 10) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization629 : Realization (cfmap selected629) table629 0 :=
  reference629 ▸
    ({
      numbering := (index program629).symm
      map_eq := numbered629
      point_eq := by decide +kernel } : Realization (evaluate program629) table629 0)
def ring629 : List (Fin 100) := [5, 0, 11, 6, 59, 53, 47, 42, 31, 26, 37, 21, 16]
def boundary629 : List (Fin 22) := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 1, 2]
theorem cpring629 : table629.map.cpring 0 = ring629 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace629 (et : List Color) :
    (cfmap selected629).map.RingTrace (cfring selected629).reverse et ↔
      KempeBoundarySplit.GraphTrace graph629 boundary629.reverse et := by
  rw [cfring, List.reverse_reverse, realization629.forwardRingTrace,
    cpring629, faces629.ringTrace_iff]
  rfl
def darts629 : List (Fin 100) := [94]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration629 : (ctrenum selected629.prog).map realization629.numbering =
    numberedKernelEdges program629 :=
  Realization.map_numbering_of_heq (n := 100) (t := table629) (p := 0)
    {
      numbering := (index program629).symm
      map_eq := numbered629
      point_eq := by decide +kernel } reference629 (kernelEdges_heq program629)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract629 : (cfcontract selected629).map realization629.numbering =
    darts629 := by
  unfold cfcontract
  erw [← listMask_map, enumeration629]
  decide +kernel
theorem contractTrace629 (et : List Color) :
    (cfmap selected629).map.CcRingTrace (cfcontract selected629)
      (cfring selected629).reverse et ↔
      ∃ k : faces629.ContractAssignment darts629,
        et = trace (boundary629.reverse.map k.val) := by
  rw [realization629.ccRingTrace, contract629, cfring, List.reverse_reverse,
    realization629.ring, cpring629, faces629.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid629 : (cfmap selected629).map.ValidContract
    (cfring selected629) (cfcontract selected629) := by
  have hs : (contractCtree selected629).isSome = true := by decide +kernel
  cases hc : contractCtree selected629 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected630 : Config := { cf630 with contract := [27] }
def program630 : List Step := [
  .join, .rotate 2, .join, .rotate 13, .fork, .rotate 11,
  .join, .rotate 1, .fork, .rotate 9, .join, .rotate 2,
  .join, .rotate 11, .fork, .rotate 9, .join, .rotate 8,
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 9,
  .fork, .rotate 7, .fork, .fork, .rotate 6, .join,
  .rotate 6, .fork, .rotate 2, .fork, .fork, .rotate 2,
  .fork, .rotate 2, .fork]
theorem reference630 : evaluate program630 = cfmap selected630 := evaluate_eq _
def table630 : Data 104 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cbedgf"
  nodes := "\u0005\u0019\u0001\u000c\u0003\u0006\u000b\u000f\u0007@\t0\u0004^\r\u0008\u0015%" ++
    "\u0011\u0016\u0013\u0000\u0014G\u0017\u0002\u001fQ\u001b&\u001d \u0010)!D#\u0012" ++
    "\u001eH'\"/;+L-\u001a5C1<36*?7R9,4b=8\naA2$KE\u0018(YIF.UMVO\u001c:ZSNP]WJTe[X\u000e" ++
    "g_B>fc\\d`"
  faces := "\u0002\u0015\u0004\u0019\u0000\u000c\u0008\u0005\n\u000f\u0006@\u000e\u0003\u0007" ++
    "^\u0012 \u0014%\u0010\u0016\u0018\u0013\u0001G\u001c/\u001eQ\u001a&\"\u001f$)\u0011D" ++
    "(\u001d!H,6.;*L2\u000b4C0<85:?+R>37bB\t1aF#\u0017KJ'EYN-PU\u001bVT9MZXOI]\\SWe`\rAgd" ++
    "=[f_c"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered630 : numbered program630 = table630.map := by
  apply table630.eq_of_tables
  decide +kernel
def vertex630 : Fin 104 → Fin 23 := lookup ("BCBOBANANVNMAOAVDEDPDCCPCOGHGRGFEFEQEPFRFQIJIWIHL" ++
    "MLULKJKJTJWKUKTMVMUPQPOQRQOHWHSHRWTWSRSROSTSOVOVUTUTOOU")
def representative630 : Fin 23 → Fin 104 := lookupBase 0 ("\u0005\u0000\u0001\u0010\u0011" ++
    "\u001f\u001a\u001b*+50\u000b\u0006\u0003\u0013#\u001dO93\t-")
def graph630 : SimpleGraph (Fin 23) :=
  ConfigurationFaceGraph.graph table630.map vertex630
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph630.Adj := by unfold graph630; infer_instance
def faces630 : ConfigurationFaceGraph.Presentation table630.map graph630 where
  vertex := vertex630
  representative := representative630
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 10) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization630 : Realization (cfmap selected630) table630 0 :=
  reference630 ▸
    ({
      numbering := (index program630).symm
      map_eq := numbered630
      point_eq := by decide +kernel } : Realization (evaluate program630) table630 0)
def ring630 : List (Fin 104) := [5, 0, 21, 16, 32, 31, 26, 47, 42, 54, 53, 48, 11, 6]
def boundary630 : List (Fin 23) := [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring630 : table630.map.cpring 0 = ring630 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace630 (et : List Color) :
    (cfmap selected630).map.RingTrace (cfring selected630).reverse et ↔
      KempeBoundarySplit.GraphTrace graph630 boundary630.reverse et := by
  rw [cfring, List.reverse_reverse, realization630.forwardRingTrace,
    cpring630, faces630.ringTrace_iff]
  rfl
def darts630 : List (Fin 104) := [98]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration630 : (ctrenum selected630.prog).map realization630.numbering =
    numberedKernelEdges program630 :=
  Realization.map_numbering_of_heq (n := 104) (t := table630) (p := 0)
    {
      numbering := (index program630).symm
      map_eq := numbered630
      point_eq := by decide +kernel } reference630 (kernelEdges_heq program630)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract630 : (cfcontract selected630).map realization630.numbering =
    darts630 := by
  unfold cfcontract
  erw [← listMask_map, enumeration630]
  decide +kernel
theorem contractTrace630 (et : List Color) :
    (cfmap selected630).map.CcRingTrace (cfcontract selected630)
      (cfring selected630).reverse et ↔
      ∃ k : faces630.ContractAssignment darts630,
        et = trace (boundary630.reverse.map k.val) := by
  rw [realization630.ccRingTrace, contract630, cfring, List.reverse_reverse,
    realization630.ring, cpring630, faces630.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid630 : (cfmap selected630).map.ValidContract
    (cfring selected630) (cfcontract selected630) := by
  have hs : (contractCtree selected630).isSome = true := by decide +kernel
  cases hc : contractCtree selected630 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.TriangleChainBInputs
