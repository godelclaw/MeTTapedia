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

namespace FourColor.TriangleChainDInputs

open ExecutableConfiguration ConfigurationTable
set_option maxRecDepth 32768


def selected033 : Config := { cf033 with contract := [23] }
def program033 : List Step := [
  .join, .rotate 3, .join, .rotate 9, .join, .rotate 9,
  .fork, .rotate 6, .join, .rotate 2, .join, .rotate 8,
  .fork, .rotate 6, .join, .rotate 1, .fork, .rotate 6,
  .fork, .rotate 4, .fork, .fork, .rotate 2, .fork,
  .rotate 2, .fork]
theorem reference033 : evaluate program033 = cfmap selected033 := evaluate_eq _
def table033 : Data 70 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBED"
  nodes := "\u0005!\u0001\u0012\u0003\u000c\u000b\u0011\u00070\t&\u0006\u0015\r<\u000f\u0008" ++
    "\u00047\u0013\u000e\u001b/\u0017\"\u0019\u001c\u0000%\u001d4\u001f\u0002\u001a8#" ++
    "\u001e+3',)\u0016*@-\u0018\n?1( ;5\u0014$C96\u0010E=2.DA:B>"
  faces := "\u0002\u001c\u0004!\u0000\u0012\u0008\u000c\n\u0011\u00060\u000e\u0005\u0010" ++
    "\u0015\u0007<\u0014\u0003\r7\u0018+\u001a/\u0016\"\u001e\u001b %\u00014$\u0019\u001d" ++
    "8(\u000b*3&,.)\u0017@2\t'?6\u001f\u0013;:#5C>\u000f1EB-9D=A"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered033 : numbered program033 = table033.map := by
  apply table033.eq_of_tables
  decide +kernel
def vertex033 : Fin 70 → Fin 16 := lookup ("CDCLCBJAJPJIABAKAPBLBKFGFNFEDEDMDLENEMHIHOHGGOGNIP" ++
    "IOLMLKMNMKPKPONONKKO")
def representative033 : Fin 16 → Fin 70 := lookupBase 0 ("\u0007\u0005\u0000\u0001\u001b\u0016" ++
    "\u0017&\u000b\u0006\u000f\u0003\u001f\u0019)\t")
def graph033 : SimpleGraph (Fin 16) :=
  ConfigurationFaceGraph.graph table033.map vertex033
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph033.Adj := by unfold graph033; infer_instance
def faces033 : ConfigurationFaceGraph.Presentation table033.map graph033 where
  vertex := vertex033
  representative := representative033
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization033 : Realization (cfmap selected033) table033 0 :=
  reference033 ▸
    ({
      numbering := (index program033).symm
      map_eq := numbered033
      point_eq := by decide +kernel } : Realization (evaluate program033) table033 0)
def ring033 : List (Fin 70) := [5, 0, 28, 27, 22, 43, 38, 11, 6, 12]
def boundary033 : List (Fin 16) := [0, 9, 8, 7, 6, 5, 4, 3, 2, 1]
theorem cpring033 : table033.map.cpring 0 = ring033 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace033 (et : List Color) :
    (cfmap selected033).map.RingTrace (cfring selected033).reverse et ↔
      KempeBoundarySplit.GraphTrace graph033 boundary033.reverse et := by
  rw [cfring, List.reverse_reverse, realization033.forwardRingTrace,
    cpring033, faces033.ringTrace_iff]
  rfl
def darts033 : List (Fin 70) := [67]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration033 : (ctrenum selected033.prog).map realization033.numbering =
    numberedKernelEdges program033 :=
  Realization.map_numbering_of_heq (n := 70) (t := table033) (p := 0)
    {
      numbering := (index program033).symm
      map_eq := numbered033
      point_eq := by decide +kernel } reference033 (kernelEdges_heq program033)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract033 : (cfcontract selected033).map realization033.numbering =
    darts033 := by
  unfold cfcontract
  erw [← listMask_map, enumeration033]
  decide +kernel
theorem contractTrace033 (et : List Color) :
    (cfmap selected033).map.CcRingTrace (cfcontract selected033)
      (cfring selected033).reverse et ↔
      ∃ k : faces033.ContractAssignment darts033,
        et = trace (boundary033.reverse.map k.val) := by
  rw [realization033.ccRingTrace, contract033, cfring, List.reverse_reverse,
    realization033.ring, cpring033, faces033.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid033 : (cfmap selected033).map.ValidContract
    (cfring selected033) (cfcontract selected033) := by
  have hs : (contractCtree selected033).isSome = true := by decide +kernel
  cases hc : contractCtree selected033 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected036 : Config := { cf036 with contract := [23] }
def program036 : List Step := [
  .join, .rotate 7, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 3, .join, .rotate 8, .fork, .rotate 4,
  .join, .rotate 6, .join, .rotate 1, .fork, .rotate 2,
  .fork, .rotate 3, .fork, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 2, .fork]
theorem reference036 : evaluate program036 = cfmap selected036 := evaluate_eq _
def table036 : Data 70 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBED"
  nodes := "\u0005\u0015\u0001\u001c\u0003\u0016\u000b3\u0007\u000c\t\u0011\nC\r\u0012\u000f" ++
    "\u0000\u00104\u0013\u0002\u001b\u001f\u0017&\u0019+\u00047\u001d\u0018%/!0#\u0006" ++
    "\u001a;',) *?-\"$@1\u0008\u001485\u001e6<9(:E=.2DA\u000eB>"
  faces := "\u0002\u0011\u0004\u0015\u0000\u001c\u0008%\n3\u0006\u000c\u000e\t\u0010C\u000b" ++
    "\u0012\u0014\u000f\u00014\u0018\u0005\u001a\u001f\u0016&\u001e\u0003\u00177\"+$/ 0(" ++
    "\u0019*;\u001b,.)!?2#\u0007@6\u0013\u001d8:5'<>9-EB1\rD=A"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered036 : numbered program036 = table036.map := by
  apply table036.eq_of_tables
  decide +kernel
def vertex036 : Fin 70 → Fin 16 := lookup ("JAJPJICDCLCBBLBKBAAKAPHIHOHGIPIOEFEMEDGOGNGFFNFMDM" ++
    "DLPKPOOKONNKNMLMLKKM")
def representative036 : Fin 16 → Fin 70 := lookupBase 0 ("\u0001\u000b\u0006\u0007 !\u001b" ++
    "\u0016\u0005\u0000\u000f\t#)\u0019\u0003")
def graph036 : SimpleGraph (Fin 16) :=
  ConfigurationFaceGraph.graph table036.map vertex036
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph036.Adj := by unfold graph036; infer_instance
def faces036 : ConfigurationFaceGraph.Presentation table036.map graph036 where
  vertex := vertex036
  representative := representative036
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization036 : Realization (cfmap selected036) table036 0 :=
  reference036 ▸
    ({
      numbering := (index program036).symm
      map_eq := numbered036
      point_eq := by decide +kernel } : Realization (evaluate program036) table036 0)
def ring036 : List (Fin 70) := [5, 0, 17, 11, 6, 37, 32, 43, 27, 22]
def boundary036 : List (Fin 16) := [7, 6, 5, 4, 3, 2, 1, 0, 9, 8]
theorem cpring036 : table036.map.cpring 0 = ring036 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace036 (et : List Color) :
    (cfmap selected036).map.RingTrace (cfring selected036).reverse et ↔
      KempeBoundarySplit.GraphTrace graph036 boundary036.reverse et := by
  rw [cfring, List.reverse_reverse, realization036.forwardRingTrace,
    cpring036, faces036.ringTrace_iff]
  rfl
def darts036 : List (Fin 70) := [60]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration036 : (ctrenum selected036.prog).map realization036.numbering =
    numberedKernelEdges program036 :=
  Realization.map_numbering_of_heq (n := 70) (t := table036) (p := 0)
    {
      numbering := (index program036).symm
      map_eq := numbered036
      point_eq := by decide +kernel } reference036 (kernelEdges_heq program036)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract036 : (cfcontract selected036).map realization036.numbering =
    darts036 := by
  unfold cfcontract
  erw [← listMask_map, enumeration036]
  decide +kernel
theorem contractTrace036 (et : List Color) :
    (cfmap selected036).map.CcRingTrace (cfcontract selected036)
      (cfring selected036).reverse et ↔
      ∃ k : faces036.ContractAssignment darts036,
        et = trace (boundary036.reverse.map k.val) := by
  rw [realization036.ccRingTrace, contract036, cfring, List.reverse_reverse,
    realization036.ring, cpring036, faces036.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid036 : (cfmap selected036).map.ValidContract
    (cfring selected036) (cfcontract selected036) := by
  have hs : (contractCtree selected036).isSome = true := by decide +kernel
  cases hc : contractCtree selected036 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected047 : Config := { cf047 with contract := [25] }
def program047 : List Step := [
  .join, .rotate 3, .join, .rotate 10, .join, .rotate 10,
  .fork, .rotate 8, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 1, .fork, .rotate 6, .join, .rotate 1,
  .fork, .rotate 6, .fork, .rotate 4, .fork, .rotate 2,
  .fork, .rotate 3, .fork, .fork]
theorem reference047 : evaluate program047 = cfmap selected047 := evaluate_eq _
def table047 : Data 74 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIH"
  nodes := "\u0005\u001f\u0001\u0012\u0003\u000c\u000b\u0011\u00074\t*\u0006\u0015\r<\u000f" ++
    "\u0008\u0004;\u0013\u000e\u001b)\u0017\u001c\u0019\u0000\u001a8\u001d\u0002%3!&#" ++
    "\u0016$@'\u0018/7+0- .D1\"\n?5,\u001eC9\u0014\u0010I=6(GA:2HEBF>"
  faces := "\u0002\u001b\u0004\u001f\u0000\u0012\u0008\u000c\n\u0011\u00064\u000e\u0005\u0010" ++
    "\u0015\u0007<\u0014\u0003\r;\u0018%\u001a)\u0016\u001c\u001e\u0019\u00018\"/$3 &(#" ++
    "\u0017@,\u000b.7*02-!D6\t+?:\u001d\u0013C>\u000f5IB'9GF1AH=E"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered047 : numbered program047 = table047.map := by
  apply table047.eq_of_tables
  decide +kernel
def vertex047 : Fin 74 → Fin 17 := lookup ("CDCMCBKAKQKJABALAQBMBLEFENEDDNDMGHGOGFFOFNIJIPIHHP" ++
    "HOJQJPMNMLQLQPNONLOPOLLP")
def representative047 : Fin 17 → Fin 74 := lookupBase 0 ("\u0007\u0005\u0000\u0001\u0016\u0017" ++
    " !*\u000b\u0006\u000f\u0003\u0019#-\t")
def graph047 : SimpleGraph (Fin 17) :=
  ConfigurationFaceGraph.graph table047.map vertex047
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph047.Adj := by unfold graph047; infer_instance
def faces047 : ConfigurationFaceGraph.Presentation table047.map graph047 where
  vertex := vertex047
  representative := representative047
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization047 : Realization (cfmap selected047) table047 0 :=
  reference047 ▸
    ({
      numbering := (index program047).symm
      map_eq := numbered047
      point_eq := by decide +kernel } : Realization (evaluate program047) table047 0)
def ring047 : List (Fin 74) := [5, 0, 27, 22, 37, 32, 47, 42, 11, 6, 12]
def boundary047 : List (Fin 17) := [0, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]
theorem cpring047 : table047.map.cpring 0 = ring047 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace047 (et : List Color) :
    (cfmap selected047).map.RingTrace (cfring selected047).reverse et ↔
      KempeBoundarySplit.GraphTrace graph047 boundary047.reverse et := by
  rw [cfring, List.reverse_reverse, realization047.forwardRingTrace,
    cpring047, faces047.ringTrace_iff]
  rfl
def darts047 : List (Fin 74) := [71]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration047 : (ctrenum selected047.prog).map realization047.numbering =
    numberedKernelEdges program047 :=
  Realization.map_numbering_of_heq (n := 74) (t := table047) (p := 0)
    {
      numbering := (index program047).symm
      map_eq := numbered047
      point_eq := by decide +kernel } reference047 (kernelEdges_heq program047)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract047 : (cfcontract selected047).map realization047.numbering =
    darts047 := by
  unfold cfcontract
  erw [← listMask_map, enumeration047]
  decide +kernel
theorem contractTrace047 (et : List Color) :
    (cfmap selected047).map.CcRingTrace (cfcontract selected047)
      (cfring selected047).reverse et ↔
      ∃ k : faces047.ContractAssignment darts047,
        et = trace (boundary047.reverse.map k.val) := by
  rw [realization047.ccRingTrace, contract047, cfring, List.reverse_reverse,
    realization047.ring, cpring047, faces047.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid047 : (cfmap selected047).map.ValidContract
    (cfring selected047) (cfcontract selected047) := by
  have hs : (contractCtree selected047).isSome = true := by decide +kernel
  cases hc : contractCtree selected047 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected132 : Config := { cf132 with contract := [32] }
def program132 : List Step := [
  .join, .rotate 4, .join, .rotate 9, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 3, .join, .rotate 10,
  .fork, .rotate 4, .join, .rotate 9, .join, .rotate 2,
  .join, .rotate 9, .fork, .rotate 2, .join, .rotate 8,
  .fork, .fork, .fork, .rotate 2, .fork, .rotate 3,
  .fork, .fork, .fork]
theorem reference132 : evaluate program132 = cfmap selected132 := evaluate_eq _
def table132 : Data 96 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^"
  nodes := "\u0005A\u0001\u000c\u0003\u0011\u000b\u001b\u0007\"\t\u001c\u0004Q\r\u0012\u000f" ++
    "\u0017\u0010V\u0013\u0018\u0015\u0006\u0016R\u0019\u0008!%\u001dJ\u001f,\nU#\u001e+1" ++
    "'2)7&F-8/(*;3<5\u00000B946E=N?\u0002:IC>.MGD _KH@ZO\u000e\u001aYS$\u0014]WTP^[X\\L"
  faces := "\u00027\u0004A\u0000\u000c\u0008\u0017\n\u001b\u0006\"\u000e\u0003\u0010Q\u0005" ++
    "\u0012\u0014\u000f\u0016V\u0011\u0018\u001a\u0015\u0007R\u001e\u000b %\u001cJ$\t" ++
    "\u001dU(,*1&2.!0F'84)6;+<:/3B>5@E\u0001ND9=IH-CML\u001fG_P?\rZT\u0019#YX\u0013S]\\OW" ++
    "^K["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered132 : numbered program132 = table132.map := by
  apply table132.eq_of_tables
  decide +kernel
def vertex132 : Fin 96 → Fin 21 := lookup ("BABNBCFEFUFGCNCOCDDODSDEESEUHGHPHIGUGPKJKTKLJIJQJT" ++
    "LTLRLATQTRARAMANRQRMQIQMIPIMNMNOUSUPSOSPOMOPPM")
def representative132 : Fin 21 → Fin 96 := lookupBase 0 ("\u0001\u0000\u0005\u0011\u0007\u0006" ++
    "\u000b\u001c!'&+?\u0003\u000f\u001f/5\u0015)\t")
def graph132 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table132.map vertex132
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph132.Adj := by unfold graph132; infer_instance
def faces132 : ConfigurationFaceGraph.Presentation table132.map graph132 where
  vertex := vertex132
  representative := representative132
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization132 : Realization (cfmap selected132) table132 0 :=
  reference132 ▸
    ({
      numbering := (index program132).symm
      map_eq := numbered132
      point_eq := by decide +kernel } : Realization (evaluate program132) table132 0)
def ring132 : List (Fin 96) := [5, 0, 55, 43, 38, 44, 33, 28, 11, 6, 23, 17]
def boundary132 : List (Fin 21) := [3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2]
theorem cpring132 : table132.map.cpring 0 = ring132 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace132 (et : List Color) :
    (cfmap selected132).map.RingTrace (cfring selected132).reverse et ↔
      KempeBoundarySplit.GraphTrace graph132 boundary132.reverse et := by
  rw [cfring, List.reverse_reverse, realization132.forwardRingTrace,
    cpring132, faces132.ringTrace_iff]
  rfl
def darts132 : List (Fin 96) := [95]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration132 : (ctrenum selected132.prog).map realization132.numbering =
    numberedKernelEdges program132 :=
  Realization.map_numbering_of_heq (n := 96) (t := table132) (p := 0)
    {
      numbering := (index program132).symm
      map_eq := numbered132
      point_eq := by decide +kernel } reference132 (kernelEdges_heq program132)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract132 : (cfcontract selected132).map realization132.numbering =
    darts132 := by
  unfold cfcontract
  erw [← listMask_map, enumeration132]
  decide +kernel
theorem contractTrace132 (et : List Color) :
    (cfmap selected132).map.CcRingTrace (cfcontract selected132)
      (cfring selected132).reverse et ↔
      ∃ k : faces132.ContractAssignment darts132,
        et = trace (boundary132.reverse.map k.val) := by
  rw [realization132.ccRingTrace, contract132, cfring, List.reverse_reverse,
    realization132.ring, cpring132, faces132.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid132 : (cfmap selected132).map.ValidContract
    (cfring selected132) (cfcontract selected132) := by
  have hs : (contractCtree selected132).isSome = true := by decide +kernel
  cases hc : contractCtree selected132 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected162 : Config := { cf162 with contract := [33] }
def program162 : List Step := [
  .join, .rotate 4, .join, .rotate 10, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 3, .join, .rotate 11,
  .fork, .rotate 3, .join, .rotate 2, .join, .rotate 10,
  .fork, .rotate 2, .join, .rotate 9, .fork, .rotate 2,
  .join, .rotate 8, .fork, .fork, .fork, .rotate 2,
  .fork, .rotate 3, .fork, .fork, .fork]
theorem reference162 : evaluate program162 = cfmap selected162 := evaluate_eq _
def table162 : Data 100 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cb"
  nodes := "\u0005E\u0001\u000c\u0003\u0011\u000b\u001b\u0007\"\t\u001c\u0004U\r\u0012\u000f" ++
    "\u0017\u0010Z\u0013\u0018\u0015\u0006\u0016V\u0019\u0008!%\u001dN\u001f&\nY#\u001e+J" ++
    "'2),15-6/;*<3.0?7@9\u00004F=8:IARC\u0002>MGB(QKH cOLD^S\u000e\u001a]W$\u0014a[XTb_\\" ++
    "`P"
  faces := "\u0002;\u0004E\u0000\u000c\u0008\u0017\n\u001b\u0006\"\u000e\u0003\u0010U\u0005" ++
    "\u0012\u0014\u000f\u0016Z\u0011\u0018\u001a\u0015\u0007V\u001e\u000b %\u001cN$\t" ++
    "\u001dY(!*J&2.+05,64)-<8/:?1@>37FB9DI\u0001RH=AML'GQP\u001fKcTC\r^X\u0019#]\\\u0013W" ++
    "a`S[bO_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered162 : numbered program162 = table162.map := by
  apply table162.eq_of_tables
  decide +kernel
def vertex162 : Fin 100 → Fin 22 := lookup ("BABOBCFEFVFGCOCPCDDPDTDEETEVHGHQHIGVGQJIJRJKLKLUL" ++
    "MKRKUMUMSMAURUSASANAOSRSNRIRNIQINONOPVTVQTPTQPNPQQN")
def representative162 : Fin 22 → Fin 100 := lookupBase 0 ("\u0001\u0000\u0005\u0011\u0007" ++
    "\u0006\u000b\u001c!&+,1C\u0003\u000f\u001f)9\u0015/\t")
def graph162 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table162.map vertex162
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph162.Adj := by unfold graph162; infer_instance
def faces162 : ConfigurationFaceGraph.Presentation table162.map graph162 where
  vertex := vertex162
  representative := representative162
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization162 : Realization (cfmap selected162) table162 0 :=
  reference162 ▸
    ({
      numbering := (index program162).symm
      map_eq := numbered162
      point_eq := by decide +kernel } : Realization (evaluate program162) table162 0)
def ring162 : List (Fin 100) := [5, 0, 59, 49, 44, 43, 38, 33, 28, 11, 6, 23, 17]
def boundary162 : List (Fin 22) := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 1, 2]
theorem cpring162 : table162.map.cpring 0 = ring162 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace162 (et : List Color) :
    (cfmap selected162).map.RingTrace (cfring selected162).reverse et ↔
      KempeBoundarySplit.GraphTrace graph162 boundary162.reverse et := by
  rw [cfring, List.reverse_reverse, realization162.forwardRingTrace,
    cpring162, faces162.ringTrace_iff]
  rfl
def darts162 : List (Fin 100) := [99]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration162 : (ctrenum selected162.prog).map realization162.numbering =
    numberedKernelEdges program162 :=
  Realization.map_numbering_of_heq (n := 100) (t := table162) (p := 0)
    {
      numbering := (index program162).symm
      map_eq := numbered162
      point_eq := by decide +kernel } reference162 (kernelEdges_heq program162)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract162 : (cfcontract selected162).map realization162.numbering =
    darts162 := by
  unfold cfcontract
  erw [← listMask_map, enumeration162]
  decide +kernel
theorem contractTrace162 (et : List Color) :
    (cfmap selected162).map.CcRingTrace (cfcontract selected162)
      (cfring selected162).reverse et ↔
      ∃ k : faces162.ContractAssignment darts162,
        et = trace (boundary162.reverse.map k.val) := by
  rw [realization162.ccRingTrace, contract162, cfring, List.reverse_reverse,
    realization162.ring, cpring162, faces162.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid162 : (cfmap selected162).map.ValidContract
    (cfring selected162) (cfcontract selected162) := by
  have hs : (contractCtree selected162).isSome = true := by decide +kernel
  cases hc : contractCtree selected162 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected341 : Config := { cf341 with contract := [26] }
def program341 : List Step := [
  .join, .rotate 8, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 3, .join, .rotate 9, .fork, .rotate 5,
  .join, .rotate 6, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 2, .fork, .rotate 3, .fork, .rotate 1,
  .fork, .rotate 1, .fork, .rotate 1, .fork, .rotate 2,
  .fork]
theorem reference341 : evaluate program341 = cfmap selected341 := evaluate_eq _
def table341 : Data 80 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON"
  nodes := "\u0005\u0015\u0001\u001c\u0003\u0016\u000b9\u0007\u000c\t\u0011\nM\r\u0012\u000f" ++
    "\u0000\u0010:\u0013\u0002\u001b\u001f\u0017&\u0019+\u0004=\u001d\u0018%5!6#\u0006" ++
    "\u001aA',)1*E-2/ 0I3\"$J7\u0008\u0014>;\u001e<B?(@FC.DOG48NK\u000eLH"
  faces := "\u0002\u0011\u0004\u0015\u0000\u001c\u0008%\n9\u0006\u000c\u000e\t\u0010M\u000b" ++
    "\u0012\u0014\u000f\u0001:\u0018\u0005\u001a\u001f\u0016&\u001e\u0003\u0017=\"1$5 6(" ++
    "\u0019*A\u001b,.)0E+24/!I8#\u0007J<\u0013\u001d>@;'BD?-FHC3OL7\rNGK"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered341 : numbered program341 = table341.map := by
  apply table341.eq_of_tables
  decide +kernel
def vertex341 : Fin 80 → Fin 18 := lookup ("KAKRKJCDCMCBBMBLBAALARIJIQIHJRJQEFENEDHQHPHGGPGOGF" ++
    "FOFNDNDMRLRQQLQPPLPOOLONMNMLLN")
def representative341 : Fin 18 → Fin 80 := lookupBase 0 ("\u0001\u000b\u0006\u0007 !+\u001b" ++
    "\u0016\u0005\u0000\u000f\t#/)\u0019\u0003")
def graph341 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table341.map vertex341
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph341.Adj := by unfold graph341; infer_instance
def faces341 : ConfigurationFaceGraph.Presentation table341.map graph341 where
  vertex := vertex341
  representative := representative341
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization341 : Realization (cfmap selected341) table341 0 :=
  reference341 ▸
    ({
      numbering := (index program341).symm
      map_eq := numbered341
      point_eq := by decide +kernel } : Realization (evaluate program341) table341 0)
def ring341 : List (Fin 80) := [5, 0, 17, 11, 6, 37, 32, 49, 43, 27, 22]
def boundary341 : List (Fin 18) := [8, 7, 6, 5, 4, 3, 2, 1, 0, 10, 9]
theorem cpring341 : table341.map.cpring 0 = ring341 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace341 (et : List Color) :
    (cfmap selected341).map.RingTrace (cfring selected341).reverse et ↔
      KempeBoundarySplit.GraphTrace graph341 boundary341.reverse et := by
  rw [cfring, List.reverse_reverse, realization341.forwardRingTrace,
    cpring341, faces341.ringTrace_iff]
  rfl
def darts341 : List (Fin 80) := [66]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration341 : (ctrenum selected341.prog).map realization341.numbering =
    numberedKernelEdges program341 :=
  Realization.map_numbering_of_heq (n := 80) (t := table341) (p := 0)
    {
      numbering := (index program341).symm
      map_eq := numbered341
      point_eq := by decide +kernel } reference341 (kernelEdges_heq program341)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract341 : (cfcontract selected341).map realization341.numbering =
    darts341 := by
  unfold cfcontract
  erw [← listMask_map, enumeration341]
  decide +kernel
theorem contractTrace341 (et : List Color) :
    (cfmap selected341).map.CcRingTrace (cfcontract selected341)
      (cfring selected341).reverse et ↔
      ∃ k : faces341.ContractAssignment darts341,
        et = trace (boundary341.reverse.map k.val) := by
  rw [realization341.ccRingTrace, contract341, cfring, List.reverse_reverse,
    realization341.ring, cpring341, faces341.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid341 : (cfmap selected341).map.ValidContract
    (cfring selected341) (cfcontract selected341) := by
  have hs : (contractCtree selected341).isSome = true := by decide +kernel
  cases hc : contractCtree selected341 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected356 : Config := { cf356 with contract := [27] }
def program356 : List Step := [
  .join, .rotate 3, .join, .rotate 11, .join, .rotate 11,
  .fork, .rotate 9, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 2, .join, .rotate 9, .fork, .rotate 7,
  .join, .rotate 1, .fork, .rotate 7, .fork, .rotate 5,
  .fork, .fork, .fork, .rotate 2, .fork, .rotate 2,
  .fork]
theorem reference356 : evaluate program356 = cfmap selected356 := evaluate_eq _
def table356 : Data 84 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSR"
  nodes := "\u0005\u001f\u0001\u0012\u0003\u000c\u000b\u0011\u0007:\t0\u0006\u0015\rJ\u000f" ++
    "\u0008\u0004A\u0013\u000e\u001b+\u0017\u001c\u0019\u0000\u001a>\u001d\u0002%9!,#&" ++
    "\u0016/'B)\u0018$F-(5=163 4N7\"\nM;2\u001eE?\u0014*IC@.QGD\u0010SK<8ROHPL"
  faces := "\u0002\u001b\u0004\u001f\u0000\u0012\u0008\u000c\n\u0011\u0006:\u000e\u0005\u0010" ++
    "\u0015\u0007J\u0014\u0003\rA\u0018&\u001a+\u0016\u001c\u001e\u0019\u0001>\"5$9 ,(%*/" ++
    "\u0017B.#'F2\u000b4=0683!N<\t1M@\u001d\u0013ED)?IH-CQL\u000f;SP7GRKO"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered356 : numbered program356 = table356.map := by
  apply table356.eq_of_tables
  decide +kernel
def vertex356 : Fin 84 → Fin 19 := lookup ("CDCNCBLALSLKABAMASBNBMEFEOEDDODNHIHQHGFGFPFOGQGPJK" ++
    "JRJIIRIQKSKRNONMOPOMPQPMSMSRQRQMMR")
def representative356 : Fin 19 → Fin 84 := lookupBase 0 ("\u0007\u0005\u0000\u0001\u0016\u0017" ++
    "% !0\u000b\u0006\u000f\u0003\u0019)#3\t")
def graph356 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table356.map vertex356
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph356.Adj := by unfold graph356; infer_instance
def faces356 : ConfigurationFaceGraph.Presentation table356.map graph356 where
  vertex := vertex356
  representative := representative356
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization356 : Realization (cfmap selected356) table356 0 :=
  reference356 ▸
    ({
      numbering := (index program356).symm
      map_eq := numbered356
      point_eq := by decide +kernel } : Realization (evaluate program356) table356 0)
def ring356 : List (Fin 84) := [5, 0, 27, 22, 38, 37, 32, 53, 48, 11, 6, 12]
def boundary356 : List (Fin 19) := [0, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]
theorem cpring356 : table356.map.cpring 0 = ring356 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace356 (et : List Color) :
    (cfmap selected356).map.RingTrace (cfring selected356).reverse et ↔
      KempeBoundarySplit.GraphTrace graph356 boundary356.reverse et := by
  rw [cfring, List.reverse_reverse, realization356.forwardRingTrace,
    cpring356, faces356.ringTrace_iff]
  rfl
def darts356 : List (Fin 84) := [73]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration356 : (ctrenum selected356.prog).map realization356.numbering =
    numberedKernelEdges program356 :=
  Realization.map_numbering_of_heq (n := 84) (t := table356) (p := 0)
    {
      numbering := (index program356).symm
      map_eq := numbered356
      point_eq := by decide +kernel } reference356 (kernelEdges_heq program356)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract356 : (cfcontract selected356).map realization356.numbering =
    darts356 := by
  unfold cfcontract
  erw [← listMask_map, enumeration356]
  decide +kernel
theorem contractTrace356 (et : List Color) :
    (cfmap selected356).map.CcRingTrace (cfcontract selected356)
      (cfring selected356).reverse et ↔
      ∃ k : faces356.ContractAssignment darts356,
        et = trace (boundary356.reverse.map k.val) := by
  rw [realization356.ccRingTrace, contract356, cfring, List.reverse_reverse,
    realization356.ring, cpring356, faces356.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid356 : (cfmap selected356).map.ValidContract
    (cfring selected356) (cfcontract selected356) := by
  have hs : (contractCtree selected356).isSome = true := by decide +kernel
  cases hc : contractCtree selected356 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected385 : Config := { cf385 with contract := [33] }
def program385 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 4, .join, .rotate 11, .join, .rotate 11,
  .join, .rotate 11, .fork, .rotate 9, .join, .rotate 1,
  .fork, .rotate 7, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 7, .fork, .fork, .fork, .fork,
  .rotate 3, .fork, .rotate 1, .fork, .rotate 1, .fork]
theorem reference385 : evaluate program385 = cfmap selected385 := evaluate_eq _
def table385 : Data 100 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cb"
  nodes := "\u0005\u000f\u00016\u0003;\u000b\u001b\u0007\u000c\t\u0000\nF\r\u0002\u00155" ++
    "\u0011(\u0013\"\u0006!\u0017J\u0019\u0008\u0016'\u001dN\u001f\u0018\u001c+#R%\u001e" ++
    "\u0014])$1E-2/\u00100Y3\u0012\u0004I7<9A:c=B?,@VC.\u000eMG8\u001aQKH UOL&aSPDZW4X^[*" ++
    "\\b_T`>"
  faces := "\u0002\u000b\u0004\u000f\u00006\u0008\u0016\n\u001b\u0006\u000c\u000e\t\u0001F" ++
    "\u00121\u00145\u0010(\u0018\u001c\u001a!\u0007J\u001e\" '\u0017N$\u0015&+\u001dR*" ++
    "\u0013#].A0E,24/\u0011Y8\u0003:I\u0005<>9@c;BD?-VH\r7ML\u0019GQP\u001fKUT%OaXC3Z\\W)" ++
    "^`[Sb=_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered385 : numbered program385 = table385.map := by
  apply table385.eq_of_tables
  decide +kernel
def vertex385 : Fin 100 → Fin 22 := lookup ("CDCOCBEFEPEDDPDOJKJUJIFGFQFPGHGRGQHIHSHRIUISLMLVL" ++
    "KKVKUBOBNBAANATAMMTMVOPONPQPNQRQNRSRNVTVUUTUSSTSNNT")
def representative385 : Fin 22 → Fin 100 := lookupBase 0 (";\u0005\u0000\u0001\u0006\u0007" ++
    "\u0017\u001d\u0015\u0010\u0011,-9\u0003\t\u0019\u001f%?\u0013/")
def graph385 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table385.map vertex385
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph385.Adj := by unfold graph385; infer_instance
def faces385 : ConfigurationFaceGraph.Presentation table385.map graph385 where
  vertex := vertex385
  representative := representative385
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization385 : Realization (cfmap selected385) table385 0 :=
  reference385 ▸
    ({
      numbering := (index program385).symm
      map_eq := numbered385
      point_eq := by decide +kernel } : Realization (evaluate program385) table385 0)
def ring385 : List (Fin 100) := [5, 0, 11, 6, 22, 28, 34, 21, 16, 49, 44, 65, 59]
def boundary385 : List (Fin 22) := [0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]
theorem cpring385 : table385.map.cpring 0 = ring385 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace385 (et : List Color) :
    (cfmap selected385).map.RingTrace (cfring selected385).reverse et ↔
      KempeBoundarySplit.GraphTrace graph385 boundary385.reverse et := by
  rw [cfring, List.reverse_reverse, realization385.forwardRingTrace,
    cpring385, faces385.ringTrace_iff]
  rfl
def darts385 : List (Fin 100) := [85]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration385 : (ctrenum selected385.prog).map realization385.numbering =
    numberedKernelEdges program385 :=
  Realization.map_numbering_of_heq (n := 100) (t := table385) (p := 0)
    {
      numbering := (index program385).symm
      map_eq := numbered385
      point_eq := by decide +kernel } reference385 (kernelEdges_heq program385)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract385 : (cfcontract selected385).map realization385.numbering =
    darts385 := by
  unfold cfcontract
  erw [← listMask_map, enumeration385]
  decide +kernel
theorem contractTrace385 (et : List Color) :
    (cfmap selected385).map.CcRingTrace (cfcontract selected385)
      (cfring selected385).reverse et ↔
      ∃ k : faces385.ContractAssignment darts385,
        et = trace (boundary385.reverse.map k.val) := by
  rw [realization385.ccRingTrace, contract385, cfring, List.reverse_reverse,
    realization385.ring, cpring385, faces385.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid385 : (cfmap selected385).map.ValidContract
    (cfring selected385) (cfcontract selected385) := by
  have hs : (contractCtree selected385).isSome = true := by decide +kernel
  cases hc : contractCtree selected385 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected476 : Config := { cf476 with contract := [33] }
def program476 : List Step := [
  .join, .rotate 3, .join, .rotate 12, .join, .rotate 12,
  .fork, .rotate 10, .join, .rotate 1, .fork, .rotate 5,
  .join, .rotate 5, .join, .rotate 10, .join, .rotate 10,
  .join, .rotate 10, .join, .rotate 10, .fork, .rotate 9,
  .fork, .rotate 7, .fork, .fork, .fork, .fork,
  .rotate 3, .fork, .rotate 1, .fork, .rotate 1, .fork]
theorem reference476 : evaluate program476 = cfmap selected476 := evaluate_eq _
def table476 : Data 100 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cb"
  nodes := "\u0005\u001f\u0001\u0012\u0003\u000c\u000b\u0011\u0007B\t \u0006\u0015\rc\u000f" ++
    "\u0008\u0004I\u0013\u000e\u001b+\u0017\u001c\u0019\u0000\u001aF\u001d\u0002%E!>#8" ++
    "\u00161'J)\u0018&7-N/(,=3R5.2A9];4$Y?:\nVC\"\u001eMG\u0014*QKH0UOL6aSPDZW@X^[<\\b_T`" ++
    "\u0010"
  faces := "\u0002\u001b\u0004\u001f\u0000\u0012\u0008\u000c\n\u0011\u0006B\u000e\u0005\u0010" ++
    "\u0015\u0007c\u0014\u0003\rI\u0018&\u001a+\u0016\u001c\u001e\u0019\u0001F\"\u000b$E " ++
    ">(,*1\u0017J.207'N486=-R:%<A3]@#9YD\t!VH\u001d\u0013ML)GQP/KUT5OaXC?Z\\W;^`[Sb\u000f" ++
    "_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered476 : numbered program476 = table476.map := by
  apply table476.eq_of_tables
  decide +kernel
def vertex476 : Fin 100 → Fin 22 := lookup ("CDCOCBMAMTMLABANATBOBNEFEPEDDPDOKLKVKJFGFQFPGHGRG" ++
    "QHIHSHRIJIUISJVJULTLVOPONPQPNQRQNRSRNVTVUUTUSSTSNNT")
def representative476 : Fin 22 → Fin 100 := lookupBase 0 ("\u0007\u0005\u0000\u0001\u0016" ++
    "\u0017'-3% \u000b\u0006\u000f\u0003\u0019)/5\t;#")
def graph476 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table476.map vertex476
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph476.Adj := by unfold graph476; infer_instance
def faces476 : ConfigurationFaceGraph.Presentation table476.map graph476 where
  vertex := vertex476
  representative := representative476
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization476 : Realization (cfmap selected476) table476 0 :=
  reference476 ▸
    ({
      numbering := (index program476).symm
      map_eq := numbered476
      point_eq := by decide +kernel } : Realization (evaluate program476) table476 0)
def ring476 : List (Fin 100) := [5, 0, 27, 22, 38, 44, 50, 56, 37, 32, 11, 6, 12]
def boundary476 : List (Fin 22) := [0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]
theorem cpring476 : table476.map.cpring 0 = ring476 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace476 (et : List Color) :
    (cfmap selected476).map.RingTrace (cfring selected476).reverse et ↔
      KempeBoundarySplit.GraphTrace graph476 boundary476.reverse et := by
  rw [cfring, List.reverse_reverse, realization476.forwardRingTrace,
    cpring476, faces476.ringTrace_iff]
  rfl
def darts476 : List (Fin 100) := [85]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration476 : (ctrenum selected476.prog).map realization476.numbering =
    numberedKernelEdges program476 :=
  Realization.map_numbering_of_heq (n := 100) (t := table476) (p := 0)
    {
      numbering := (index program476).symm
      map_eq := numbered476
      point_eq := by decide +kernel } reference476 (kernelEdges_heq program476)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract476 : (cfcontract selected476).map realization476.numbering =
    darts476 := by
  unfold cfcontract
  erw [← listMask_map, enumeration476]
  decide +kernel
theorem contractTrace476 (et : List Color) :
    (cfmap selected476).map.CcRingTrace (cfcontract selected476)
      (cfring selected476).reverse et ↔
      ∃ k : faces476.ContractAssignment darts476,
        et = trace (boundary476.reverse.map k.val) := by
  rw [realization476.ccRingTrace, contract476, cfring, List.reverse_reverse,
    realization476.ring, cpring476, faces476.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid476 : (cfmap selected476).map.ValidContract
    (cfring selected476) (cfcontract selected476) := by
  have hs : (contractCtree selected476).isSome = true := by decide +kernel
  cases hc : contractCtree selected476 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected503 : Config := { cf503 with contract := [34] }
def program503 : List Step := [
  .join, .rotate 3, .join, .rotate 13, .join, .rotate 13,
  .fork, .rotate 11, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 4, .join, .rotate 11, .join, .rotate 11,
  .join, .rotate 11, .fork, .rotate 9, .join, .rotate 1,
  .fork, .rotate 9, .fork, .rotate 7, .fork, .fork,
  .fork, .fork, .rotate 3, .fork, .rotate 1, .fork,
  .rotate 1, .fork]
theorem reference503 : evaluate program503 = cfmap selected503 := evaluate_eq _
def table503 : Data 104 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^" ++
    "a`cbedgf"
  nodes := "\u0005\u001f\u0001\u0012\u0003\u000c\u000b\u0011\u0007F\t<\u0006\u0015\rg\u000f" ++
    "\u0008\u0004M\u0013\u000e\u001b+\u0017\u001c\u0019\u0000\u001aJ\u001d\u0002%E!8#2" ++
    "\u00161'N)\u0018&7-R/(,;3V5.$a94AI=B? @]C\"\nZG>\u001eQK\u0014*UOL0YSP6eWTH^[D\\b_:`" ++
    "fcXd\u0010"
  faces := "\u0002\u001b\u0004\u001f\u0000\u0012\u0008\u000c\n\u0011\u0006F\u000e\u0005\u0010" ++
    "\u0015\u0007g\u0014\u0003\rM\u0018&\u001a+\u0016\u001c\u001e\u0019\u0001J\"A$E 8(,*1" ++
    "\u0017N.207'R4%6;-V:#3a>\u000b@I<BD?!]H\t=ZL\u001d\u0013QP)KUT/OYX5Se\\GC^`[9bd_Wf" ++
    "\u000fc"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered503 : numbered program503 = table503.map := by
  apply table503.eq_of_tables
  decide +kernel
def vertex503 : Fin 104 → Fin 23 := lookup ("CDCPCBNANUNMABAOAUBPBOEFEQEDDQDPJKJVJIFGFRFQGHGSG" ++
    "RHIHTHSIVITLMLWLKKWKVMUMWPQPOQRQORSROSTSOWUWVVUVTTUTOOU")
def representative503 : Fin 23 → Fin 104 := lookupBase 0 ("\u0007\u0005\u0000\u0001\u0016" ++
    "\u0017'-% !<\u000b\u0006\u000f\u0003\u0019)/5\t#?")
def graph503 : SimpleGraph (Fin 23) :=
  ConfigurationFaceGraph.graph table503.map vertex503
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph503.Adj := by unfold graph503; infer_instance
def faces503 : ConfigurationFaceGraph.Presentation table503.map graph503 where
  vertex := vertex503
  representative := representative503
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization503 : Realization (cfmap selected503) table503 0 :=
  reference503 ▸
    ({
      numbering := (index program503).symm
      map_eq := numbered503
      point_eq := by decide +kernel } : Realization (evaluate program503) table503 0)
def ring503 : List (Fin 104) := [5, 0, 27, 22, 38, 44, 50, 37, 32, 65, 60, 11, 6, 12]
def boundary503 : List (Fin 23) := [0, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]
theorem cpring503 : table503.map.cpring 0 = ring503 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace503 (et : List Color) :
    (cfmap selected503).map.RingTrace (cfring selected503).reverse et ↔
      KempeBoundarySplit.GraphTrace graph503 boundary503.reverse et := by
  rw [cfring, List.reverse_reverse, realization503.forwardRingTrace,
    cpring503, faces503.ringTrace_iff]
  rfl
def darts503 : List (Fin 104) := [89]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration503 : (ctrenum selected503.prog).map realization503.numbering =
    numberedKernelEdges program503 :=
  Realization.map_numbering_of_heq (n := 104) (t := table503) (p := 0)
    {
      numbering := (index program503).symm
      map_eq := numbered503
      point_eq := by decide +kernel } reference503 (kernelEdges_heq program503)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract503 : (cfcontract selected503).map realization503.numbering =
    darts503 := by
  unfold cfcontract
  erw [← listMask_map, enumeration503]
  decide +kernel
theorem contractTrace503 (et : List Color) :
    (cfmap selected503).map.CcRingTrace (cfcontract selected503)
      (cfring selected503).reverse et ↔
      ∃ k : faces503.ContractAssignment darts503,
        et = trace (boundary503.reverse.map k.val) := by
  rw [realization503.ccRingTrace, contract503, cfring, List.reverse_reverse,
    realization503.ring, cpring503, faces503.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid503 : (cfmap selected503).map.ValidContract
    (cfring selected503) (cfcontract selected503) := by
  have hs : (contractCtree selected503).isSome = true := by decide +kernel
  cases hc : contractCtree selected503 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected571 : Config := { cf571 with contract := [12, 13, 27] }
def program571 : List Step := [
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 9, .fork, .rotate 5, .join, .rotate 6,
  .join, .rotate 1, .join, .rotate 1, .fork, .rotate 2,
  .join, .rotate 1, .fork, .rotate 3, .fork, .rotate 1,
  .fork, .rotate 1, .fork, .rotate 3, .fork, .fork]
theorem reference571 : evaluate program571 = cfmap selected571 := evaluate_eq _
def table571 : Data 80 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON"
  nodes := "\u0005\u000f\u0001\u0016\u0003\u0010\u000b9\u0007\u000c\t\u0000\nI\r\u0002\u0015" ++
    "\u0019\u0011 \u0013%\u0004:\u0017\u0012\u001f/\u001b0\u001d5\u0014=!&#+$A',)\u001a*E" ++
    "-\u001c\u001eJ163\u00064F7\u0008\u0018>;\"<B?(@OC.8MG\u000e2NKHLD"
  faces := "\u0002\u000b\u0004\u000f\u0000\u0016\u00085\n9\u0006\u000c\u000e\t\u0001I\u0012" ++
    "\u0005\u0014\u0019\u0010 \u0018\u0003\u0011:\u001c+\u001e/\u001a0\"\u0013$=\u0015&(#" ++
    "*A%,.)\u001bE2\u001d4J\u001f683\u0007F<\u0017!>@;'BD?-OH7\rML1GNCK"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered571 : numbered program571 = table571.map := by
  apply table571.eq_of_tables
  decide +kernel
def vertex571 : Fin 80 → Fin 18 := lookup ("BABLBCKJKRKAARALDCDMDECLCMHGHPHIEMENEFFNFOFGGOGPIP" ++
    "IQIJJQJRMLMNNLNOOLOPRQRLQPQLLP")
def representative571 : Fin 18 → Fin 80 := lookupBase 0 ("\u0001\u0000\u0005\u0010\u0015%" ++
    "\u001b\u001a\u001f\u0007\u0006\u0003\u0013#)\u001d3\t")
def graph571 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table571.map vertex571
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph571.Adj := by unfold graph571; infer_instance
def faces571 : ConfigurationFaceGraph.Presentation table571.map graph571 where
  vertex := vertex571
  representative := representative571
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 9) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization571 : Realization (cfmap selected571) table571 0 :=
  reference571 ▸
    ({
      numbering := (index program571).symm
      map_eq := numbered571
      point_eq := by decide +kernel } : Realization (evaluate program571) table571 0)
def ring571 : List (Fin 80) := [5, 0, 11, 6, 53, 31, 26, 43, 37, 21, 16]
def boundary571 : List (Fin 18) := [3, 4, 5, 6, 7, 8, 9, 10, 0, 1, 2]
theorem cpring571 : table571.map.cpring 0 = ring571 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace571 (et : List Color) :
    (cfmap selected571).map.RingTrace (cfring selected571).reverse et ↔
      KempeBoundarySplit.GraphTrace graph571 boundary571.reverse et := by
  rw [cfring, List.reverse_reverse, realization571.forwardRingTrace,
    cpring571, faces571.ringTrace_iff]
  rfl
def darts571 : List (Fin 80) := [48, 47, 79]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration571 : (ctrenum selected571.prog).map realization571.numbering =
    numberedKernelEdges program571 :=
  Realization.map_numbering_of_heq (n := 80) (t := table571) (p := 0)
    {
      numbering := (index program571).symm
      map_eq := numbered571
      point_eq := by decide +kernel } reference571 (kernelEdges_heq program571)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract571 : (cfcontract selected571).map realization571.numbering =
    darts571 := by
  unfold cfcontract
  erw [← listMask_map, enumeration571]
  decide +kernel
theorem contractTrace571 (et : List Color) :
    (cfmap selected571).map.CcRingTrace (cfcontract selected571)
      (cfring selected571).reverse et ↔
      ∃ k : faces571.ContractAssignment darts571,
        et = trace (boundary571.reverse.map k.val) := by
  rw [realization571.ccRingTrace, contract571, cfring, List.reverse_reverse,
    realization571.ring, cpring571, faces571.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid571 : (cfmap selected571).map.ValidContract
    (cfring selected571) (cfcontract selected571) := by
  have hs : (contractCtree selected571).isSome = true := by decide +kernel
  cases hc : contractCtree selected571 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected575 : Config := { cf575 with contract := [12, 13, 28] }
def program575 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 6, .join, .rotate 3,
  .join, .rotate 9, .join, .rotate 9, .fork, .rotate 7,
  .join, .rotate 1, .fork, .rotate 7, .fork, .rotate 5,
  .fork, .fork, .fork, .rotate 2, .fork, .rotate 2,
  .fork]
theorem reference575 : evaluate program575 = cfmap selected575 := evaluate_eq _
def table575 : Data 84 where
  base := 0
  edges := "\u0001\u0000\u0003\u0002\u0005\u0004\u0007\u0006\t\u0008\u000b\n\r\u000c\u000f" ++
    "\u000e\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a\u001d" ++
    "\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSR"
  nodes := "\u0005\u0019\u0001\u000c\u0003\u0006\u000b\u000f\u0007:\t0\u0004J\r\u0008\u0015%" ++
    "\u0011\u0016\u0013\u0000\u0014A\u0017\u0002\u001f9\u001b,\u001d&\u0010+!>#\u0012 /'B" ++
    ")\"\u001eF-(5=163\u001a4N7\u001c\nM;2$E?\u0018*IC@.QGD\u000eSK<8ROHPL"
  faces := "\u0002\u0015\u0004\u0019\u0000\u000c\u0008\u0005\n\u000f\u0006:\u000e\u0003\u0007" ++
    "J\u0012 \u0014%\u0010\u0016\u0018\u0013\u0001A\u001c5\u001e9\u001a,\"&$+\u0011>(" ++
    "\u001f*/!B.\u001d'F2\u000b4=0683\u001bN<\t1M@#\u0017ED)?IH-CQL\r;SP7GRKO"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered575 : numbered program575 = table575.map := by
  apply table575.eq_of_tables
  decide +kernel
def vertex575 : Fin 84 → Fin 19 := lookup ("BCBMBALALSLKAMASDEDNDCCNCMHIHQHGEFEOENFGFPFOGQGPJK" ++
    "JRJIIRIQKSKRNONMOPOMPQPMSMSRQRQMMR")
def representative575 : Fin 19 → Fin 84 := lookupBase 0 ("\u0005\u0000\u0001\u0010\u0011!" ++
    "\u001f\u001a\u001b0\u000b\u0006\u0003\u0013#)\u001d3\t")
def graph575 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table575.map vertex575
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph575.Adj := by unfold graph575; infer_instance
def faces575 : ConfigurationFaceGraph.Presentation table575.map graph575 where
  vertex := vertex575
  representative := representative575
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 9) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization575 : Realization (cfmap selected575) table575 0 :=
  reference575 ▸
    ({
      numbering := (index program575).symm
      map_eq := numbered575
      point_eq := by decide +kernel } : Realization (evaluate program575) table575 0)
def ring575 : List (Fin 84) := [5, 0, 21, 16, 32, 38, 31, 26, 53, 48, 11, 6]
def boundary575 : List (Fin 19) := [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring575 : table575.map.cpring 0 = ring575 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace575 (et : List Color) :
    (cfmap selected575).map.RingTrace (cfring selected575).reverse et ↔
      KempeBoundarySplit.GraphTrace graph575 boundary575.reverse et := by
  rw [cfring, List.reverse_reverse, realization575.forwardRingTrace,
    cpring575, faces575.ringTrace_iff]
  rfl
def darts575 : List (Fin 84) := [44, 57, 81]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration575 : (ctrenum selected575.prog).map realization575.numbering =
    numberedKernelEdges program575 :=
  Realization.map_numbering_of_heq (n := 84) (t := table575) (p := 0)
    {
      numbering := (index program575).symm
      map_eq := numbered575
      point_eq := by decide +kernel } reference575 (kernelEdges_heq program575)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract575 : (cfcontract selected575).map realization575.numbering =
    darts575 := by
  unfold cfcontract
  erw [← listMask_map, enumeration575]
  decide +kernel
theorem contractTrace575 (et : List Color) :
    (cfmap selected575).map.CcRingTrace (cfcontract selected575)
      (cfring selected575).reverse et ↔
      ∃ k : faces575.ContractAssignment darts575,
        et = trace (boundary575.reverse.map k.val) := by
  rw [realization575.ccRingTrace, contract575, cfring, List.reverse_reverse,
    realization575.ring, cpring575, faces575.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid575 : (cfmap selected575).map.ValidContract
    (cfring selected575) (cfcontract selected575) := by
  have hs : (contractCtree selected575).isSome = true := by decide +kernel
  cases hc : contractCtree selected575 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.TriangleChainDInputs
