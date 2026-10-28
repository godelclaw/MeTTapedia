import MettapediaFourColor.ConfigurationContract
import MettapediaFourColor.ExecutableContract
import MettapediaFourColor.BoundaryTriangleContractRepair
import FourColor.Configurations

/-!
# Native prescribed-degree family on the R049 embedded core

The flat tables retain one ASCII byte per entry. Every complete
permutation table is checked against its native reference
construction. The selected contraction comes from the retained upper
member; it may differ from the lower member's published reducer. No new
colouring table or independent lower-member repair is supplied here.

The reference mathematics is due to Robertson, Sanders, Seymour and
Thomas, Gonthier and Werner, and Chris Emery.
-/

namespace FourColor.R049DegreeInputs

open ExecutableConfiguration ConfigurationTable

set_option maxRecDepth 32768


def selected049 : Config := { cf049 with contract := [28] }
def program049 : List Step := [
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 3,
  .join, .rotate 9, .fork, .rotate 3, .join, .rotate 8,
  .fork, .rotate 4, .join, .rotate 6, .join, .rotate 1,
  .fork, .rotate 2, .join, .rotate 1, .fork, .rotate 5,
  .fork, .rotate 4, .fork, .rotate 3, .fork, .fork]
theorem reference049 : evaluate program049 = cfmap selected049 := evaluate_eq _
def table049 : Data 80 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^"
  nodes :=
    "\u0015I\u0011\u001c\u0013\u0016\u001b\u001f\u0017&\u0019 \u0014M\u001d\u0018" ++
    "%)!0#*\u001aY'\"/3+:-?$R1,9C5D7\u0010.U;@=4>NA68QEJG\u0012HVK\u001eBZOF2_S<L" ++
    "]W(P^[X\\T"
  faces :=
    "\u00129\u0014I\u0010\u001c\u0018\u0015\u001a\u001f\u0016&\u001e\u0013\u0017M" ++
    "\"\u001b$) 0(\u0019!Y,%.3*:2#+R6?8C4D<->U/@B=5NF7HQ\u0011JLG\u001dVPAEZT1;_X" ++
    "K']\\OW^S["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered049 : numbered program049 = table049.map := by
  apply table049.eq_of_tables
  decide +kernel
def vertex049 : Fin 80 → Fin 18 := lookup
  ("KAKMKJIJINIHJMJNGHGOGFHNHOEFEREDFOFRBCBQBADRDPDCCPCQAQALAMMLMNQPQLRORPNLNOLP" ++
  "LOOP")
def representative049 : Fin 18 → Fin 80 := lookupBase 16
  ("\u001145/*% \u001b\u0016\u0015\u0010G\u0013\u0019#=7-")
def graph049 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table049.map vertex049
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph049.Adj := by unfold graph049; infer_instance
def faces049 : ConfigurationFaceGraph.Presentation table049.map graph049 where
  vertex := vertex049
  representative := representative049
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization049 : Realization (cfmap selected049) table049 0 :=
  reference049 ▸
    ({
      numbering := (index program049).symm
      map_eq := numbered049
      point_eq := by decide +kernel } : Realization (evaluate program049) table049 0)
def ring049 : List (Fin 80) := [5, 0, 41, 36, 47, 31, 26, 21, 16, 11, 6]
def boundary049 : List (Fin 18) := [8, 7, 6, 5, 4, 3, 2, 1, 0, 10, 9]
theorem cpring049 : table049.map.cpring 0 = ring049 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace049 (et : List Color) :
    (cfmap selected049).map.RingTrace (cfring selected049).reverse et ↔
      KempeBoundarySplit.GraphTrace graph049 boundary049.reverse et := by
  rw [cfring, List.reverse_reverse, realization049.forwardRingTrace,
    cpring049, faces049.ringTrace_iff]
  rfl
def darts049 : List (Fin 80) := [77]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration049 : (ctrenum selected049.prog).map realization049.numbering =
    numberedKernelEdges program049 :=
  Realization.map_numbering_of_heq (n := 80) (t := table049) (p := 0)
    {
      numbering := (index program049).symm
      map_eq := numbered049
      point_eq := by decide +kernel } reference049 (kernelEdges_heq program049)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract049 : (cfcontract selected049).map realization049.numbering =
    darts049 := by
  unfold cfcontract
  erw [← listMask_map, enumeration049]
  decide +kernel
theorem contractTrace049 (et : List Color) :
    (cfmap selected049).map.CcRingTrace (cfcontract selected049)
      (cfring selected049).reverse et ↔
      ∃ k : faces049.ContractAssignment darts049,
        et = trace (boundary049.reverse.map k.val) := by
  rw [realization049.ccRingTrace, contract049, cfring, List.reverse_reverse,
    realization049.ring, cpring049, faces049.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid049 : (cfmap selected049).map.ValidContract
    (cfring selected049) (cfcontract selected049) := by
  have hs : (contractCtree selected049).isSome = true := by decide +kernel
  cases hc : contractCtree selected049 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected050 : Config := { cf050 with contract := [28] }
def program050 : List Step := [
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 2, .join, .rotate 9, .fork, .rotate 7,
  .join, .rotate 1, .fork, .rotate 6, .join, .rotate 1,
  .fork, .rotate 6, .join, .rotate 6, .fork, .rotate 2,
  .fork, .rotate 2, .fork, .rotate 2, .fork, .rotate 1,
  .fork]
theorem reference050 : evaluate program050 = cfmap selected050 := evaluate_eq _
def table050 : Data 80 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^"
  nodes :=
    "\u0015\u001f\u0011D\u0013:\u001b+\u0017\u001c\u0019\u0010\u001aJ\u001d\u0012" ++
    "%9!,#&\u0016/'V)\u0018$U-(5C163 4R7\"?I;@=0>QA2\u0014MENG<\u001eYKFH]OB8_S.*" ++
    "ZWLX^[P\\T"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010D\u0018&\u001a+\u0016\u001c\u001e\u0019\u0011J" ++
    "\"5$9 ,(%*/\u0017V.#'U2?4C0683!R<\u0015>I:@B=1QF\u0013HM;NL\u001dEYPGA]T7-_X" ++
    ")KZ\\WO^S["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered050 : numbered program050 = table050.map := by
  apply table050.eq_of_tables
  decide +kernel
def vertex050 : Fin 80 → Fin 18 := lookup
  ("KJKMKAIHINIJJNJMFEFRFGHGHOHNGRGODCDPDEEPERBABQBCCQCPAMALAQMNMLQLQPRPRONONLLO" ++
  "LPPO")
def representative050 : Fin 18 → Fin 80 := lookupBase 16
  ("\u0015:10! %\u0017\u0016\u0011\u0010G\u0013\u0019)3=#")
def graph050 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table050.map vertex050
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph050.Adj := by unfold graph050; infer_instance
def faces050 : ConfigurationFaceGraph.Presentation table050.map graph050 where
  vertex := vertex050
  representative := representative050
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization050 : Realization (cfmap selected050) table050 0 :=
  reference050 ▸
    ({
      numbering := (index program050).symm
      map_eq := numbered050
      point_eq := by decide +kernel } : Realization (evaluate program050) table050 0)
def ring050 : List (Fin 80) := [5, 0, 11, 6, 22, 21, 16, 37, 32, 47, 42]
def boundary050 : List (Fin 18) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]
theorem cpring050 : table050.map.cpring 0 = ring050 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace050 (et : List Color) :
    (cfmap selected050).map.RingTrace (cfring selected050).reverse et ↔
      KempeBoundarySplit.GraphTrace graph050 boundary050.reverse et := by
  rw [cfring, List.reverse_reverse, realization050.forwardRingTrace,
    cpring050, faces050.ringTrace_iff]
  rfl
def darts050 : List (Fin 80) := [74]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration050 : (ctrenum selected050.prog).map realization050.numbering =
    numberedKernelEdges program050 :=
  Realization.map_numbering_of_heq (n := 80) (t := table050) (p := 0)
    {
      numbering := (index program050).symm
      map_eq := numbered050
      point_eq := by decide +kernel } reference050 (kernelEdges_heq program050)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract050 : (cfcontract selected050).map realization050.numbering =
    darts050 := by
  unfold cfcontract
  erw [← listMask_map, enumeration050]
  decide +kernel
theorem contractTrace050 (et : List Color) :
    (cfmap selected050).map.CcRingTrace (cfcontract selected050)
      (cfring selected050).reverse et ↔
      ∃ k : faces050.ContractAssignment darts050,
        et = trace (boundary050.reverse.map k.val) := by
  rw [realization050.ccRingTrace, contract050, cfring, List.reverse_reverse,
    realization050.ring, cpring050, faces050.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid050 : (cfmap selected050).map.ValidContract
    (cfring selected050) (cfcontract selected050) := by
  have hs : (contractCtree selected050).isSome = true := by decide +kernel
  cases hc : contractCtree selected050 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected125 : Config := { cf125 with contract := [27] }
def program125 : List Step := [
  .join, .rotate 3, .join, .rotate 10, .join, .rotate 10,
  .fork, .rotate 8, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 7, .join, .rotate 1, .fork, .rotate 7,
  .fork, .rotate 5, .fork, .rotate 5, .join, .rotate 5,
  .fork, .rotate 2, .fork, .fork, .rotate 2, .fork]
theorem reference125 : evaluate program125 = cfmap selected125 := evaluate_eq _
def table125 : Data 80 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^"
  nodes :=
    "\u0015/\u0011\"\u0013\u001c\u001b!\u0017@\u00196\u0016%\u001dZ\u001f\u0018" ++
    "\u0014G#\u001e+M',)\u0010*D-\u00125?1H3&;C7<90:N=2\u001a]A8.UE$4QIRK(>VOJLYS" ++
    "FP_WT ^[B\\X"
  faces :=
    "\u0012+\u0014/\u0010\"\u0018\u001c\u001a!\u0016@\u001e\u0015 %\u0017Z$\u0013" ++
    "\u001dG(5*M&,.)\u0011D2;4?0H8\u001b:C6<>91NB\u00197]F-#UJ3LQ'RP=IVTKEYXOS_\\" ++
    "\u001fA^W["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered125 : numbered program125 = table125.map := by
  apply table125.eq_of_tables
  decide +kernel
def vertex125 : Fin 80 → Fin 18 := lookup
  ("JIJMJKBABQBCAKALAQKMKLHGHNHIINIMFEFRFGDCDPDEEPERCQCPMNMLGRGOGNRPRONONLOPOLQL" ++
  "QPPL")
def representative125 : Fin 18 → Fin 80 := lookupBase 16
  ("\u0017\u0016\u001b610'&\u0011\u0010\u0015\u001f\u0013)K9\u00193")
def graph125 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table125.map vertex125
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph125.Adj := by unfold graph125; infer_instance
def faces125 : ConfigurationFaceGraph.Presentation table125.map graph125 where
  vertex := vertex125
  representative := representative125
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization125 : Realization (cfmap selected125) table125 0 :=
  reference125 ▸
    ({
      numbering := (index program125).symm
      map_eq := numbered125
      point_eq := by decide +kernel } : Realization (evaluate program125) table125 0)
def ring125 : List (Fin 80) := [5, 0, 27, 22, 37, 32, 43, 38, 11, 6, 12]
def boundary125 : List (Fin 18) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
theorem cpring125 : table125.map.cpring 0 = ring125 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace125 (et : List Color) :
    (cfmap selected125).map.RingTrace (cfring selected125).reverse et ↔
      KempeBoundarySplit.GraphTrace graph125 boundary125.reverse et := by
  rw [cfring, List.reverse_reverse, realization125.forwardRingTrace,
    cpring125, faces125.ringTrace_iff]
  rfl
def darts125 : List (Fin 80) := [73]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration125 : (ctrenum selected125.prog).map realization125.numbering =
    numberedKernelEdges program125 :=
  Realization.map_numbering_of_heq (n := 80) (t := table125) (p := 0)
    {
      numbering := (index program125).symm
      map_eq := numbered125
      point_eq := by decide +kernel } reference125 (kernelEdges_heq program125)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract125 : (cfcontract selected125).map realization125.numbering =
    darts125 := by
  unfold cfcontract
  erw [← listMask_map, enumeration125]
  decide +kernel
theorem contractTrace125 (et : List Color) :
    (cfmap selected125).map.CcRingTrace (cfcontract selected125)
      (cfring selected125).reverse et ↔
      ∃ k : faces125.ContractAssignment darts125,
        et = trace (boundary125.reverse.map k.val) := by
  rw [realization125.ccRingTrace, contract125, cfring, List.reverse_reverse,
    realization125.ring, cpring125, faces125.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid125 : (cfmap selected125).map.ValidContract
    (cfring selected125) (cfcontract selected125) := by
  have hs : (contractCtree selected125).isSome = true := by decide +kernel
  cases hc : contractCtree selected125 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected137 : Config := { cf137 with contract := [29] }
def program137 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 1,
  .fork, .rotate 7, .join, .rotate 1, .fork, .rotate 6,
  .join, .rotate 1, .fork, .rotate 6, .join, .rotate 6,
  .fork, .rotate 2, .fork, .rotate 2, .fork, .rotate 2,
  .fork, .rotate 1, .fork]
theorem reference137 : evaluate program137 = cfmap selected137 := evaluate_eq _
def table137 : Data 84 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cb"
  nodes :=
    "\u0015\u001f\u0011H\u0013>\u001b)\u0017\u001c\u0019\u0010\u001aN\u001d\u0012" ++
    "%3!&#\u0016$Z'\u0018/=+0- .Y1\"9G5:7*8V;,CM?DA4BUE6\u0014QIRK@\u001e]OJLaSF<" ++
    "cW2(^[P\\b_T`X"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010H\u0018%\u001a)\u0016\u001c\u001e\u0019\u0011N" ++
    "\"/$3 &(#\u0017Z,9.=*02-!Y6C8G4:<7+V@\u0015BM>DFA5UJ\u0013LQ?RP\u001dI]TKEaX" ++
    ";1c\\'O^`[SbW_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered137 : numbered program137 = table137.map := by
  apply table137.eq_of_tables
  decide +kernel
def vertex137 : Fin 84 → Fin 19 := lookup
  ("LKLNLAJIJOJKKOKNHGHPHIIPIOFEFSFGGSGPDCDQDEEQESBABRBCCRCQANAMARNONMRMRQSQSPOP" ++
  "OMMPMQQP")
def representative137 : Fin 19 → Fin 84 := lookupBase 16
  ("\u0015>54+*! \u0017\u0016\u0011\u0010K\u0013\u0019#7A-")
def graph137 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table137.map vertex137
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph137.Adj := by unfold graph137; infer_instance
def faces137 : ConfigurationFaceGraph.Presentation table137.map graph137 where
  vertex := vertex137
  representative := representative137
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization137 : Realization (cfmap selected137) table137 0 :=
  reference137 ▸
    ({
      numbering := (index program137).symm
      map_eq := numbered137
      point_eq := by decide +kernel } : Realization (evaluate program137) table137 0)
def ring137 : List (Fin 84) := [5, 0, 11, 6, 21, 16, 31, 26, 41, 36, 51, 46]
def boundary137 : List (Fin 19) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]
theorem cpring137 : table137.map.cpring 0 = ring137 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace137 (et : List Color) :
    (cfmap selected137).map.RingTrace (cfring selected137).reverse et ↔
      KempeBoundarySplit.GraphTrace graph137 boundary137.reverse et := by
  rw [cfring, List.reverse_reverse, realization137.forwardRingTrace,
    cpring137, faces137.ringTrace_iff]
  rfl
def darts137 : List (Fin 84) := [78]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration137 : (ctrenum selected137.prog).map realization137.numbering =
    numberedKernelEdges program137 :=
  Realization.map_numbering_of_heq (n := 84) (t := table137) (p := 0)
    {
      numbering := (index program137).symm
      map_eq := numbered137
      point_eq := by decide +kernel } reference137 (kernelEdges_heq program137)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract137 : (cfcontract selected137).map realization137.numbering =
    darts137 := by
  unfold cfcontract
  erw [← listMask_map, enumeration137]
  decide +kernel
theorem contractTrace137 (et : List Color) :
    (cfmap selected137).map.CcRingTrace (cfcontract selected137)
      (cfring selected137).reverse et ↔
      ∃ k : faces137.ContractAssignment darts137,
        et = trace (boundary137.reverse.map k.val) := by
  rw [realization137.ccRingTrace, contract137, cfring, List.reverse_reverse,
    realization137.ring, cpring137, faces137.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid137 : (cfmap selected137).map.ValidContract
    (cfring selected137) (cfcontract selected137) := by
  have hs : (contractCtree selected137).isSome = true := by decide +kernel
  cases hc : contractCtree selected137 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected338 : Config := { cf338 with contract := [18] }
def program338 : List Step := [
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 5, .join, .rotate 3,
  .join, .rotate 8, .join, .rotate 8, .fork, .rotate 7,
  .join, .rotate 7, .fork, .rotate 5, .fork, .fork,
  .rotate 2, .fork, .rotate 2, .fork, .rotate 1, .fork]
theorem reference338 : evaluate program338 = cfmap selected338 := evaluate_eq _
def table338 : Data 80 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^"
  nodes :=
    "\u0015)\u0011\u001c\u0013\u0016\u001b\u001f\u0017F\u0019@\u0014R\u001d\u0018" ++
    "%5!&#\u0010$M'\u0012/E+<-6 ;1J3\"0?7N92.Y=8*IAVC,\u001aUGB4QK(:]OL\u001e_SHD" ++
    "ZW>X^[P\\T"
  faces :=
    "\u0012%\u0014)\u0010\u001c\u0018\u0015\u001a\u001f\u0016F\u001e\u0013\u0017R" ++
    "\"0$5 &(#\u0011M,@.E*<264;!J8/:?1N>-7YB\u001bDI+VH\u0019AUL3'QP9K]T\u001dG_X" ++
    "C=Z\\WO^S["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered338 : numbered program338 = table338.map := by
  apply table338.eq_of_tables
  decide +kernel
def vertex338 : Fin 80 → Fin 18 := lookup
  ("KJKLKABABQBCALAQIHIMIJJMJLEDEREFHGHNHMGFGOGNFRFODCDPDRCQCPMNMLNONLQLQPRPROOP" ++
  "OLLP")
def representative338 : Fin 18 → Fin 80 := lookupBase 16
  ("\u0015\u0016\u001b+*/1! \u0011\u0010\u0013#39C\u0019-")
def graph338 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table338.map vertex338
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph338.Adj := by unfold graph338; infer_instance
def faces338 : ConfigurationFaceGraph.Presentation table338.map graph338 where
  vertex := vertex338
  representative := representative338
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization338 : Realization (cfmap selected338) table338 0 :=
  reference338 ▸
    ({
      numbering := (index program338).symm
      map_eq := numbered338
      point_eq := by decide +kernel } : Realization (evaluate program338) table338 0)
def ring338 : List (Fin 80) := [5, 0, 21, 16, 32, 38, 31, 26, 48, 11, 6]
def boundary338 : List (Fin 18) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]
theorem cpring338 : table338.map.cpring 0 = ring338 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace338 (et : List Color) :
    (cfmap selected338).map.RingTrace (cfring selected338).reverse et ↔
      KempeBoundarySplit.GraphTrace graph338 boundary338.reverse et := by
  rw [cfring, List.reverse_reverse, realization338.forwardRingTrace,
    cpring338, faces338.ringTrace_iff]
  rfl
def darts338 : List (Fin 80) := [62]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration338 : (ctrenum selected338.prog).map realization338.numbering =
    numberedKernelEdges program338 :=
  Realization.map_numbering_of_heq (n := 80) (t := table338) (p := 0)
    {
      numbering := (index program338).symm
      map_eq := numbered338
      point_eq := by decide +kernel } reference338 (kernelEdges_heq program338)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract338 : (cfcontract selected338).map realization338.numbering =
    darts338 := by
  unfold cfcontract
  erw [← listMask_map, enumeration338]
  decide +kernel
theorem contractTrace338 (et : List Color) :
    (cfmap selected338).map.CcRingTrace (cfcontract selected338)
      (cfring selected338).reverse et ↔
      ∃ k : faces338.ContractAssignment darts338,
        et = trace (boundary338.reverse.map k.val) := by
  rw [realization338.ccRingTrace, contract338, cfring, List.reverse_reverse,
    realization338.ring, cpring338, faces338.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid338 : (cfmap selected338).map.ValidContract
    (cfring selected338) (cfcontract selected338) := by
  have hs : (contractCtree selected338).isSome = true := by decide +kernel
  cases hc : contractCtree selected338 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected359 : Config := { cf359 with contract := [19] }
def program359 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 1,
  .fork, .rotate 6, .join, .rotate 2, .join, .rotate 8,
  .fork, .rotate 7, .join, .rotate 7, .fork, .rotate 5,
  .fork, .rotate 2, .fork, .rotate 2, .fork, .rotate 2,
  .fork, .fork]
theorem reference359 : evaluate program359 = cfmap selected359 := evaluate_eq _
def table359 : Data 84 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cb"
  nodes :=
    "\u0015)\u0011\u001c\u0013\u0016\u001b\u001f\u0017J\u0019D\u0014R\u001d\u0018" ++
    "%3!&#\u0010$Q'\u0012/?+0- .N1\"9I5@7:*C;Z=,8YA<4MEVG6\u001aUKF2]O(\u001ecSLH" ++
    "^WB>a[PXb_\\`T"
  faces :=
    "\u0012%\u0014)\u0010\u001c\u0018\u0015\u001a\u001f\u0016J\u001e\u0013\u0017R" ++
    "\"/$3 &(#\u0011Q,:.?*02-!N6D8I4@<9>C+ZB7;YF\u001bHM5VL\u0019EUP1']T\u001dKcX" ++
    "GA^\\=Oa`W[bS_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered359 : numbered program359 = table359.map := by
  apply table359.eq_of_tables
  decide +kernel
def vertex359 : Fin 84 → Fin 19 := lookup
  ("LKLMLABABRBCAMARJIJNJKKNKMHGHOHIIOINEDESEFGFGPGOFSFPDCDQDSCRCQNONMRMRQSQSPOP" ++
  "OMPQPMMQ")
def representative359 : Fin 19 → Fin 84 := lookupBase 16
  ("\u0015\u0016\u001b549+*! \u0011\u0010\u0013#-=G\u00197")
def graph359 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table359.map vertex359
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph359.Adj := by unfold graph359; infer_instance
def faces359 : ConfigurationFaceGraph.Presentation table359.map graph359 where
  vertex := vertex359
  representative := representative359
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization359 : Realization (cfmap selected359) table359 0 :=
  reference359 ▸
    ({
      numbering := (index program359).symm
      map_eq := numbered359
      point_eq := by decide +kernel } : Realization (evaluate program359) table359 0)
def ring359 : List (Fin 84) := [5, 0, 21, 16, 31, 26, 42, 41, 36, 52, 11, 6]
def boundary359 : List (Fin 19) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]
theorem cpring359 : table359.map.cpring 0 = ring359 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace359 (et : List Color) :
    (cfmap selected359).map.RingTrace (cfring selected359).reverse et ↔
      KempeBoundarySplit.GraphTrace graph359 boundary359.reverse et := by
  rw [cfring, List.reverse_reverse, realization359.forwardRingTrace,
    cpring359, faces359.ringTrace_iff]
  rfl
def darts359 : List (Fin 84) := [74]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration359 : (ctrenum selected359.prog).map realization359.numbering =
    numberedKernelEdges program359 :=
  Realization.map_numbering_of_heq (n := 84) (t := table359) (p := 0)
    {
      numbering := (index program359).symm
      map_eq := numbered359
      point_eq := by decide +kernel } reference359 (kernelEdges_heq program359)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract359 : (cfcontract selected359).map realization359.numbering =
    darts359 := by
  unfold cfcontract
  erw [← listMask_map, enumeration359]
  decide +kernel
theorem contractTrace359 (et : List Color) :
    (cfmap selected359).map.CcRingTrace (cfcontract selected359)
      (cfring selected359).reverse et ↔
      ∃ k : faces359.ContractAssignment darts359,
        et = trace (boundary359.reverse.map k.val) := by
  rw [realization359.ccRingTrace, contract359, cfring, List.reverse_reverse,
    realization359.ring, cpring359, faces359.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid359 : (cfmap selected359).map.ValidContract
    (cfring selected359) (cfcontract selected359) := by
  have hs : (contractCtree selected359).isSome = true := by decide +kernel
  cases hc : contractCtree selected359 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected403 : Config := { cf403 with contract := [26] }
def program403 : List Step := [
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 9, .fork, .rotate 4, .join, .rotate 2,
  .join, .rotate 8, .fork, .rotate 2, .fork, .rotate 4,
  .join, .rotate 6, .fork, .rotate 2, .join, .rotate 5,
  .fork, .rotate 2, .fork, .fork, .rotate 2, .fork]
theorem reference403 : evaluate program403 = cfmap selected403 := evaluate_eq _
def table403 : Data 80 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^"
  nodes :=
    "\u0015\u001f\u0011&\u0013 \u001b=\u0017\u001c\u0019\u0010\u001a]\u001d\u0012" ++
    "%)!>#C\u0014D'\"/M+6-0591:3\u0016.U724Z;\u0018$G?HA*(NE@BQIRK,FVOJLYS8P_WT<^" ++
    "[\u001e\\X"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010&\u00185\u001a=\u0016\u001c\u001e\u0019\u0011]" ++
    "\"\u0015$) >(\u0013!D,C.M*62/490:8-1U<3\u0017Z@#BG%HF'?NJALQ+RPEIVTK7YXOS_\\" ++
    ";\u001d^W["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered403 : numbered program403 = table403.map := by
  apply table403.eq_of_tables
  decide +kernel
def vertex403 : Fin 80 → Fin 18 := lookup
  ("KAKLKJBCBQBAAQALIJIMIHJLJMFGFRFEDEDPDCEREPCPCQHMHNHGMLMNGNGOGRNLNORORPOLOPQP" ++
  "QLLP")
def representative403 : Fin 18 → Fin 80 := lookupBase 16
  ("\u0011\u0016\u00170/*+% \u0015\u0010\u0013#AK3\u0019-")
def graph403 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table403.map vertex403
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph403.Adj := by unfold graph403; infer_instance
def faces403 : ConfigurationFaceGraph.Presentation table403.map graph403 where
  vertex := vertex403
  representative := representative403
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization403 : Realization (cfmap selected403) table403 0 :=
  reference403 ▸
    ({
      numbering := (index program403).symm
      map_eq := numbered403
      point_eq := by decide +kernel } : Realization (evaluate program403) table403 0)
def ring403 : List (Fin 80) := [5, 0, 11, 6, 37, 32, 31, 26, 51, 21, 16]
def boundary403 : List (Fin 18) := [8, 7, 6, 5, 4, 3, 2, 1, 0, 10, 9]
theorem cpring403 : table403.map.cpring 0 = ring403 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace403 (et : List Color) :
    (cfmap selected403).map.RingTrace (cfring selected403).reverse et ↔
      KempeBoundarySplit.GraphTrace graph403 boundary403.reverse et := by
  rw [cfring, List.reverse_reverse, realization403.forwardRingTrace,
    cpring403, faces403.ringTrace_iff]
  rfl
def darts403 : List (Fin 80) := [70]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration403 : (ctrenum selected403.prog).map realization403.numbering =
    numberedKernelEdges program403 :=
  Realization.map_numbering_of_heq (n := 80) (t := table403) (p := 0)
    {
      numbering := (index program403).symm
      map_eq := numbered403
      point_eq := by decide +kernel } reference403 (kernelEdges_heq program403)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract403 : (cfcontract selected403).map realization403.numbering =
    darts403 := by
  unfold cfcontract
  erw [← listMask_map, enumeration403]
  decide +kernel
theorem contractTrace403 (et : List Color) :
    (cfmap selected403).map.CcRingTrace (cfcontract selected403)
      (cfring selected403).reverse et ↔
      ∃ k : faces403.ContractAssignment darts403,
        et = trace (boundary403.reverse.map k.val) := by
  rw [realization403.ccRingTrace, contract403, cfring, List.reverse_reverse,
    realization403.ring, cpring403, faces403.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid403 : (cfmap selected403).map.ValidContract
    (cfring selected403) (cfcontract selected403) := by
  have hs : (contractCtree selected403).isSome = true := by decide +kernel
  cases hc : contractCtree selected403 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected412 : Config := { cf412 with contract := [28] }
def program412 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 10, .fork, .rotate 3, .join, .rotate 9,
  .fork, .rotate 3, .join, .rotate 2, .join, .rotate 8,
  .fork, .rotate 2, .fork, .rotate 3, .fork, .rotate 2,
  .join, .rotate 1, .fork, .rotate 4, .fork, .rotate 1,
  .fork, .rotate 2, .fork]
theorem reference412 : evaluate program412 = cfmap selected412 := evaluate_eq _
def table412 : Data 84 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cb"
  nodes :=
    "\u0015\u001f\u0011&\u0013 \u001bG\u0017\u001c\u0019\u0010\u001aa\u001d\u0012" ++
    "%)!0#*\u0014H'\"/3+L-4$K1,9Q5@7:?C;D=\u00168UA<>^E\u0018(VI2.YMRO6P]SBJZWNXc" ++
    "[TFb_\u001e`\\"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010&\u0018?\u001aG\u0016\u001c\u001e\u0019\u0011a" ++
    "\"\u0015$) 0(\u0013!H,%.3*L2#+K6/8Q4@<9>C:DB7;UF=\u0017^J'1VN-PY5RTOA]XIMZ\\" ++
    "WSc`E\u001db[_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered412 : numbered program412 = table412.map := by
  apply table412.eq_of_tables
  decide +kernel
def vertex412 : Fin 84 → Fin 19 := lookup
  ("LALMLKBCBRBAARAMJKJNJIKMKNHIHOHGINIOFGFSFEDEDQDCESEQCQCRNMNOGOGPGSSPSQOMOPPM" ++
  "PQRQRMMQ")
def representative412 : Fin 19 → Fin 84 := lookupBase 16
  ("\u0011\u0016\u0017:94/*% \u0015\u0010\u0013#-O=\u00197")
def graph412 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table412.map vertex412
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph412.Adj := by unfold graph412; infer_instance
def faces412 : ConfigurationFaceGraph.Presentation table412.map graph412 where
  vertex := vertex412
  representative := representative412
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization412 : Realization (cfmap selected412) table412 0 :=
  reference412 ▸
    ({
      numbering := (index program412).symm
      map_eq := numbered412
      point_eq := by decide +kernel } : Realization (evaluate program412) table412 0)
def ring412 : List (Fin 84) := [5, 0, 11, 6, 47, 42, 41, 36, 31, 26, 21, 16]
def boundary412 : List (Fin 19) := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 10]
theorem cpring412 : table412.map.cpring 0 = ring412 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace412 (et : List Color) :
    (cfmap selected412).map.RingTrace (cfring selected412).reverse et ↔
      KempeBoundarySplit.GraphTrace graph412 boundary412.reverse et := by
  rw [cfring, List.reverse_reverse, realization412.forwardRingTrace,
    cpring412, faces412.ringTrace_iff]
  rfl
def darts412 : List (Fin 84) := [74]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration412 : (ctrenum selected412.prog).map realization412.numbering =
    numberedKernelEdges program412 :=
  Realization.map_numbering_of_heq (n := 84) (t := table412) (p := 0)
    {
      numbering := (index program412).symm
      map_eq := numbered412
      point_eq := by decide +kernel } reference412 (kernelEdges_heq program412)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract412 : (cfcontract selected412).map realization412.numbering =
    darts412 := by
  unfold cfcontract
  erw [← listMask_map, enumeration412]
  decide +kernel
theorem contractTrace412 (et : List Color) :
    (cfmap selected412).map.CcRingTrace (cfcontract selected412)
      (cfring selected412).reverse et ↔
      ∃ k : faces412.ContractAssignment darts412,
        et = trace (boundary412.reverse.map k.val) := by
  rw [realization412.ccRingTrace, contract412, cfring, List.reverse_reverse,
    realization412.ring, cpring412, faces412.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid412 : (cfmap selected412).map.ValidContract
    (cfring selected412) (cfcontract selected412) := by
  have hs : (contractCtree selected412).isSome = true := by decide +kernel
  cases hc : contractCtree selected412 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.R049DegreeInputs
