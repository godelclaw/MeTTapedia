import MettapediaFourColor.ConfigurationContract
import MettapediaFourColor.ExecutableContract
import MettapediaFourColor.BoundaryTriangleContractRepair
import FourColor.Configurations

/-!
# Native prescribed-degree family on the R104 embedded core

The flat tables retain one ASCII byte per entry. Every complete
permutation table is checked against its native reference
construction. The selected contraction comes from the retained upper
member; it may differ from the lower member's published reducer. No new
colouring table or independent lower-member repair is supplied here.

The reference mathematics is due to Robertson, Sanders, Seymour and
Thomas, Gonthier and Werner, and Chris Emery.
-/

namespace FourColor.R104DegreeInputs

open ExecutableConfiguration ConfigurationTable

set_option maxRecDepth 32768


def selected155 : Config := { cf155 with contract := [18, 19, 32] }
def program155 : List Step := [
  .join, .rotate 4, .join, .rotate 11, .join, .rotate 11,
  .join, .rotate 11, .fork, .rotate 9, .join, .rotate 1,
  .fork, .rotate 8, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 8, .fork, .rotate 5, .fork, .rotate 1,
  .fork, .rotate 4, .join, .rotate 5, .fork, .fork,
  .rotate 1, .fork, .rotate 1, .fork]
theorem reference155 : evaluate program155 = cfmap selected155 := evaluate_eq _
def table155 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u00155\u0011(\u0013\"\u001b!\u0017F\u0019@\u0016'\u001d\\\u001f\u0018\u001c" ++
    "+#Q%\u001e\u0014M)$1?-2/\u00100J3\u0012;W7<9,:g=.EIARC6\u001aXGB4NK*LiO&D[Sc" ++
    "U8H_YT `]Z^daVbhe>fP"
  faces :=
    "\u00121\u00145\u0010(\u0018\u001c\u001a!\u0016F\u001e\" '\u0017\\$\u0015&+" ++
    "\u001dQ*\u0013#M.;0?,24/\u0011J8E:W6<>9-gB\u001bDI@RH\u0019AXL3)NPK%iTCV[7cZ" ++
    "GS_^\u001fY`b]Udfa=hOe"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered155 : numbered program155 = table155.map := by
  apply table155.eq_of_tables
  decide +kernel
def vertex155 : Fin 90 → Fin 20 := lookup
  ("JIJSJKBABRBCALAMARLKLNLMKSKNHGHOHIIOISFEFPFGGPGODCDTDECRCTSOSNNONMETEQEPTRTQ" ++
  "RMRQQMQPPMPOOM")
def representative155 : Fin 20 → Fin 90 := lookupBase 16
  ("\u0017\u0016\u001b@76-,\u0011\u0010\u0015\u001d\u001f%/9U\u0019\u0013C")
def graph155 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table155.map vertex155
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph155.Adj := by unfold graph155; infer_instance
def faces155 : ConfigurationFaceGraph.Presentation table155.map graph155 where
  vertex := vertex155
  representative := representative155
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization155 : Realization (cfmap selected155) table155 0 :=
  reference155 ▸
    ({
      numbering := (index program155).symm
      map_eq := numbered155
      point_eq := by decide +kernel } : Realization (evaluate program155) table155 0)
def ring155 : List (Fin 90) := [5, 0, 33, 28, 43, 38, 53, 48, 11, 6, 12, 18]
def boundary155 : List (Fin 20) := [11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
theorem cpring155 : table155.map.cpring 0 = ring155 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace155 (et : List Color) :
    (cfmap selected155).map.RingTrace (cfring selected155).reverse et ↔
      KempeBoundarySplit.GraphTrace graph155 boundary155.reverse et := by
  rw [cfring, List.reverse_reverse, realization155.forwardRingTrace,
    cpring155, faces155.ringTrace_iff]
  rfl
def darts155 : List (Fin 90) := [44, 71, 84]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration155 : (ctrenum selected155.prog).map realization155.numbering =
    numberedKernelEdges program155 :=
  Realization.map_numbering_of_heq (n := 90) (t := table155) (p := 0)
    {
      numbering := (index program155).symm
      map_eq := numbered155
      point_eq := by decide +kernel } reference155 (kernelEdges_heq program155)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract155 : (cfcontract selected155).map realization155.numbering =
    darts155 := by
  unfold cfcontract
  erw [← listMask_map, enumeration155]
  decide +kernel
theorem contractTrace155 (et : List Color) :
    (cfmap selected155).map.CcRingTrace (cfcontract selected155)
      (cfring selected155).reverse et ↔
      ∃ k : faces155.ContractAssignment darts155,
        et = trace (boundary155.reverse.map k.val) := by
  rw [realization155.ccRingTrace, contract155, cfring, List.reverse_reverse,
    realization155.ring, cpring155, faces155.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid155 : (cfmap selected155).map.ValidContract
    (cfring selected155) (cfcontract selected155) := by
  have hs : (contractCtree selected155).isSome = true := by decide +kernel
  cases hc : contractCtree selected155 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected156 : Config := { cf156 with contract := [14, 28, 32] }
def program156 : List Step := [
  .join, .rotate 4, .join, .rotate 11, .join, .rotate 11,
  .join, .rotate 11, .fork, .rotate 9, .join, .rotate 1,
  .fork, .rotate 6, .join, .rotate 3, .join, .rotate 9,
  .join, .rotate 9, .fork, .rotate 8, .fork, .rotate 5,
  .fork, .rotate 1, .fork, .rotate 3, .fork, .fork,
  .rotate 1, .fork, .rotate 1, .fork]
theorem reference156 : evaluate program156 = cfmap selected156 := evaluate_eq _
def table156 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u00155\u0011(\u0013\"\u001b!\u0017L\u00196\u0016'\u001d\\\u001f\u0018\u001c" ++
    "+#W%\u001e\u0014S)$1A-2/\u00100P3\u0012;O7H9B,G=g?.<KCcE>:[ID\u001aXM84TQ*Ri" ++
    "U&N_YJ `]Z^daFbhe@fV"
  faces :=
    "\u00121\u00145\u0010(\u0018\u001c\u001a!\u0016L\u001e\" '\u0017\\$\u0015&+" ++
    "\u001dW*\u0013#S.<0A,24/\u0011P8\u001b:O6H>B@G-gD;FK=cJ9C[N\u00197XR3)TVQ%iZ" ++
    "MI_^\u001fY`b]Edfa?hUe"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered156 : numbered program156 = table156.map := by
  apply table156.eq_of_tables
  decide +kernel
def vertex156 : Fin 90 → Fin 20 := lookup
  ("JIJSJKBABRBCALAMARLKLNLMKSKNHGHOHIIOISDCDTDEGFGPGOFEFQFPETEQCRCTSOSNNONMTRTQ" ++
  "RMRQQMQPPMPOOM")
def representative156 : Fin 20 → Fin 90 := lookupBase 16
  ("\u0017\u0016\u001b6;=-,\u0011\u0010\u0015\u001d\u001f%/?E\u0019\u00139")
def graph156 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table156.map vertex156
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph156.Adj := by unfold graph156; infer_instance
def faces156 : ConfigurationFaceGraph.Presentation table156.map graph156 where
  vertex := vertex156
  representative := representative156
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization156 : Realization (cfmap selected156) table156 0 :=
  reference156 ▸
    ({
      numbering := (index program156).symm
      map_eq := numbered156
      point_eq := by decide +kernel } : Realization (evaluate program156) table156 0)
def ring156 : List (Fin 90) := [5, 0, 33, 28, 44, 50, 43, 38, 11, 6, 12, 18]
def boundary156 : List (Fin 20) := [11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
theorem cpring156 : table156.map.cpring 0 = ring156 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace156 (et : List Color) :
    (cfmap selected156).map.RingTrace (cfring selected156).reverse et ↔
      KempeBoundarySplit.GraphTrace graph156 boundary156.reverse et := by
  rw [cfring, List.reverse_reverse, realization156.forwardRingTrace,
    cpring156, faces156.ringTrace_iff]
  rfl
def darts156 : List (Fin 90) := [34, 68, 84]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration156 : (ctrenum selected156.prog).map realization156.numbering =
    numberedKernelEdges program156 :=
  Realization.map_numbering_of_heq (n := 90) (t := table156) (p := 0)
    {
      numbering := (index program156).symm
      map_eq := numbered156
      point_eq := by decide +kernel } reference156 (kernelEdges_heq program156)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract156 : (cfcontract selected156).map realization156.numbering =
    darts156 := by
  unfold cfcontract
  erw [← listMask_map, enumeration156]
  decide +kernel
theorem contractTrace156 (et : List Color) :
    (cfmap selected156).map.CcRingTrace (cfcontract selected156)
      (cfring selected156).reverse et ↔
      ∃ k : faces156.ContractAssignment darts156,
        et = trace (boundary156.reverse.map k.val) := by
  rw [realization156.ccRingTrace, contract156, cfring, List.reverse_reverse,
    realization156.ring, cpring156, faces156.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid156 : (cfmap selected156).map.ValidContract
    (cfring selected156) (cfcontract selected156) := by
  have hs : (contractCtree selected156).isSome = true := by decide +kernel
  cases hc : contractCtree selected156 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected248 : Config := { cf248 with contract := [4, 28, 30] }
def program248 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 5, .join, .rotate 1,
  .join, .rotate 1, .join, .rotate 1, .fork, .rotate 5,
  .fork, .rotate 1, .fork, .fork, .fork, .rotate 3,
  .fork, .fork]
theorem reference248 : evaluate program248 = cfmap selected248 := evaluate_eq _
def table248 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015\u001f\u0011:\u0013?\u001b+\u0017\u001c\u0019\u0010\u001aP\u001d\u0012" ++
    "%9!,#&\u0016/'X)\u0018$\\-(5O163 4c7\"\u0014S;@=E>WAFCKDdGLI0J`M2\u001eTQ<R[" ++
    "UB*_YV.i]ZNga8Hhebf^"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010:\u0018&\u001a+\u0016\u001c\u001e\u0019\u0011P" ++
    "\"5$9 ,(%*/\u0017X.#'\\2K4O0683!c<\u0013>S\u0015@B=DW?FHCJdELNI1`R\u001d;TVQ" ++
    "A[Z)U_^-YibM7gfGah]e"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered248 : numbered program248 = table248.map := by
  apply table248.eq_of_tables
  decide +kernel
def vertex248 : Fin 90 → Fin 20 := lookup
  ("CDCTCBEFEQEDDQDTHIHOHGFGFPFQGOGPJKJSJIISIOBTBRBAARAMALLMLNLKKNKSTQTRRQRMQPQM" ++
  "POPMSNSONMNOOM")
def representative248 : Fin 20 → Fin 90 := lookupBase 16
  ("?\u0015\u0010\u0011\u0016\u0017% !01ECI#)\u0019=3\u0013")
def graph248 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table248.map vertex248
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph248.Adj := by unfold graph248; infer_instance
def faces248 : ConfigurationFaceGraph.Presentation table248.map graph248 where
  vertex := vertex248
  representative := representative248
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization248 : Realization (cfmap selected248) table248 0 :=
  reference248 ▸
    ({
      numbering := (index program248).symm
      map_eq := numbered248
      point_eq := by decide +kernel } : Realization (evaluate program248) table248 0)
def ring248 : List (Fin 90) := [5, 0, 11, 6, 22, 21, 16, 37, 32, 59, 53, 47]
def boundary248 : List (Fin 20) := [0, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]
theorem cpring248 : table248.map.cpring 0 = ring248 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace248 (et : List Color) :
    (cfmap selected248).map.RingTrace (cfring selected248).reverse et ↔
      KempeBoundarySplit.GraphTrace graph248 boundary248.reverse et := by
  rw [cfring, List.reverse_reverse, realization248.forwardRingTrace,
    cpring248, faces248.ringTrace_iff]
  rfl
def darts248 : List (Fin 90) := [12, 68, 79]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration248 : (ctrenum selected248.prog).map realization248.numbering =
    numberedKernelEdges program248 :=
  Realization.map_numbering_of_heq (n := 90) (t := table248) (p := 0)
    {
      numbering := (index program248).symm
      map_eq := numbered248
      point_eq := by decide +kernel } reference248 (kernelEdges_heq program248)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract248 : (cfcontract selected248).map realization248.numbering =
    darts248 := by
  unfold cfcontract
  erw [← listMask_map, enumeration248]
  decide +kernel
theorem contractTrace248 (et : List Color) :
    (cfmap selected248).map.CcRingTrace (cfcontract selected248)
      (cfring selected248).reverse et ↔
      ∃ k : faces248.ContractAssignment darts248,
        et = trace (boundary248.reverse.map k.val) := by
  rw [realization248.ccRingTrace, contract248, cfring, List.reverse_reverse,
    realization248.ring, cpring248, faces248.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid248 : (cfmap selected248).map.ValidContract
    (cfring selected248) (cfcontract selected248) := by
  have hs : (contractCtree selected248).isSome = true := by decide +kernel
  cases hc : contractCtree selected248 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected265 : Config := { cf265 with contract := [14, 29, 31] }
def program265 : List Step := [
  .join, .rotate 4, .join, .rotate 12, .join, .rotate 12,
  .join, .rotate 12, .fork, .rotate 10, .join, .rotate 1,
  .fork, .rotate 8, .join, .rotate 2, .join, .rotate 10,
  .fork, .rotate 8, .join, .rotate 1, .fork, .rotate 8,
  .fork, .rotate 5, .fork, .rotate 1, .fork, .fork,
  .fork, .rotate 3, .fork, .fork]
theorem reference265 : evaluate program265 = cfmap selected265 := evaluate_eq _
def table265 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u00155\u0011(\u0013\"\u001b!\u0017P\u0019F\u0016'\u001dh\u001f\u0018\u001c+" ++
    "#[%\u001e\u0014W)$1A-2/\u00100T3\u0012;O7B9<,E=\\?.:`C>KSGLI6JgM8\u001adQH4X" ++
    "U*V_Y&@c]ZDma^RkeN lifjb"
  faces :=
    "\u00121\u00145\u0010(\u0018\u001c\u001a!\u0016P\u001e\" '\u0017h$\u0015&+" ++
    "\u001d[*\u0013#W.<0A,24/\u0011T8K:O6B>;@E-\\D9=`H\u001bJSFLNI7gR\u0019GdV3)X" ++
    "ZU%_^?YcbC]mfQMkj\u001felai"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered265 : numbered program265 = table265.map := by
  apply table265.eq_of_tables
  decide +kernel
def vertex265 : Fin 94 → Fin 21 := lookup
  ("KJKTKLBABSBCAMANASMLMOMNLTLOIHIPIJJPJTFEFRFGHGHQHPGRGQDCDUDEEUERCSCUTPTOOPON" ++
  "PQPNQRQNUSURSNSRRN")
def representative265 : Fin 21 → Fin 94 := lookupBase 16
  ("\u0017\u0016\u001bF76;-,\u0011\u0010\u0015\u001d\u001f%/?9\u0019\u0013I")
def graph265 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table265.map vertex265
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph265.Adj := by unfold graph265; infer_instance
def faces265 : ConfigurationFaceGraph.Presentation table265.map graph265 where
  vertex := vertex265
  representative := representative265
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization265 : Realization (cfmap selected265) table265 0 :=
  reference265 ▸
    ({
      numbering := (index program265).symm
      map_eq := numbered265
      point_eq := by decide +kernel } : Realization (evaluate program265) table265 0)
def ring265 : List (Fin 94) := [5, 0, 33, 28, 44, 43, 38, 59, 54, 11, 6, 12, 18]
def boundary265 : List (Fin 21) := [12, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
theorem cpring265 : table265.map.cpring 0 = ring265 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace265 (et : List Color) :
    (cfmap selected265).map.RingTrace (cfring selected265).reverse et ↔
      KempeBoundarySplit.GraphTrace graph265 boundary265.reverse et := by
  rw [cfring, List.reverse_reverse, realization265.forwardRingTrace,
    cpring265, faces265.ringTrace_iff]
  rfl
def darts265 : List (Fin 94) := [34, 72, 83]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration265 : (ctrenum selected265.prog).map realization265.numbering =
    numberedKernelEdges program265 :=
  Realization.map_numbering_of_heq (n := 94) (t := table265) (p := 0)
    {
      numbering := (index program265).symm
      map_eq := numbered265
      point_eq := by decide +kernel } reference265 (kernelEdges_heq program265)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract265 : (cfcontract selected265).map realization265.numbering =
    darts265 := by
  unfold cfcontract
  erw [← listMask_map, enumeration265]
  decide +kernel
theorem contractTrace265 (et : List Color) :
    (cfmap selected265).map.CcRingTrace (cfcontract selected265)
      (cfring selected265).reverse et ↔
      ∃ k : faces265.ContractAssignment darts265,
        et = trace (boundary265.reverse.map k.val) := by
  rw [realization265.ccRingTrace, contract265, cfring, List.reverse_reverse,
    realization265.ring, cpring265, faces265.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid265 : (cfmap selected265).map.ValidContract
    (cfring selected265) (cfcontract selected265) := by
  have hs : (contractCtree selected265).isSome = true := by decide +kernel
  cases hc : contractCtree selected265 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected435 : Config := { cf435 with contract := [11, 12, 30] }
def program435 : List Step := [
  .join, .rotate 9, .join, .rotate 2, .join, .rotate 11,
  .fork, .rotate 9, .join, .rotate 9, .join, .rotate 1,
  .fork, .rotate 8, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 1, .fork, .rotate 4, .join, .rotate 1,
  .fork, .rotate 1, .fork, .fork, .rotate 3, .fork,
  .fork, .rotate 2, .fork]
theorem reference435 : evaluate program435 = cfmap selected435 := evaluate_eq _
def table435 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015!\u0011@\u0013E\u001bO\u0017\"\u0019\u001c\u0010%\u001dW\u001f\u0012" ++
    "\u001aS#\u001e+5'J)\u00161?-2/&0d3(;I7<9,:_=.\u0014`AFC6D\\G8*XKPM\u0018NTQ$" ++
    "R[U LgYVHc]>Bia^4heZfb"
  faces :=
    "\u0012\u001c\u0014!\u0010@\u0018+\u001aO\u0016\"\u001e\u001b %\u0011W$\u0019" ++
    "\u001dS(1*5&J.;0?,24/'d8E:I6<>9-_B\u0013D`\u0015FHC7\\L)NX\u0017PRM#TVQ" ++
    "\u001f[ZKUg^G=cbA]if3Yhae"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered435 : numbered program435 = table435.map := by
  apply table435.eq_of_tables
  decide +kernel
def vertex435 : Fin 90 → Fin 20 := lookup
  ("LKLMLAIHISIJKJKNKMJSJNGFGPGHEDEQEFFQFPCBCTCDDTDQAMARABBRBTHPHOHSSOSNNONMOPOM" ++
  "TRTQRMRQPQPMMQ")
def representative435 : Fin 20 → Fin 90 := lookupBase 16
  ("\u001576-,'&\u0017\u0016\u001b\u0011\u0010\u0013\u001fM)/C\u00199")
def graph435 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table435.map vertex435
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph435.Adj := by unfold graph435; infer_instance
def faces435 : ConfigurationFaceGraph.Presentation table435.map graph435 where
  vertex := vertex435
  representative := representative435
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization435 : Realization (cfmap selected435) table435 0 :=
  reference435 ▸
    ({
      numbering := (index program435).symm
      map_eq := numbered435
      point_eq := by decide +kernel } : Realization (evaluate program435) table435 0)
def ring435 : List (Fin 90) := [5, 0, 12, 11, 6, 27, 22, 33, 28, 43, 38, 53]
def boundary435 : List (Fin 20) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]
theorem cpring435 : table435.map.cpring 0 = ring435 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace435 (et : List Color) :
    (cfmap selected435).map.RingTrace (cfring selected435).reverse et ↔
      KempeBoundarySplit.GraphTrace graph435 boundary435.reverse et := by
  rw [cfring, List.reverse_reverse, realization435.forwardRingTrace,
    cpring435, faces435.ringTrace_iff]
  rfl
def darts435 : List (Fin 90) := [58, 37, 87]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration435 : (ctrenum selected435.prog).map realization435.numbering =
    numberedKernelEdges program435 :=
  Realization.map_numbering_of_heq (n := 90) (t := table435) (p := 0)
    {
      numbering := (index program435).symm
      map_eq := numbered435
      point_eq := by decide +kernel } reference435 (kernelEdges_heq program435)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract435 : (cfcontract selected435).map realization435.numbering =
    darts435 := by
  unfold cfcontract
  erw [← listMask_map, enumeration435]
  decide +kernel
theorem contractTrace435 (et : List Color) :
    (cfmap selected435).map.CcRingTrace (cfcontract selected435)
      (cfring selected435).reverse et ↔
      ∃ k : faces435.ContractAssignment darts435,
        et = trace (boundary435.reverse.map k.val) := by
  rw [realization435.ccRingTrace, contract435, cfring, List.reverse_reverse,
    realization435.ring, cpring435, faces435.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid435 : (cfmap selected435).map.ValidContract
    (cfring selected435) (cfcontract selected435) := by
  have hs : (contractCtree selected435).isSome = true := by decide +kernel
  cases hc : contractCtree selected435 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected471 : Config := { cf471 with contract := [19, 20, 33] }
def program471 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 4,
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 10, .fork, .rotate 3, .join, .rotate 9,
  .fork, .rotate 3, .join, .rotate 1, .fork, .rotate 4,
  .fork, .fork, .rotate 3, .join, .rotate 1, .fork,
  .rotate 1, .fork, .fork, .fork]
theorem reference471 : evaluate program471 = cfmap selected471 := evaluate_eq _
def table471 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u0015\u001f\u0011&\u0013+\u001bM\u0017\u001c\u0019\u0010\u001ac\u001d\u0012" ++
    "%/!6#0\u0014R',) *N-\"591@3:$Q72?C;V=D4hA<I[EJG\u0016H_K\u0018.UO8(mSP>dW\\Y" ++
    "FZ`]L^ga\u001eXkebBlifjT"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010&\u0018I\u001aM\u0016\u001c\u001e\u0019\u0011c" ++
    "\"+$/ 6(\u0013*R\u0015,.)!N2%490@8#1Q<5>C:VB3;hF?H[DJLG\u0017_P-7UT'OmX=ZdE" ++
    "\\^YK`b]\u001dgfWakjAelSi"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered471 : numbered program471 = table471.map := by
  apply table471.eq_of_tables
  decide +kernel
def vertex471 : Fin 94 → Fin 21 := lookup
  ("MAMNMLBCBSBAASANJKJTJILNLOLKKOKTHIHPHGITIPFGFQFEGPGQDEDUDCCUCSTOTPONOPEQEREU" ++
  "URUSSRSNRQRNQPQNNP")
def representative471 : Fin 21 → Fin 94 := lookupBase 16
  ("\u0011\u0016\u0017D?:50% !\u0015\u0010\u0013)3=Y\u0019#G")
def graph471 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table471.map vertex471
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph471.Adj := by unfold graph471; infer_instance
def faces471 : ConfigurationFaceGraph.Presentation table471.map graph471 where
  vertex := vertex471
  representative := representative471
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization471 : Realization (cfmap selected471) table471 0 :=
  reference471 ▸
    ({
      numbering := (index program471).symm
      map_eq := numbered471
      point_eq := by decide +kernel } : Realization (evaluate program471) table471 0)
def ring471 : List (Fin 94) := [5, 0, 11, 6, 57, 52, 47, 42, 37, 32, 21, 16, 27]
def boundary471 : List (Fin 21) := [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 12, 11]
theorem cpring471 : table471.map.cpring 0 = ring471 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace471 (et : List Color) :
    (cfmap selected471).map.RingTrace (cfring selected471).reverse et ↔
      KempeBoundarySplit.GraphTrace graph471 boundary471.reverse et := by
  rw [cfring, List.reverse_reverse, realization471.forwardRingTrace,
    cpring471, faces471.ringTrace_iff]
  rfl
def darts471 : List (Fin 94) := [70, 51, 91]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration471 : (ctrenum selected471.prog).map realization471.numbering =
    numberedKernelEdges program471 :=
  Realization.map_numbering_of_heq (n := 94) (t := table471) (p := 0)
    {
      numbering := (index program471).symm
      map_eq := numbered471
      point_eq := by decide +kernel } reference471 (kernelEdges_heq program471)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract471 : (cfcontract selected471).map realization471.numbering =
    darts471 := by
  unfold cfcontract
  erw [← listMask_map, enumeration471]
  decide +kernel
theorem contractTrace471 (et : List Color) :
    (cfmap selected471).map.CcRingTrace (cfcontract selected471)
      (cfring selected471).reverse et ↔
      ∃ k : faces471.ContractAssignment darts471,
        et = trace (boundary471.reverse.map k.val) := by
  rw [realization471.ccRingTrace, contract471, cfring, List.reverse_reverse,
    realization471.ring, cpring471, faces471.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid471 : (cfmap selected471).map.ValidContract
    (cfring selected471) (cfcontract selected471) := by
  have hs : (contractCtree selected471).isSome = true := by decide +kernel
  cases hc : contractCtree selected471 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.R104DegreeInputs
