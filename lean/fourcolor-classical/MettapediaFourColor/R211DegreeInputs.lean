import MettapediaFourColor.ConfigurationContract
import MettapediaFourColor.ExecutableContract
import MettapediaFourColor.BoundaryTriangleContractRepair
import FourColor.Configurations

/-!
# Native prescribed-degree family on the R211 embedded core

The flat tables retain one ASCII byte per entry. Every complete
permutation table is checked against its native reference
construction. The selected contraction comes from the retained upper
member; it may differ from the lower member's published reducer. No new
colouring table or independent lower-member repair is supplied here.

The reference mathematics is due to Robertson, Sanders, Seymour and
Thomas, Gonthier and Werner, and Chris Emery.
-/

namespace FourColor.R211DegreeInputs

open ExecutableConfiguration ConfigurationTable

set_option maxRecDepth 32768


def selected211 : Config := { cf211 with contract := [9, 30, 36] }
def program211 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 3, .join, .rotate 11, .join, .rotate 11,
  .fork, .rotate 9, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 5, .fork, .rotate 2,
  .join, .rotate 7, .fork, .fork, .fork, .rotate 2,
  .join, .rotate 1, .fork, .rotate 1, .fork, .fork]
theorem reference211 : evaluate program211 = cfmap selected211 := evaluate_eq _
def table211 : Data 100 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsr"
  nodes :=
    "\u0015\u001f\u0011N\u0013S\u001b+\u0017\u001c\u0019\u0010\u001aM\u001d\u0012" ++
    "%?!2#,\u00161'J)\u0018&5-X/($\\3.;I7<9 :m=\"EeAFC6DiG8*TK\u001e\u0014WO`Q@L[" ++
    "UP0_YV4s]ZRnafcBdjgHhqk>brolp^"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010N\u0018&\u001a+\u0016\u001c\u001e\u0019\u0011M" ++
    "\";$? 2(,*1\u0017J.%05'X4#-\\8E:I6<>9!mBSDe@FHC7iL)\u001dTP\u0013RW\u0015`VK" ++
    "O[Z/U_^3YsbQdnAfhcGjlg=qpakr]o"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered211 : numbered program211 = table211.map := by
  apply table211.eq_of_tables
  decide +kernel
def vertex211 : Fin 100 → Fin 22 := lookup
  ("LKLOLMJIJTJKKTKOFEFRFGIHIPITHGHQHPGRGQDCDUDEEUERBABVBCCVCUTPTOMOMNMAOPONPQPN" ++
  "QRQNANASAVVSVUUSURSNSRRN")
def representative211 : Fin 22 → Fin 100 := lookupBase 16
  ("A@76! %'\u0017\u0016\u0011\u0010\u0015Q\u0013)/#c\u00199C")
def graph211 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table211.map vertex211
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph211.Adj := by unfold graph211; infer_instance
def faces211 : ConfigurationFaceGraph.Presentation table211.map graph211 where
  vertex := vertex211
  representative := representative211
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization211 : Realization (cfmap selected211) table211 0 :=
  reference211 ▸
    ({
      numbering := (index program211).symm
      map_eq := numbered211
      point_eq := by decide +kernel } : Realization (evaluate program211) table211 0)
def ring211 : List (Fin 100) := [5, 0, 11, 6, 22, 28, 21, 16, 43, 38, 53, 48, 67]
def boundary211 : List (Fin 22) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
theorem cpring211 : table211.map.cpring 0 = ring211 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace211 (et : List Color) :
    (cfmap selected211).map.RingTrace (cfring selected211).reverse et ↔
      KempeBoundarySplit.GraphTrace graph211 boundary211.reverse et := by
  rw [cfring, List.reverse_reverse, realization211.forwardRingTrace,
    cpring211, faces211.ringTrace_iff]
  rfl
def darts211 : List (Fin 100) := [47, 79, 97]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration211 : (ctrenum selected211.prog).map realization211.numbering =
    numberedKernelEdges program211 :=
  Realization.map_numbering_of_heq (n := 100) (t := table211) (p := 0)
    {
      numbering := (index program211).symm
      map_eq := numbered211
      point_eq := by decide +kernel } reference211 (kernelEdges_heq program211)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract211 : (cfcontract selected211).map realization211.numbering =
    darts211 := by
  unfold cfcontract
  erw [← listMask_map, enumeration211]
  decide +kernel
theorem contractTrace211 (et : List Color) :
    (cfmap selected211).map.CcRingTrace (cfcontract selected211)
      (cfring selected211).reverse et ↔
      ∃ k : faces211.ContractAssignment darts211,
        et = trace (boundary211.reverse.map k.val) := by
  rw [realization211.ccRingTrace, contract211, cfring, List.reverse_reverse,
    realization211.ring, cpring211, faces211.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid211 : (cfmap selected211).map.ValidContract
    (cfring selected211) (cfcontract selected211) := by
  have hs : (contractCtree selected211).isSome = true := by decide +kernel
  cases hc : contractCtree selected211 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected272 : Config := { cf272 with contract := [9, 30, 36] }
def program272 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 1,
  .fork, .rotate 6, .join, .rotate 8, .fork, .rotate 2,
  .join, .rotate 7, .fork, .fork, .fork, .rotate 2,
  .join, .rotate 1, .fork, .rotate 1, .fork, .fork]
theorem reference272 : evaluate program272 = cfmap selected272 := evaluate_eq _
def table272 : Data 100 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsr"
  nodes :=
    "\u0015\u001f\u0011D\u0013I\u001b+\u0017\u001c\u0019\u0010\u001aJ\u001d\u0012" ++
    "%9!,#&\u0016/'X)\u0018$\\-(5C163 4m7\"?e;@=0>iA2\u0014MENGS\u001eTKFHWO`Q:L[" ++
    "UP*_YV.s]ZRnafc<djgBhqk8brolp^"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010D\u0018&\u001a+\u0016\u001c\u001e\u0019\u0011J" ++
    "\"5$9 ,(%*/\u0017X.#'\\2?4C0683!m<S>e:@B=1iF\u0013HM\u0015NL\u001dETPGRWI`VK" ++
    "O[Z)U_^-YsbQdn;fhcAjlg7qpakr]o"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered272 : numbered program272 = table272.map := by
  apply table272.eq_of_tables
  decide +kernel
def vertex272 : Fin 100 → Fin 22 := lookup
  ("KJKTKLIHIPIJJPJTFEFRFGHGHQHPGRGQDCDUDEEUERBABVBCCVCULTLOLMTPTOMOMNMAOPONPQPN" ++
  "QRQNANASAVVSVUUSURSNSRRN")
def representative272 : Fin 22 → Fin 100 := lookupBase 16
  (";:10! %\u0017\u0016\u0011\u0010\u0015IQG\u0019)#c\u00133=")
def graph272 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table272.map vertex272
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph272.Adj := by unfold graph272; infer_instance
def faces272 : ConfigurationFaceGraph.Presentation table272.map graph272 where
  vertex := vertex272
  representative := representative272
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization272 : Realization (cfmap selected272) table272 0 :=
  reference272 ▸
    ({
      numbering := (index program272).symm
      map_eq := numbered272
      point_eq := by decide +kernel } : Realization (evaluate program272) table272 0)
def ring272 : List (Fin 100) := [5, 0, 11, 6, 22, 21, 16, 37, 32, 47, 42, 67, 57]
def boundary272 : List (Fin 22) := [12, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
theorem cpring272 : table272.map.cpring 0 = ring272 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace272 (et : List Color) :
    (cfmap selected272).map.RingTrace (cfring selected272).reverse et ↔
      KempeBoundarySplit.GraphTrace graph272 boundary272.reverse et := by
  rw [cfring, List.reverse_reverse, realization272.forwardRingTrace,
    cpring272, faces272.ringTrace_iff]
  rfl
def darts272 : List (Fin 100) := [41, 79, 97]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration272 : (ctrenum selected272.prog).map realization272.numbering =
    numberedKernelEdges program272 :=
  Realization.map_numbering_of_heq (n := 100) (t := table272) (p := 0)
    {
      numbering := (index program272).symm
      map_eq := numbered272
      point_eq := by decide +kernel } reference272 (kernelEdges_heq program272)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract272 : (cfcontract selected272).map realization272.numbering =
    darts272 := by
  unfold cfcontract
  erw [← listMask_map, enumeration272]
  decide +kernel
theorem contractTrace272 (et : List Color) :
    (cfmap selected272).map.CcRingTrace (cfcontract selected272)
      (cfring selected272).reverse et ↔
      ∃ k : faces272.ContractAssignment darts272,
        et = trace (boundary272.reverse.map k.val) := by
  rw [realization272.ccRingTrace, contract272, cfring, List.reverse_reverse,
    realization272.ring, cpring272, faces272.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid272 : (cfmap selected272).map.ValidContract
    (cfring selected272) (cfcontract selected272) := by
  have hs : (contractCtree selected272).isSome = true := by decide +kernel
  cases hc : contractCtree selected272 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected273 : Config := { cf273 with contract := [32] }
def program273 : List Step := [
  .join, .rotate 9, .join, .rotate 1, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 3, .join, .rotate 11,
  .fork, .rotate 6, .join, .rotate 7, .join, .rotate 1,
  .join, .rotate 1, .join, .rotate 1, .fork, .rotate 2,
  .fork, .rotate 4, .fork, .fork, .rotate 1, .fork,
  .rotate 1, .fork, .rotate 3, .fork, .fork, .fork]
theorem reference273 : evaluate program273 = cfmap selected273 := evaluate_eq _
def table273 : Data 100 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsr"
  nodes :=
    "\u0015+\u00112\u0013,\u001bU\u0017\u001c\u0019!\u001as\u001d\"\u001f' Z#(%" ++
    "\u0010&V)\u001215-</A\u0014Y3.;Q7R9\u00160a=B?G@eCHEMFjINK6LfO8:iS\u0018*]W4" ++
    "$^[X\\b_>`ncDPmgTJqkhdrolp\u001e"
  faces :=
    "\u0012'\u0014+\u00102\u0018;\u001aU\u0016\u001c\u001e\u0019 s\u001b\"$\u001f" ++
    "&Z!(*%\u0011V.\u001505,<4\u0013-Y8M:Q6R>/@a1BD?FeAHJELjGNPK7fT9\u0017iX)3]\\" ++
    "#W^`[=bd_CnhOSmlIgqpckr\u001do"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered273 : numbered program273 = table273.map := by
  apply table273.eq_of_tables
  decide +kernel
def vertex273 : Fin 100 → Fin 22 := lookup
  ("KLKTKJBCBSBAASANAMMNMOMLLOLTIJIPIHJTJPDEDVDCHPHQHGGQGRGFFRFUFEEUEVCVCSTOTPON" ++
  "OPPNPQQNQRVUVSURUSRNRSSN")
def representative273 : Fin 22 → Fin 100 := lookupBase 16
  ("\u001b\u0016\u001767GA1,\u0015\u0010\u0011!\u001f%/?E\u0019\u0013K9")
def graph273 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table273.map vertex273
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph273.Adj := by unfold graph273; infer_instance
def faces273 : ConfigurationFaceGraph.Presentation table273.map graph273 where
  vertex := vertex273
  representative := representative273
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization273 : Realization (cfmap selected273) table273 0 :=
  reference273 ▸
    ({
      numbering := (index program273).symm
      map_eq := numbered273
      point_eq := by decide +kernel } : Realization (evaluate program273) table273 0)
def ring273 : List (Fin 100) := [5, 0, 23, 17, 11, 6, 43, 38, 61, 55, 49, 33, 28]
def boundary273 : List (Fin 22) := [8, 7, 6, 5, 4, 3, 2, 1, 0, 12, 11, 10, 9]
theorem cpring273 : table273.map.cpring 0 = ring273 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace273 (et : List Color) :
    (cfmap selected273).map.RingTrace (cfring selected273).reverse et ↔
      KempeBoundarySplit.GraphTrace graph273 boundary273.reverse et := by
  rw [cfring, List.reverse_reverse, realization273.forwardRingTrace,
    cpring273, faces273.ringTrace_iff]
  rfl
def darts273 : List (Fin 100) := [78]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration273 : (ctrenum selected273.prog).map realization273.numbering =
    numberedKernelEdges program273 :=
  Realization.map_numbering_of_heq (n := 100) (t := table273) (p := 0)
    {
      numbering := (index program273).symm
      map_eq := numbered273
      point_eq := by decide +kernel } reference273 (kernelEdges_heq program273)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract273 : (cfcontract selected273).map realization273.numbering =
    darts273 := by
  unfold cfcontract
  erw [← listMask_map, enumeration273]
  decide +kernel
theorem contractTrace273 (et : List Color) :
    (cfmap selected273).map.CcRingTrace (cfcontract selected273)
      (cfring selected273).reverse et ↔
      ∃ k : faces273.ContractAssignment darts273,
        et = trace (boundary273.reverse.map k.val) := by
  rw [realization273.ccRingTrace, contract273, cfring, List.reverse_reverse,
    realization273.ring, cpring273, faces273.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid273 : (cfmap selected273).map.ValidContract
    (cfring selected273) (cfcontract selected273) := by
  have hs : (contractCtree selected273).isSome = true := by decide +kernel
  cases hc : contractCtree selected273 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected295 : Config := { cf295 with contract := [33] }
def program295 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 3, .join, .rotate 12,
  .fork, .rotate 3, .join, .rotate 11, .fork, .rotate 5,
  .join, .rotate 8, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 2, .fork, .rotate 4, .fork, .fork,
  .rotate 5, .fork, .fork, .rotate 3, .fork, .rotate 1,
  .fork, .rotate 1, .fork]
theorem reference295 : evaluate program295 = cfmap selected295 := evaluate_eq _
def table295 : Data 104 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwv"
  nodes :=
    "\u0015+\u00112\u0013,\u001bY\u0017\u001c\u0019!\u001aw\u001d\"\u001f' ^#(%" ++
    "\u0010&Z)\u001215-</6\u0014]3.;?7F9K0m=8EUAVC\u0016:qGLIQJfMRO@PbSBDeW\u0018" ++
    "*a[4$j_\\TicXNugd`nk>lroHpvsht\u001e"
  faces :=
    "\u0012'\u0014+\u00102\u0018E\u001aY\u0016\u001c\u001e\u0019 w\u001b\"$\u001f" ++
    "&^!(*%\u0011Z.\u001505,<4\u0013-]81:?6F>/7mBQDU@VH9Jq;LNIPfKRTOAbXC\u0017e\\" ++
    ")3a`#[jdSWihMcul_=npkGrtogv\u001ds"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered295 : numbered program295 = table295.map := by
  apply table295.eq_of_tables
  decide +kernel
def vertex295 : Fin 104 → Fin 23 := lookup
  ("LMLULKBCBTBAATAOANNONPNMMPMUJKJQJIKUKQHIHRHGIQIRDEDWDCGRGSGFFSFVFEEVEWCWCTUP" ++
  "UQPOPQWVWTVSVTQOQRRORSSOSTTO")
def representative295 : Fin 23 → Fin 104 := lookupBase 16
  ("\u001b\u0016\u0017@AK;61,\u0015\u0010\u0011!\u001f%/9I\u0019\u0013OC")
def graph295 : SimpleGraph (Fin 23) :=
  ConfigurationFaceGraph.graph table295.map vertex295
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph295.Adj := by unfold graph295; infer_instance
def faces295 : ConfigurationFaceGraph.Presentation table295.map graph295 where
  vertex := vertex295
  representative := representative295
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization295 : Realization (cfmap selected295) table295 0 :=
  reference295 ▸
    ({
      numbering := (index program295).symm
      map_eq := numbered295
      point_eq := by decide +kernel } : Realization (evaluate program295) table295 0)
def ring295 : List (Fin 104) := [5, 0, 23, 17, 11, 6, 53, 48, 65, 59, 43, 38, 33, 28]
def boundary295 : List (Fin 23) := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 13, 12, 11, 10]
theorem cpring295 : table295.map.cpring 0 = ring295 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace295 (et : List Color) :
    (cfmap selected295).map.RingTrace (cfring selected295).reverse et ↔
      KempeBoundarySplit.GraphTrace graph295 boundary295.reverse et := by
  rw [cfring, List.reverse_reverse, realization295.forwardRingTrace,
    cpring295, faces295.ringTrace_iff]
  rfl
def darts295 : List (Fin 104) := [90]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration295 : (ctrenum selected295.prog).map realization295.numbering =
    numberedKernelEdges program295 :=
  Realization.map_numbering_of_heq (n := 104) (t := table295) (p := 0)
    {
      numbering := (index program295).symm
      map_eq := numbered295
      point_eq := by decide +kernel } reference295 (kernelEdges_heq program295)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract295 : (cfcontract selected295).map realization295.numbering =
    darts295 := by
  unfold cfcontract
  erw [← listMask_map, enumeration295]
  decide +kernel
theorem contractTrace295 (et : List Color) :
    (cfmap selected295).map.CcRingTrace (cfcontract selected295)
      (cfring selected295).reverse et ↔
      ∃ k : faces295.ContractAssignment darts295,
        et = trace (boundary295.reverse.map k.val) := by
  rw [realization295.ccRingTrace, contract295, cfring, List.reverse_reverse,
    realization295.ring, cpring295, faces295.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid295 : (cfmap selected295).map.ValidContract
    (cfring selected295) (cfcontract selected295) := by
  have hs : (contractCtree selected295).isSome = true := by decide +kernel
  cases hc : contractCtree selected295 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected299 : Config := { cf299 with contract := [13, 31, 37] }
def program299 : List Step := [
  .join, .rotate 12, .join, .rotate 1, .fork, .rotate 11,
  .join, .rotate 1, .fork, .rotate 9, .join, .rotate 2,
  .join, .rotate 11, .fork, .rotate 9, .join, .rotate 1,
  .fork, .rotate 8, .join, .rotate 1, .fork, .rotate 5,
  .fork, .rotate 2, .join, .rotate 7, .fork, .fork,
  .fork, .rotate 2, .join, .rotate 1, .fork, .rotate 1,
  .fork, .fork]
theorem reference299 : evaluate program299 = cfmap selected299 := evaluate_eq _
def table299 : Data 104 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwv"
  nodes :=
    "\u0015\u001f\u0011R\u0013W\u001b)\u0017\u001c\u0019\u0010\u001aQ\u001d\u0012" ++
    "%5!&#\u0016$N'\u0018/C+6-0 91\\3\".`72?M;@=*>qA,IiEJG:HmK<(XO\u001e\u0014[Sd" ++
    "UDP_YT4c]Z8wa^VrejgFhnkLluoBfvsptb"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010R\u0018%\u001a)\u0016\u001c\u001e\u0019\u0011Q" ++
    "\"0$5 &(#\u0017N,?.C*62/49!\\8-1`<I>M:@B=+qFWHiDJLG;mP'\u001dXT\u0013V[" ++
    "\u0015dZOS_^3Ycb7]wfUhrEjlgKnpkAuteovas"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered299 : numbered program299 = table299.map := by
  apply table299.eq_of_tables
  decide +kernel
def vertex299 : Fin 104 → Fin 23 := lookup
  ("MLMPMNKJKUKLLULPIHIQIJJQJUFEFSFGHGHRHQGSGRDCDVDEEVESBABWBCCWCVUQUPNPNONAPQPO" ++
  "QRQORSROAOATAWWTWVVTVSTOTSSO")
def representative299 : Fin 23 → Fin 104 := lookupBase 16
  ("ED;:+*/! \u0017\u0016\u0011\u0010\u0015U\u0013#3-g\u0019=G")
def graph299 : SimpleGraph (Fin 23) :=
  ConfigurationFaceGraph.graph table299.map vertex299
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph299.Adj := by unfold graph299; infer_instance
def faces299 : ConfigurationFaceGraph.Presentation table299.map graph299 where
  vertex := vertex299
  representative := representative299
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization299 : Realization (cfmap selected299) table299 0 :=
  reference299 ▸
    ({
      numbering := (index program299).symm
      map_eq := numbered299
      point_eq := by decide +kernel } : Realization (evaluate program299) table299 0)
def ring299 : List (Fin 104) := [5, 0, 11, 6, 21, 16, 32, 31, 26, 47, 42, 57, 52, 71]
def boundary299 : List (Fin 23) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
theorem cpring299 : table299.map.cpring 0 = ring299 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace299 (et : List Color) :
    (cfmap selected299).map.RingTrace (cfring selected299).reverse et ↔
      KempeBoundarySplit.GraphTrace graph299 boundary299.reverse et := by
  rw [cfring, List.reverse_reverse, realization299.forwardRingTrace,
    cpring299, faces299.ringTrace_iff]
  rfl
def darts299 : List (Fin 104) := [51, 83, 101]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration299 : (ctrenum selected299.prog).map realization299.numbering =
    numberedKernelEdges program299 :=
  Realization.map_numbering_of_heq (n := 104) (t := table299) (p := 0)
    {
      numbering := (index program299).symm
      map_eq := numbered299
      point_eq := by decide +kernel } reference299 (kernelEdges_heq program299)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract299 : (cfcontract selected299).map realization299.numbering =
    darts299 := by
  unfold cfcontract
  erw [← listMask_map, enumeration299]
  decide +kernel
theorem contractTrace299 (et : List Color) :
    (cfmap selected299).map.CcRingTrace (cfcontract selected299)
      (cfring selected299).reverse et ↔
      ∃ k : faces299.ContractAssignment darts299,
        et = trace (boundary299.reverse.map k.val) := by
  rw [realization299.ccRingTrace, contract299, cfring, List.reverse_reverse,
    realization299.ring, cpring299, faces299.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid299 : (cfmap selected299).map.ValidContract
    (cfring selected299) (cfcontract selected299) := by
  have hs : (contractCtree selected299).isSome = true := by decide +kernel
  cases hc : contractCtree selected299 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected480 : Config := { cf480 with contract := [20, 24, 36] }
def program480 : List Step := [
  .join, .rotate 2, .join, .rotate 12, .fork, .rotate 9,
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 9,
  .join, .rotate 7, .join, .rotate 3, .join, .rotate 10,
  .join, .rotate 10, .fork, .rotate 9, .fork, .rotate 5,
  .join, .rotate 1, .fork, .rotate 1, .fork, .fork,
  .rotate 3, .fork, .rotate 1, .fork, .rotate 2, .fork,
  .fork]
theorem reference480 : evaluate program480 = cfmap selected480 := evaluate_eq _
def table480 : Data 100 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsr"
  nodes :=
    "\u0015+\u0011\u001c\u0013\u0016\u001b\u001f\u0017L\u00196\u0014s\u001d\u0018" ++
    "%U!,#&\u0010/'])\u0012$Y-(5A1P3 ;O7H9B0G=j?2<KCiE>:eID\u001abM84^QVS\"TZW.Xa" ++
    "[*Rm_\\NfcJdngF@qk`hrolp\u001e"
  faces :=
    "\u0012&\u0014+\u0010\u001c\u0018\u0015\u001a\u001f\u0016L\u001e\u0013\u0017s" ++
    "\"5$U ,(%*/\u0011].#'Y2<4A0P8\u001b:O6H>B@G1jD;FK=iJ9CeN\u00197bR3T^!VXS-Z\\" ++
    "W)a`Q[mdMIfhcEnl?_qpgkr\u001do"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered480 : numbered program480 = table480.map := by
  apply table480.eq_of_tables
  decide +kernel
def vertex480 : Fin 100 → Fin 22 := lookup
  ("MLMNMABABSBCANASJIJTJKLKLOLNKTKOHGHQHIDCDVDEGFGRGQFEFUFREVEUCSCVIQIPITTPTOOP" ++
  "ONPQPNVSVUUSURQRQNRSRNNS")
def representative480 : Fin 22 → Fin 100 := lookupBase 16
  ("\u0015\u0016\u001b6;=10! %\u0011\u0010\u0013)S3?\u0019#E9")
def graph480 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table480.map vertex480
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph480.Adj := by unfold graph480; infer_instance
def faces480 : ConfigurationFaceGraph.Presentation table480.map graph480 where
  vertex := vertex480
  representative := representative480
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization480 : Realization (cfmap selected480) table480 0 :=
  reference480 ▸
    ({
      numbering := (index program480).symm
      map_eq := numbered480
      point_eq := by decide +kernel } : Realization (evaluate program480) table480 0)
def ring480 : List (Fin 100) := [5, 0, 22, 21, 16, 37, 32, 44, 50, 43, 38, 11, 6]
def boundary480 : List (Fin 22) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0]
theorem cpring480 : table480.map.cpring 0 = ring480 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace480 (et : List Color) :
    (cfmap selected480).map.RingTrace (cfring selected480).reverse et ↔
      KempeBoundarySplit.GraphTrace graph480 boundary480.reverse et := by
  rw [cfring, List.reverse_reverse, realization480.forwardRingTrace,
    cpring480, faces480.ringTrace_iff]
  rfl
def darts480 : List (Fin 100) := [46, 89, 97]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration480 : (ctrenum selected480.prog).map realization480.numbering =
    numberedKernelEdges program480 :=
  Realization.map_numbering_of_heq (n := 100) (t := table480) (p := 0)
    {
      numbering := (index program480).symm
      map_eq := numbered480
      point_eq := by decide +kernel } reference480 (kernelEdges_heq program480)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract480 : (cfcontract selected480).map realization480.numbering =
    darts480 := by
  unfold cfcontract
  erw [← listMask_map, enumeration480]
  decide +kernel
theorem contractTrace480 (et : List Color) :
    (cfmap selected480).map.CcRingTrace (cfcontract selected480)
      (cfring selected480).reverse et ↔
      ∃ k : faces480.ContractAssignment darts480,
        et = trace (boundary480.reverse.map k.val) := by
  rw [realization480.ccRingTrace, contract480, cfring, List.reverse_reverse,
    realization480.ring, cpring480, faces480.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid480 : (cfmap selected480).map.ValidContract
    (cfring selected480) (cfcontract selected480) := by
  have hs : (contractCtree selected480).isSome = true := by decide +kernel
  cases hc : contractCtree selected480 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected511 : Config := { cf511 with contract := [21, 25, 37] }
def program511 : List Step := [
  .join, .rotate 2, .join, .rotate 13, .fork, .rotate 11,
  .join, .rotate 1, .fork, .rotate 10, .join, .rotate 1,
  .fork, .rotate 9, .join, .rotate 7, .join, .rotate 3,
  .join, .rotate 10, .join, .rotate 10, .fork, .rotate 9,
  .fork, .rotate 5, .join, .rotate 1, .fork, .rotate 1,
  .fork, .fork, .rotate 3, .fork, .rotate 1, .fork,
  .rotate 2, .fork, .fork]
theorem reference511 : evaluate program511 = cfmap selected511 := evaluate_eq _
def table511 : Data 104 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwv"
  nodes :=
    "\u0015)\u0011\u001c\u0013\u0016\u001b\u001f\u0017P\u0019:\u0014w\u001d\u0018" ++
    "%3!&#\u0010$a'\u0012/Y+0- .]1\"9E5T7*?S;L=F4KAnC6@OGmIB>iMH\u001afQ<8bUZW,X^" ++
    "[2\\e_(Vqc`RjgNhrkJDuodlvspt\u001e"
  faces :=
    "\u0012%\u0014)\u0010\u001c\u0018\u0015\u001a\u001f\u0016P\u001e\u0013\u0017w" ++
    "\"/$3 &(#\u0011a,9.Y*02-!]6@8E4T<\u001b>S:LBFDK5nH?JOAmN=GiR\u0019;fV7Xb+Z\\" ++
    "W1^`['edU_qhQMjlgIrpCcutkov\u001ds"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered511 : numbered program511 = table511.map := by
  apply table511.eq_of_tables
  decide +kernel
def vertex511 : Fin 104 → Fin 23 := lookup
  ("NMNONABABTBCAOATLKLPLMMPMOJIJUJKKUKPHGHRHIDCDWDEGFGSGRFEFVFSEWEVCTCWIRIQIUUQ" ++
  "UPPQPOQRQOWTWVVTVSRSROSTSOOT")
def representative511 : Fin 23 → Fin 104 := lookupBase 16
  ("\u0015\u0016\u001b:?A54+*! \u0011\u0010\u0013#W7C\u0019-I=")
def graph511 : SimpleGraph (Fin 23) :=
  ConfigurationFaceGraph.graph table511.map vertex511
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph511.Adj := by unfold graph511; infer_instance
def faces511 : ConfigurationFaceGraph.Presentation table511.map graph511 where
  vertex := vertex511
  representative := representative511
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization511 : Realization (cfmap selected511) table511 0 :=
  reference511 ▸
    ({
      numbering := (index program511).symm
      map_eq := numbered511
      point_eq := by decide +kernel } : Realization (evaluate program511) table511 0)
def ring511 : List (Fin 104) := [5, 0, 21, 16, 31, 26, 41, 36, 48, 54, 47, 42, 11, 6]
def boundary511 : List (Fin 23) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0]
theorem cpring511 : table511.map.cpring 0 = ring511 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace511 (et : List Color) :
    (cfmap selected511).map.RingTrace (cfring selected511).reverse et ↔
      KempeBoundarySplit.GraphTrace graph511 boundary511.reverse et := by
  rw [cfring, List.reverse_reverse, realization511.forwardRingTrace,
    cpring511, faces511.ringTrace_iff]
  rfl
def darts511 : List (Fin 104) := [50, 93, 101]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration511 : (ctrenum selected511.prog).map realization511.numbering =
    numberedKernelEdges program511 :=
  Realization.map_numbering_of_heq (n := 104) (t := table511) (p := 0)
    {
      numbering := (index program511).symm
      map_eq := numbered511
      point_eq := by decide +kernel } reference511 (kernelEdges_heq program511)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract511 : (cfcontract selected511).map realization511.numbering =
    darts511 := by
  unfold cfcontract
  erw [← listMask_map, enumeration511]
  decide +kernel
theorem contractTrace511 (et : List Color) :
    (cfmap selected511).map.CcRingTrace (cfcontract selected511)
      (cfring selected511).reverse et ↔
      ∃ k : faces511.ContractAssignment darts511,
        et = trace (boundary511.reverse.map k.val) := by
  rw [realization511.ccRingTrace, contract511, cfring, List.reverse_reverse,
    realization511.ring, cpring511, faces511.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid511 : (cfmap selected511).map.ValidContract
    (cfring selected511) (cfcontract selected511) := by
  have hs : (contractCtree selected511).isSome = true := by decide +kernel
  cases hc : contractCtree selected511 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.R211DegreeInputs
