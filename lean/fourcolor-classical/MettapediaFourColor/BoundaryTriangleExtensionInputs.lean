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

namespace FourColor.BoundaryTriangleExtensionInputs

open ExecutableConfiguration ConfigurationTable
set_option maxRecDepth 32768


def selected011 : Config := { cf011 with contract := [1, 2, 8, 9] }
def program011 : List Step := [
  .join, .rotate 8, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 1, .fork, .rotate 5, .join, .rotate 1,
  .join, .rotate 6, .join, .rotate 1, .fork, .rotate 2,
  .join, .rotate 6, .fork, .fork, .fork, .rotate 3,
  .fork, .rotate 2, .fork]
theorem reference011 : evaluate program011 = cfmap selected011 := evaluate_eq _
def table011 : Data 76 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfihkj"
  nodes := "%/!^#F+9',) *e-\"5U163&4b7(?K;@=E>OAPC0:ZGLI<JVMBDYQiS2N]WRHa[X$f_\\8kc.`jgThd"
  faces := "\"+$/ ^(5*9&,.)!e2E4U0683'b<F>K:@B=DO?PH%JZ;LNIAVRCTY1iXMQ]\\GWa`#[fd7-kh_Sjcg"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered011 : numbered program011 = table011.map := by
  apply table011.eq_of_tables
  decide +kernel
def vertex011 : Fin 76 → Fin 17 := lookup ("FGFNFEHIHQHGGQGNJAJOJIIOIQCDCPCBBPBLBADEDMDPPMPL" ++
    "ALAKAOLMLKMEMKENEKQOQNKNKOON")
def representative011 : Fin 17 → Fin 76 := lookupBase 32 "1?:;% !&'0SCI#3=)"
def graph011 : SimpleGraph (Fin 17) :=
  ConfigurationFaceGraph.graph table011.map vertex011
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph011.Adj := by unfold graph011; infer_instance
def faces011 : ConfigurationFaceGraph.Presentation table011.map graph011 where
  vertex := vertex011
  representative := representative011
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 6) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization011 : Realization (cfmap selected011) table011 0 :=
  reference011 ▸
    ({
      numbering := (index program011).symm
      map_eq := numbered011
      point_eq := by decide +kernel } : Realization (evaluate program011) table011 0)
def ring011 : List (Fin 76) := [5, 0, 11, 6, 21, 16, 37, 31, 26, 38]
def boundary011 : List (Fin 17) := [3, 2, 1, 0, 9, 8, 7, 6, 5, 4]
theorem cpring011 : table011.map.cpring 0 = ring011 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace011 (et : List Color) :
    (cfmap selected011).map.RingTrace (cfring selected011).reverse et ↔
      KempeBoundarySplit.GraphTrace graph011 boundary011.reverse et := by
  rw [cfring, List.reverse_reverse, realization011.forwardRingTrace,
    cpring011, faces011.ringTrace_iff]
  rfl
def darts011 : List (Fin 76) := [62, 15, 22, 53]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration011 : (ctrenum selected011.prog).map realization011.numbering =
    numberedKernelEdges program011 :=
  Realization.map_numbering_of_heq (n := 76) (t := table011) (p := 0)
    {
      numbering := (index program011).symm
      map_eq := numbered011
      point_eq := by decide +kernel } reference011 (kernelEdges_heq program011)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract011 : (cfcontract selected011).map realization011.numbering =
    darts011 := by
  unfold cfcontract
  erw [← listMask_map, enumeration011]
  decide +kernel
theorem contractTrace011 (et : List Color) :
    (cfmap selected011).map.CcRingTrace (cfcontract selected011)
      (cfring selected011).reverse et ↔
      ∃ k : faces011.ContractAssignment darts011,
        et = trace (boundary011.reverse.map k.val) := by
  rw [realization011.ccRingTrace, contract011, cfring, List.reverse_reverse,
    realization011.ring, cpring011, faces011.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid011 : (cfmap selected011).map.ValidContract
    (cfring selected011) (cfcontract selected011) := by
  have hs : (contractCtree selected011).isSome = true := by decide +kernel
  cases hc : contractCtree selected011 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected015 : Config := { cf015 with contract := [8, 9, 15, 16] }
def program015 : List Step := [
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 8, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 1, .fork, .rotate 6, .join, .rotate 7,
  .fork, .rotate 2, .join, .rotate 6, .fork, .fork,
  .fork, .rotate 3, .fork, .rotate 2, .fork]
theorem reference015 : evaluate program015 = cfmap selected015 := evaluate_eq _
def table015 : Data 80 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfihkjmlon"
  nodes := "%/!J#O+^',) *P-\"5?1b3&;I7<90:i=2EYAFC6DfG8$SKTM@.ZQLN]UmWBRa[V(e_\\4jc`Hog>dnkXlh"
  faces := "\"+$/ J(5*^&,.)!P2;4?0b8E:I6<>91iBODY@FHC7fL#NS%TR-KZVMX]Am\\QUa`'[ed3_jhG=olcWngk"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered015 : numbered program015 = table015.map := by
  apply table015.eq_of_tables
  decide +kernel
def vertex015 : Fin 80 → Fin 18 := lookup ("CDCQCBEFENEDDNDQGHGOGFIJIRIHHRHOKAKPKJJPJRBQBMBA" ++
    "QNQMAMALAPMNMLNFNLFOFLRPROLOLPPO")
def representative015 : Fin 18 → Fin 80 := lookupBase 32 "A% !&'0167@WM)3C#9"
def graph015 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table015.map vertex015
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph015.Adj := by unfold graph015; infer_instance
def faces015 : ConfigurationFaceGraph.Presentation table015.map graph015 where
  vertex := vertex015
  representative := representative015
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 6) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization015 : Realization (cfmap selected015) table015 0 :=
  reference015 ▸
    ({
      numbering := (index program015).symm
      map_eq := numbered015
      point_eq := by decide +kernel } : Realization (evaluate program015) table015 0)
def ring015 : List (Fin 80) := [5, 0, 11, 6, 21, 16, 27, 22, 37, 32, 47]
def boundary015 : List (Fin 18) := [0, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]
theorem cpring015 : table015.map.cpring 0 = ring015 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace015 (et : List Color) :
    (cfmap selected015).map.RingTrace (cfring selected015).reverse et ↔
      KempeBoundarySplit.GraphTrace graph015 boundary015.reverse et := by
  rw [cfring, List.reverse_reverse, realization015.forwardRingTrace,
    cpring015, faces015.ringTrace_iff]
  rfl
def darts015 : List (Fin 80) := [66, 31, 38, 57]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration015 : (ctrenum selected015.prog).map realization015.numbering =
    numberedKernelEdges program015 :=
  Realization.map_numbering_of_heq (n := 80) (t := table015) (p := 0)
    {
      numbering := (index program015).symm
      map_eq := numbered015
      point_eq := by decide +kernel } reference015 (kernelEdges_heq program015)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract015 : (cfcontract selected015).map realization015.numbering =
    darts015 := by
  unfold cfcontract
  erw [← listMask_map, enumeration015]
  decide +kernel
theorem contractTrace015 (et : List Color) :
    (cfmap selected015).map.CcRingTrace (cfcontract selected015)
      (cfring selected015).reverse et ↔
      ∃ k : faces015.ContractAssignment darts015,
        et = trace (boundary015.reverse.map k.val) := by
  rw [realization015.ccRingTrace, contract015, cfring, List.reverse_reverse,
    realization015.ring, cpring015, faces015.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid015 : (cfmap selected015).map.ValidContract
    (cfring selected015) (cfcontract selected015) := by
  have hs : (contractCtree selected015).isSome = true := by decide +kernel
  cases hc : contractCtree selected015 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected027 : Config := { cf027 with contract := [6] }
def program027 : List Step := [
  .join, .rotate 2, .join, .rotate 8, .fork, .rotate 6,
  .join, .rotate 1, .fork, .rotate 4, .join, .rotate 6,
  .fork, .rotate 3, .join, .rotate 1, .fork, .rotate 4,
  .join, .rotate 1, .fork, .rotate 3, .fork, .rotate 1,
  .fork]
theorem reference027 : evaluate program027 = cfmap selected027 := evaluate_eq _
def table027 : Data 66 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`"
  nodes := "%9!,#&+/'@):$a-(5I163 4M7\"?C;N=D*XA<0SEJG2HWK8>[OTQFR_ULB\\YPZ`]V^."
  faces := "\"5$9 ,(%*/&@.#'a2D4I0683!M<+>C:NB);XF?HS1JLG7WP=R[ETVQK_ZAO\\^YU`-]"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered027 : numbered program027 = table027.map := by
  apply table027.eq_of_tables
  decide +kernel
def vertex027 : Fin 66 → Fin 15 := lookup ("BCBJBAIAINIHAJANDEDKDCCKCJGHGOGFHNHOEFELEKKLKJFO" ++
    "FMFLLMLJONOMMNMJJN")
def representative027 : Fin 15 → Fin 66 := lookupBase 32 "% !01?:+&#3GQ)="
def graph027 : SimpleGraph (Fin 15) :=
  ConfigurationFaceGraph.graph table027.map vertex027
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph027.Adj := by unfold graph027; infer_instance
def faces027 : ConfigurationFaceGraph.Presentation table027.map graph027 where
  vertex := vertex027
  representative := representative027
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization027 : Realization (cfmap selected027) table027 0 :=
  reference027 ▸
    ({
      numbering := (index program027).symm
      map_eq := numbered027
      point_eq := by decide +kernel } : Realization (evaluate program027) table027 0)
def ring027 : List (Fin 66) := [5, 0, 21, 16, 36, 31, 26, 11, 6]
def boundary027 : List (Fin 15) := [8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring027 : table027.map.cpring 0 = ring027 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace027 (et : List Color) :
    (cfmap selected027).map.RingTrace (cfring selected027).reverse et ↔
      KempeBoundarySplit.GraphTrace graph027 boundary027.reverse et := by
  rw [cfring, List.reverse_reverse, realization027.forwardRingTrace,
    cpring027, faces027.ringTrace_iff]
  rfl
def darts027 : List (Fin 66) := [65]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration027 : (ctrenum selected027.prog).map realization027.numbering =
    numberedKernelEdges program027 :=
  Realization.map_numbering_of_heq (n := 66) (t := table027) (p := 0)
    {
      numbering := (index program027).symm
      map_eq := numbered027
      point_eq := by decide +kernel } reference027 (kernelEdges_heq program027)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract027 : (cfcontract selected027).map realization027.numbering =
    darts027 := by
  unfold cfcontract
  erw [← listMask_map, enumeration027]
  decide +kernel
theorem contractTrace027 (et : List Color) :
    (cfmap selected027).map.CcRingTrace (cfcontract selected027)
      (cfring selected027).reverse et ↔
      ∃ k : faces027.ContractAssignment darts027,
        et = trace (boundary027.reverse.map k.val) := by
  rw [realization027.ccRingTrace, contract027, cfring, List.reverse_reverse,
    realization027.ring, cpring027, faces027.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid027 : (cfmap selected027).map.ValidContract
    (cfring selected027) (cfcontract selected027) := by
  have hs : (contractCtree selected027).isSome = true := by decide +kernel
  cases hc : contractCtree selected027 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected035 : Config := { cf035 with contract := [6] }
def program035 : List Step := [
  .join, .rotate 2, .join, .rotate 9, .fork, .rotate 7,
  .join, .rotate 1, .fork, .rotate 6, .join, .rotate 1,
  .fork, .rotate 5, .join, .rotate 6, .fork, .rotate 4,
  .fork, .rotate 4, .join, .rotate 4, .fork, .rotate 2,
  .fork, .fork]
theorem reference035 : evaluate program035 = cfmap selected035 := evaluate_eq _
def table035 : Data 70 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbed"
  nodes := "%9!,#&+/'J)D$e-(5C163 4Q7\"?W;@=0>NA2IMERG:*XKFB_O8H[S\\U<L`YTVc]PZda^b."
  faces := "\"5$9 ,(%*/&J.#'e2?4C0683!Q<I>W:@B=1NF+HMDRL)EXPA7_TGV[;\\ZKS`^UOcbY]d-a"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered035 : numbered program035 = table035.map := by
  apply table035.eq_of_tables
  decide +kernel
def vertex035 : Fin 70 → Fin 16 := lookup ("BCBKBAJAJOJIAKAODEDLDCCLCKFGFMFEEMELHIHPHGIOIPLM" ++
    "LKGPGNGMPOPNMNMKNONKKO")
def representative035 : Fin 16 → Fin 70 := lookupBase 32 "% !01:;D+&#3=U)G"
def graph035 : SimpleGraph (Fin 16) :=
  ConfigurationFaceGraph.graph table035.map vertex035
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph035.Adj := by unfold graph035; infer_instance
def faces035 : ConfigurationFaceGraph.Presentation table035.map graph035 where
  vertex := vertex035
  representative := representative035
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization035 : Realization (cfmap selected035) table035 0 :=
  reference035 ▸
    ({
      numbering := (index program035).symm
      map_eq := numbered035
      point_eq := by decide +kernel } : Realization (evaluate program035) table035 0)
def ring035 : List (Fin 70) := [5, 0, 21, 16, 31, 26, 41, 36, 11, 6]
def boundary035 : List (Fin 16) := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring035 : table035.map.cpring 0 = ring035 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace035 (et : List Color) :
    (cfmap selected035).map.RingTrace (cfring selected035).reverse et ↔
      KempeBoundarySplit.GraphTrace graph035 boundary035.reverse et := by
  rw [cfring, List.reverse_reverse, realization035.forwardRingTrace,
    cpring035, faces035.ringTrace_iff]
  rfl
def darts035 : List (Fin 70) := [69]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration035 : (ctrenum selected035.prog).map realization035.numbering =
    numberedKernelEdges program035 :=
  Realization.map_numbering_of_heq (n := 70) (t := table035) (p := 0)
    {
      numbering := (index program035).symm
      map_eq := numbered035
      point_eq := by decide +kernel } reference035 (kernelEdges_heq program035)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract035 : (cfcontract selected035).map realization035.numbering =
    darts035 := by
  unfold cfcontract
  erw [← listMask_map, enumeration035]
  decide +kernel
theorem contractTrace035 (et : List Color) :
    (cfmap selected035).map.CcRingTrace (cfcontract selected035)
      (cfring selected035).reverse et ↔
      ∃ k : faces035.ContractAssignment darts035,
        et = trace (boundary035.reverse.map k.val) := by
  rw [realization035.ccRingTrace, contract035, cfring, List.reverse_reverse,
    realization035.ring, cpring035, faces035.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid035 : (cfmap selected035).map.ValidContract
    (cfring selected035) (cfcontract selected035) := by
  have hs : (contractCtree selected035).isSome = true := by decide +kernel
  cases hc : contractCtree selected035 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected324 : Config := { cf324 with contract := [22] }
def program324 : List Step := [
  .join, .rotate 2, .join, .rotate 8, .fork, .rotate 6,
  .join, .rotate 1, .fork, .rotate 6, .join, .rotate 6,
  .join, .rotate 6, .join, .rotate 6, .fork, .rotate 4,
  .fork, .fork, .fork, .fork]
theorem reference324 : evaluate program324 = cfmap selected324 := evaluate_eq _
def table324 : Data 66 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`"
  nodes := "%9!,#&+/'L)F$a-(5?163 4S7\"0E;P=2:KATC<@OGXIB*\\MH>WQ8D[URJ_YVN`]Z^."
  faces := "\"5$9 ,(%*/&L.#'a2:4?0683!S<@>E1PBFDK;TH+JOAXN)G\\R=7WVCQ[ZIU_^MY`-]"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered324 : numbered program324 = table324.map := by
  apply table324.eq_of_tables
  decide +kernel
def vertex324 : Fin 66 → Fin 15 := lookup ("BCBJBAIAIOIHAJAODEDKDCCKCJEFELEKFGFMFLGHGNGMHOHN" ++
    "KLKJLMLJMNMJNONJJO")
def representative324 : Fin 15 → Fin 66 := lookupBase 32 "% !01;A+&#3=CI)"
def graph324 : SimpleGraph (Fin 15) :=
  ConfigurationFaceGraph.graph table324.map vertex324
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph324.Adj := by unfold graph324; infer_instance
def faces324 : ConfigurationFaceGraph.Presentation table324.map graph324 where
  vertex := vertex324
  representative := representative324
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization324 : Realization (cfmap selected324) table324 0 :=
  reference324 ▸
    ({
      numbering := (index program324).symm
      map_eq := numbered324
      point_eq := by decide +kernel } : Realization (evaluate program324) table324 0)
def ring324 : List (Fin 66) := [5, 0, 21, 16, 26, 32, 38, 11, 6]
def boundary324 : List (Fin 15) := [8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring324 : table324.map.cpring 0 = ring324 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace324 (et : List Color) :
    (cfmap selected324).map.RingTrace (cfring selected324).reverse et ↔
      KempeBoundarySplit.GraphTrace graph324 boundary324.reverse et := by
  rw [cfring, List.reverse_reverse, realization324.forwardRingTrace,
    cpring324, faces324.ringTrace_iff]
  rfl
def darts324 : List (Fin 66) := [59]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration324 : (ctrenum selected324.prog).map realization324.numbering =
    numberedKernelEdges program324 :=
  Realization.map_numbering_of_heq (n := 66) (t := table324) (p := 0)
    {
      numbering := (index program324).symm
      map_eq := numbered324
      point_eq := by decide +kernel } reference324 (kernelEdges_heq program324)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract324 : (cfcontract selected324).map realization324.numbering =
    darts324 := by
  unfold cfcontract
  erw [← listMask_map, enumeration324]
  decide +kernel
theorem contractTrace324 (et : List Color) :
    (cfmap selected324).map.CcRingTrace (cfcontract selected324)
      (cfring selected324).reverse et ↔
      ∃ k : faces324.ContractAssignment darts324,
        et = trace (boundary324.reverse.map k.val) := by
  rw [realization324.ccRingTrace, contract324, cfring, List.reverse_reverse,
    realization324.ring, cpring324, faces324.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid324 : (cfmap selected324).map.ValidContract
    (cfring selected324) (cfcontract selected324) := by
  have hs : (contractCtree selected324).isSome = true := by decide +kernel
  cases hc : contractCtree selected324 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected327 : Config := { cf327 with contract := [23] }
def program327 : List Step := [
  .join, .rotate 8, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 8, .fork, .rotate 5, .join, .rotate 5,
  .join, .rotate 1, .join, .rotate 1, .fork, .rotate 2,
  .fork, .rotate 3, .fork, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 2, .fork]
theorem reference327 : evaluate program327 = cfmap selected327 := evaluate_eq _
def table327 : Data 70 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbed"
  nodes := "%/!6#0+S',) *c-\"591@3E$T72?O;P=&4WAFCKD[GLI:J_M<>`Q(8XUBV\\YHZe]NRda.b^"
  faces := "\"+$/ 6(?*S&,.)!c2%490@8#1T<K>O:PB3DW5FHCJ[ELNI;_R='`V7AXZUG\\^YMebQ-d]a"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered327 : numbered program327 = table327.map := by
  apply table327.eq_of_tables
  decide +kernel
def vertex327 : Fin 70 → Fin 16 := lookup ("BABKBCJIJPJAAPAKDCDLDECKCLHGHOHIELEMEFFMFNFGGNGO" ++
    "IOIPLKLMMKMNNKNOPOPKKO")
def representative327 : Fin 16 → Fin 70 := lookupBase 32 "! %05E;:'&#3CI=)"
def graph327 : SimpleGraph (Fin 16) :=
  ConfigurationFaceGraph.graph table327.map vertex327
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph327.Adj := by unfold graph327; infer_instance
def faces327 : ConfigurationFaceGraph.Presentation table327.map graph327 where
  vertex := vertex327
  representative := representative327
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization327 : Realization (cfmap selected327) table327 0 :=
  reference327 ▸
    ({
      numbering := (index program327).symm
      map_eq := numbered327
      point_eq := by decide +kernel } : Realization (evaluate program327) table327 0)
def ring327 : List (Fin 70) := [5, 0, 11, 6, 31, 26, 43, 37, 21, 16]
def boundary327 : List (Fin 16) := [3, 4, 5, 6, 7, 8, 9, 0, 1, 2]
theorem cpring327 : table327.map.cpring 0 = ring327 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace327 (et : List Color) :
    (cfmap selected327).map.RingTrace (cfring selected327).reverse et ↔
      KempeBoundarySplit.GraphTrace graph327 boundary327.reverse et := by
  rw [cfring, List.reverse_reverse, realization327.forwardRingTrace,
    cpring327, faces327.ringTrace_iff]
  rfl
def darts327 : List (Fin 70) := [60]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration327 : (ctrenum selected327.prog).map realization327.numbering =
    numberedKernelEdges program327 :=
  Realization.map_numbering_of_heq (n := 70) (t := table327) (p := 0)
    {
      numbering := (index program327).symm
      map_eq := numbered327
      point_eq := by decide +kernel } reference327 (kernelEdges_heq program327)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract327 : (cfcontract selected327).map realization327.numbering =
    darts327 := by
  unfold cfcontract
  erw [← listMask_map, enumeration327]
  decide +kernel
theorem contractTrace327 (et : List Color) :
    (cfmap selected327).map.CcRingTrace (cfcontract selected327)
      (cfring selected327).reverse et ↔
      ∃ k : faces327.ContractAssignment darts327,
        et = trace (boundary327.reverse.map k.val) := by
  rw [realization327.ccRingTrace, contract327, cfring, List.reverse_reverse,
    realization327.ring, cpring327, faces327.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid327 : (cfmap selected327).map.ValidContract
    (cfring selected327) (cfcontract selected327) := by
  have hs : (contractCtree selected327).isSome = true := by decide +kernel
  cases hc : contractCtree selected327 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected334 : Config := { cf334 with contract := [24] }
def program334 : List Step := [
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 9, .fork, .rotate 3, .join, .rotate 8,
  .fork, .rotate 4, .join, .rotate 6, .join, .rotate 1,
  .fork, .rotate 2, .fork, .rotate 3, .fork, .rotate 1,
  .fork, .rotate 1, .fork, .rotate 2, .fork]
theorem reference334 : evaluate program334 = cfmap selected334 := evaluate_eq _
def table334 : Data 74 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfih"
  nodes := "%/!6#0+W',) *g-\"591@3:$X72?C;J=O4[A<ISETG&>_KPMDNcQFHdU(8\\YBZ`]L^iaRVhe.fb"
  faces := "\"+$/ 6(I*W&,.)!g2%490@8#1X<5>C:JB3;[FOHSDTL=N_?PRMEcVG'dZ7A\\^YK`b]QifU-hae"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered334 : numbered program334 = table334.map := by
  apply table334.eq_of_tables
  decide +kernel
def vertex334 : Fin 74 → Fin 17 := lookup ("BCBLBADEDMDCCMCLKAKQKJALAQIJIPIHJQJPFGFNFEHPHOHG" ++
    "GOGNENEMQLQPPLPOOLONMNMLLN")
def representative334 : Fin 17 → Fin 74 := lookupBase 32 "% !&'DE?:50#)GM=3"
def graph334 : SimpleGraph (Fin 17) :=
  ConfigurationFaceGraph.graph table334.map vertex334
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph334.Adj := by unfold graph334; infer_instance
def faces334 : ConfigurationFaceGraph.Presentation table334.map graph334 where
  vertex := vertex334
  representative := representative334
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization334 : Realization (cfmap selected334) table334 0 :=
  reference334 ▸
    ({
      numbering := (index program334).symm
      map_eq := numbered334
      point_eq := by decide +kernel } : Realization (evaluate program334) table334 0)
def ring334 : List (Fin 74) := [5, 0, 11, 6, 41, 36, 47, 31, 26, 21, 16]
def boundary334 : List (Fin 17) := [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring334 : table334.map.cpring 0 = ring334 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace334 (et : List Color) :
    (cfmap selected334).map.RingTrace (cfring selected334).reverse et ↔
      KempeBoundarySplit.GraphTrace graph334 boundary334.reverse et := by
  rw [cfring, List.reverse_reverse, realization334.forwardRingTrace,
    cpring334, faces334.ringTrace_iff]
  rfl
def darts334 : List (Fin 74) := [64]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration334 : (ctrenum selected334.prog).map realization334.numbering =
    numberedKernelEdges program334 :=
  Realization.map_numbering_of_heq (n := 74) (t := table334) (p := 0)
    {
      numbering := (index program334).symm
      map_eq := numbered334
      point_eq := by decide +kernel } reference334 (kernelEdges_heq program334)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract334 : (cfcontract selected334).map realization334.numbering =
    darts334 := by
  unfold cfcontract
  erw [← listMask_map, enumeration334]
  decide +kernel
theorem contractTrace334 (et : List Color) :
    (cfmap selected334).map.CcRingTrace (cfcontract selected334)
      (cfring selected334).reverse et ↔
      ∃ k : faces334.ContractAssignment darts334,
        et = trace (boundary334.reverse.map k.val) := by
  rw [realization334.ccRingTrace, contract334, cfring, List.reverse_reverse,
    realization334.ring, cpring334, faces334.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid334 : (cfmap selected334).map.ValidContract
    (cfring selected334) (cfcontract selected334) := by
  have hs : (contractCtree selected334).isSome = true := by decide +kernel
  cases hc : contractCtree selected334 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected567 : Config := { cf567 with contract := [26] }
def program567 : List Step := [
  .join, .rotate 2, .join, .rotate 9, .fork, .rotate 7,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 7,
  .join, .rotate 7, .join, .rotate 7, .join, .rotate 7,
  .fork, .rotate 5, .fork, .fork, .fork, .fork,
  .fork]
theorem reference567 : evaluate program567 = cfmap selected567 := evaluate_eq _
def table567 : Data 76 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfihkj"
  nodes := "%9!,#&+/'R)L$k-(5?163 4Y7\"0E;V=2:KAZC<@QG^IBFUMbOH*fSN>]W8Da[XJe_\\Pic`Tjgdh."
  faces := "\"5$9 ,(%*/&R.#'k2:4?0683!Y<@>E1VBFDK;ZHLJQA^N+PUGbT)MfX=7]\\CWa`I[edO_ihScj-g"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered567 : numbered program567 = table567.map := by
  apply table567.eq_of_tables
  decide +kernel
def vertex567 : Fin 76 → Fin 17 := lookup ("BCBKBAJAJQJIAKAQDEDLDCCLCKEFEMELFGFNFMGHGOGNHIHP" ++
    "HOIQIPLMLKMNMKNONKOPOKPQPKKQ")
def representative567 : Fin 17 → Fin 76 := lookupBase 32 "% !01;AG+&#3=CIO)"
def graph567 : SimpleGraph (Fin 17) :=
  ConfigurationFaceGraph.graph table567.map vertex567
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph567.Adj := by unfold graph567; infer_instance
def faces567 : ConfigurationFaceGraph.Presentation table567.map graph567 where
  vertex := vertex567
  representative := representative567
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 9) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization567 : Realization (cfmap selected567) table567 0 :=
  reference567 ▸
    ({
      numbering := (index program567).symm
      map_eq := numbered567
      point_eq := by decide +kernel } : Realization (evaluate program567) table567 0)
def ring567 : List (Fin 76) := [5, 0, 21, 16, 26, 32, 38, 44, 11, 6]
def boundary567 : List (Fin 17) := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring567 : table567.map.cpring 0 = ring567 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace567 (et : List Color) :
    (cfmap selected567).map.RingTrace (cfring selected567).reverse et ↔
      KempeBoundarySplit.GraphTrace graph567 boundary567.reverse et := by
  rw [cfring, List.reverse_reverse, realization567.forwardRingTrace,
    cpring567, faces567.ringTrace_iff]
  rfl
def darts567 : List (Fin 76) := [69]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration567 : (ctrenum selected567.prog).map realization567.numbering =
    numberedKernelEdges program567 :=
  Realization.map_numbering_of_heq (n := 76) (t := table567) (p := 0)
    {
      numbering := (index program567).symm
      map_eq := numbered567
      point_eq := by decide +kernel } reference567 (kernelEdges_heq program567)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract567 : (cfcontract selected567).map realization567.numbering =
    darts567 := by
  unfold cfcontract
  erw [← listMask_map, enumeration567]
  decide +kernel
theorem contractTrace567 (et : List Color) :
    (cfmap selected567).map.CcRingTrace (cfcontract selected567)
      (cfring selected567).reverse et ↔
      ∃ k : faces567.ContractAssignment darts567,
        et = trace (boundary567.reverse.map k.val) := by
  rw [realization567.ccRingTrace, contract567, cfring, List.reverse_reverse,
    realization567.ring, cpring567, faces567.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid567 : (cfmap selected567).map.ValidContract
    (cfring selected567) (cfcontract selected567) := by
  have hs : (contractCtree selected567).isSome = true := by decide +kernel
  cases hc : contractCtree selected567 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected570 : Config := { cf570 with contract := [26] }
def program570 : List Step := [
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 9, .fork, .rotate 6, .join, .rotate 5,
  .join, .rotate 1, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 2, .fork, .rotate 3, .fork, .rotate 1,
  .fork, .rotate 1, .fork, .rotate 1, .fork, .rotate 2,
  .fork]
theorem reference570 : evaluate program570 = cfmap selected570 := evaluate_eq _
def table570 : Data 80 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfihkjmlon"
  nodes := "%/!6#0+Y',) *m-\"591@3E$Z72?U;V=&4]AFCKDaGLIQJeMRO:PiS<>jW(8^[B\\b_H`fcNdogTXnk.lh"
  faces := "\"+$/ 6(?*Y&,.)!m2%490@8#1Z<Q>U:VB3D]5FHCJaELNIPeKRTO;iX='j\\7A^`[Gbd_MfhcSolW-ngk"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered570 : numbered program570 = table570.map := by
  apply table570.eq_of_tables
  decide +kernel
def vertex570 : Fin 80 → Fin 18 := lookup ("BABLBCKJKRKAARALDCDMDECLCMIHIQIJEMENEFFNFOFGGOGP" ++
    "GHHPHQJQJRMLMNNLNOOLOPPLPQRQRLLQ")
def representative570 : Fin 18 → Fin 80 := lookupBase 32 "! %05EK;:'&#3CIO=)"
def graph570 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table570.map vertex570
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph570.Adj := by unfold graph570; infer_instance
def faces570 : ConfigurationFaceGraph.Presentation table570.map graph570 where
  vertex := vertex570
  representative := representative570
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 9) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization570 : Realization (cfmap selected570) table570 0 :=
  reference570 ▸
    ({
      numbering := (index program570).symm
      map_eq := numbered570
      point_eq := by decide +kernel } : Realization (evaluate program570) table570 0)
def ring570 : List (Fin 80) := [5, 0, 11, 6, 31, 26, 49, 43, 37, 21, 16]
def boundary570 : List (Fin 18) := [3, 4, 5, 6, 7, 8, 9, 10, 0, 1, 2]
theorem cpring570 : table570.map.cpring 0 = ring570 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace570 (et : List Color) :
    (cfmap selected570).map.RingTrace (cfring selected570).reverse et ↔
      KempeBoundarySplit.GraphTrace graph570 boundary570.reverse et := by
  rw [cfring, List.reverse_reverse, realization570.forwardRingTrace,
    cpring570, faces570.ringTrace_iff]
  rfl
def darts570 : List (Fin 80) := [66]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration570 : (ctrenum selected570.prog).map realization570.numbering =
    numberedKernelEdges program570 :=
  Realization.map_numbering_of_heq (n := 80) (t := table570) (p := 0)
    {
      numbering := (index program570).symm
      map_eq := numbered570
      point_eq := by decide +kernel } reference570 (kernelEdges_heq program570)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract570 : (cfcontract selected570).map realization570.numbering =
    darts570 := by
  unfold cfcontract
  erw [← listMask_map, enumeration570]
  decide +kernel
theorem contractTrace570 (et : List Color) :
    (cfmap selected570).map.CcRingTrace (cfcontract selected570)
      (cfring selected570).reverse et ↔
      ∃ k : faces570.ContractAssignment darts570,
        et = trace (boundary570.reverse.map k.val) := by
  rw [realization570.ccRingTrace, contract570, cfring, List.reverse_reverse,
    realization570.ring, cpring570, faces570.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid570 : (cfmap selected570).map.ValidContract
    (cfring selected570) (cfcontract selected570) := by
  have hs : (contractCtree selected570).isSome = true := by decide +kernel
  cases hc : contractCtree selected570 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected576 : Config := { cf576 with contract := [27] }
def program576 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 10, .fork, .rotate 3, .join, .rotate 9,
  .fork, .rotate 5, .join, .rotate 6, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 2, .fork, .rotate 3,
  .fork, .rotate 1, .fork, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 2, .fork]
theorem reference576 : evaluate program576 = cfmap selected576 := evaluate_eq _
def table576 : Data 84 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsr"
  nodes := "%/!6#0+]',) *q-\"591@3:$^72?C;J=O4aA<IYEZG&>eKPMUNiQVSDTmWFHn[(8b_B`fcLdjgRhskX\\ro.pl"
  faces := "\"+$/ 6(I*]&,.)!q2%490@8#1^<5>C:JB3;aFUHYDZL=Ne?PRMTiOVXSEm\\G'n`7Abd_KfhcQjlgWsp[-rko"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered576 : numbered program576 = table576.map := by
  apply table576.eq_of_tables
  decide +kernel
def vertex576 : Fin 84 → Fin 19 := lookup ("BABMBCLKLSLAASAMDCDNDECMCNFEFOFGENEOJIJRJKGOGPGH" ++
    "HPHQHIIQIRKRKSNMNOOMOPPMPQQMQRSRSMMR")
def representative576 : Fin 19 → Fin 84 := lookupBase 32 "! %05:?OED'&#3=MSG)"
def graph576 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table576.map vertex576
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph576.Adj := by unfold graph576; infer_instance
def faces576 : ConfigurationFaceGraph.Presentation table576.map graph576 where
  vertex := vertex576
  representative := representative576
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 9) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization576 : Realization (cfmap selected576) table576 0 :=
  reference576 ▸
    ({
      numbering := (index program576).symm
      map_eq := numbered576
      point_eq := by decide +kernel } : Realization (evaluate program576) table576 0)
def ring576 : List (Fin 84) := [5, 0, 11, 6, 41, 36, 53, 47, 31, 26, 21, 16]
def boundary576 : List (Fin 19) := [3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2]
theorem cpring576 : table576.map.cpring 0 = ring576 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace576 (et : List Color) :
    (cfmap selected576).map.RingTrace (cfring selected576).reverse et ↔
      KempeBoundarySplit.GraphTrace graph576 boundary576.reverse et := by
  rw [cfring, List.reverse_reverse, realization576.forwardRingTrace,
    cpring576, faces576.ringTrace_iff]
  rfl
def darts576 : List (Fin 84) := [70]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration576 : (ctrenum selected576.prog).map realization576.numbering =
    numberedKernelEdges program576 :=
  Realization.map_numbering_of_heq (n := 84) (t := table576) (p := 0)
    {
      numbering := (index program576).symm
      map_eq := numbered576
      point_eq := by decide +kernel } reference576 (kernelEdges_heq program576)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract576 : (cfcontract selected576).map realization576.numbering =
    darts576 := by
  unfold cfcontract
  erw [← listMask_map, enumeration576]
  decide +kernel
theorem contractTrace576 (et : List Color) :
    (cfmap selected576).map.CcRingTrace (cfcontract selected576)
      (cfring selected576).reverse et ↔
      ∃ k : faces576.ContractAssignment darts576,
        et = trace (boundary576.reverse.map k.val) := by
  rw [realization576.ccRingTrace, contract576, cfring, List.reverse_reverse,
    realization576.ring, cpring576, faces576.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid576 : (cfmap selected576).map.ValidContract
    (cfring selected576) (cfcontract selected576) := by
  have hs : (contractCtree selected576).isSome = true := by decide +kernel
  cases hc : contractCtree selected576 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected622 : Config := { cf622 with contract := [29] }
def program622 : List Step := [
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 8,
  .join, .rotate 8, .join, .rotate 8, .join, .rotate 8,
  .join, .rotate 8, .fork, .rotate 6, .fork, .fork,
  .fork, .fork, .fork, .fork]
theorem reference622 : evaluate program622 = cfmap selected622 := evaluate_eq _
def table622 : Data 86 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrut"
  nodes := "%9!,#&+/'X)R$u-(5?163 4_7\"0E;\\=2:KA`C<@QGdIBFWMh" ++
    "OHL[SlUN*pYT>c]8Dga^JkebPoifVsmjZtqnr."
  faces := "\"5$9 ,(%*/&X.#'u2:4?0683!_<@>E1\\BFDK;`HLJQAdNRPW" ++
    "GhT+V[MlZ)Sp^=7cbC]gfIakjOeonUisrYmt-q"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered622 : numbered program622 = table622.map := by
  apply table622.eq_of_tables
  decide +kernel
def vertex622 : Fin 86 → Fin 19 := lookup ("BCBLBAKAKSKJALASDEDMDCCMCLEFENEMFGFOFNGHGPGOHIHQ" ++
    "HPIJIRIQJSJRMNMLNONLOPOLPQPLQRQLRSRLLS")
def representative622 : Fin 19 → Fin 86 := lookupBase 32 "% !01;AGM+&#3=CIOU)"
def graph622 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table622.map vertex622
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph622.Adj := by unfold graph622; infer_instance
def faces622 : ConfigurationFaceGraph.Presentation table622.map graph622 where
  vertex := vertex622
  representative := representative622
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 10) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization622 : Realization (cfmap selected622) table622 0 :=
  reference622 ▸
    ({
      numbering := (index program622).symm
      map_eq := numbered622
      point_eq := by decide +kernel } : Realization (evaluate program622) table622 0)
def ring622 : List (Fin 86) := [5, 0, 21, 16, 26, 32, 38, 44, 50, 11, 6]
def boundary622 : List (Fin 19) := [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring622 : table622.map.cpring 0 = ring622 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace622 (et : List Color) :
    (cfmap selected622).map.RingTrace (cfring selected622).reverse et ↔
      KempeBoundarySplit.GraphTrace graph622 boundary622.reverse et := by
  rw [cfring, List.reverse_reverse, realization622.forwardRingTrace,
    cpring622, faces622.ringTrace_iff]
  rfl
def darts622 : List (Fin 86) := [75]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration622 : (ctrenum selected622.prog).map realization622.numbering =
    numberedKernelEdges program622 :=
  Realization.map_numbering_of_heq (n := 86) (t := table622) (p := 0)
    {
      numbering := (index program622).symm
      map_eq := numbered622
      point_eq := by decide +kernel } reference622 (kernelEdges_heq program622)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract622 : (cfcontract selected622).map realization622.numbering =
    darts622 := by
  unfold cfcontract
  erw [← listMask_map, enumeration622]
  decide +kernel
theorem contractTrace622 (et : List Color) :
    (cfmap selected622).map.CcRingTrace (cfcontract selected622)
      (cfring selected622).reverse et ↔
      ∃ k : faces622.ContractAssignment darts622,
        et = trace (boundary622.reverse.map k.val) := by
  rw [realization622.ccRingTrace, contract622, cfring, List.reverse_reverse,
    realization622.ring, cpring622, faces622.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid622 : (cfmap selected622).map.ValidContract
    (cfring selected622) (cfcontract selected622) := by
  have hs : (contractCtree selected622).isSome = true := by decide +kernel
  cases hc : contractCtree selected622 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected623 : Config := { cf623 with contract := [30] }
def program623 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 10, .fork, .rotate 7, .join, .rotate 5,
  .join, .rotate 1, .join, .rotate 1, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 2, .fork, .rotate 3,
  .fork, .rotate 1, .fork, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 1, .fork, .rotate 2, .fork]
theorem reference623 : evaluate program623 = cfmap selected623 := evaluate_eq _
def table623 : Data 90 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwvyx"
  nodes := "%/!6#0+_',) *w-\"591@3E$`72?[;\\=&4cAFCKDgGLIQJkMR" ++
    "OWPoSXU:VsY<>t](8daBbheHfliNjpmTnyqZ^xu.vr"
  faces := "\"+$/ 6(?*_&,.)!w2%490@8#1`<W>[:\\B3Dc5FHCJgELNIPk" ++
    "KRTOVoQXZU;s^='tb7AdfaGhjeMlniSprmYyv]-xqu"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered623 : numbered program623 = table623.map := by
  apply table623.eq_of_tables
  decide +kernel
def vertex623 : Fin 90 → Fin 20 := lookup ("BABMBCLKLTLAATAMDCDNDECMCNJIJSJKENEOEFFOFPFGGPGQ" ++
    "GHHQHRHIIRISKSKTNMNOOMOPPMPQQMQRRMRSTSTMMS")
def representative623 : Fin 20 → Fin 90 := lookupBase 32 "! %05EKQ;:'&#3CIOU=)"
def graph623 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table623.map vertex623
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph623.Adj := by unfold graph623; infer_instance
def faces623 : ConfigurationFaceGraph.Presentation table623.map graph623 where
  vertex := vertex623
  representative := representative623
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 10) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization623 : Realization (cfmap selected623) table623 0 :=
  reference623 ▸
    ({
      numbering := (index program623).symm
      map_eq := numbered623
      point_eq := by decide +kernel } : Realization (evaluate program623) table623 0)
def ring623 : List (Fin 90) := [5, 0, 11, 6, 31, 26, 55, 49, 43, 37, 21, 16]
def boundary623 : List (Fin 20) := [3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2]
theorem cpring623 : table623.map.cpring 0 = ring623 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace623 (et : List Color) :
    (cfmap selected623).map.RingTrace (cfring selected623).reverse et ↔
      KempeBoundarySplit.GraphTrace graph623 boundary623.reverse et := by
  rw [cfring, List.reverse_reverse, realization623.forwardRingTrace,
    cpring623, faces623.ringTrace_iff]
  rfl
def darts623 : List (Fin 90) := [76]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration623 : (ctrenum selected623.prog).map realization623.numbering =
    numberedKernelEdges program623 :=
  Realization.map_numbering_of_heq (n := 90) (t := table623) (p := 0)
    {
      numbering := (index program623).symm
      map_eq := numbered623
      point_eq := by decide +kernel } reference623 (kernelEdges_heq program623)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract623 : (cfcontract selected623).map realization623.numbering =
    darts623 := by
  unfold cfcontract
  erw [← listMask_map, enumeration623]
  decide +kernel
theorem contractTrace623 (et : List Color) :
    (cfmap selected623).map.CcRingTrace (cfcontract selected623)
      (cfring selected623).reverse et ↔
      ∃ k : faces623.ContractAssignment darts623,
        et = trace (boundary623.reverse.map k.val) := by
  rw [realization623.ccRingTrace, contract623, cfring, List.reverse_reverse,
    realization623.ring, cpring623, faces623.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid623 : (cfmap selected623).map.ValidContract
    (cfring selected623) (cfcontract selected623) := by
  have hs : (contractCtree selected623).isSome = true := by decide +kernel
  cases hc : contractCtree selected623 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected626 : Config := { cf626 with contract := [31] }
def program626 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 11, .fork, .rotate 4, .join, .rotate 9,
  .join, .rotate 1, .fork, .rotate 5, .join, .rotate 7,
  .join, .rotate 1, .join, .rotate 1, .fork, .rotate 2,
  .fork, .rotate 3, .fork, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 1, .fork, .rotate 1, .fork, .rotate 2,
  .fork]
theorem reference626 : evaluate program626 = cfmap selected626 := evaluate_eq _
def table626 : Data 94 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwvyx{z}|"
  nodes := "%/!6#0+c',) *{-\"591@3E$d72?I;P=U4gAFC:DkG<O_K`M&" ++
    ">oQVS[TsW\\YJZw]LNxa(8heBfliHjpmRntqXr}u^b|y.zv"
  faces := "\"+$/ 6(O*c&,.)!{2%490@8#1d<E>I:PB3Dg5FHC;kL[N_J`" ++
    "R=To?VXSZsU\\^YKwbM'xf7AhjeGlniQprmWtvq]}za-|uy"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered626 : numbered program626 = table626.map := by
  apply table626.eq_of_tables
  decide +kernel
def vertex626 : Fin 94 → Fin 21 := lookup ("BABNBCMLMUMAAUANDCDODECNCOGFGQGHEOEPEFFPFQKJKTKL" ++
    "HQHRHIIRISIJJSJTLTLUONOPPNPQQNQRRNRSSNSTUTUNNT")
def representative626 : Fin 21 → Fin 94 := lookupBase 32 "! %05;:?UKJ'&#3C=SYM)"
def graph626 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table626.map vertex626
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph626.Adj := by unfold graph626; infer_instance
def faces626 : ConfigurationFaceGraph.Presentation table626.map graph626 where
  vertex := vertex626
  representative := representative626
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 10) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization626 : Realization (cfmap selected626) table626 0 :=
  reference626 ▸
    ({
      numbering := (index program626).symm
      map_eq := numbered626
      point_eq := by decide +kernel } : Realization (evaluate program626) table626 0)
def ring626 : List (Fin 94) := [5, 0, 11, 6, 47, 42, 59, 53, 31, 26, 37, 21, 16]
def boundary626 : List (Fin 21) := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 1, 2]
theorem cpring626 : table626.map.cpring 0 = ring626 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace626 (et : List Color) :
    (cfmap selected626).map.RingTrace (cfring selected626).reverse et ↔
      KempeBoundarySplit.GraphTrace graph626 boundary626.reverse et := by
  rw [cfring, List.reverse_reverse, realization626.forwardRingTrace,
    cpring626, faces626.ringTrace_iff]
  rfl
def darts626 : List (Fin 94) := [80]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration626 : (ctrenum selected626.prog).map realization626.numbering =
    numberedKernelEdges program626 :=
  Realization.map_numbering_of_heq (n := 94) (t := table626) (p := 0)
    {
      numbering := (index program626).symm
      map_eq := numbered626
      point_eq := by decide +kernel } reference626 (kernelEdges_heq program626)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract626 : (cfcontract selected626).map realization626.numbering =
    darts626 := by
  unfold cfcontract
  erw [← listMask_map, enumeration626]
  decide +kernel
theorem contractTrace626 (et : List Color) :
    (cfmap selected626).map.CcRingTrace (cfcontract selected626)
      (cfring selected626).reverse et ↔
      ∃ k : faces626.ContractAssignment darts626,
        et = trace (boundary626.reverse.map k.val) := by
  rw [realization626.ccRingTrace, contract626, cfring, List.reverse_reverse,
    realization626.ring, cpring626, faces626.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid626 : (cfmap selected626).map.ValidContract
    (cfring selected626) (cfcontract selected626) := by
  have hs : (contractCtree selected626).isSome = true := by decide +kernel
  cases hc : contractCtree selected626 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.BoundaryTriangleExtensionInputs
