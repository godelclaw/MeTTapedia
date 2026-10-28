import MettapediaFourColor.ConfigurationContract
import MettapediaFourColor.ExecutableContract
import MettapediaFourColor.BoundaryTriangleContractRepair
import FourColor.Configurations
import MettapediaFourColor.SkeletonDegreeInputs

/-!
# Shared contractions within one embedded skeleton

Every complete permutation table is checked against its native reference
construction. The selected contraction comes from the retained upper
member; it may differ from the lower member's published reducer. No new
colouring table or independent lower-member repair is supplied here.

The reference mathematics is due to Robertson, Sanders, Seymour and
Thomas, Gonthier and Werner, and Chris Emery.
-/

namespace FourColor.SkeletonGeneratorInputs

open ExecutableConfiguration ConfigurationTable

set_option maxRecDepth 32768


def selected022 : Config := { cf022 with contract := [27] }
def program022 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 3,
  .join, .rotate 10, .fork, .rotate 4, .join, .rotate 8,
  .join, .rotate 1, .fork, .rotate 3, .join, .rotate 8,
  .fork, .rotate 2, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 5, .fork, .rotate 3, .fork, .rotate 1,
  .fork, .fork, .rotate 1, .fork]
theorem reference022 : evaluate program022 = cfmap selected022 := evaluate_eq _
def table022 : Data 90 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwvyx"
  nodes := "%_!,#&+/'6)0$c-(591@3E*k72?I;P=J4oAFC:DwG<OSKTMY" ++
    ">dQLNgUZW Xp[`]\"^ha.RyeVbli8jsmB\\tqnrxuHvf"
  faces := "\"Y$_ ,(%*/&6.#'c2+490@8)1k<E>I:PB3Do5FHC;wL?NSJT" ++
    "R=KdVMXgOZ\\W^p!`b]-hfQUyja7lniAsr[mtvqGxeu"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered022 : numbered program022 = table022.map := by
  apply table022.eq_of_tables
  decide +kernel
def vertex022 : Fin 90 → Fin 20 := lookup ("LALNLKJKJOJIKNKOHIHPHGIOIPEFESEDGPGQGFFQFSCDCTCB" ++
    "DSDTBTBRBAARAMANNMNOTSTROMOPPMPQMRMQQRQSSR")
def representative022 : Fin 20 → Fin 90 := lookupBase 32 "!OJ?:;50+&% ]#)3CW=M"
def graph022 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table022.map vertex022
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph022.Adj := by unfold graph022; infer_instance
def faces022 : ConfigurationFaceGraph.Presentation table022.map graph022 where
  vertex := vertex022
  representative := representative022
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 6) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization022 : Realization (cfmap selected022) table022 0 :=
  reference022 ▸
    ({
      numbering := (index program022).symm
      map_eq := numbered022
      point_eq := by decide +kernel } : Realization (evaluate program022) table022 0)
def ring022 : List (Fin 90) := [5, 0, 57, 47, 42, 31, 26, 37, 21, 16, 11, 6]
def boundary022 : List (Fin 20) := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 10]
theorem cpring022 : table022.map.cpring 0 = ring022 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace022 (et : List Color) :
    (cfmap selected022).map.RingTrace (cfring selected022).reverse et ↔
      KempeBoundarySplit.GraphTrace graph022 boundary022.reverse et := by
  rw [cfring, List.reverse_reverse, realization022.forwardRingTrace,
    cpring022, faces022.ringTrace_iff]
  rfl
def darts022 : List (Fin 90) := [80]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration022 : (ctrenum selected022.prog).map realization022.numbering =
    numberedKernelEdges program022 :=
  Realization.map_numbering_of_heq (n := 90) (t := table022) (p := 0)
    {
      numbering := (index program022).symm
      map_eq := numbered022
      point_eq := by decide +kernel } reference022 (kernelEdges_heq program022)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract022 : (cfcontract selected022).map realization022.numbering =
    darts022 := by
  unfold cfcontract
  erw [← listMask_map, enumeration022]
  decide +kernel
theorem contractTrace022 (et : List Color) :
    (cfmap selected022).map.CcRingTrace (cfcontract selected022)
      (cfring selected022).reverse et ↔
      ∃ k : faces022.ContractAssignment darts022,
        et = trace (boundary022.reverse.map k.val) := by
  rw [realization022.ccRingTrace, contract022, cfring, List.reverse_reverse,
    realization022.ring, cpring022, faces022.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid022 : (cfmap selected022).map.ValidContract
    (cfring selected022) (cfcontract selected022) := by
  have hs : (contractCtree selected022).isSome = true := by decide +kernel
  cases hc : contractCtree selected022 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected081 : Config := { cf081 with contract := [26] }
def program081 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 6, .join, .rotate 3,
  .join, .rotate 9, .join, .rotate 9, .fork, .rotate 7,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 7,
  .fork, .rotate 3, .fork, .rotate 1, .fork, .rotate 3,
  .fork, .fork, .rotate 1, .fork]
theorem reference081 : evaluate program081 = cfmap selected081 := evaluate_eq _
def table081 : Data 90 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwvyx"
  nodes := "%/!Z#P+9',) *`-\"5E163&4l7(?Y;L=F0KApC2@OGkIB>gMH" ++
    "U_QVS:TdW<$c[w]R.oa\\XheNfyiJ8smbDtqnrxu^vj"
  faces := "\"+$/ Z(5*9&,.)!`2@4E0683'l<U>Y:LBFDK1pH?JOAkN=Gg" ++
    "R%T_PVXS;d\\#^cQwb-[ofWMhjeIyn7asrCmtvq]xiu"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered081 : numbered program081 = table081.map := by
  apply table081.eq_of_tables
  decide +kernel
def vertex081 : Fin 90 → Fin 20 := lookup ("LKLNLAJIJOJKKOKNHGHPHIIPIODCDTDEGFGQGPFEFSFQETES" ++
    "BABRBCCRCTANAMARNONMTRTSSRSQOPOMPQPMMQMRRQ")
def representative081 : Fin 20 → Fin 90 := lookupBase 32 "%P;:?A10'&! ]#)3CSI="
def graph081 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table081.map vertex081
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph081.Adj := by unfold graph081; infer_instance
def faces081 : ConfigurationFaceGraph.Presentation table081.map graph081 where
  vertex := vertex081
  representative := representative081
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization081 : Realization (cfmap selected081) table081 0 :=
  reference081 ▸
    ({
      numbering := (index program081).symm
      map_eq := numbered081
      point_eq := by decide +kernel } : Realization (evaluate program081) table081 0)
def ring081 : List (Fin 90) := [5, 0, 11, 6, 21, 16, 32, 38, 31, 26, 53, 48]
def boundary081 : List (Fin 20) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]
theorem cpring081 : table081.map.cpring 0 = ring081 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace081 (et : List Color) :
    (cfmap selected081).map.RingTrace (cfring selected081).reverse et ↔
      KempeBoundarySplit.GraphTrace graph081 boundary081.reverse et := by
  rw [cfring, List.reverse_reverse, realization081.forwardRingTrace,
    cpring081, faces081.ringTrace_iff]
  rfl
def darts081 : List (Fin 90) := [87]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration081 : (ctrenum selected081.prog).map realization081.numbering =
    numberedKernelEdges program081 :=
  Realization.map_numbering_of_heq (n := 90) (t := table081) (p := 0)
    {
      numbering := (index program081).symm
      map_eq := numbered081
      point_eq := by decide +kernel } reference081 (kernelEdges_heq program081)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract081 : (cfcontract selected081).map realization081.numbering =
    darts081 := by
  unfold cfcontract
  erw [← listMask_map, enumeration081]
  decide +kernel
theorem contractTrace081 (et : List Color) :
    (cfmap selected081).map.CcRingTrace (cfcontract selected081)
      (cfring selected081).reverse et ↔
      ∃ k : faces081.ContractAssignment darts081,
        et = trace (boundary081.reverse.map k.val) := by
  rw [realization081.ccRingTrace, contract081, cfring, List.reverse_reverse,
    realization081.ring, cpring081, faces081.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid081 : (cfmap selected081).map.ValidContract
    (cfring selected081) (cfcontract selected081) := by
  have hs : (contractCtree selected081).isSome = true := by decide +kernel
  cases hc : contractCtree selected081 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1

abbrev selected095 : Config := cf095


def selected096 : Config := { cf096 with contract := [27] }
def program096 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 10,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 2,
  .join, .rotate 10, .fork, .rotate 8, .join, .rotate 1,
  .fork, .rotate 7, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 7, .fork, .rotate 3, .fork, .rotate 4,
  .fork, .fork, .rotate 1, .fork, .fork]
theorem reference096 : evaluate program096 = cfmap selected096 := evaluate_eq _
def table096 : Data 94 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwvyx{z}|"
  nodes := "%/!^#T+9',) *d-\"5E163&4l7(?S;F=@0IApC2>xGBO]KPM:" ++
    "NkQ<YcUZWJXh[L$g_waV.oe`\\}iR8smfDtqnr{ubH|yvzj"
  faces := "\"+$/ ^(5*9&,.)!d2@4E0683'l<O>S:FB?DI1pH=AxLYN]JP" ++
    "RM;kV%XcTZ\\WKh`#bgUwf-_oj[Q}n7esrCmtvqa{zGu|iy"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered096 : numbered program096 = table096.map := by
  apply table096.eq_of_tables
  decide +kernel
def vertex096 : Fin 94 → Fin 21 := lookup ("MLMOMAKJKPKLLPLOIHIQIJJQJPFEFTFGHGHRHQGTGRDCDUDE" ++
    "EUETBABSBCCSCUAOANASOPONUSUTPQPNQRQNNRNSRTRSST")
def representative096 : Fin 21 → Fin 94 := lookupBase 32 "%TKJ;:?10'&! a#)3CW=M"
def graph096 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table096.map vertex096
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph096.Adj := by unfold graph096; infer_instance
def faces096 : ConfigurationFaceGraph.Presentation table096.map graph096 where
  vertex := vertex096
  representative := representative096
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization096 : Realization (cfmap selected096) table096 0 :=
  reference096 ▸
    ({
      numbering := (index program096).symm
      map_eq := numbered096
      point_eq := by decide +kernel } : Realization (evaluate program096) table096 0)
def ring096 : List (Fin 94) := [5, 0, 11, 6, 21, 16, 32, 31, 26, 47, 42, 57, 52]
def boundary096 : List (Fin 21) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0]
theorem cpring096 : table096.map.cpring 0 = ring096 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace096 (et : List Color) :
    (cfmap selected096).map.RingTrace (cfring selected096).reverse et ↔
      KempeBoundarySplit.GraphTrace graph096 boundary096.reverse et := by
  rw [cfring, List.reverse_reverse, realization096.forwardRingTrace,
    cpring096, faces096.ringTrace_iff]
  rfl
def darts096 : List (Fin 94) := [87]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration096 : (ctrenum selected096.prog).map realization096.numbering =
    numberedKernelEdges program096 :=
  Realization.map_numbering_of_heq (n := 94) (t := table096) (p := 0)
    {
      numbering := (index program096).symm
      map_eq := numbered096
      point_eq := by decide +kernel } reference096 (kernelEdges_heq program096)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract096 : (cfcontract selected096).map realization096.numbering =
    darts096 := by
  unfold cfcontract
  erw [← listMask_map, enumeration096]
  decide +kernel
theorem contractTrace096 (et : List Color) :
    (cfmap selected096).map.CcRingTrace (cfcontract selected096)
      (cfring selected096).reverse et ↔
      ∃ k : faces096.ContractAssignment darts096,
        et = trace (boundary096.reverse.map k.val) := by
  rw [realization096.ccRingTrace, contract096, cfring, List.reverse_reverse,
    realization096.ring, cpring096, faces096.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid096 : (cfmap selected096).map.ValidContract
    (cfring selected096) (cfcontract selected096) := by
  have hs : (contractCtree selected096).isSome = true := by decide +kernel
  cases hc : contractCtree selected096 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected147 : Config := { cf147 with contract := [24, 29, 32] }
def program147 : List Step := [
  .join, .rotate 8, .join, .rotate 3, .join, .rotate 11,
  .join, .rotate 11, .fork, .rotate 9, .join, .rotate 1,
  .fork, .rotate 8, .join, .rotate 1, .fork, .rotate 6,
  .join, .rotate 1, .join, .rotate 1, .fork, .rotate 6,
  .fork, .fork, .fork, .rotate 3, .fork, .rotate 1,
  .fork, .fork]
theorem reference147 : evaluate program147 = cfmap selected147 := evaluate_eq _
def table147 : Data 90 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwvyx"
  nodes := "%1!P#U+E'8)2 7-`/\",;3d5.*h94AO=B?&@sC(K_GLI<JoM>" ++
    "$cQVS[TtW\\YFZl]H0gaR6keb:yif^pmNnwqDXxurvj"
  faces := "\",$1 P(A*E&8.207!`4+6;-d:)3h>K@O<BD?'sH[J_FLNI=o" ++
    "R#Tc%VXSZtU\\^YGlb/Qgf5akj9eyn]MprmCwvWqxiu"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered147 : numbered program147 = table147.map := by
  apply table147.eq_of_tables
  decide +kernel
def vertex147 : Fin 90 → Fin 20 := lookup ("KJKNKLGFGQGHJIJOJNIHIPIOHQHPEDESEFFSFQCBCTCDDTDS" ++
    "LNLMLAAMARABBRBTNONMOPOMPQPMTRTSSRSQRMRQQM")
def representative147 : Fin 20 → Fin 90 := lookupBase 32 "UGF=<'&+-! %S#/5)Y?I"
def graph147 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table147.map vertex147
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph147.Adj := by unfold graph147; infer_instance
def faces147 : ConfigurationFaceGraph.Presentation table147.map graph147 where
  vertex := vertex147
  representative := representative147
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization147 : Realization (cfmap selected147) table147 0 :=
  reference147 ▸
    ({
      numbering := (index program147).symm
      map_eq := numbered147
      point_eq := by decide +kernel } : Realization (evaluate program147) table147 0)
def ring147 : List (Fin 90) := [5, 0, 12, 18, 11, 6, 33, 28, 43, 38, 59, 53]
def boundary147 : List (Fin 20) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
theorem cpring147 : table147.map.cpring 0 = ring147 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace147 (et : List Color) :
    (cfmap selected147).map.RingTrace (cfring selected147).reverse et ↔
      KempeBoundarySplit.GraphTrace graph147 boundary147.reverse et := by
  rw [cfring, List.reverse_reverse, realization147.forwardRingTrace,
    cpring147, faces147.ringTrace_iff]
  rfl
def darts147 : List (Fin 90) := [56, 75, 87]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration147 : (ctrenum selected147.prog).map realization147.numbering =
    numberedKernelEdges program147 :=
  Realization.map_numbering_of_heq (n := 90) (t := table147) (p := 0)
    {
      numbering := (index program147).symm
      map_eq := numbered147
      point_eq := by decide +kernel } reference147 (kernelEdges_heq program147)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract147 : (cfcontract selected147).map realization147.numbering =
    darts147 := by
  unfold cfcontract
  erw [← listMask_map, enumeration147]
  decide +kernel
theorem contractTrace147 (et : List Color) :
    (cfmap selected147).map.CcRingTrace (cfcontract selected147)
      (cfring selected147).reverse et ↔
      ∃ k : faces147.ContractAssignment darts147,
        et = trace (boundary147.reverse.map k.val) := by
  rw [realization147.ccRingTrace, contract147, cfring, List.reverse_reverse,
    realization147.ring, cpring147, faces147.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid147 : (cfmap selected147).map.ValidContract
    (cfring selected147) (cfcontract selected147) := by
  have hs : (contractCtree selected147).isSome = true := by decide +kernel
  cases hc : contractCtree selected147 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected149 : Config := { cf149 with contract := [29] }
def program149 : List Step := [
  .join, .rotate 9, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 3, .join, .rotate 10, .fork, .rotate 6,
  .join, .rotate 6, .join, .rotate 1, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 2, .fork, .rotate 3,
  .fork, .rotate 1, .fork, .rotate 1, .fork, .rotate 3,
  .fork, .fork, .fork]
theorem reference149 : evaluate program149 = cfmap selected149 := evaluate_eq _
def table149 : Data 90 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwvyx"
  nodes := "%5!<#6+_',)1*y-2/ 0`3\";?7F9K$c=8E[A\\C&:gGLIQJkMR" ++
    "OWPpSXU@VlYBDo](4da>bheHftiNZsm^Twqnjxurv."
  faces := "\"1$5 <(E*_&,.)0y+24/!`8%:?6F>#7cBWD[@\\H9Jg;LNIPk" ++
    "KRTOVpQXZUAl^C'ob3=dfaGhjeMtnY]srSmwviqx-u"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered149 : numbered program149 = table149.map := by
  apply table149.eq_of_tables
  decide +kernel
def vertex149 : Fin 90 → Fin 20 := lookup ("KLKNKJBCBRBAARAMALLMLNIJIOIHJNJODEDTDCHOHPHGGPGQ" ++
    "GFFQFSFEESETCTCRNMNOOMOPPMPQTSTRSQSRQMQRRM")
def representative149 : Fin 20 → Fin 90 := lookupBase 32 "+&'@AQK;6% !/#9IO)UC"
def graph149 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table149.map vertex149
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph149.Adj := by unfold graph149; infer_instance
def faces149 : ConfigurationFaceGraph.Presentation table149.map graph149 where
  vertex := vertex149
  representative := representative149
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization149 : Realization (cfmap selected149) table149 0 :=
  reference149 ▸
    ({
      numbering := (index program149).symm
      map_eq := numbered149
      point_eq := by decide +kernel } : Realization (evaluate program149) table149 0)
def ring149 : List (Fin 90) := [5, 0, 17, 11, 6, 37, 32, 55, 49, 43, 27, 22]
def boundary149 : List (Fin 20) := [8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 10, 9]
theorem cpring149 : table149.map.cpring 0 = ring149 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace149 (et : List Color) :
    (cfmap selected149).map.RingTrace (cfring selected149).reverse et ↔
      KempeBoundarySplit.GraphTrace graph149 boundary149.reverse et := by
  rw [cfring, List.reverse_reverse, realization149.forwardRingTrace,
    cpring149, faces149.ringTrace_iff]
  rfl
def darts149 : List (Fin 90) := [72]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration149 : (ctrenum selected149.prog).map realization149.numbering =
    numberedKernelEdges program149 :=
  Realization.map_numbering_of_heq (n := 90) (t := table149) (p := 0)
    {
      numbering := (index program149).symm
      map_eq := numbered149
      point_eq := by decide +kernel } reference149 (kernelEdges_heq program149)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract149 : (cfcontract selected149).map realization149.numbering =
    darts149 := by
  unfold cfcontract
  erw [← listMask_map, enumeration149]
  decide +kernel
theorem contractTrace149 (et : List Color) :
    (cfmap selected149).map.CcRingTrace (cfcontract selected149)
      (cfring selected149).reverse et ↔
      ∃ k : faces149.ContractAssignment darts149,
        et = trace (boundary149.reverse.map k.val) := by
  rw [realization149.ccRingTrace, contract149, cfring, List.reverse_reverse,
    realization149.ring, cpring149, faces149.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid149 : (cfmap selected149).map.ValidContract
    (cfring selected149) (cfcontract selected149) := by
  have hs : (contractCtree selected149).isSome = true := by decide +kernel
  cases hc : contractCtree selected149 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected187 : Config := { cf187 with contract := [25, 30, 33] }
def program187 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 1,
  .fork, .rotate 6, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 6, .fork, .fork, .fork, .rotate 3,
  .fork, .rotate 1, .fork, .fork]
theorem reference187 : evaluate program187 = cfmap selected187 := evaluate_eq _
def table187 : Data 94 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwvyx{z}|"
  nodes := "%/!T#Y+;',) *d-\"5I1<36&?7h9(4l=8ESAFC0DwG2OcKPM@" ++
    "NsQB$gUZW_Xx[`]J^paL.keV:oif>}mjbtqRr{uH\\|yvzn"
  faces := "\"+$/ T(6*;&,.)!d2E4I0<85:?'h>37lBODS@FHC1wL_NcJP" ++
    "RMAsV#Xg%Z\\W^xY`b]Kpf-Ukj9eon=i}raQtvqG{z[u|my"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered187 : numbered program187 = table187.map := by
  apply table187.eq_of_tables
  decide +kernel
def vertex187 : Fin 94 → Fin 21 := lookup ("LKLOLMJIJPJKKPKOGFGRGHIHIQIPHRHQEDETEFFTFRCBCUCD" ++
    "DUDTMOMNMAANASABBSBUOPONPQPNQRQNUSUTTSTRSNSRRN")
def representative187 : Fin 21 → Fin 94 := lookupBase 32 "YKJA@105'&! %W#)93]CM"
def graph187 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table187.map vertex187
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph187.Adj := by unfold graph187; infer_instance
def faces187 : ConfigurationFaceGraph.Presentation table187.map graph187 where
  vertex := vertex187
  representative := representative187
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization187 : Realization (cfmap selected187) table187 0 :=
  reference187 ▸
    ({
      numbering := (index program187).symm
      map_eq := numbered187
      point_eq := by decide +kernel } : Realization (evaluate program187) table187 0)
def ring187 : List (Fin 94) := [5, 0, 11, 6, 22, 21, 16, 37, 32, 47, 42, 63, 57]
def boundary187 : List (Fin 21) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
theorem cpring187 : table187.map.cpring 0 = ring187 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace187 (et : List Color) :
    (cfmap selected187).map.RingTrace (cfring selected187).reverse et ↔
      KempeBoundarySplit.GraphTrace graph187 boundary187.reverse et := by
  rw [cfring, List.reverse_reverse, realization187.forwardRingTrace,
    cpring187, faces187.ringTrace_iff]
  rfl
def darts187 : List (Fin 94) := [60, 79, 91]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration187 : (ctrenum selected187.prog).map realization187.numbering =
    numberedKernelEdges program187 :=
  Realization.map_numbering_of_heq (n := 94) (t := table187) (p := 0)
    {
      numbering := (index program187).symm
      map_eq := numbered187
      point_eq := by decide +kernel } reference187 (kernelEdges_heq program187)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract187 : (cfcontract selected187).map realization187.numbering =
    darts187 := by
  unfold cfcontract
  erw [← listMask_map, enumeration187]
  decide +kernel
theorem contractTrace187 (et : List Color) :
    (cfmap selected187).map.CcRingTrace (cfcontract selected187)
      (cfring selected187).reverse et ↔
      ∃ k : faces187.ContractAssignment darts187,
        et = trace (boundary187.reverse.map k.val) := by
  rw [realization187.ccRingTrace, contract187, cfring, List.reverse_reverse,
    realization187.ring, cpring187, faces187.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid187 : (cfmap selected187).map.ValidContract
    (cfring selected187) (cfcontract selected187) := by
  have hs : (contractCtree selected187).isSome = true := by decide +kernel
  cases hc : contractCtree selected187 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected188 : Config := { cf188 with contract := [32] }
def program188 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 3, .join, .rotate 11, .fork, .rotate 3,
  .join, .rotate 10, .fork, .rotate 5, .join, .rotate 7,
  .join, .rotate 1, .join, .rotate 1, .fork, .rotate 2,
  .fork, .rotate 3, .fork, .rotate 5, .fork, .fork,
  .rotate 3, .fork, .rotate 1, .fork, .rotate 1, .fork]
theorem reference188 : evaluate program188 = cfmap selected188 := evaluate_eq _
def table188 : Data 94 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwvyx{z}|"
  nodes := "%5!<#6+c',)1*}-2/ 0d3\";?7F9@$g=8EIAPCU:sGBO_K`M&" ++
    "DwQVS[TlW\\YJZh]LNka(4pe>^oibX{mjftqHrxuRv|ynz."
  faces := "\"1$5 <(O*c&,.)0}+24/!d8%:?6F>#7gB;DI@PH9AsL[N_J`" ++
    "RCTwEVXSZlU\\^YKhbM'kf3=pj]aonWi{reGtvqQxzum|-y"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered188 : numbered program188 = table188.map := by
  apply table188.eq_of_tables
  decide +kernel
def vertex188 : Fin 94 → Fin 21 := lookup ("LMLOLKBCBSBAASANAMMNMOJKJPJIKOKPHIHQHGIPIQDEDUDC" ++
    "GQGRGFFRFTFEETEUCUCSONOPUTUSTRTSPNPQQNQRRNRSSN")
def representative188 : Fin 21 → Fin 94 := lookupBase 32 "+&'JKUE@;6% !/#9CS)YM"
def graph188 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table188.map vertex188
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph188.Adj := by unfold graph188; infer_instance
def faces188 : ConfigurationFaceGraph.Presentation table188.map graph188 where
  vertex := vertex188
  representative := representative188
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization188 : Realization (cfmap selected188) table188 0 :=
  reference188 ▸
    ({
      numbering := (index program188).symm
      map_eq := numbered188
      point_eq := by decide +kernel } : Realization (evaluate program188) table188 0)
def ring188 : List (Fin 94) := [5, 0, 17, 11, 6, 47, 42, 59, 53, 37, 32, 27, 22]
def boundary188 : List (Fin 21) := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 12, 11, 10]
theorem cpring188 : table188.map.cpring 0 = ring188 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace188 (et : List Color) :
    (cfmap selected188).map.RingTrace (cfring selected188).reverse et ↔
      KempeBoundarySplit.GraphTrace graph188 boundary188.reverse et := by
  rw [cfring, List.reverse_reverse, realization188.forwardRingTrace,
    cpring188, faces188.ringTrace_iff]
  rfl
def darts188 : List (Fin 94) := [84]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration188 : (ctrenum selected188.prog).map realization188.numbering =
    numberedKernelEdges program188 :=
  Realization.map_numbering_of_heq (n := 94) (t := table188) (p := 0)
    {
      numbering := (index program188).symm
      map_eq := numbered188
      point_eq := by decide +kernel } reference188 (kernelEdges_heq program188)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract188 : (cfcontract selected188).map realization188.numbering =
    darts188 := by
  unfold cfcontract
  erw [← listMask_map, enumeration188]
  decide +kernel
theorem contractTrace188 (et : List Color) :
    (cfmap selected188).map.CcRingTrace (cfcontract selected188)
      (cfring selected188).reverse et ↔
      ∃ k : faces188.ContractAssignment darts188,
        et = trace (boundary188.reverse.map k.val) := by
  rw [realization188.ccRingTrace, contract188, cfring, List.reverse_reverse,
    realization188.ring, cpring188, faces188.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid188 : (cfmap selected188).map.ValidContract
    (cfring selected188) (cfcontract selected188) := by
  have hs : (contractCtree selected188).isSome = true := by decide +kernel
  cases hc : contractCtree selected188 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected244 : Config := { cf244 with contract := [11, 12, 32] }
def program244 : List Step := [
  .join, .rotate 3, .join, .rotate 11, .join, .rotate 11,
  .fork, .rotate 7, .join, .rotate 3, .join, .rotate 10,
  .join, .rotate 10, .fork, .rotate 7, .join, .rotate 2,
  .join, .rotate 9, .fork, .rotate 8, .fork, .rotate 6,
  .fork, .fork, .fork, .rotate 3, .fork, .rotate 1,
  .fork, .rotate 2, .fork]
theorem reference244 : evaluate program244 = cfmap selected244 := evaluate_eq _
def table244 : Data 90 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwvyx"
  nodes := "%A!2#,+1'\\)L&5-w/($c3.;W7H9B G=`?\"<KCdE>:hIDQ_MX" ++
    "OR6[SsU8PoYT*l]N@ga4FkebJtif^pmZnyqVjxu0vr"
  faces := "\"<$A 2(,*1&\\.%05'w4#-c8R:W6H>B@G!`D;FK=dJ9ChN+P_" ++
    "LXTQV[7sZOSo^)Mlb?3gfEakjIetn]YprmUyvi/xqu"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered244 : numbered program244 = table244.map := by
  apply table244.eq_of_tables
  decide +kernel
def vertex244 : Fin 90 → Fin 20 := lookup ("KJKNKLBABRBCALAMARLNLMGFGQGHJIJOJNIHIPIOHQHPDCDT" ++
    "DEFEFSFQETESCRCTNONMOPOMPQPMTRTSSRSQMQMRRQ")
def representative244 : Fin 20 → Fin 90 := lookupBase 32 "'&+LQ76;=! %/#?E9)UO"
def graph244 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table244.map vertex244
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph244.Adj := by unfold graph244; infer_instance
def faces244 : ConfigurationFaceGraph.Presentation table244.map graph244 where
  vertex := vertex244
  representative := representative244
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization244 : Realization (cfmap selected244) table244 0 :=
  reference244 ▸
    ({
      numbering := (index program244).symm
      map_eq := numbered244
      point_eq := by decide +kernel } : Realization (evaluate program244) table244 0)
def ring244 : List (Fin 90) := [5, 0, 28, 34, 27, 22, 50, 49, 44, 11, 6, 12]
def boundary244 : List (Fin 20) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
theorem cpring244 : table244.map.cpring 0 = ring244 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace244 (et : List Color) :
    (cfmap selected244).map.RingTrace (cfring selected244).reverse et ↔
      KempeBoundarySplit.GraphTrace graph244 boundary244.reverse et := by
  rw [cfring, List.reverse_reverse, realization244.forwardRingTrace,
    cpring244, faces244.ringTrace_iff]
  rfl
def darts244 : List (Fin 90) := [40, 55, 89]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration244 : (ctrenum selected244.prog).map realization244.numbering =
    numberedKernelEdges program244 :=
  Realization.map_numbering_of_heq (n := 90) (t := table244) (p := 0)
    {
      numbering := (index program244).symm
      map_eq := numbered244
      point_eq := by decide +kernel } reference244 (kernelEdges_heq program244)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract244 : (cfcontract selected244).map realization244.numbering =
    darts244 := by
  unfold cfcontract
  erw [← listMask_map, enumeration244]
  decide +kernel
theorem contractTrace244 (et : List Color) :
    (cfmap selected244).map.CcRingTrace (cfcontract selected244)
      (cfring selected244).reverse et ↔
      ∃ k : faces244.ContractAssignment darts244,
        et = trace (boundary244.reverse.map k.val) := by
  rw [realization244.ccRingTrace, contract244, cfring, List.reverse_reverse,
    realization244.ring, cpring244, faces244.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid244 : (cfmap selected244).map.ValidContract
    (cfring selected244) (cfcontract selected244) := by
  have hs : (contractCtree selected244).isSome = true := by decide +kernel
  cases hc : contractCtree selected244 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected254 : Config := { cf254 with contract := [11, 12, 33] }
def program254 : List Step := [
  .join, .rotate 3, .join, .rotate 12, .join, .rotate 12,
  .fork, .rotate 8, .join, .rotate 3, .join, .rotate 11,
  .join, .rotate 11, .fork, .rotate 9, .join, .rotate 1,
  .fork, .rotate 8, .join, .rotate 1, .fork, .rotate 8,
  .fork, .rotate 6, .fork, .fork, .fork, .rotate 3,
  .fork, .rotate 1, .fork, .rotate 2, .fork]
theorem reference254 : evaluate program254 = cfmap selected254 := evaluate_eq _
def table254 : Data 94 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwvyx{z}|"
  nodes := "%A!2#,+1'`)V&5-{/($g3.;U7H9B G=d?\"<KChE>:lIDQ_MR" ++
    "O6PwS8[cW\\YLZs]N*paX@ke4FoifJxmjbtq^r}uTn|y0zv"
  faces := "\"<$A 2(,*1&`.%05'{4#-g8Q:U6H>B@G!dD;FK=hJ9ClN[P_" ++
    "LRTO7wX+ZcV\\^YMsb)Wpf?3kjEeonIixra]tvqS}zm/|uy"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered254 : numbered program254 = table254.map := by
  apply table254.eq_of_tables
  decide +kernel
def vertex254 : Fin 94 → Fin 21 := lookup ("LKLOLMBABSBCAMANASMOMNHGHRHIKJKPKOJIJQJPIRIQFEFT" ++
    "FGGTGRDCDUDEEUETCSCUOPONPQPNQRQNUSUTTSTRNRNSSR")
def representative254 : Fin 21 → Fin 94 := lookupBase 32 "'&+VML76;=! %/#?E9)OY"
def graph254 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table254.map vertex254
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph254.Adj := by unfold graph254; infer_instance
def faces254 : ConfigurationFaceGraph.Presentation table254.map graph254 where
  vertex := vertex254
  representative := representative254
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization254 : Realization (cfmap selected254) table254 0 :=
  reference254 ▸
    ({
      numbering := (index program254).symm
      map_eq := numbered254
      point_eq := by decide +kernel } : Realization (evaluate program254) table254 0)
def ring254 : List (Fin 94) := [5, 0, 28, 34, 27, 22, 49, 44, 59, 54, 11, 6, 12]
def boundary254 : List (Fin 21) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
theorem cpring254 : table254.map.cpring 0 = ring254 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace254 (et : List Color) :
    (cfmap selected254).map.RingTrace (cfring selected254).reverse et ↔
      KempeBoundarySplit.GraphTrace graph254 boundary254.reverse et := by
  rw [cfring, List.reverse_reverse, realization254.forwardRingTrace,
    cpring254, faces254.ringTrace_iff]
  rfl
def darts254 : List (Fin 94) := [40, 53, 93]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration254 : (ctrenum selected254.prog).map realization254.numbering =
    numberedKernelEdges program254 :=
  Realization.map_numbering_of_heq (n := 94) (t := table254) (p := 0)
    {
      numbering := (index program254).symm
      map_eq := numbered254
      point_eq := by decide +kernel } reference254 (kernelEdges_heq program254)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract254 : (cfcontract selected254).map realization254.numbering =
    darts254 := by
  unfold cfcontract
  erw [← listMask_map, enumeration254]
  decide +kernel
theorem contractTrace254 (et : List Color) :
    (cfmap selected254).map.CcRingTrace (cfcontract selected254)
      (cfring selected254).reverse et ↔
      ∃ k : faces254.ContractAssignment darts254,
        et = trace (boundary254.reverse.map k.val) := by
  rw [realization254.ccRingTrace, contract254, cfring, List.reverse_reverse,
    realization254.ring, cpring254, faces254.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid254 : (cfmap selected254).map.ValidContract
    (cfring selected254) (cfcontract selected254) := by
  have hs : (contractCtree selected254).isSome = true := by decide +kernel
  cases hc : contractCtree selected254 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected361 : Config := { cf361 with contract := [17] }
def program361 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 6,
  .join, .rotate 4, .join, .rotate 10, .join, .rotate 10,
  .join, .rotate 10, .fork, .rotate 8, .join, .rotate 1,
  .fork, .rotate 7, .join, .rotate 1, .fork, .rotate 6,
  .fork, .fork, .fork, .rotate 3, .fork, .rotate 1,
  .fork, .rotate 1, .fork]
theorem reference361 : evaluate program361 = cfmap selected361 := evaluate_eq _
def table361 : Data 90 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwvyx"
  nodes := "%/!V#[+;',) *c-\"5U1H3B&A7`9(6G=d?8<KChE>4sIDQ_MR" ++
    "O0PoS2$yW\\YLZl]N:ga.@kebFwif^pmTntqJrxujvX"
  faces := "\"+$/ V(6*;&,.)!c2Q4U0H8<:A'`>B@G7dD5FK=hJ3CsN[P_" ++
    "LRTO1oX#Zy%\\^YMlb9-gf?akjEewn]SprmItvqixWu"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered361 : numbered program361 = table361.map := by
  apply table361.eq_of_tables
  decide +kernel
def vertex361 : Fin 90 → Fin 20 := lookup ("LKLMLAJIJNJKKNKMEDESEFIHIOINHGHPHOGFGQGPFSFQCBCT" ++
    "CDDTDSAMARABBRBTNONMOPOMPQPMTRTSSRSQQRQMMR")
def representative361 : Fin 20 → Fin 90 := lookupBase 32 "%ML105=7'&! #)9?EY3O"
def graph361 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table361.map vertex361
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph361.Adj := by unfold graph361; infer_instance
def faces361 : ConfigurationFaceGraph.Presentation table361.map graph361 where
  vertex := vertex361
  representative := representative361
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization361 : Realization (cfmap selected361) table361 0 :=
  reference361 ▸
    ({
      numbering := (index program361).symm
      map_eq := numbered361
      point_eq := by decide +kernel } : Realization (evaluate program361) table361 0)
def ring361 : List (Fin 90) := [5, 0, 11, 6, 22, 28, 34, 21, 16, 49, 44, 59]
def boundary361 : List (Fin 20) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]
theorem cpring361 : table361.map.cpring 0 = ring361 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace361 (et : List Color) :
    (cfmap selected361).map.RingTrace (cfring selected361).reverse et ↔
      KempeBoundarySplit.GraphTrace graph361 boundary361.reverse et := by
  rw [cfring, List.reverse_reverse, realization361.forwardRingTrace,
    cpring361, faces361.ringTrace_iff]
  rfl
def darts361 : List (Fin 90) := [72]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration361 : (ctrenum selected361.prog).map realization361.numbering =
    numberedKernelEdges program361 :=
  Realization.map_numbering_of_heq (n := 90) (t := table361) (p := 0)
    {
      numbering := (index program361).symm
      map_eq := numbered361
      point_eq := by decide +kernel } reference361 (kernelEdges_heq program361)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract361 : (cfcontract selected361).map realization361.numbering =
    darts361 := by
  unfold cfcontract
  erw [← listMask_map, enumeration361]
  decide +kernel
theorem contractTrace361 (et : List Color) :
    (cfmap selected361).map.CcRingTrace (cfcontract selected361)
      (cfring selected361).reverse et ↔
      ∃ k : faces361.ContractAssignment darts361,
        et = trace (boundary361.reverse.map k.val) := by
  rw [realization361.ccRingTrace, contract361, cfring, List.reverse_reverse,
    realization361.ring, cpring361, faces361.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid361 : (cfmap selected361).map.ValidContract
    (cfring selected361) (cfcontract selected361) := by
  have hs : (contractCtree selected361).isSome = true := by decide +kernel
  cases hc : contractCtree selected361 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected378 : Config := { cf378 with contract := [18] }
def program378 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 8,
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 1,
  .fork, .rotate 6, .fork, .fork, .rotate 3, .fork,
  .rotate 3, .fork, .rotate 3, .fork, .rotate 1, .fork]
theorem reference378 : evaluate program378 = cfmap selected378 := evaluate_eq _
def table378 : Data 94 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwvyx{z}|"
  nodes := "%/!Z#_+;',) *g-\"5K1<36&?7d9(4h=8EYALCF0OGpI2DwMH" ++
    "UcQVS@ToWB$}[`]P^laR:ke.>sifbtmXJ{qjnxuNv|yrz\\"
  faces := "\"+$/ Z(6*;&,.)!g2F4K0<85:?'d>37hBUDY@LHEJO1pNCGw" ++
    "R_TcPVXSAo\\#^}%`b]Qlf9-kj=esnaWtrIi{vmMxzuq|[y"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered378 : numbered program378 = table378.map := by
  apply table378.eq_of_tables
  decide +kernel
def vertex378 : Fin 94 → Fin 21 := lookup ("MLMNMAKJKOKLLOLNHGHQHIJIJPJOIQIPEDETEFGFGRGQFTFR" ++
    "CBCUCDDUDTANASABBSBUOPONPQPNUSUTQRQNTSTRRSRNNS")
def representative378 : Fin 21 → Fin 94 := lookupBase 32 "%QPA@E105'&! #)93I]CS"
def graph378 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table378.map vertex378
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph378.Adj := by unfold graph378; infer_instance
def faces378 : ConfigurationFaceGraph.Presentation table378.map graph378 where
  vertex := vertex378
  representative := representative378
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization378 : Realization (cfmap selected378) table378 0 :=
  reference378 ▸
    ({
      numbering := (index program378).symm
      map_eq := numbered378
      point_eq := by decide +kernel } : Realization (evaluate program378) table378 0)
def ring378 : List (Fin 94) := [5, 0, 11, 6, 22, 21, 16, 38, 37, 32, 53, 48, 63]
def boundary378 : List (Fin 21) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0]
theorem cpring378 : table378.map.cpring 0 = ring378 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace378 (et : List Color) :
    (cfmap selected378).map.RingTrace (cfring selected378).reverse et ↔
      KempeBoundarySplit.GraphTrace graph378 boundary378.reverse et := by
  rw [cfring, List.reverse_reverse, realization378.forwardRingTrace,
    cpring378, faces378.ringTrace_iff]
  rfl
def darts378 : List (Fin 94) := [80]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration378 : (ctrenum selected378.prog).map realization378.numbering =
    numberedKernelEdges program378 :=
  Realization.map_numbering_of_heq (n := 94) (t := table378) (p := 0)
    {
      numbering := (index program378).symm
      map_eq := numbered378
      point_eq := by decide +kernel } reference378 (kernelEdges_heq program378)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract378 : (cfcontract selected378).map realization378.numbering =
    darts378 := by
  unfold cfcontract
  erw [← listMask_map, enumeration378]
  decide +kernel
theorem contractTrace378 (et : List Color) :
    (cfmap selected378).map.CcRingTrace (cfcontract selected378)
      (cfring selected378).reverse et ↔
      ∃ k : faces378.ContractAssignment darts378,
        et = trace (boundary378.reverse.map k.val) := by
  rw [realization378.ccRingTrace, contract378, cfring, List.reverse_reverse,
    realization378.ring, cpring378, faces378.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid378 : (cfmap selected378).map.ValidContract
    (cfring selected378) (cfcontract selected378) := by
  have hs : (contractCtree selected378).isSome = true := by decide +kernel
  cases hc : contractCtree selected378 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected414 : Config := { cf414 with contract := [26] }
def program414 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 5,
  .join, .rotate 8, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 3, .join, .rotate 9, .fork, .rotate 3,
  .join, .rotate 8, .fork, .rotate 4, .fork, .rotate 1,
  .fork, .rotate 1, .fork, .rotate 4, .join, .rotate 4,
  .fork, .fork, .rotate 1, .fork]
theorem reference414 : evaluate program414 = cfmap selected414 := evaluate_eq _
def table414 : Data 90 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwvyx"
  nodes := "%k!,#&+/'6);$Z-(5E1L3F*]7<9A:a=B?0@eC2KOGVIP4pMH" ++
    "UYQfS JlWR.^[8\\b_>`ycDTogwi\"XsmhNtqnrxujvd"
  faces := "\"U$k ,(%*/&6.#'Z2A4E0L8):]+<>9@a;BD?1eH5JOFVN3Gp" ++
    "RKTYPfXIQl\\-7^`[=bd_CyhSjo!wnWgsrMmtvqixcu"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered414 : numbered program414 = table414.map := by
  apply table414.eq_of_tables
  decide +kernel
def vertex414 : Fin 90 → Fin 20 := lookup ("LALMLKJKJNJIKMKNFGFQFEINIOIHHOHPHGGPGQDEDSDCEQES" ++
    "BCBTBACSCTNMNOOMOPPMPQATARAMTSTRSQSRRQRMMQ")
def representative414 : Fin 20 → Fin 90 := lookupBase 32 "!PKF501;+&% #)9?3iIS"
def graph414 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table414.map vertex414
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph414.Adj := by unfold graph414; infer_instance
def faces414 : ConfigurationFaceGraph.Presentation table414.map graph414 where
  vertex := vertex414
  representative := representative414
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization414 : Realization (cfmap selected414) table414 0 :=
  reference414 ▸
    ({
      numbering := (index program414).symm
      map_eq := numbered414
      point_eq := by decide +kernel } : Realization (evaluate program414) table414 0)
def ring414 : List (Fin 90) := [5, 0, 53, 48, 43, 38, 21, 16, 33, 27, 11, 6]
def boundary414 : List (Fin 20) := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 10]
theorem cpring414 : table414.map.cpring 0 = ring414 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace414 (et : List Color) :
    (cfmap selected414).map.RingTrace (cfring selected414).reverse et ↔
      KempeBoundarySplit.GraphTrace graph414 boundary414.reverse et := by
  rw [cfring, List.reverse_reverse, realization414.forwardRingTrace,
    cpring414, faces414.ringTrace_iff]
  rfl
def darts414 : List (Fin 90) := [66]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration414 : (ctrenum selected414.prog).map realization414.numbering =
    numberedKernelEdges program414 :=
  Realization.map_numbering_of_heq (n := 90) (t := table414) (p := 0)
    {
      numbering := (index program414).symm
      map_eq := numbered414
      point_eq := by decide +kernel } reference414 (kernelEdges_heq program414)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract414 : (cfcontract selected414).map realization414.numbering =
    darts414 := by
  unfold cfcontract
  erw [← listMask_map, enumeration414]
  decide +kernel
theorem contractTrace414 (et : List Color) :
    (cfmap selected414).map.CcRingTrace (cfcontract selected414)
      (cfring selected414).reverse et ↔
      ∃ k : faces414.ContractAssignment darts414,
        et = trace (boundary414.reverse.map k.val) := by
  rw [realization414.ccRingTrace, contract414, cfring, List.reverse_reverse,
    realization414.ring, cpring414, faces414.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid414 : (cfmap selected414).map.ValidContract
    (cfring selected414) (cfcontract selected414) := by
  have hs : (contractCtree selected414).isSome = true := by decide +kernel
  cases hc : contractCtree selected414 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected416 : Config := { cf416 with contract := [24] }
def program416 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 4, .join, .rotate 5,
  .join, .rotate 9, .join, .rotate 9, .join, .rotate 9,
  .join, .rotate 9, .fork, .rotate 8, .fork, .rotate 6,
  .fork, .fork, .fork, .rotate 3, .fork, .rotate 1,
  .fork, .rotate 1, .fork]
theorem reference416 : evaluate program416 = cfmap selected416 := evaluate_eq _
def table416 : Data 90 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwvyx"
  nodes := "%9!,#&+/'\\):$y-(5E163 4c7\"?_;X=R0KA`C2@QGdIBFWMh" ++
    "OHL[SsUN>oYT*l]<Dga8JkebPwif^pmZntqVrxujv."
  faces := "\"5$9 ,(%*/&\\.#'y2@4E0683!c<+>_:XBFDK1`HLJQAdNRPW" ++
    "GhT?V[MsZ=So^);lbC7gfIakjOewn]YprmUtvqix-u"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered416 : numbered program416 = table416.map := by
  apply table416.eq_of_tables
  decide +kernel
def vertex416 : Fin 90 → Fin 20 := lookup ("LKLMLABABRBCAMARJIJNJKKNKMDCDTDEIHIOINHGHPHOGFGQ" ++
    "GPFEFSFQETESCRCTNONMOPOMPQPMTRTSSRSQQRQMMR")
def representative416 : Fin 20 → Fin 90 := lookupBase 32 "%&+:?MGA10! #3CIO)U="
def graph416 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table416.map vertex416
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph416.Adj := by unfold graph416; infer_instance
def faces416 : ConfigurationFaceGraph.Presentation table416.map graph416 where
  vertex := vertex416
  representative := representative416
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization416 : Realization (cfmap selected416) table416 0 :=
  reference416 ▸
    ({
      numbering := (index program416).symm
      map_eq := numbered416
      point_eq := by decide +kernel } : Realization (evaluate program416) table416 0)
def ring416 : List (Fin 90) := [5, 0, 21, 16, 32, 38, 44, 50, 31, 26, 11, 6]
def boundary416 : List (Fin 20) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]
theorem cpring416 : table416.map.cpring 0 = ring416 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace416 (et : List Color) :
    (cfmap selected416).map.RingTrace (cfring selected416).reverse et ↔
      KempeBoundarySplit.GraphTrace graph416 boundary416.reverse et := by
  rw [cfring, List.reverse_reverse, realization416.forwardRingTrace,
    cpring416, faces416.ringTrace_iff]
  rfl
def darts416 : List (Fin 90) := [83]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration416 : (ctrenum selected416.prog).map realization416.numbering =
    numberedKernelEdges program416 :=
  Realization.map_numbering_of_heq (n := 90) (t := table416) (p := 0)
    {
      numbering := (index program416).symm
      map_eq := numbered416
      point_eq := by decide +kernel } reference416 (kernelEdges_heq program416)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract416 : (cfcontract selected416).map realization416.numbering =
    darts416 := by
  unfold cfcontract
  erw [← listMask_map, enumeration416]
  decide +kernel
theorem contractTrace416 (et : List Color) :
    (cfmap selected416).map.CcRingTrace (cfcontract selected416)
      (cfring selected416).reverse et ↔
      ∃ k : faces416.ContractAssignment darts416,
        et = trace (boundary416.reverse.map k.val) := by
  rw [realization416.ccRingTrace, contract416, cfring, List.reverse_reverse,
    realization416.ring, cpring416, faces416.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid416 : (cfmap selected416).map.ValidContract
    (cfring selected416) (cfcontract selected416) := by
  have hs : (contractCtree selected416).isSome = true := by decide +kernel
  cases hc : contractCtree selected416 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected430 : Config := { cf430 with contract := [30] }
def program430 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 1,
  .fork, .rotate 5, .join, .rotate 8, .fork, .rotate 6,
  .fork, .rotate 6, .join, .rotate 1, .fork, .rotate 4,
  .join, .rotate 1, .join, .rotate 1, .fork, .rotate 3,
  .fork, .rotate 1, .fork, .rotate 1, .fork]
theorem reference430 : evaluate program430 = cfmap selected430 := evaluate_eq _
def table430 : Data 90 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwvyx"
  nodes := "%9!,#&+/'J)D$y-(5C163 4Q7\"?W;@=0>NA2IME\\Ga*lKFB[" ++
    "O8:gSXU<VkYPHo]b_R`scheTfwiZLpm^ntqdrxujv."
  faces := "\"5$9 ,(%*/&J.#'y2?4C0683!Q<R>W:@B=1NF+HMD\\L)ElPA" ++
    "7[TaVg;XZUOk^G`oIbd_fsShjeYwnK]prmctvqix-u"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered430 : numbered program430 = table430.map := by
  apply table430.eq_of_tables
  decide +kernel
def vertex430 : Fin 90 → Fin 20 := lookup ("LKLMLABABRBCAMARJIJNJKKNKMHGHOHIIOINDCDTDECRCTNO" ++
    "NMGFGPGOOPOMETESEFFSFQFPPQPMTRTSSRSQQRQMMR")
def representative430 : Fin 20 → Fin 90 := lookupBase 32 "%&+DIS;:10! #3=Ue)_G"
def graph430 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table430.map vertex430
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph430.Adj := by unfold graph430; infer_instance
def faces430 : ConfigurationFaceGraph.Presentation table430.map graph430 where
  vertex := vertex430
  representative := representative430
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization430 : Realization (cfmap selected430) table430 0 :=
  reference430 ▸
    ({
      numbering := (index program430).symm
      map_eq := numbered430
      point_eq := by decide +kernel } : Realization (evaluate program430) table430 0)
def ring430 : List (Fin 90) := [5, 0, 21, 16, 31, 26, 50, 65, 41, 36, 11, 6]
def boundary430 : List (Fin 20) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]
theorem cpring430 : table430.map.cpring 0 = ring430 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace430 (et : List Color) :
    (cfmap selected430).map.RingTrace (cfring selected430).reverse et ↔
      KempeBoundarySplit.GraphTrace graph430 boundary430.reverse et := by
  rw [cfring, List.reverse_reverse, realization430.forwardRingTrace,
    cpring430, faces430.ringTrace_iff]
  rfl
def darts430 : List (Fin 90) := [87]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration430 : (ctrenum selected430.prog).map realization430.numbering =
    numberedKernelEdges program430 :=
  Realization.map_numbering_of_heq (n := 90) (t := table430) (p := 0)
    {
      numbering := (index program430).symm
      map_eq := numbered430
      point_eq := by decide +kernel } reference430 (kernelEdges_heq program430)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract430 : (cfcontract selected430).map realization430.numbering =
    darts430 := by
  unfold cfcontract
  erw [← listMask_map, enumeration430]
  decide +kernel
theorem contractTrace430 (et : List Color) :
    (cfmap selected430).map.CcRingTrace (cfcontract selected430)
      (cfring selected430).reverse et ↔
      ∃ k : faces430.ContractAssignment darts430,
        et = trace (boundary430.reverse.map k.val) := by
  rw [realization430.ccRingTrace, contract430, cfring, List.reverse_reverse,
    realization430.ring, cpring430, faces430.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid430 : (cfmap selected430).map.ValidContract
    (cfring selected430) (cfcontract selected430) := by
  have hs : (contractCtree selected430).isSome = true := by decide +kernel
  cases hc : contractCtree selected430 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected445 : Config := { cf445 with contract := [23] }
def program445 : List Step := [
  .join, .rotate 2, .join, .rotate 12, .fork, .rotate 10,
  .join, .rotate 1, .fork, .rotate 6, .join, .rotate 4,
  .join, .rotate 10, .join, .rotate 10, .join, .rotate 10,
  .fork, .rotate 8, .join, .rotate 1, .fork, .rotate 8,
  .fork, .rotate 6, .fork, .fork, .fork, .rotate 3,
  .fork, .rotate 1, .fork, .rotate 1, .fork]
theorem reference445 : evaluate program445 = cfmap selected445 := evaluate_eq _
def table445 : Data 94 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwvyx{z}|"
  nodes := "%9!,#&+/'`)V$}-(5E163 4g7\"?_;R=L0KAdC2@QGhIBFUMl" ++
    "OH>wSN[cW\\Y:Zs]<*paXDke8JoifP{mjbtq^rxuTv|ynz."
  faces := "\"5$9 ,(%*/&`.#'}2@4E0683!g<[>_:RBFDK1dHLJQAhN?PU" ++
    "GlT=MwX+ZcV\\^Y;sb)WpfC7kjIeonOi{ra]tvqSxzum|-y"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered445 : numbered program445 = table445.map := by
  apply table445.eq_of_tables
  decide +kernel
def vertex445 : Fin 94 → Fin 21 := lookup ("MLMNMABABSBCANASKJKOKLLOLNFEFTFGJIJPJOIHIQIPHGHR" ++
    "HQGTGRDCDUDEEUETCSCUOPONPQPNQRQNUSUTTSTRRSRNNS")
def representative445 : Fin 21 → Fin 94 := lookupBase 32 "%&+V;:?GA10! #3CIO)=Y"
def graph445 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table445.map vertex445
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph445.Adj := by unfold graph445; infer_instance
def faces445 : ConfigurationFaceGraph.Presentation table445.map graph445 where
  vertex := vertex445
  representative := representative445
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization445 : Realization (cfmap selected445) table445 0 :=
  reference445 ▸
    ({
      numbering := (index program445).symm
      map_eq := numbered445
      point_eq := by decide +kernel } : Realization (evaluate program445) table445 0)
def ring445 : List (Fin 94) := [5, 0, 21, 16, 32, 38, 44, 31, 26, 59, 54, 11, 6]
def boundary445 : List (Fin 21) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0]
theorem cpring445 : table445.map.cpring 0 = ring445 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace445 (et : List Color) :
    (cfmap selected445).map.RingTrace (cfring selected445).reverse et ↔
      KempeBoundarySplit.GraphTrace graph445 boundary445.reverse et := by
  rw [cfring, List.reverse_reverse, realization445.forwardRingTrace,
    cpring445, faces445.ringTrace_iff]
  rfl
def darts445 : List (Fin 94) := [87]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration445 : (ctrenum selected445.prog).map realization445.numbering =
    numberedKernelEdges program445 :=
  Realization.map_numbering_of_heq (n := 94) (t := table445) (p := 0)
    {
      numbering := (index program445).symm
      map_eq := numbered445
      point_eq := by decide +kernel } reference445 (kernelEdges_heq program445)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract445 : (cfcontract selected445).map realization445.numbering =
    darts445 := by
  unfold cfcontract
  erw [← listMask_map, enumeration445]
  decide +kernel
theorem contractTrace445 (et : List Color) :
    (cfmap selected445).map.CcRingTrace (cfcontract selected445)
      (cfring selected445).reverse et ↔
      ∃ k : faces445.ContractAssignment darts445,
        et = trace (boundary445.reverse.map k.val) := by
  rw [realization445.ccRingTrace, contract445, cfring, List.reverse_reverse,
    realization445.ring, cpring445, faces445.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid445 : (cfmap selected445).map.ValidContract
    (cfring selected445) (cfcontract selected445) := by
  have hs : (contractCtree selected445).isSome = true := by decide +kernel
  cases hc : contractCtree selected445 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected455 : Config := { cf455 with contract := [27] }
def program455 : List Step := [
  .join, .rotate 2, .join, .rotate 12, .fork, .rotate 3,
  .join, .rotate 11, .fork, .rotate 4, .join, .rotate 9,
  .join, .rotate 1, .fork, .rotate 3, .join, .rotate 9,
  .fork, .rotate 3, .join, .rotate 8, .fork, .rotate 4,
  .fork, .rotate 1, .fork, .rotate 1, .fork, .rotate 4,
  .join, .rotate 4, .fork, .fork, .rotate 1, .fork]
theorem reference455 : evaluate program455 = cfmap selected455 := evaluate_eq _
def table455 : Data 94 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwvyx{z}|"
  nodes := "%o!,#&+/'6)0$^-(591@3E*a72?I;P=J4eAFC:DiG<OSKZMT" ++
    ">tQLY]UjW Np[V.b_8`fcBd}gHXsk{m\"\\wqlRxurv|ynzh"
  faces := "\"Y$o ,(%*/&6.#'^2+490@8)1a<E>I:PB3De5FHC;iL?NSJZ" ++
    "R=KtVOX]Tj\\MUp`-7bd_AfhcG}lWns!{r[kwvQqxzum|gy"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered455 : numbered program455 = table455.map := by
  apply table455.eq_of_tables
  decide +kernel
def vertex455 : Fin 94 → Fin 21 := lookup ("MAMNMLKLKOKJLNLOIJIPIHJOJPFGFRFEHPHQHGGQGRDEDTDC" ++
    "ERETBCBUBACTCUONOPPNPQQNQRAUASANUTUSTRTSSRSNNR")
def representative455 : Fin 21 → Fin 94 := lookupBase 32 "!TOJ?:;50+&% #)3C=mMW"
def graph455 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table455.map vertex455
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph455.Adj := by unfold graph455; infer_instance
def faces455 : ConfigurationFaceGraph.Presentation table455.map graph455 where
  vertex := vertex455
  representative := representative455
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization455 : Realization (cfmap selected455) table455 0 :=
  reference455 ▸
    ({
      numbering := (index program455).symm
      map_eq := numbered455
      point_eq := by decide +kernel } : Realization (evaluate program455) table455 0)
def ring455 : List (Fin 94) := [5, 0, 57, 52, 47, 42, 31, 26, 37, 21, 16, 11, 6]
def boundary455 : List (Fin 21) := [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 12, 11]
theorem cpring455 : table455.map.cpring 0 = ring455 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace455 (et : List Color) :
    (cfmap selected455).map.RingTrace (cfring selected455).reverse et ↔
      KempeBoundarySplit.GraphTrace graph455 boundary455.reverse et := by
  rw [cfring, List.reverse_reverse, realization455.forwardRingTrace,
    cpring455, faces455.ringTrace_iff]
  rfl
def darts455 : List (Fin 94) := [70]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration455 : (ctrenum selected455.prog).map realization455.numbering =
    numberedKernelEdges program455 :=
  Realization.map_numbering_of_heq (n := 94) (t := table455) (p := 0)
    {
      numbering := (index program455).symm
      map_eq := numbered455
      point_eq := by decide +kernel } reference455 (kernelEdges_heq program455)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract455 : (cfcontract selected455).map realization455.numbering =
    darts455 := by
  unfold cfcontract
  erw [← listMask_map, enumeration455]
  decide +kernel
theorem contractTrace455 (et : List Color) :
    (cfmap selected455).map.CcRingTrace (cfcontract selected455)
      (cfring selected455).reverse et ↔
      ∃ k : faces455.ContractAssignment darts455,
        et = trace (boundary455.reverse.map k.val) := by
  rw [realization455.ccRingTrace, contract455, cfring, List.reverse_reverse,
    realization455.ring, cpring455, faces455.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid455 : (cfmap selected455).map.ValidContract
    (cfring selected455) (cfcontract selected455) := by
  have hs : (contractCtree selected455).isSome = true := by decide +kernel
  cases hc : contractCtree selected455 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected456 : Config := { cf456 with contract := [31] }
def program456 : List Step := [
  .join, .rotate 2, .join, .rotate 12, .fork, .rotate 10,
  .join, .rotate 1, .fork, .rotate 9, .join, .rotate 1,
  .fork, .rotate 7, .join, .rotate 8, .join, .rotate 1,
  .fork, .rotate 8, .fork, .rotate 6, .fork, .rotate 6,
  .join, .rotate 1, .fork, .rotate 5, .join, .rotate 1,
  .fork, .rotate 3, .fork, .rotate 1, .fork, .rotate 1,
  .fork]
theorem reference456 : evaluate program456 = cfmap selected456 := evaluate_eq _
def table456 : Data 94 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwvyx{z}|"
  nodes := "%9!,#&+/'T)J$}-(5C163 4[7\"?a;@=0>XA2ISEfG\\OWKPMD" ++
    "NsQF*pULBeY8:k]b_<`ocZHwgli^j{mdVtqRrxuhv|ynz."
  faces := "\"5$9 ,(%*/&T.#'}2?4C0683![<\\>a:@B=1XFOHSDfL+NWJP" ++
    "RMEsV)KpZA7e^I`k;bd_YohGjw]lnic{rUQtvqgxzum|-y"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered456 : numbered program456 = table456.map := by
  apply table456.eq_of_tables
  decide +kernel
def vertex456 : Fin 94 → Fin 21 := lookup ("MLMNMABABSBCANASKJKOKLLOLNIHIPIJJPJOFEFTFGDCDUDE" ++
    "EUETCSCUOPONHGHQHPPQPNGTGRGQQRQNUSUTTSTRRSRNNS")
def representative456 : Fin 21 → Fin 94 := lookupBase 32 "%&+JEDI;:10! #3=_i)GM"
def graph456 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table456.map vertex456
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph456.Adj := by unfold graph456; infer_instance
def faces456 : ConfigurationFaceGraph.Presentation table456.map graph456 where
  vertex := vertex456
  representative := representative456
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization456 : Realization (cfmap selected456) table456 0 :=
  reference456 ▸
    ({
      numbering := (index program456).symm
      map_eq := numbered456
      point_eq := by decide +kernel } : Realization (evaluate program456) table456 0)
def ring456 : List (Fin 94) := [5, 0, 21, 16, 31, 26, 60, 41, 36, 47, 42, 11, 6]
def boundary456 : List (Fin 21) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0]
theorem cpring456 : table456.map.cpring 0 = ring456 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace456 (et : List Color) :
    (cfmap selected456).map.RingTrace (cfring selected456).reverse et ↔
      KempeBoundarySplit.GraphTrace graph456 boundary456.reverse et := by
  rw [cfring, List.reverse_reverse, realization456.forwardRingTrace,
    cpring456, faces456.ringTrace_iff]
  rfl
def darts456 : List (Fin 94) := [91]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration456 : (ctrenum selected456.prog).map realization456.numbering =
    numberedKernelEdges program456 :=
  Realization.map_numbering_of_heq (n := 94) (t := table456) (p := 0)
    {
      numbering := (index program456).symm
      map_eq := numbered456
      point_eq := by decide +kernel } reference456 (kernelEdges_heq program456)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract456 : (cfcontract selected456).map realization456.numbering =
    darts456 := by
  unfold cfcontract
  erw [← listMask_map, enumeration456]
  decide +kernel
theorem contractTrace456 (et : List Color) :
    (cfmap selected456).map.CcRingTrace (cfcontract selected456)
      (cfring selected456).reverse et ↔
      ∃ k : faces456.ContractAssignment darts456,
        et = trace (boundary456.reverse.map k.val) := by
  rw [realization456.ccRingTrace, contract456, cfring, List.reverse_reverse,
    realization456.ring, cpring456, faces456.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid456 : (cfmap selected456).map.ValidContract
    (cfring selected456) (cfcontract selected456) := by
  have hs : (contractCtree selected456).isSome = true := by decide +kernel
  cases hc : contractCtree selected456 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.SkeletonGeneratorInputs
