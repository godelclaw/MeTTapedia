import MettapediaFourColor.ConfigurationContract
import MettapediaFourColor.ExecutableContract
import MettapediaFourColor.BoundaryTriangleContractRepair
import FourColor.Configurations

/-!
# Native maps and contracts for the bounded fan degree step

Four pure-five fan disks and their one-six boundary-triangle extensions
are decoded into complete native permutation tables. The lower contract
retains the upper member's selected interior edge. Every boundary and
selected dart is checked against the pinned reference construction.
These are representation and contract checks, with no colouring table.

The reference mathematics is due to Robertson, Sanders, Seymour and
Thomas, Gonthier and Werner, and Chris Emery.
-/

namespace FourColor.FanDegreeContractInputs

open ExecutableConfiguration ConfigurationTable

set_option maxRecDepth 32768


def selected024 : Config := { cf024 with contract := [18] }
def program024 : List Step := [
  .join, .rotate 2, .join, .rotate 7, .fork, .rotate 5,
  .join, .rotate 1, .fork, .rotate 5, .join, .rotate 5,
  .join, .rotate 5, .fork, .rotate 3, .fork, .fork,
  .fork]
theorem reference024 : evaluate program024 = cfmap selected024 := evaluate_eq _
def table024 : Data 56 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWV"
  nodes := "%9!,#&+/'F)@$W-(5?163 4M7\"0E;J=2:IANC<*RGB>QK8DUOLHVSPT."
  faces := "\"5$9 ,(%*/&F.#'W2:4?0683!M<@>E1JB+DI;NH)ARL=7QPCKUTGOV-S"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered024 : numbered program024 = table024.map := by
  apply table024.eq_of_tables
  decide +kernel
def vertex024 : Fin 56 → Fin 13 := lookup "BCBIBAHAHMHGAIAMDEDJDCCJCIEFEKEJFGFLFKGMGLJKJIKLKILMLIIM"
def representative024 : Fin 13 → Fin 56 := lookupBase 32 "% !01;+&#3=C)"
def graph024 : SimpleGraph (Fin 13) :=
  ConfigurationFaceGraph.graph table024.map vertex024
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph024.Adj := by unfold graph024; infer_instance
def faces024 : ConfigurationFaceGraph.Presentation table024.map graph024 where
  vertex := vertex024
  representative := representative024
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization024 : Realization (cfmap selected024) table024 0 :=
  reference024 ▸
    ({
      numbering := (index program024).symm
      map_eq := numbered024
      point_eq := by decide +kernel } : Realization (evaluate program024) table024 0)
def ring024 : List (Fin 56) := [5, 0, 21, 16, 26, 32, 11, 6]
def boundary024 : List (Fin 13) := [7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring024 : table024.map.cpring 0 = ring024 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace024 (et : List Color) :
    (cfmap selected024).map.RingTrace (cfring selected024).reverse et ↔
      KempeBoundarySplit.GraphTrace graph024 boundary024.reverse et := by
  rw [cfring, List.reverse_reverse, realization024.forwardRingTrace,
    cpring024, faces024.ringTrace_iff]
  rfl
def darts024 : List (Fin 56) := [49]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration024 : (ctrenum selected024.prog).map realization024.numbering =
    numberedKernelEdges program024 :=
  Realization.map_numbering_of_heq (n := 56) (t := table024) (p := 0)
    {
      numbering := (index program024).symm
      map_eq := numbered024
      point_eq := by decide +kernel } reference024 (kernelEdges_heq program024)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract024 : (cfcontract selected024).map realization024.numbering =
    darts024 := by
  unfold cfcontract
  erw [← listMask_map, enumeration024]
  decide +kernel
theorem contractTrace024 (et : List Color) :
    (cfmap selected024).map.CcRingTrace (cfcontract selected024)
      (cfring selected024).reverse et ↔
      ∃ k : faces024.ContractAssignment darts024,
        et = trace (boundary024.reverse.map k.val) := by
  rw [realization024.ccRingTrace, contract024, cfring, List.reverse_reverse,
    realization024.ring, cpring024, faces024.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid024 : (cfmap selected024).map.ValidContract
    (cfring selected024) (cfcontract selected024) := by
  have hs : (contractCtree selected024).isSome = true := by decide +kernel
  cases hc : contractCtree selected024 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected026 : Config := { cf026 with contract := [19] }
def program026 : List Step := [
  .join, .rotate 7, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 7, .fork, .rotate 4, .join, .rotate 5,
  .join, .rotate 1, .fork, .rotate 2, .fork, .rotate 3,
  .fork, .rotate 1, .fork, .rotate 2, .fork]
theorem reference026 : evaluate program026 = cfmap selected026 := evaluate_eq _
def table026 : Data 60 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z"
  nodes := "%/!6#0+M',) *Y-\"591@3E$N72?I;J=&4QAFC:DUG<>VK(8ROBP[SHLZW.XT"
  faces := "\"+$/ 6(?*M&,.)!Y2%490@8#1N<E>I:JB3DQ5FHC;UL='VP7ARTOG[XK-ZSW"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered026 : numbered program026 = table026.map := by
  apply table026.eq_of_tables
  decide +kernel
def vertex026 : Fin 60 → Fin 14 := lookup
  ("BABJBCIHINIAANAJDCDKDECJCKGFGMGHEKELEFFLFMHMHNKJ" ++
  "KLLJLMNMNJJM")
def representative026 : Fin 14 → Fin 60 := lookupBase 32 "! %05;:'&#3C=)"
def graph026 : SimpleGraph (Fin 14) :=
  ConfigurationFaceGraph.graph table026.map vertex026
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph026.Adj := by unfold graph026; infer_instance
def faces026 : ConfigurationFaceGraph.Presentation table026.map graph026 where
  vertex := vertex026
  representative := representative026
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization026 : Realization (cfmap selected026) table026 0 :=
  reference026 ▸
    ({
      numbering := (index program026).symm
      map_eq := numbered026
      point_eq := by decide +kernel } : Realization (evaluate program026) table026 0)
def ring026 : List (Fin 60) := [5, 0, 11, 6, 31, 26, 37, 21, 16]
def boundary026 : List (Fin 14) := [3, 4, 5, 6, 7, 8, 0, 1, 2]
theorem cpring026 : table026.map.cpring 0 = ring026 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace026 (et : List Color) :
    (cfmap selected026).map.RingTrace (cfring selected026).reverse et ↔
      KempeBoundarySplit.GraphTrace graph026 boundary026.reverse et := by
  rw [cfring, List.reverse_reverse, realization026.forwardRingTrace,
    cpring026, faces026.ringTrace_iff]
  rfl
def darts026 : List (Fin 60) := [50]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration026 : (ctrenum selected026.prog).map realization026.numbering =
    numberedKernelEdges program026 :=
  Realization.map_numbering_of_heq (n := 60) (t := table026) (p := 0)
    {
      numbering := (index program026).symm
      map_eq := numbered026
      point_eq := by decide +kernel } reference026 (kernelEdges_heq program026)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract026 : (cfcontract selected026).map realization026.numbering =
    darts026 := by
  unfold cfcontract
  erw [← listMask_map, enumeration026]
  decide +kernel
theorem contractTrace026 (et : List Color) :
    (cfmap selected026).map.CcRingTrace (cfcontract selected026)
      (cfring selected026).reverse et ↔
      ∃ k : faces026.ContractAssignment darts026,
        et = trace (boundary026.reverse.map k.val) := by
  rw [realization026.ccRingTrace, contract026, cfring, List.reverse_reverse,
    realization026.ring, cpring026, faces026.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid026 : (cfmap selected026).map.ValidContract
    (cfring selected026) (cfcontract selected026) := by
  have hs : (contractCtree selected026).isSome = true := by decide +kernel
  cases hc : contractCtree selected026 with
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
def vertex324 : Fin 66 → Fin 15 := lookup
  ("BCBJBAIAIOIHAJAODEDKDCCKCJEFELEKFGFMFLGHGNGMHOHN" ++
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
def vertex327 : Fin 70 → Fin 16 := lookup
  ("BABKBCJIJPJAAPAKDCDLDECKCLHGHOHIELEMEFFMFNFGGNGO" ++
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
def vertex567 : Fin 76 → Fin 17 := lookup
  ("BCBKBAJAJQJIAKAQDEDLDCCLCKEFEMELFGFNFMGHGOGNHIHP" ++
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


def selected570 : Config := { cf570 with contract := [27] }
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
def vertex570 : Fin 80 → Fin 18 := lookup
  ("BABLBCKJKRKAARALDCDMDECLCMIHIQIJEMENEFFNFOFGGOGP" ++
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
def darts570 : List (Fin 80) := [70]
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


def selected622 : Config := { cf622 with contract := [30] }
def program622 : List Step := [
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 8,
  .join, .rotate 8, .join, .rotate 8, .join, .rotate 8,
  .join, .rotate 8, .fork, .rotate 6, .fork, .fork,
  .fork, .fork, .fork, .fork]
theorem reference622 : evaluate program622 = cfmap selected622 := evaluate_eq _
def table622 : Data 86 where
  base := 32
  edges :=
    "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrut"
  nodes :=
    "%9!,#&+/'X)R$u-(5?163 4_7\"0E;\\=2:KA`C<@QGdIBFWMh" ++
    "OHL[SlUN*pYT>c]8Dga^JkebPoifVsmjZtqnr."
  faces :=
    "\"5$9 ,(%*/&X.#'u2:4?0683!_<@>E1\\BFDK;`HLJQAdNRPW" ++
    "GhT+V[MlZ)Sp^=7cbC]gfIakjOeonUisrYmt-q"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered622 : numbered program622 = table622.map := by
  apply table622.eq_of_tables
  decide +kernel
def vertex622 : Fin 86 → Fin 19 := lookup
  ("BCBLBAKAKSKJALASDEDMDCCMCLEFENEMFGFOFNGHGPGOHIHQ" ++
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
def darts622 : List (Fin 86) := [79]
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


def selected623 : Config := { cf623 with contract := [31] }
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
  edges :=
    "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwvyx"
  nodes :=
    "%/!6#0+_',) *w-\"591@3E$`72?[;\\=&4cAFCKDgGLIQJkMR" ++
    "OWPoSXU:VsY<>t](8daBbheHfliNjpmTnyqZ^xu.vr"
  faces :=
    "\"+$/ 6(?*_&,.)!w2%490@8#1`<W>[:\\B3Dc5FHCJgELNIPk" ++
    "KRTOVoQXZU;s^='tb7AdfaGhjeMlniSprmYyv]-xqu"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered623 : numbered program623 = table623.map := by
  apply table623.eq_of_tables
  decide +kernel
def vertex623 : Fin 90 → Fin 20 := lookup
  ("BABMBCLKLTLAATAMDCDNDECMCNJIJSJKENEOEFFOFPFGGPGQ" ++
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
def darts623 : List (Fin 90) := [80]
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


end FourColor.FanDegreeContractInputs
