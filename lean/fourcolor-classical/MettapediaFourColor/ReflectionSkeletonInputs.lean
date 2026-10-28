import MettapediaFourColor.SkeletonFifthInputs
import MettapediaFourColor.SkeletonGeneratorInputs
import MettapediaFourColor.SkeletonSecondInputs
import MettapediaFourColor.SkeletonThirdInputs
import MettapediaFourColor.ConfigurationContract
import MettapediaFourColor.ExecutableContract
import MettapediaFourColor.BoundaryTriangleContractRepair
import FourColor.Configurations

/-!
# Native inputs for reflected boundary-triangle repair

The flat tables retain one ASCII byte per entry. Every complete
permutation table is checked against its native reference
construction. The selected contraction comes from the retained upper
member; it may differ from the lower member's published reducer. No new
colouring table or independent lower-member repair is supplied here.

The reference mathematics is due to Robertson, Sanders, Seymour and
Thomas, Gonthier and Werner, and Chris Emery.
-/

namespace FourColor.ReflectionSkeletonInputs

open ExecutableConfiguration ConfigurationTable

set_option maxRecDepth 32768


def selected018 : Config := { cf018 with contract := [23] }
def program018 : List Step := [
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 6, .join, .rotate 2,
  .join, .rotate 8, .fork, .rotate 6, .join, .rotate 1,
  .fork, .rotate 6, .join, .rotate 6, .fork, .rotate 3,
  .fork, .rotate 3, .fork, .fork, .rotate 1, .fork]
theorem reference018 : evaluate program018 = cfmap selected018 := evaluate_eq _
def table018 : Data 80 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^"
  nodes :=
    "\u0015\u001f\u0011D\u0013:\u001b)\u0017\u001c\u0019\u0010\u001aJ\u001d\u0012" ++
    "%5!&#\u0016$R'\u0018/C+6-0 91V3\".Q72?I;@=*>NA,\u0014ME]G<\u001eUKFB_O8(YSL4" ++
    "ZWTX^[H\\P"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010D\u0018%\u001a)\u0016\u001c\u001e\u0019\u0011J" ++
    "\"0$5 &(#\u0017R,?.C*62/49!V8-1Q<\u0015>I:@B=+NF\u0013HM;]L\u001dEUPA7_T'KYX" ++
    "3SZ\\WG^O["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered018 : numbered program018 = table018.map := by
  apply table018.eq_of_tables
  decide +kernel
def vertex018 : Fin 80 → Fin 18 := lookup
  ("KJKMKAIHINIJJNJMGFGOGHHOHNDCDRDEFEFPFOEREPBABQBCCQCRAMALAQMNMLRQRPNONLOPOLLP" ++
  "LQQP")
def representative018 : Fin 18 → Fin 80 := lookupBase 16
  ("\u0015:+*/! \u0017\u0016\u0011\u0010G\u0013\u0019#3=-")
def graph018 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table018.map vertex018
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph018.Adj := by unfold graph018; infer_instance
def faces018 : ConfigurationFaceGraph.Presentation table018.map graph018 where
  vertex := vertex018
  representative := representative018
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 6) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization018 : Realization (cfmap selected018) table018 0 :=
  reference018 ▸
    ({
      numbering := (index program018).symm
      map_eq := numbered018
      point_eq := by decide +kernel } : Realization (evaluate program018) table018 0)
def ring018 : List (Fin 80) := [5, 0, 11, 6, 21, 16, 32, 31, 26, 47, 42]
def boundary018 : List (Fin 18) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]
theorem cpring018 : table018.map.cpring 0 = ring018 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace018 (et : List Color) :
    (cfmap selected018).map.RingTrace (cfring selected018).reverse et ↔
      KempeBoundarySplit.GraphTrace graph018 boundary018.reverse et := by
  rw [cfring, List.reverse_reverse, realization018.forwardRingTrace,
    cpring018, faces018.ringTrace_iff]
  rfl
def darts018 : List (Fin 80) := [77]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration018 : (ctrenum selected018.prog).map realization018.numbering =
    numberedKernelEdges program018 :=
  Realization.map_numbering_of_heq (n := 80) (t := table018) (p := 0)
    {
      numbering := (index program018).symm
      map_eq := numbered018
      point_eq := by decide +kernel } reference018 (kernelEdges_heq program018)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract018 : (cfcontract selected018).map realization018.numbering =
    darts018 := by
  unfold cfcontract
  erw [← listMask_map, enumeration018]
  decide +kernel
theorem contractTrace018 (et : List Color) :
    (cfmap selected018).map.CcRingTrace (cfcontract selected018)
      (cfring selected018).reverse et ↔
      ∃ k : faces018.ContractAssignment darts018,
        et = trace (boundary018.reverse.map k.val) := by
  rw [realization018.ccRingTrace, contract018, cfring, List.reverse_reverse,
    realization018.ring, cpring018, faces018.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid018 : (cfmap selected018).map.ValidContract
    (cfring selected018) (cfcontract selected018) := by
  have hs : (contractCtree selected018).isSome = true := by decide +kernel
  cases hc : contractCtree selected018 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected051 : Config := { cf051 with contract := [23] }
def program051 : List Step := [
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 1,
  .fork, .rotate 6, .join, .rotate 1, .fork, .rotate 6,
  .join, .rotate 6, .join, .rotate 6, .fork, .rotate 3,
  .fork, .fork, .rotate 3, .fork, .rotate 1, .fork]
theorem reference051 : evaluate program051 = cfmap selected051 := evaluate_eq _
def table051 : Data 80 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^"
  nodes :=
    "\u0015\u001f\u0011D\u0013>\u001b)\u0017\u001c\u0019\u0010\u001aJ\u001d\u0012" ++
    "%3!&#\u0016$V'\u0018/=+0- ._1\"9C5:7*8Q;,4I?NA6\u0014MERG@\u001eYKFBUO<H]SP(" ++
    "ZWLX^[T\\2"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010D\u0018%\u001a)\u0016\u001c\u001e\u0019\u0011J" ++
    "\"/$3 &(#\u0017V,9.=*02-!_6>8C4:<7+Q@\u0015BI5NF\u0013HM?RL\u001dEYPA;UTGO]X" ++
    "'KZ\\WS^1["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered051 : numbered program051 = table051.map := by
  apply table051.eq_of_tables
  decide +kernel
def vertex051 : Fin 80 → Fin 18 := lookup
  ("KJKMKAIHINIJJNJMGFGOGHHOHNEDEPEFFPFOCBCRCDDRDPBABQBRAMALAQMNMLRQRPQLQPNONLLO" ++
  "LPPO")
def representative051 : Fin 18 → Fin 80 := lookupBase 16
  ("\u001554+*! \u0017\u0016\u0011\u0010G\u0013\u0019#-A7")
def graph051 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table051.map vertex051
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph051.Adj := by unfold graph051; infer_instance
def faces051 : ConfigurationFaceGraph.Presentation table051.map graph051 where
  vertex := vertex051
  representative := representative051
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization051 : Realization (cfmap selected051) table051 0 :=
  reference051 ▸
    ({
      numbering := (index program051).symm
      map_eq := numbered051
      point_eq := by decide +kernel } : Realization (evaluate program051) table051 0)
def ring051 : List (Fin 80) := [5, 0, 11, 6, 21, 16, 31, 26, 41, 36, 46]
def boundary051 : List (Fin 18) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]
theorem cpring051 : table051.map.cpring 0 = ring051 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace051 (et : List Color) :
    (cfmap selected051).map.RingTrace (cfring selected051).reverse et ↔
      KempeBoundarySplit.GraphTrace graph051 boundary051.reverse et := by
  rw [cfring, List.reverse_reverse, realization051.forwardRingTrace,
    cpring051, faces051.ringTrace_iff]
  rfl
def darts051 : List (Fin 80) := [66]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration051 : (ctrenum selected051.prog).map realization051.numbering =
    numberedKernelEdges program051 :=
  Realization.map_numbering_of_heq (n := 80) (t := table051) (p := 0)
    {
      numbering := (index program051).symm
      map_eq := numbered051
      point_eq := by decide +kernel } reference051 (kernelEdges_heq program051)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract051 : (cfcontract selected051).map realization051.numbering =
    darts051 := by
  unfold cfcontract
  erw [← listMask_map, enumeration051]
  decide +kernel
theorem contractTrace051 (et : List Color) :
    (cfmap selected051).map.CcRingTrace (cfcontract selected051)
      (cfring selected051).reverse et ↔
      ∃ k : faces051.ContractAssignment darts051,
        et = trace (boundary051.reverse.map k.val) := by
  rw [realization051.ccRingTrace, contract051, cfring, List.reverse_reverse,
    realization051.ring, cpring051, faces051.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid051 : (cfmap selected051).map.ValidContract
    (cfring selected051) (cfcontract selected051) := by
  have hs : (contractCtree selected051).isSome = true := by decide +kernel
  cases hc : contractCtree selected051 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1

abbrev selected073 := SkeletonSecondInputs.selected073

abbrev program073 := SkeletonSecondInputs.program073

abbrev table073 := SkeletonSecondInputs.table073

abbrev vertex073 := SkeletonSecondInputs.vertex073

abbrev representative073 := SkeletonSecondInputs.representative073

abbrev graph073 := SkeletonSecondInputs.graph073

abbrev faces073 := SkeletonSecondInputs.faces073

abbrev realization073 := SkeletonSecondInputs.realization073

abbrev ring073 := SkeletonSecondInputs.ring073

abbrev boundary073 := SkeletonSecondInputs.boundary073

abbrev darts073 := SkeletonSecondInputs.darts073


def selected084 : Config := { cf084 with contract := [24] }
def program084 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 8,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 1,
  .fork, .rotate 3, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 1, .fork, .fork, .rotate 3, .fork,
  .rotate 1, .fork, .rotate 1, .fork]
theorem reference084 : evaluate program084 = cfmap selected084 := evaluate_eq _
def table084 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015\u001f\u0011:\u0013?\u001b)\u0017\u001c\u0019\u0010\u001aW\u001d\u0012" ++
    "%O!&#\u0016$S'\u0018/9+D-I5C163*4_7,\u0014i;@=0>\\A2.cEJG HXKPM\"NTQ(R[U" ++
    "\u001eLgYVB`]8^daFbheZf<"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010:\u0018%\u001a)\u0016\u001c\u001e\u0019\u0011W" ++
    "\"I$O &(#\u0017S,5.9*D2?4C0683+_<\u0013>i\u0015@B=1\\F-Hc/JLGNX!PRM'TVQ" ++
    "\u001d[ZKUg^A7`b]EdfaYh;e"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered084 : numbered program084 = table084.map := by
  apply table084.eq_of_tables
  decide +kernel
def vertex084 : Fin 90 → Fin 20 := lookup
  ("FEFPFGDCDSDEESEPBABTBCCTCSKJKNKLIHIRIJJRJNGPGOGHHOHRLNLMLAAMAQATTQTSSQSPQMQP" ++
  "RORNNONMMOMPPO")
def representative084 : Fin 20 → Fin 90 := lookupBase 16
  ("! \u0017\u0016\u0011\u0010\u001510+*/G-=\u0013M3\u0019#")
def graph084 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table084.map vertex084
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph084.Adj := by unfold graph084; infer_instance
def faces084 : ConfigurationFaceGraph.Presentation table084.map graph084 where
  vertex := vertex084
  representative := representative084
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization084 : Realization (cfmap selected084) table084 0 :=
  reference084 ▸
    ({
      numbering := (index program084).symm
      map_eq := numbered084
      point_eq := by decide +kernel } : Realization (evaluate program084) table084 0)
def ring084 : List (Fin 90) := [5, 0, 11, 6, 21, 16, 57, 31, 26, 37, 32, 47]
def boundary084 : List (Fin 20) := [7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6]
theorem cpring084 : table084.map.cpring 0 = ring084 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace084 (et : List Color) :
    (cfmap selected084).map.RingTrace (cfring selected084).reverse et ↔
      KempeBoundarySplit.GraphTrace graph084 boundary084.reverse et := by
  rw [cfring, List.reverse_reverse, realization084.forwardRingTrace,
    cpring084, faces084.ringTrace_iff]
  rfl
def darts084 : List (Fin 90) := [83]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration084 : (ctrenum selected084.prog).map realization084.numbering =
    numberedKernelEdges program084 :=
  Realization.map_numbering_of_heq (n := 90) (t := table084) (p := 0)
    {
      numbering := (index program084).symm
      map_eq := numbered084
      point_eq := by decide +kernel } reference084 (kernelEdges_heq program084)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract084 : (cfcontract selected084).map realization084.numbering =
    darts084 := by
  unfold cfcontract
  erw [← listMask_map, enumeration084]
  decide +kernel
theorem contractTrace084 (et : List Color) :
    (cfmap selected084).map.CcRingTrace (cfcontract selected084)
      (cfring selected084).reverse et ↔
      ∃ k : faces084.ContractAssignment darts084,
        et = trace (boundary084.reverse.map k.val) := by
  rw [realization084.ccRingTrace, contract084, cfring, List.reverse_reverse,
    realization084.ring, cpring084, faces084.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid084 : (cfmap selected084).map.ValidContract
    (cfring selected084) (cfcontract selected084) := by
  have hs : (contractCtree selected084).isSome = true := by decide +kernel
  cases hc : contractCtree selected084 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected148 : Config := { cf148 with contract := [26] }
def program148 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 1,
  .fork, .rotate 6, .join, .rotate 7, .fork, .fork,
  .fork, .rotate 2, .join, .rotate 1, .fork, .rotate 1,
  .fork, .fork]
theorem reference148 : evaluate program148 = cfmap selected148 := evaluate_eq _
def table148 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015\u001f\u0011D\u0013I\u001b+\u0017\u001c\u0019\u0010\u001aJ\u001d\u0012" ++
    "%9!,#&\u0016/'N)\u0018$R-(5C163 4c7\"?[;@=0>_A2\u0014MEVG:\u001eQKF*UOL.iSPH" ++
    "dW\\Y<Z`]B^ga8XhebfT"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010D\u0018&\u001a+\u0016\u001c\u001e\u0019\u0011J" ++
    "\"5$9 ,(%*/\u0017N.#'R2?4C0683!c<I>[:@B=1_F\u0013HM\u0015VL\u001dEQP)KUT-OiX" ++
    "GZd;\\^YA`b]7gfWahSe"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered148 : numbered program148 = table148.map := by
  apply table148.eq_of_tables
  decide +kernel
def vertex148 : Fin 90 → Fin 20 := lookup
  ("KJKNKLIHIOIJJOJNFEFQFGHGHPHOGQGPDCDSDEESEQBABTBCCTCSLNLMLANONMOPOMPQPMAMARAT" ++
  "TRTSSRSQRMRQQM")
def representative148 : Fin 20 → Fin 90 := lookupBase 16
  (";:10! %\u0017\u0016\u0011\u0010\u0015G\u0013\u0019)#Y3=")
def graph148 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table148.map vertex148
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph148.Adj := by unfold graph148; infer_instance
def faces148 : ConfigurationFaceGraph.Presentation table148.map graph148 where
  vertex := vertex148
  representative := representative148
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization148 : Realization (cfmap selected148) table148 0 :=
  reference148 ▸
    ({
      numbering := (index program148).symm
      map_eq := numbered148
      point_eq := by decide +kernel } : Realization (evaluate program148) table148 0)
def ring148 : List (Fin 90) := [5, 0, 11, 6, 22, 21, 16, 37, 32, 47, 42, 57]
def boundary148 : List (Fin 20) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
theorem cpring148 : table148.map.cpring 0 = ring148 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace148 (et : List Color) :
    (cfmap selected148).map.RingTrace (cfring selected148).reverse et ↔
      KempeBoundarySplit.GraphTrace graph148 boundary148.reverse et := by
  rw [cfring, List.reverse_reverse, realization148.forwardRingTrace,
    cpring148, faces148.ringTrace_iff]
  rfl
def darts148 : List (Fin 90) := [69]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration148 : (ctrenum selected148.prog).map realization148.numbering =
    numberedKernelEdges program148 :=
  Realization.map_numbering_of_heq (n := 90) (t := table148) (p := 0)
    {
      numbering := (index program148).symm
      map_eq := numbered148
      point_eq := by decide +kernel } reference148 (kernelEdges_heq program148)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract148 : (cfcontract selected148).map realization148.numbering =
    darts148 := by
  unfold cfcontract
  erw [← listMask_map, enumeration148]
  decide +kernel
theorem contractTrace148 (et : List Color) :
    (cfmap selected148).map.CcRingTrace (cfcontract selected148)
      (cfring selected148).reverse et ↔
      ∃ k : faces148.ContractAssignment darts148,
        et = trace (boundary148.reverse.map k.val) := by
  rw [realization148.ccRingTrace, contract148, cfring, List.reverse_reverse,
    realization148.ring, cpring148, faces148.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid148 : (cfmap selected148).map.ValidContract
    (cfring selected148) (cfcontract selected148) := by
  have hs : (contractCtree selected148).isSome = true := by decide +kernel
  cases hc : contractCtree selected148 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected191 : Config := { cf191 with contract := [28] }
def program191 : List Step := [
  .join, .rotate 2, .join, .rotate 12, .fork, .rotate 3,
  .join, .rotate 11, .fork, .rotate 3, .join, .rotate 10,
  .fork, .rotate 3, .join, .rotate 9, .fork, .rotate 3,
  .join, .rotate 8, .fork, .rotate 2, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 5, .fork, .rotate 1,
  .fork, .rotate 2, .fork, .rotate 1, .fork, .rotate 1,
  .fork]
theorem reference191 : evaluate program191 = cfmap selected191 := evaluate_eq _
def table191 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u0015S\u0011\u001c\u0013\u0016\u001b\u001f\u0017&\u0019 \u0014W\u001d\u0018" ++
    "%)!0#*\u001ac'\"/3+:-4$g1,9=5D7>.k;6CG?HAM8XE@B[INK\u0010L_OTQ\u0012R`U" ++
    "\u001eF\\YJZm]PVda(bhe2fli<j^"
  faces :=
    "\u0012M\u0014S\u0010\u001c\u0018\u0015\u001a\u001f\u0016&\u001e\u0013\u0017W" ++
    "\"\u001b$) 0(\u0019!c,%.3*:2#+g6/8=4D<-5k@9BG>HF7?XJAL[CNPKR_\u0011TVQ\u001d" ++
    "`ZEI\\^YOmbU'dfa1hje;l]i"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered191 : numbered program191 = table191.map := by
  apply table191.eq_of_tables
  decide +kernel
def vertex191 : Fin 94 → Fin 21 := lookup
  ("MAMOMLKLKPKJLOLPIJIQIHJPJQGHGRGFHQHREFESEDFRFSCDCUCBDSDUBUBTBAATANAOONOPUSUT" ++
  "TSTNPNPQQNQRRNRSSN")
def representative191 : Fin 21 → Fin 94 := lookupBase 16
  ("\u0011C>94/*% \u001b\u0016\u0015\u0010Q\u0013\u0019#-7KA")
def graph191 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table191.map vertex191
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph191.Adj := by unfold graph191; infer_instance
def faces191 : ConfigurationFaceGraph.Presentation table191.map graph191 where
  vertex := vertex191
  representative := representative191
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization191 : Realization (cfmap selected191) table191 0 :=
  reference191 ▸
    ({
      numbering := (index program191).symm
      map_eq := numbered191
      point_eq := by decide +kernel } : Realization (evaluate program191) table191 0)
def ring191 : List (Fin 94) := [5, 0, 61, 51, 46, 41, 36, 31, 26, 21, 16, 11, 6]
def boundary191 : List (Fin 21) := [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 12, 11]
theorem cpring191 : table191.map.cpring 0 = ring191 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace191 (et : List Color) :
    (cfmap selected191).map.RingTrace (cfring selected191).reverse et ↔
      KempeBoundarySplit.GraphTrace graph191 boundary191.reverse et := by
  rw [cfring, List.reverse_reverse, realization191.forwardRingTrace,
    cpring191, faces191.ringTrace_iff]
  rfl
def darts191 : List (Fin 94) := [79]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration191 : (ctrenum selected191.prog).map realization191.numbering =
    numberedKernelEdges program191 :=
  Realization.map_numbering_of_heq (n := 94) (t := table191) (p := 0)
    {
      numbering := (index program191).symm
      map_eq := numbered191
      point_eq := by decide +kernel } reference191 (kernelEdges_heq program191)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract191 : (cfcontract selected191).map realization191.numbering =
    darts191 := by
  unfold cfcontract
  erw [← listMask_map, enumeration191]
  decide +kernel
theorem contractTrace191 (et : List Color) :
    (cfmap selected191).map.CcRingTrace (cfcontract selected191)
      (cfring selected191).reverse et ↔
      ∃ k : faces191.ContractAssignment darts191,
        et = trace (boundary191.reverse.map k.val) := by
  rw [realization191.ccRingTrace, contract191, cfring, List.reverse_reverse,
    realization191.ring, cpring191, faces191.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid191 : (cfmap selected191).map.ValidContract
    (cfring selected191) (cfcontract selected191) := by
  have hs : (contractCtree selected191).isSome = true := by decide +kernel
  cases hc : contractCtree selected191 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1

abbrev selected197 := SkeletonFifthInputs.selected197

abbrev program197 := SkeletonFifthInputs.program197

abbrev table197 := SkeletonFifthInputs.table197

abbrev vertex197 := SkeletonFifthInputs.vertex197

abbrev representative197 := SkeletonFifthInputs.representative197

abbrev graph197 := SkeletonFifthInputs.graph197

abbrev faces197 := SkeletonFifthInputs.faces197

abbrev realization197 := SkeletonFifthInputs.realization197

abbrev ring197 := SkeletonFifthInputs.ring197

abbrev boundary197 := SkeletonFifthInputs.boundary197

abbrev darts197 := SkeletonFifthInputs.darts197

abbrev selected219 := SkeletonThirdInputs.selected219

abbrev program219 := SkeletonThirdInputs.program219

abbrev table219 := SkeletonThirdInputs.table219

abbrev vertex219 := SkeletonThirdInputs.vertex219

abbrev representative219 := SkeletonThirdInputs.representative219

abbrev graph219 := SkeletonThirdInputs.graph219

abbrev faces219 := SkeletonThirdInputs.faces219

abbrev realization219 := SkeletonThirdInputs.realization219

abbrev ring219 := SkeletonThirdInputs.ring219

abbrev boundary219 := SkeletonThirdInputs.boundary219

abbrev darts219 := SkeletonThirdInputs.darts219


def selected335 : Config := { cf335 with contract := [1, 2, 27] }
def program335 : List Step := [
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 4, .join, .rotate 4,
  .join, .rotate 8, .join, .rotate 8, .join, .rotate 8,
  .fork, .rotate 7, .fork, .rotate 5, .fork, .fork,
  .fork, .rotate 3, .fork, .rotate 1, .fork]
theorem reference335 : evaluate program335 = cfmap selected335 := evaluate_eq _
def table335 : Data 80 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^"
  nodes :=
    "\u0015)\u0011\u001c\u0013\u0016\u001b\u001f\u0017F\u0019*\u0014_\u001d\u0018" ++
    "%5!&#\u0010$M'\u0012/I+B-< ;1J3\"0A7N926E=R?8.YC>\u001aVG,4QK(:UOL@]SPHZWDX^" ++
    "[T\\\u001e"
  faces :=
    "\u0012%\u0014)\u0010\u001c\u0018\u0015\u001a\u001f\u0016F\u001e\u0013\u0017_" ++
    "\"0$5 &(#\u0011M,\u001b.I*B264;!J8<:A1N>/@E7RD-=YH\u0019+VL3'QP9KUT?O]XGCZ\\" ++
    "WS^\u001d["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered335 : numbered program335 = table335.map := by
  apply table335.eq_of_tables
  decide +kernel
def vertex335 : Fin 80 → Fin 18 := lookup
  ("KJKLKABABQBCALAQIHIMIJJMJLDCDRDEHGHNHMGFGOGNFEFPFOEREPCQCRMNMLNONLOPOLRQRPPQ" ++
  "PLLQ")
def representative335 : Fin 18 → Fin 80 := lookupBase 16
  ("\u0015\u0016\u001b*/71! \u0011\u0010\u0013#39?\u0019-")
def graph335 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table335.map vertex335
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph335.Adj := by unfold graph335; infer_instance
def faces335 : ConfigurationFaceGraph.Presentation table335.map graph335 where
  vertex := vertex335
  representative := representative335
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization335 : Realization (cfmap selected335) table335 0 :=
  reference335 ▸
    ({
      numbering := (index program335).symm
      map_eq := numbered335
      point_eq := by decide +kernel } : Realization (evaluate program335) table335 0)
def ring335 : List (Fin 80) := [5, 0, 21, 16, 32, 38, 44, 31, 26, 11, 6]
def boundary335 : List (Fin 18) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]
theorem cpring335 : table335.map.cpring 0 = ring335 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace335 (et : List Color) :
    (cfmap selected335).map.RingTrace (cfring selected335).reverse et ↔
      KempeBoundarySplit.GraphTrace graph335 boundary335.reverse et := by
  rw [cfring, List.reverse_reverse, realization335.forwardRingTrace,
    cpring335, faces335.ringTrace_iff]
  rfl
def darts335 : List (Fin 80) := [12, 25, 77]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration335 : (ctrenum selected335.prog).map realization335.numbering =
    numberedKernelEdges program335 :=
  Realization.map_numbering_of_heq (n := 80) (t := table335) (p := 0)
    {
      numbering := (index program335).symm
      map_eq := numbered335
      point_eq := by decide +kernel } reference335 (kernelEdges_heq program335)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract335 : (cfcontract selected335).map realization335.numbering =
    darts335 := by
  unfold cfcontract
  erw [← listMask_map, enumeration335]
  decide +kernel
theorem contractTrace335 (et : List Color) :
    (cfmap selected335).map.CcRingTrace (cfcontract selected335)
      (cfring selected335).reverse et ↔
      ∃ k : faces335.ContractAssignment darts335,
        et = trace (boundary335.reverse.map k.val) := by
  rw [realization335.ccRingTrace, contract335, cfring, List.reverse_reverse,
    realization335.ring, cpring335, faces335.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid335 : (cfmap selected335).map.ValidContract
    (cfring selected335) (cfcontract selected335) := by
  have hs : (contractCtree selected335).isSome = true := by decide +kernel
  cases hc : contractCtree selected335 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected370 : Config := { cf370 with contract := [30] }
def program370 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 2,
  .join, .rotate 9, .fork, .rotate 6, .join, .rotate 8,
  .fork, .rotate 6, .fork, .rotate 4, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 1, .fork, .fork,
  .rotate 3, .fork, .rotate 1, .fork]
theorem reference370 : evaluate program370 = cfmap selected370 := evaluate_eq _
def table370 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015)\u0011\u001c\u0013\u0016\u001b\u001f\u0017@\u0019:\u0014i\u001d\u0018" ++
    "%5!&#\u0010$G'\u0012/S+6-0 91D3\".W72?C;H=M\u001a`A<4[E(>cINK*L\\OTQ,RXU8V_Y" ++
    "FPg]ZBdaJbhe^f\u001e"
  faces :=
    "\u0012%\u0014)\u0010\u001c\u0018\u0015\u001a\u001f\u0016@\u001e\u0013\u0017i" ++
    "\"0$5 &(#\u0011G,M.S*62/49!D8-1W<\u001b>C:HB\u0019;`F3'[J=Lc?NPKR\\+TVQ7XZUE" ++
    "_^OYgbAIdfa]h\u001de"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered370 : numbered program370 = table370.map := by
  apply table370.eq_of_tables
  decide +kernel
def vertex370 : Fin 90 → Fin 20 := lookup
  ("LKLMLABABRBCAMARJIJNJKKNKMGFGSGHIHIOINHSHODCDTDECRCTNONMETEQEFFQFPFSSPSOOPOM" ++
  "PQPMTRTQQRQMMR")
def representative370 : Fin 20 → Fin 90 := lookupBase 16
  ("\u0015\u0016\u001b:?+*/! \u0011\u0010\u0013#3QK\u0019-=")
def graph370 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table370.map vertex370
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph370.Adj := by unfold graph370; infer_instance
def faces370 : ConfigurationFaceGraph.Presentation table370.map graph370 where
  vertex := vertex370
  representative := representative370
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization370 : Realization (cfmap selected370) table370 0 :=
  reference370 ▸
    ({
      numbering := (index program370).symm
      map_eq := numbered370
      point_eq := by decide +kernel } : Realization (evaluate program370) table370 0)
def ring370 : List (Fin 90) := [5, 0, 21, 16, 32, 31, 26, 61, 47, 42, 11, 6]
def boundary370 : List (Fin 20) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]
theorem cpring370 : table370.map.cpring 0 = ring370 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace370 (et : List Color) :
    (cfmap selected370).map.RingTrace (cfring selected370).reverse et ↔
      KempeBoundarySplit.GraphTrace graph370 boundary370.reverse et := by
  rw [cfring, List.reverse_reverse, realization370.forwardRingTrace,
    cpring370, faces370.ringTrace_iff]
  rfl
def darts370 : List (Fin 90) := [79]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration370 : (ctrenum selected370.prog).map realization370.numbering =
    numberedKernelEdges program370 :=
  Realization.map_numbering_of_heq (n := 90) (t := table370) (p := 0)
    {
      numbering := (index program370).symm
      map_eq := numbered370
      point_eq := by decide +kernel } reference370 (kernelEdges_heq program370)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract370 : (cfcontract selected370).map realization370.numbering =
    darts370 := by
  unfold cfcontract
  erw [← listMask_map, enumeration370]
  decide +kernel
theorem contractTrace370 (et : List Color) :
    (cfmap selected370).map.CcRingTrace (cfcontract selected370)
      (cfring selected370).reverse et ↔
      ∃ k : faces370.ContractAssignment darts370,
        et = trace (boundary370.reverse.map k.val) := by
  rw [realization370.ccRingTrace, contract370, cfring, List.reverse_reverse,
    realization370.ring, cpring370, faces370.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid370 : (cfmap selected370).map.ValidContract
    (cfring selected370) (cfcontract selected370) := by
  have hs : (contractCtree selected370).isSome = true := by decide +kernel
  cases hc : contractCtree selected370 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1

abbrev selected410 := SkeletonSecondInputs.selected410

abbrev program410 := SkeletonSecondInputs.program410

abbrev table410 := SkeletonSecondInputs.table410

abbrev vertex410 := SkeletonSecondInputs.vertex410

abbrev representative410 := SkeletonSecondInputs.representative410

abbrev graph410 := SkeletonSecondInputs.graph410

abbrev faces410 := SkeletonSecondInputs.faces410

abbrev realization410 := SkeletonSecondInputs.realization410

abbrev ring410 := SkeletonSecondInputs.ring410

abbrev boundary410 := SkeletonSecondInputs.boundary410

abbrev darts410 := SkeletonSecondInputs.darts410


def selected418 : Config := { cf418 with contract := [26] }
def program418 : List Step := [
  .join, .rotate 8, .join, .rotate 3, .join, .rotate 11,
  .join, .rotate 11, .fork, .rotate 9, .join, .rotate 1,
  .fork, .rotate 8, .join, .rotate 1, .fork, .rotate 6,
  .join, .rotate 1, .join, .rotate 1, .fork, .rotate 6,
  .fork, .fork, .fork, .rotate 3, .fork, .fork,
  .rotate 2, .fork]
theorem reference418 : evaluate program418 = cfmap selected418 := evaluate_eq _
def table418 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015!\u0011@\u0013E\u001b5\u0017(\u0019\"\u0010'\u001dP\u001f\u0012\u001c+" ++
    "#T%\u001e\u001aX)$1?-2/\u00160d3\u0018;O7<9,:_=.\u0014SAFCKD`GLI6J\\M8 WQB&[" ++
    "UR*gYVNc]>Hia^4heZfb"
  faces :=
    "\u0012\u001c\u0014!\u0010@\u00181\u001a5\u0016(\u001e\" '\u0011P$\u001b&+" ++
    "\u001dT*\u0019#X.;0?,24/\u0017d8K:O6<>9-_B\u0013DS\u0015FHCJ`ELNI7\\R\u001fA" ++
    "WV%Q[Z)Ug^M=cbG]if3Yhae"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered418 : numbered program418 = table418.map := by
  apply table418.eq_of_tables
  decide +kernel
def vertex418 : Fin 90 → Fin 20 := lookup
  ("KJKNKLGFGQGHJIJOJNIHIPIOHQHPEDEREFFRFQCBCTCDDTDRLNLMLAAMASABBSBTNONMOPOMPQPM" ++
  "TSTRSMSRQRQMMR")
def representative418 : Fin 20 → Fin 90 := lookupBase 16
  ("E76-,\u0017\u0016\u001b\u001d\u0011\u0010\u0015C\u0013\u001f%\u0019/I9")
def graph418 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table418.map vertex418
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph418.Adj := by unfold graph418; infer_instance
def faces418 : ConfigurationFaceGraph.Presentation table418.map graph418 where
  vertex := vertex418
  representative := representative418
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization418 : Realization (cfmap selected418) table418 0 :=
  reference418 ▸
    ({
      numbering := (index program418).symm
      map_eq := numbered418
      point_eq := by decide +kernel } : Realization (evaluate program418) table418 0)
def ring418 : List (Fin 90) := [5, 0, 12, 18, 11, 6, 33, 28, 43, 38, 59, 53]
def boundary418 : List (Fin 20) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
theorem cpring418 : table418.map.cpring 0 = ring418 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace418 (et : List Color) :
    (cfmap selected418).map.RingTrace (cfring selected418).reverse et ↔
      KempeBoundarySplit.GraphTrace graph418 boundary418.reverse et := by
  rw [cfring, List.reverse_reverse, realization418.forwardRingTrace,
    cpring418, faces418.ringTrace_iff]
  rfl
def darts418 : List (Fin 90) := [80]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration418 : (ctrenum selected418.prog).map realization418.numbering =
    numberedKernelEdges program418 :=
  Realization.map_numbering_of_heq (n := 90) (t := table418) (p := 0)
    {
      numbering := (index program418).symm
      map_eq := numbered418
      point_eq := by decide +kernel } reference418 (kernelEdges_heq program418)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract418 : (cfcontract selected418).map realization418.numbering =
    darts418 := by
  unfold cfcontract
  erw [← listMask_map, enumeration418]
  decide +kernel
theorem contractTrace418 (et : List Color) :
    (cfmap selected418).map.CcRingTrace (cfcontract selected418)
      (cfring selected418).reverse et ↔
      ∃ k : faces418.ContractAssignment darts418,
        et = trace (boundary418.reverse.map k.val) := by
  rw [realization418.ccRingTrace, contract418, cfring, List.reverse_reverse,
    realization418.ring, cpring418, faces418.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid418 : (cfmap selected418).map.ValidContract
    (cfring selected418) (cfcontract selected418) := by
  have hs : (contractCtree selected418).isSome = true := by decide +kernel
  cases hc : contractCtree selected418 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected446 : Config := { cf446 with contract := [8] }
def program446 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 5, .join, .rotate 9, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 3, .join, .rotate 10,
  .fork, .rotate 3, .join, .rotate 9, .fork, .rotate 2,
  .fork, .rotate 3, .fork, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 3, .fork, .rotate 3, .fork, .rotate 2,
  .fork]
theorem reference446 : evaluate program446 = cfmap selected446 := evaluate_eq _
def table446 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u0015%\u0011,\u00131\u001bS\u0017\u001c\u0019!\u001ak\u001d\"\u001f\u0010 T" ++
    "#\u0012+;'B)<\u0014W-2/70[385&6_9(AE=L?F*gC>KOGPI\u0016@`MHJcQ\u0018$XU.V\\Y" ++
    "4Zd]:NhaR^meDbli\u001ejf"
  faces :=
    "\u0012!\u0014%\u0010,\u0018K\u001aS\u0016\u001c\u001e\u0019 k\u001b\"$\u001f" ++
    "\u0011T(7*;&B.\u00130W\u001524/6[18:5'_>+@E<LD)=gHAJOFPN?G`RI\u0017cV#-XZU3" ++
    "\\^Y9dbMQhf]Cmja\u001dlei"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered446 : numbered program446 = table446.map := by
  apply table446.eq_of_tables
  decide +kernel
def vertex446 : Fin 94 → Fin 21 := lookup
  ("LMLOLKBCBTBAATANAMMNMOHIHRHGKOKPKJJPJQJIIQIRFGFSFEGRGSDEDUDCESEUCUCTONOPPNPQ" ++
  "QNQRUSUTRNRSTSTNNS")
def representative446 : Fin 21 → Fin 94 := lookupBase 16
  ("\u001b\u0016\u0017FA<+&'1\u0015\u0010\u0011\u001f\u0013/5)?\u0019I")
def graph446 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table446.map vertex446
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph446.Adj := by unfold graph446; infer_instance
def faces446 : ConfigurationFaceGraph.Presentation table446.map graph446 where
  vertex := vertex446
  representative := representative446
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization446 : Realization (cfmap selected446) table446 0 :=
  reference446 ▸
    ({
      numbering := (index program446).symm
      map_eq := numbered446
      point_eq := by decide +kernel } : Realization (evaluate program446) table446 0)
def ring446 : List (Fin 94) := [5, 0, 17, 11, 6, 59, 54, 49, 44, 27, 22, 39, 33]
def boundary446 : List (Fin 21) := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 12, 11, 10]
theorem cpring446 : table446.map.cpring 0 = ring446 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace446 (et : List Color) :
    (cfmap selected446).map.RingTrace (cfring selected446).reverse et ↔
      KempeBoundarySplit.GraphTrace graph446 boundary446.reverse et := by
  rw [cfring, List.reverse_reverse, realization446.forwardRingTrace,
    cpring446, faces446.ringTrace_iff]
  rfl
def darts446 : List (Fin 94) := [91]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration446 : (ctrenum selected446.prog).map realization446.numbering =
    numberedKernelEdges program446 :=
  Realization.map_numbering_of_heq (n := 94) (t := table446) (p := 0)
    {
      numbering := (index program446).symm
      map_eq := numbered446
      point_eq := by decide +kernel } reference446 (kernelEdges_heq program446)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract446 : (cfcontract selected446).map realization446.numbering =
    darts446 := by
  unfold cfcontract
  erw [← listMask_map, enumeration446]
  decide +kernel
theorem contractTrace446 (et : List Color) :
    (cfmap selected446).map.CcRingTrace (cfcontract selected446)
      (cfring selected446).reverse et ↔
      ∃ k : faces446.ContractAssignment darts446,
        et = trace (boundary446.reverse.map k.val) := by
  rw [realization446.ccRingTrace, contract446, cfring, List.reverse_reverse,
    realization446.ring, cpring446, faces446.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid446 : (cfmap selected446).map.ValidContract
    (cfring selected446) (cfcontract selected446) := by
  have hs : (contractCtree selected446).isSome = true := by decide +kernel
  cases hc : contractCtree selected446 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1

abbrev selected455 := SkeletonGeneratorInputs.selected455

abbrev program455 := SkeletonGeneratorInputs.program455

abbrev table455 := SkeletonGeneratorInputs.table455

abbrev vertex455 := SkeletonGeneratorInputs.vertex455

abbrev representative455 := SkeletonGeneratorInputs.representative455

abbrev graph455 := SkeletonGeneratorInputs.graph455

abbrev faces455 := SkeletonGeneratorInputs.faces455

abbrev realization455 := SkeletonGeneratorInputs.realization455

abbrev ring455 := SkeletonGeneratorInputs.ring455

abbrev boundary455 := SkeletonGeneratorInputs.boundary455

abbrev darts455 := SkeletonGeneratorInputs.darts455


def selected468 : Config := { cf468 with contract := [33] }
def program468 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 11, .fork, .rotate 3, .join, .rotate 10,
  .fork, .rotate 3, .join, .rotate 9, .fork, .rotate 4,
  .join, .rotate 1, .fork, .rotate 3, .fork, .rotate 4,
  .join, .rotate 6, .join, .rotate 6, .fork, .rotate 3,
  .fork, .rotate 1, .fork, .fork, .fork]
theorem reference468 : evaluate program468 = cfmap selected468 := evaluate_eq _
def table468 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u0015\u001f\u0011&\u0013 \u001bG\u0017\u001c\u0019\u0010\u001ac\u001d\u0012" ++
    "%)!0#*\u0014H'\"/3+:-4$K1,9=5R7L.X;6CQ?DA\u0016B_E\u0018(mI2>WM\\O@8[SdUN<hY" ++
    "TP`]F^ga\u001eVkebZlifjJ"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010&\u0018C\u001aG\u0016\u001c\u001e\u0019\u0011c" ++
    "\"\u0015$) 0(\u0013!H,%.3*:2#+K6/8=4R<-5X@LBQ>DFA\u0017_J'1mN9PW?\\T7V[MdZ;S" ++
    "h^OE`b]\u001dgfUakjYelIi"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered468 : numbered program468 = table468.map := by
  apply table468.eq_of_tables
  decide +kernel
def vertex468 : Fin 94 → Fin 21 := lookup
  ("MAMNMLBCBSBAASANKLKOKJLNLOIJIPIHJOJPGHGTGFHPHTDEDUDCCUCSONOPEFEREUFTFQFRTPTQ" ++
  "URUSSRSNRQRNQPQNNP")
def representative468 : Fin 21 → Fin 94 := lookupBase 16
  ("\u0011\u0016\u0017>?94/*% \u0015\u0010\u0013#-UO\u00197A")
def graph468 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table468.map vertex468
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph468.Adj := by unfold graph468; infer_instance
def faces468 : ConfigurationFaceGraph.Presentation table468.map graph468 where
  vertex := vertex468
  representative := representative468
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization468 : Realization (cfmap selected468) table468 0 :=
  reference468 ▸
    ({
      numbering := (index program468).symm
      map_eq := numbered468
      point_eq := by decide +kernel } : Realization (evaluate program468) table468 0)
def ring468 : List (Fin 94) := [5, 0, 11, 6, 51, 46, 60, 41, 36, 31, 26, 21, 16]
def boundary468 : List (Fin 21) := [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 12, 11]
theorem cpring468 : table468.map.cpring 0 = ring468 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace468 (et : List Color) :
    (cfmap selected468).map.RingTrace (cfring selected468).reverse et ↔
      KempeBoundarySplit.GraphTrace graph468 boundary468.reverse et := by
  rw [cfring, List.reverse_reverse, realization468.forwardRingTrace,
    cpring468, faces468.ringTrace_iff]
  rfl
def darts468 : List (Fin 94) := [91]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration468 : (ctrenum selected468.prog).map realization468.numbering =
    numberedKernelEdges program468 :=
  Realization.map_numbering_of_heq (n := 94) (t := table468) (p := 0)
    {
      numbering := (index program468).symm
      map_eq := numbered468
      point_eq := by decide +kernel } reference468 (kernelEdges_heq program468)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract468 : (cfcontract selected468).map realization468.numbering =
    darts468 := by
  unfold cfcontract
  erw [← listMask_map, enumeration468]
  decide +kernel
theorem contractTrace468 (et : List Color) :
    (cfmap selected468).map.CcRingTrace (cfcontract selected468)
      (cfring selected468).reverse et ↔
      ∃ k : faces468.ContractAssignment darts468,
        et = trace (boundary468.reverse.map k.val) := by
  rw [realization468.ccRingTrace, contract468, cfring, List.reverse_reverse,
    realization468.ring, cpring468, faces468.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid468 : (cfmap selected468).map.ValidContract
    (cfring selected468) (cfcontract selected468) := by
  have hs : (contractCtree selected468).isSome = true := by decide +kernel
  cases hc : contractCtree selected468 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.ReflectionSkeletonInputs
