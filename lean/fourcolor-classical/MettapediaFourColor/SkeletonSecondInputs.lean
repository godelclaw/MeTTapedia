import MettapediaFourColor.ConfigurationContract
import MettapediaFourColor.ExecutableContract
import MettapediaFourColor.BoundaryTriangleContractRepair
import FourColor.Configurations

/-!
# Shared contractions within one embedded skeleton

Every complete permutation table is checked against its native reference
construction. The selected contraction comes from the retained upper
member; it may differ from the lower member's published reducer. No new
colouring table or independent lower-member repair is supplied here.

The reference mathematics is due to Robertson, Sanders, Seymour and
Thomas, Gonthier and Werner, and Chris Emery.
-/

namespace FourColor.SkeletonSecondInputs

open ExecutableConfiguration ConfigurationTable

set_option maxRecDepth 32768


def selected052 : Config := { cf052 with contract := [24] }
def program052 : List Step := [
  .join, .rotate 3, .join, .rotate 9, .join, .rotate 1,
  .fork, .rotate 3, .join, .rotate 9, .fork, .rotate 3,
  .join, .rotate 8, .fork, .rotate 3, .join, .rotate 7,
  .fork, .rotate 2, .join, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 3, .fork, .rotate 3, .fork, .fork]
theorem reference052 : evaluate program052 = cfmap selected052 := evaluate_eq _
def table052 : Data 80 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfihkjmlon"
  nodes := "%Y!,#1+5'<)6$]-2/&0a3(;?7F9@*i=8EIAPCJ:bGBOSKTM DeQLNjUZW\"X^[.\\f_4HocR`mg>Vnkhld"
  faces := "\"O$Y ,(1*5&<.#0]%24/'a8+:?6F>)7iB;DI@PH9AbLENSJTRCKeVMXj!Z\\W-^`[3fdGQoh_=mlUgnck"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered052 : numbered program052 = table052.map := by
  apply table052.eq_of_tables
  decide +kernel
def vertex052 : Fin 80 → Fin 18 := lookup ("KAKMKJHIHOHGJMJNJIINIOFGFPFEGOGPDEDRDCEPERBCBQBA" ++
    "CRCQAQALAMMLMNNLNORPRQOLOPLQLPPQ")
def representative052 : Fin 18 → Fin 80 := lookupBase 32 "!JE@;6+&'% W#/)9MC"
def graph052 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table052.map vertex052
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph052.Adj := by unfold graph052; infer_instance
def faces052 : ConfigurationFaceGraph.Presentation table052.map graph052 where
  vertex := vertex052
  representative := representative052
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization052 : Realization (cfmap selected052) table052 0 :=
  reference052 ▸
    ({
      numbering := (index program052).symm
      map_eq := numbered052
      point_eq := by decide +kernel } : Realization (evaluate program052) table052 0)
def ring052 : List (Fin 80) := [5, 0, 47, 42, 37, 32, 27, 22, 11, 6, 17]
def boundary052 : List (Fin 18) := [8, 7, 6, 5, 4, 3, 2, 1, 0, 10, 9]
theorem cpring052 : table052.map.cpring 0 = ring052 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace052 (et : List Color) :
    (cfmap selected052).map.RingTrace (cfring selected052).reverse et ↔
      KempeBoundarySplit.GraphTrace graph052 boundary052.reverse et := by
  rw [cfring, List.reverse_reverse, realization052.forwardRingTrace,
    cpring052, faces052.ringTrace_iff]
  rfl
def darts052 : List (Fin 80) := [74]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration052 : (ctrenum selected052.prog).map realization052.numbering =
    numberedKernelEdges program052 :=
  Realization.map_numbering_of_heq (n := 80) (t := table052) (p := 0)
    {
      numbering := (index program052).symm
      map_eq := numbered052
      point_eq := by decide +kernel } reference052 (kernelEdges_heq program052)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract052 : (cfcontract selected052).map realization052.numbering =
    darts052 := by
  unfold cfcontract
  erw [← listMask_map, enumeration052]
  decide +kernel
theorem contractTrace052 (et : List Color) :
    (cfmap selected052).map.CcRingTrace (cfcontract selected052)
      (cfring selected052).reverse et ↔
      ∃ k : faces052.ContractAssignment darts052,
        et = trace (boundary052.reverse.map k.val) := by
  rw [realization052.ccRingTrace, contract052, cfring, List.reverse_reverse,
    realization052.ring, cpring052, faces052.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid052 : (cfmap selected052).map.ValidContract
    (cfring selected052) (cfcontract selected052) := by
  have hs : (contractCtree selected052).isSome = true := by decide +kernel
  cases hc : contractCtree selected052 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected054 : Config := { cf054 with contract := [11, 28] }
def program054 : List Step := [
  .join, .rotate 3, .join, .rotate 10, .join, .rotate 10,
  .fork, .rotate 7, .join, .rotate 2, .join, .rotate 9,
  .fork, .rotate 6, .join, .rotate 2, .join, .rotate 8,
  .fork, .rotate 7, .fork, .rotate 5, .fork, .fork,
  .rotate 3, .fork, .rotate 2, .fork, .fork]
theorem reference054 : evaluate program054 = cfmap selected054 := evaluate_eq _
def table054 : Data 80 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfihkjmlon"
  nodes := "%A!2#,+1'V)F&5-o/($]3.;Q7B9< E=Z?\":^C>KYGRIL6UMfO8JeSN*bWH@a[4Di_\\XjcTPmg`dnkhl0"
  faces := "\"<$A 2(,*1&V.%05'o4#-]8L:Q6B>;@E!ZD9=^H+JYFRNKPU7fTIMeX)Gb\\?3a`C[idWSjhO_mlcgn/k"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered054 : numbered program054 = table054.map := by
  apply table054.eq_of_tables
  decide +kernel
def vertex054 : Fin 80 → Fin 18 := lookup ("JIJMJKBABQBCAKALAQKMKLGFGOGHIHINIMHOHNDCDRDEFEFP" ++
    "FOEREPCQCRMNMLNONLRQRPOPOLPQPLLQ")
def representative054 : Fin 18 → Fin 80 := lookupBase 32 "'&+FK76;! %/#?9O)I"
def graph054 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table054.map vertex054
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph054.Adj := by unfold graph054; infer_instance
def faces054 : ConfigurationFaceGraph.Presentation table054.map graph054 where
  vertex := vertex054
  representative := representative054
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization054 : Realization (cfmap selected054) table054 0 :=
  reference054 ▸
    ({
      numbering := (index program054).symm
      map_eq := numbered054
      point_eq := by decide +kernel } : Realization (evaluate program054) table054 0)
def ring054 : List (Fin 80) := [5, 0, 28, 27, 22, 44, 43, 38, 11, 6, 12]
def boundary054 : List (Fin 18) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
theorem cpring054 : table054.map.cpring 0 = ring054 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace054 (et : List Color) :
    (cfmap selected054).map.RingTrace (cfring selected054).reverse et ↔
      KempeBoundarySplit.GraphTrace graph054 boundary054.reverse et := by
  rw [cfring, List.reverse_reverse, realization054.forwardRingTrace,
    cpring054, faces054.ringTrace_iff]
  rfl
def darts054 : List (Fin 80) := [34, 77]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration054 : (ctrenum selected054.prog).map realization054.numbering =
    numberedKernelEdges program054 :=
  Realization.map_numbering_of_heq (n := 80) (t := table054) (p := 0)
    {
      numbering := (index program054).symm
      map_eq := numbered054
      point_eq := by decide +kernel } reference054 (kernelEdges_heq program054)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract054 : (cfcontract selected054).map realization054.numbering =
    darts054 := by
  unfold cfcontract
  erw [← listMask_map, enumeration054]
  decide +kernel
theorem contractTrace054 (et : List Color) :
    (cfmap selected054).map.CcRingTrace (cfcontract selected054)
      (cfring selected054).reverse et ↔
      ∃ k : faces054.ContractAssignment darts054,
        et = trace (boundary054.reverse.map k.val) := by
  rw [realization054.ccRingTrace, contract054, cfring, List.reverse_reverse,
    realization054.ring, cpring054, faces054.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid054 : (cfmap selected054).map.ValidContract
    (cfring selected054) (cfcontract selected054) := by
  have hs : (contractCtree selected054).isSome = true := by decide +kernel
  cases hc : contractCtree selected054 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected057 : Config := { cf057 with contract := [15, 16, 27] }
def program057 : List Step := [
  .join, .rotate 3, .join, .rotate 10, .join, .rotate 10,
  .fork, .rotate 8, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 1, .fork, .rotate 6, .join, .rotate 7,
  .fork, .rotate 5, .fork, .rotate 4, .join, .rotate 5,
  .fork, .rotate 3, .fork, .fork, .fork]
theorem reference057 : evaluate program057 = cfmap selected057 := evaluate_eq _
def table057 : Data 80 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfihkjmlon"
  nodes := "%?!2#,+1'P)J&5-o/($W3.;I7<9 :T=\"E]AFC6DbG8OSKXM@*^QL>eU4NaYf[BRj_ZHicV\\mgd`nkhl0"
  faces := "\";$? 2(,*1&P.%05'o4#-W8E:I6<>9!TBOD]@FHC7bL+NSJXR)K^V=3eZM\\aAf`QYjdGUih[cml_gn/k"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered057 : numbered program057 = table057.map := by
  apply table057.eq_of_tables
  decide +kernel
def vertex057 : Fin 80 → Fin 18 := lookup ("JIJMJKBABQBCAKALAQKMKLHGHNHIINIMFEFOFGGOGNDCDRDE" ++
    "CQCRMNMLEREPEORQRPNONLOPOLPQPLLQ")
def representative057 : Fin 18 → Fin 80 := lookupBase 32 "'&+JA@76! %/#9C[)M"
def graph057 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table057.map vertex057
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph057.Adj := by unfold graph057; infer_instance
def faces057 : ConfigurationFaceGraph.Presentation table057.map graph057 where
  vertex := vertex057
  representative := representative057
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization057 : Realization (cfmap selected057) table057 0 :=
  reference057 ▸
    ({
      numbering := (index program057).symm
      map_eq := numbered057
      point_eq := by decide +kernel } : Realization (evaluate program057) table057 0)
def ring057 : List (Fin 80) := [5, 0, 27, 22, 37, 32, 47, 42, 11, 6, 12]
def boundary057 : List (Fin 18) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
theorem cpring057 : table057.map.cpring 0 = ring057 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace057 (et : List Color) :
    (cfmap selected057).map.RingTrace (cfring selected057).reverse et ↔
      KempeBoundarySplit.GraphTrace graph057 boundary057.reverse et := by
  rw [cfring, List.reverse_reverse, realization057.forwardRingTrace,
    cpring057, faces057.ringTrace_iff]
  rfl
def darts057 : List (Fin 80) := [38, 61, 73]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration057 : (ctrenum selected057.prog).map realization057.numbering =
    numberedKernelEdges program057 :=
  Realization.map_numbering_of_heq (n := 80) (t := table057) (p := 0)
    {
      numbering := (index program057).symm
      map_eq := numbered057
      point_eq := by decide +kernel } reference057 (kernelEdges_heq program057)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract057 : (cfcontract selected057).map realization057.numbering =
    darts057 := by
  unfold cfcontract
  erw [← listMask_map, enumeration057]
  decide +kernel
theorem contractTrace057 (et : List Color) :
    (cfmap selected057).map.CcRingTrace (cfcontract selected057)
      (cfring selected057).reverse et ↔
      ∃ k : faces057.ContractAssignment darts057,
        et = trace (boundary057.reverse.map k.val) := by
  rw [realization057.ccRingTrace, contract057, cfring, List.reverse_reverse,
    realization057.ring, cpring057, faces057.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid057 : (cfmap selected057).map.ValidContract
    (cfring selected057) (cfcontract selected057) := by
  have hs : (contractCtree selected057).isSome = true := by decide +kernel
  cases hc : contractCtree selected057 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected058 : Config := { cf058 with contract := [17, 27] }
def program058 : List Step := [
  .join, .rotate 3, .join, .rotate 10, .join, .rotate 10,
  .fork, .rotate 8, .join, .rotate 1, .fork, .rotate 5,
  .join, .rotate 3, .join, .rotate 8, .join, .rotate 8,
  .fork, .rotate 7, .fork, .rotate 5, .fork, .fork,
  .fork, .rotate 3, .fork, .rotate 1, .fork]
theorem reference058 : evaluate program058 = cfmap selected058 := evaluate_eq _
def table058 : Data 80 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfihkjmlon"
  nodes := "%?!2#,+1'V)@&5-o/($]3.;K7<9 :Z=\"EYARCL6QG^I8FUMbOHDiSN*fWB>a[4Je_\\Pmc`XjgThnkdl0"
  faces := "\";$? 2(,*1&V.%05'o4#-]8F:K6<>9!ZB+DY@RHLJQ7^NEPUGbTCMiX)Af\\=3a`I[edO_mhWSjlgcn/k"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered058 : numbered program058 = table058.map := by
  apply table058.eq_of_tables
  decide +kernel
def vertex058 : Fin 80 → Fin 18 := lookup ("JIJMJKBABQBCAKALAQKMKLHGHNHIINIMDCDRDEGFGOGNFEFP" ++
    "FOEREPCQCRMNMLNONLOPOLRQRPPQPLLQ")
def representative058 : Fin 18 → Fin 80 := lookupBase 32 "'&+@EG76! %/#9IO)C"
def graph058 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table058.map vertex058
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph058.Adj := by unfold graph058; infer_instance
def faces058 : ConfigurationFaceGraph.Presentation table058.map graph058 where
  vertex := vertex058
  representative := representative058
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization058 : Realization (cfmap selected058) table058 0 :=
  reference058 ▸
    ({
      numbering := (index program058).symm
      map_eq := numbered058
      point_eq := by decide +kernel } : Realization (evaluate program058) table058 0)
def ring058 : List (Fin 80) := [5, 0, 27, 22, 38, 44, 37, 32, 11, 6, 12]
def boundary058 : List (Fin 18) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
theorem cpring058 : table058.map.cpring 0 = ring058 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace058 (et : List Color) :
    (cfmap selected058).map.RingTrace (cfring selected058).reverse et ↔
      KempeBoundarySplit.GraphTrace graph058 boundary058.reverse et := by
  rw [cfring, List.reverse_reverse, realization058.forwardRingTrace,
    cpring058, faces058.ringTrace_iff]
  rfl
def darts058 : List (Fin 80) := [40, 77]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration058 : (ctrenum selected058.prog).map realization058.numbering =
    numberedKernelEdges program058 :=
  Realization.map_numbering_of_heq (n := 80) (t := table058) (p := 0)
    {
      numbering := (index program058).symm
      map_eq := numbered058
      point_eq := by decide +kernel } reference058 (kernelEdges_heq program058)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract058 : (cfcontract selected058).map realization058.numbering =
    darts058 := by
  unfold cfcontract
  erw [← listMask_map, enumeration058]
  decide +kernel
theorem contractTrace058 (et : List Color) :
    (cfmap selected058).map.CcRingTrace (cfcontract selected058)
      (cfring selected058).reverse et ↔
      ∃ k : faces058.ContractAssignment darts058,
        et = trace (boundary058.reverse.map k.val) := by
  rw [realization058.ccRingTrace, contract058, cfring, List.reverse_reverse,
    realization058.ring, cpring058, faces058.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid058 : (cfmap selected058).map.ValidContract
    (cfring selected058) (cfcontract selected058) := by
  have hs : (contractCtree selected058).isSome = true := by decide +kernel
  cases hc : contractCtree selected058 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected073 : Config := { cf073 with contract := [25] }
def program073 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 3,
  .join, .rotate 10, .fork, .rotate 3, .join, .rotate 9,
  .fork, .rotate 3, .join, .rotate 8, .fork, .rotate 3,
  .join, .rotate 7, .fork, .rotate 2, .join, .rotate 1,
  .fork, .rotate 4, .fork, .rotate 3, .fork, .rotate 1,
  .fork, .fork]
theorem reference073 : evaluate program073 = cfmap selected073 := evaluate_eq _
def table073 : Data 84 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsr"
  nodes := "%]!,#&+/'6)0$a-(591@3:*i72?C;J=D4mA<IMETGN>bKFSWOXQ HeUPRnY^[\"\\f_.LscV`jg8hqkBZrolpd"
  faces := "\"S$] ,(%*/&6.#'a2+490@8)1i<5>C:JB3;mF?HMDTL=EbPIRWNXVGOeZQ\\n!^`[-fdKUsh_7jlgAqpYkrco"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered073 : numbered program073 = table073.map := by
  apply table073.eq_of_tables
  decide +kernel
def vertex073 : Fin 84 → Fin 19 := lookup ("LALNLKJKJOJIKNKOHIHPHGIOIPFGFQFEGPGQDEDSDCEQESBC" ++
    "BRBACSCRARAMANNMNOSQSROMOPPMPQMRMQQR")
def representative073 : Fin 19 → Fin 84 := lookupBase 32 "!NID?:50+&% [#)3=QG"
def graph073 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table073.map vertex073
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph073.Adj := by unfold graph073; infer_instance
def faces073 : ConfigurationFaceGraph.Presentation table073.map graph073 where
  vertex := vertex073
  representative := representative073
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization073 : Realization (cfmap selected073) table073 0 :=
  reference073 ▸
    ({
      numbering := (index program073).symm
      map_eq := numbered073
      point_eq := by decide +kernel } : Realization (evaluate program073) table073 0)
def ring073 : List (Fin 84) := [5, 0, 51, 46, 41, 36, 31, 26, 21, 16, 11, 6]
def boundary073 : List (Fin 19) := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 10]
theorem cpring073 : table073.map.cpring 0 = ring073 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace073 (et : List Color) :
    (cfmap selected073).map.RingTrace (cfring selected073).reverse et ↔
      KempeBoundarySplit.GraphTrace graph073 boundary073.reverse et := by
  rw [cfring, List.reverse_reverse, realization073.forwardRingTrace,
    cpring073, faces073.ringTrace_iff]
  rfl
def darts073 : List (Fin 84) := [78]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration073 : (ctrenum selected073.prog).map realization073.numbering =
    numberedKernelEdges program073 :=
  Realization.map_numbering_of_heq (n := 84) (t := table073) (p := 0)
    {
      numbering := (index program073).symm
      map_eq := numbered073
      point_eq := by decide +kernel } reference073 (kernelEdges_heq program073)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract073 : (cfcontract selected073).map realization073.numbering =
    darts073 := by
  unfold cfcontract
  erw [← listMask_map, enumeration073]
  decide +kernel
theorem contractTrace073 (et : List Color) :
    (cfmap selected073).map.CcRingTrace (cfcontract selected073)
      (cfring selected073).reverse et ↔
      ∃ k : faces073.ContractAssignment darts073,
        et = trace (boundary073.reverse.map k.val) := by
  rw [realization073.ccRingTrace, contract073, cfring, List.reverse_reverse,
    realization073.ring, cpring073, faces073.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid073 : (cfmap selected073).map.ValidContract
    (cfring selected073) (cfcontract selected073) := by
  have hs : (contractCtree selected073).isSome = true := by decide +kernel
  cases hc : contractCtree selected073 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected075 : Config := { cf075 with contract := [15, 29] }
def program075 : List Step := [
  .join, .rotate 3, .join, .rotate 11, .join, .rotate 11,
  .fork, .rotate 9, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 6, .join, .rotate 2,
  .join, .rotate 8, .fork, .rotate 7, .fork, .rotate 5,
  .fork, .rotate 3, .fork, .rotate 3, .fork, .fork,
  .fork]
theorem reference075 : evaluate program075 = cfmap selected075 := evaluate_eq _
def table075 : Data 84 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsr"
  nodes := "%?!2#,+1'Z)J&5-s/($a3.;I7<9 :^=\"EUAFC6DfG8O]KVMP@YQjSBNeWR*b[L>i_4\\ncXHmg`Tqkhdrolp0"
  faces := "\";$? 2(,*1&Z.%05's4#-a8E:I6<>9!^BPDU@FHC7fL+N]JVROTYAjXMQe\\)Kb`=3id[WnhG_mlSgqpckr/o"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered075 : numbered program075 = table075.map := by
  apply table075.eq_of_tables
  decide +kernel
def vertex075 : Fin 84 → Fin 19 := lookup ("KJKNKLBABRBCALAMARLNLMIHIOIJJOJNGFGPGHHPHODCDSDE" ++
    "FEFQFPESEQCRCSNONMSRSQOPOMPQPMQRQMMR")
def representative075 : Fin 19 → Fin 84 := lookupBase 32 "'&+JOA@76! %/#9CS)M"
def graph075 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table075.map vertex075
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph075.Adj := by unfold graph075; infer_instance
def faces075 : ConfigurationFaceGraph.Presentation table075.map graph075 where
  vertex := vertex075
  representative := representative075
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization075 : Realization (cfmap selected075) table075 0 :=
  reference075 ▸
    ({
      numbering := (index program075).symm
      map_eq := numbered075
      point_eq := by decide +kernel } : Realization (evaluate program075) table075 0)
def ring075 : List (Fin 84) := [5, 0, 27, 22, 37, 32, 48, 47, 42, 11, 6, 12]
def boundary075 : List (Fin 19) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
theorem cpring075 : table075.map.cpring 0 = ring075 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace075 (et : List Color) :
    (cfmap selected075).map.RingTrace (cfring selected075).reverse et ↔
      KempeBoundarySplit.GraphTrace graph075 boundary075.reverse et := by
  rw [cfring, List.reverse_reverse, realization075.forwardRingTrace,
    cpring075, faces075.ringTrace_iff]
  rfl
def darts075 : List (Fin 84) := [38, 81]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration075 : (ctrenum selected075.prog).map realization075.numbering =
    numberedKernelEdges program075 :=
  Realization.map_numbering_of_heq (n := 84) (t := table075) (p := 0)
    {
      numbering := (index program075).symm
      map_eq := numbered075
      point_eq := by decide +kernel } reference075 (kernelEdges_heq program075)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract075 : (cfcontract selected075).map realization075.numbering =
    darts075 := by
  unfold cfcontract
  erw [← listMask_map, enumeration075]
  decide +kernel
theorem contractTrace075 (et : List Color) :
    (cfmap selected075).map.CcRingTrace (cfcontract selected075)
      (cfring selected075).reverse et ↔
      ∃ k : faces075.ContractAssignment darts075,
        et = trace (boundary075.reverse.map k.val) := by
  rw [realization075.ccRingTrace, contract075, cfring, List.reverse_reverse,
    realization075.ring, cpring075, faces075.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid075 : (cfmap selected075).map.ValidContract
    (cfring selected075) (cfcontract selected075) := by
  have hs : (contractCtree selected075).isSome = true := by decide +kernel
  cases hc : contractCtree selected075 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected121 : Config := { cf121 with contract := [13] }
def program121 : List Step := [
  .join, .rotate 3, .join, .rotate 9, .join, .rotate 1,
  .fork, .rotate 3, .join, .rotate 9, .fork, .rotate 3,
  .join, .rotate 8, .fork, .rotate 4, .join, .rotate 7,
  .join, .rotate 7, .fork, .rotate 3, .fork, .rotate 1,
  .fork, .rotate 3, .fork, .rotate 1, .fork, .rotate 2,
  .fork]
theorem reference121 : evaluate program121 = cfmap selected121 := evaluate_eq _
def table121 : Data 80 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfihkjmlon"
  nodes := "%O!,#1+5'<)6$]-2/&0a3(;?7F9@*m=8EIAVCP:bGB UKZM\"JYQiSLDeWRN^[.\\j_4HfcXdogT`nk>lh"
  faces := "\"J$O ,(1*5&<.#0]%24/'a8+:?6F>)7mB;DI@VH9AbLPNU!ZRETYKiXCQe\\M-^`[3jdGWfhcSol_=ngk"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered121 : numbered program121 = table121.map := by
  apply table121.eq_of_tables
  decide +kernel
def vertex121 : Fin 80 → Fin 18 := lookup ("JKJMJIGHGOGFIMINIHHNHOEFEPEDFOFPCDCRCBDPDRKAKLKM" ++
    "ABAQALBRBQMLMNNLNORPRQQPQLOLOPPL")
def representative121 : Fin 18 → Fin 80 := lookupBase 32 "KE@;6+&'% !M#/)9SC"
def graph121 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table121.map vertex121
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph121.Adj := by unfold graph121; infer_instance
def faces121 : ConfigurationFaceGraph.Presentation table121.map graph121 where
  vertex := vertex121
  representative := representative121
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization121 : Realization (cfmap selected121) table121 0 :=
  reference121 ▸
    ({
      numbering := (index program121).symm
      map_eq := numbered121
      point_eq := by decide +kernel } : Realization (evaluate program121) table121 0)
def ring121 : List (Fin 80) := [5, 0, 42, 48, 37, 32, 27, 22, 11, 6, 17]
def boundary121 : List (Fin 18) := [7, 6, 5, 4, 3, 2, 1, 0, 10, 9, 8]
theorem cpring121 : table121.map.cpring 0 = ring121 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace121 (et : List Color) :
    (cfmap selected121).map.RingTrace (cfring selected121).reverse et ↔
      KempeBoundarySplit.GraphTrace graph121 boundary121.reverse et := by
  rw [cfring, List.reverse_reverse, realization121.forwardRingTrace,
    cpring121, faces121.ringTrace_iff]
  rfl
def darts121 : List (Fin 80) := [77]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration121 : (ctrenum selected121.prog).map realization121.numbering =
    numberedKernelEdges program121 :=
  Realization.map_numbering_of_heq (n := 80) (t := table121) (p := 0)
    {
      numbering := (index program121).symm
      map_eq := numbered121
      point_eq := by decide +kernel } reference121 (kernelEdges_heq program121)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract121 : (cfcontract selected121).map realization121.numbering =
    darts121 := by
  unfold cfcontract
  erw [← listMask_map, enumeration121]
  decide +kernel
theorem contractTrace121 (et : List Color) :
    (cfmap selected121).map.CcRingTrace (cfcontract selected121)
      (cfring selected121).reverse et ↔
      ∃ k : faces121.ContractAssignment darts121,
        et = trace (boundary121.reverse.map k.val) := by
  rw [realization121.ccRingTrace, contract121, cfring, List.reverse_reverse,
    realization121.ring, cpring121, faces121.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid121 : (cfmap selected121).map.ValidContract
    (cfring selected121) (cfcontract selected121) := by
  have hs : (contractCtree selected121).isSome = true := by decide +kernel
  cases hc : contractCtree selected121 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected122 : Config := { cf122 with contract := [7] }
def program122 : List Step := [
  .join, .rotate 3, .join, .rotate 10, .join, .rotate 10,
  .fork, .rotate 6, .join, .rotate 3, .join, .rotate 9,
  .join, .rotate 9, .fork, .rotate 7, .join, .rotate 1,
  .fork, .rotate 7, .fork, .rotate 5, .fork, .fork,
  .fork, .rotate 3, .fork, .fork]
theorem reference122 : evaluate program122 = cfmap selected122 := evaluate_eq _
def table122 : Data 80 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfihkjmlon"
  nodes := "%A!2#,+1'V)L&5-j/($]3.;U7H9B G=Z?\"<KC^E>:bIDQYMRO6PiS8*fWN@a[4Fe_\\Joc`XmgT0nkhld"
  faces := "\"<$A 2(,*1&V.%05'j4#-]8Q:U6H>B@G!ZD;FK=^J9CbN+PYLRTO7iX)Mf\\?3a`E[edI_ohWSml/gnck"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered122 : numbered program122 = table122.map := by
  apply table122.eq_of_tables
  decide +kernel
def vertex122 : Fin 80 → Fin 18 := lookup ("JIJMJKBABQBCAKALAQKMKLFEFPFGIHINIMHGHOHNGPGODCDR" ++
    "DEEREPCQCRMNMLNONLOPOLRQRPQLQPPL")
def representative122 : Fin 18 → Fin 80 := lookupBase 32 "'&+L76;=! %/#?E9)O"
def graph122 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table122.map vertex122
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph122.Adj := by unfold graph122; infer_instance
def faces122 : ConfigurationFaceGraph.Presentation table122.map graph122 where
  vertex := vertex122
  representative := representative122
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization122 : Realization (cfmap selected122) table122 0 :=
  reference122 ▸
    ({
      numbering := (index program122).symm
      map_eq := numbered122
      point_eq := by decide +kernel } : Realization (evaluate program122) table122 0)
def ring122 : List (Fin 80) := [5, 0, 28, 34, 27, 22, 49, 44, 11, 6, 12]
def boundary122 : List (Fin 18) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
theorem cpring122 : table122.map.cpring 0 = ring122 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace122 (et : List Color) :
    (cfmap selected122).map.RingTrace (cfring selected122).reverse et ↔
      KempeBoundarySplit.GraphTrace graph122 boundary122.reverse et := by
  rw [cfring, List.reverse_reverse, realization122.forwardRingTrace,
    cpring122, faces122.ringTrace_iff]
  rfl
def darts122 : List (Fin 80) := [74]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration122 : (ctrenum selected122.prog).map realization122.numbering =
    numberedKernelEdges program122 :=
  Realization.map_numbering_of_heq (n := 80) (t := table122) (p := 0)
    {
      numbering := (index program122).symm
      map_eq := numbered122
      point_eq := by decide +kernel } reference122 (kernelEdges_heq program122)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract122 : (cfcontract selected122).map realization122.numbering =
    darts122 := by
  unfold cfcontract
  erw [← listMask_map, enumeration122]
  decide +kernel
theorem contractTrace122 (et : List Color) :
    (cfmap selected122).map.CcRingTrace (cfcontract selected122)
      (cfring selected122).reverse et ↔
      ∃ k : faces122.ContractAssignment darts122,
        et = trace (boundary122.reverse.map k.val) := by
  rw [realization122.ccRingTrace, contract122, cfring, List.reverse_reverse,
    realization122.ring, cpring122, faces122.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid122 : (cfmap selected122).map.ValidContract
    (cfring selected122) (cfcontract selected122) := by
  have hs : (contractCtree selected122).isSome = true := by decide +kernel
  cases hc : contractCtree selected122 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected126 : Config := { cf126 with contract := [12, 21, 26, 28] }
def program126 : List Step := [
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 2, .join, .rotate 9, .fork, .rotate 7,
  .join, .rotate 1, .fork, .rotate 5, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 5, .fork, .fork,
  .fork, .rotate 3, .fork, .fork]
theorem reference126 : evaluate program126 = cfmap selected126 := evaluate_eq _
def table126 : Data 80 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfihkjmlon"
  nodes := "%/!J#O+;',) *Z-\"5I1<36&?7^9(4b=8EYAFC0DiG2$]KPMUNjQVS@TfWB.a[L:e_\\>oc`XmgHRnkhld"
  faces := "\"+$/ J(6*;&,.)!Z2E4I0<85:?'^>37bBUDY@FHC1iL#N]%PRMTjOVXSAf\\-Ka`9[ed=_ohWGmlQgnck"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered126 : numbered program126 = table126.map := by
  apply table126.eq_of_tables
  decide +kernel
def vertex126 : Fin 80 → Fin 18 := lookup ("JIJMJKHGHNHIINIMEDEPEFGFGOGNFPFOCBCRCDDRDPKMKLKA" ++
    "ALAQABBQBRMNMLNONLOPOLRQRPQLQPPL")
def representative126 : Fin 18 → Fin 80 := lookupBase 32 "OA@105'&! %M#)93SC"
def graph126 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table126.map vertex126
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph126.Adj := by unfold graph126; infer_instance
def faces126 : ConfigurationFaceGraph.Presentation table126.map graph126 where
  vertex := vertex126
  representative := representative126
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization126 : Realization (cfmap selected126) table126 0 :=
  reference126 ▸
    ({
      numbering := (index program126).symm
      map_eq := numbered126
      point_eq := by decide +kernel } : Realization (evaluate program126) table126 0)
def ring126 : List (Fin 80) := [5, 0, 11, 6, 22, 21, 16, 37, 32, 53, 47]
def boundary126 : List (Fin 18) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
theorem cpring126 : table126.map.cpring 0 = ring126 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace126 (et : List Color) :
    (cfmap selected126).map.RingTrace (cfring selected126).reverse et ↔
      KempeBoundarySplit.GraphTrace graph126 boundary126.reverse et := by
  rw [cfring, List.reverse_reverse, realization126.forwardRingTrace,
    cpring126, faces126.ringTrace_iff]
  rfl
def darts126 : List (Fin 80) := [31, 50, 69, 77]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration126 : (ctrenum selected126.prog).map realization126.numbering =
    numberedKernelEdges program126 :=
  Realization.map_numbering_of_heq (n := 80) (t := table126) (p := 0)
    {
      numbering := (index program126).symm
      map_eq := numbered126
      point_eq := by decide +kernel } reference126 (kernelEdges_heq program126)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract126 : (cfcontract selected126).map realization126.numbering =
    darts126 := by
  unfold cfcontract
  erw [← listMask_map, enumeration126]
  decide +kernel
theorem contractTrace126 (et : List Color) :
    (cfmap selected126).map.CcRingTrace (cfcontract selected126)
      (cfring selected126).reverse et ↔
      ∃ k : faces126.ContractAssignment darts126,
        et = trace (boundary126.reverse.map k.val) := by
  rw [realization126.ccRingTrace, contract126, cfring, List.reverse_reverse,
    realization126.ring, cpring126, faces126.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid126 : (cfmap selected126).map.ValidContract
    (cfring selected126) (cfcontract selected126) := by
  have hs : (contractCtree selected126).isSome = true := by decide +kernel
  cases hc : contractCtree selected126 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected139 : Config := { cf139 with contract := [7] }
def program139 : List Step := [
  .join, .rotate 3, .join, .rotate 11, .join, .rotate 11,
  .fork, .rotate 8, .join, .rotate 2, .join, .rotate 10,
  .fork, .rotate 8, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 1, .fork, .rotate 7, .fork, .rotate 5,
  .fork, .fork, .rotate 3, .fork, .rotate 2, .fork,
  .rotate 2, .fork]
theorem reference139 : evaluate program139 = cfmap selected139 := evaluate_eq _
def table139 : Data 84 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsr"
  nodes := "%A!2#,+1'Z)P&5-n/($a3.;O7B9< E=^?\":bC>KYGLI6JjM8U]QVSFTiWH*f[R@e_4Dmc`\\qgXNskd0rohpl"
  faces := "\"<$A 2(,*1&Z.%05'n4#-a8K:O6B>;@E!^D9=bHUJYFLNI7jR+T]PVXSGi\\)Qf`?3edC_mh[WqlMcsp/grko"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered139 : numbered program139 = table139.map := by
  apply table139.eq_of_tables
  decide +kernel
def vertex139 : Fin 84 → Fin 19 := lookup ("KJKNKLBABRBCALAMARLNLMHGHPHIJIJOJNIPIOFEFQFGGQGP" ++
    "DCDSDEESEQCRCSNONMOPOMSRSQPQPMRMRQQM")
def representative139 : Fin 19 → Fin 84 := lookupBase 32 "'&+PGF76;! %/#?9I)S"
def graph139 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table139.map vertex139
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph139.Adj := by unfold graph139; infer_instance
def faces139 : ConfigurationFaceGraph.Presentation table139.map graph139 where
  vertex := vertex139
  representative := representative139
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization139 : Realization (cfmap selected139) table139 0 :=
  reference139 ▸
    ({
      numbering := (index program139).symm
      map_eq := numbered139
      point_eq := by decide +kernel } : Realization (evaluate program139) table139 0)
def ring139 : List (Fin 84) := [5, 0, 28, 27, 22, 43, 38, 53, 48, 11, 6, 12]
def boundary139 : List (Fin 19) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
theorem cpring139 : table139.map.cpring 0 = ring139 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace139 (et : List Color) :
    (cfmap selected139).map.RingTrace (cfring selected139).reverse et ↔
      KempeBoundarySplit.GraphTrace graph139 boundary139.reverse et := by
  rw [cfring, List.reverse_reverse, realization139.forwardRingTrace,
    cpring139, faces139.ringTrace_iff]
  rfl
def darts139 : List (Fin 84) := [78]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration139 : (ctrenum selected139.prog).map realization139.numbering =
    numberedKernelEdges program139 :=
  Realization.map_numbering_of_heq (n := 84) (t := table139) (p := 0)
    {
      numbering := (index program139).symm
      map_eq := numbered139
      point_eq := by decide +kernel } reference139 (kernelEdges_heq program139)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract139 : (cfcontract selected139).map realization139.numbering =
    darts139 := by
  unfold cfcontract
  erw [← listMask_map, enumeration139]
  decide +kernel
theorem contractTrace139 (et : List Color) :
    (cfmap selected139).map.CcRingTrace (cfcontract selected139)
      (cfring selected139).reverse et ↔
      ∃ k : faces139.ContractAssignment darts139,
        et = trace (boundary139.reverse.map k.val) := by
  rw [realization139.ccRingTrace, contract139, cfring, List.reverse_reverse,
    realization139.ring, cpring139, faces139.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid139 : (cfmap selected139).map.ValidContract
    (cfring selected139) (cfcontract selected139) := by
  have hs : (contractCtree selected139).isSome = true := by decide +kernel
  cases hc : contractCtree selected139 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected144 : Config := { cf144 with contract := [14] }
def program144 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 3,
  .join, .rotate 10, .fork, .rotate 3, .join, .rotate 9,
  .fork, .rotate 3, .join, .rotate 8, .fork, .rotate 4,
  .join, .rotate 7, .join, .rotate 7, .fork, .rotate 3,
  .fork, .rotate 4, .fork, .rotate 1, .fork, .rotate 2,
  .fork, .rotate 1, .fork]
theorem reference144 : evaluate program144 = cfmap selected144 := evaluate_eq _
def table144 : Data 84 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsr"
  nodes := "%S!,#&+/'6)0$a-(591@3:*m72?C;J=D4qA<IMEZGT>bKF YO^Q\"N]UiWPHe[VRj_.Lfc\\dsgX`nk8lroBph"
  faces := "\"N$S ,(%*/&6.#'a2+490@8)1m<5>C:JB3;qF?HMDZL=EbPTRY!^VIX]Oi\\GUe`Q-jdK[fhcWsl_7npkArgo"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered144 : numbered program144 = table144.map := by
  apply table144.eq_of_tables
  decide +kernel
def vertex144 : Fin 84 → Fin 19 := lookup ("KLKNKJIJIOIHJNJOGHGPGFHOHPEFEQEDFPFQCDCSCBDQDSLA" ++
    "LMLNABARAMBSBRNMNOSQSRRQRMOMOPPMPQQM")
def representative144 : Fin 19 → Fin 84 := lookupBase 32 "OID?:50+&% !Q#)3=WG"
def graph144 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table144.map vertex144
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph144.Adj := by unfold graph144; infer_instance
def faces144 : ConfigurationFaceGraph.Presentation table144.map graph144 where
  vertex := vertex144
  representative := representative144
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization144 : Realization (cfmap selected144) table144 0 :=
  reference144 ▸
    ({
      numbering := (index program144).symm
      map_eq := numbered144
      point_eq := by decide +kernel } : Realization (evaluate program144) table144 0)
def ring144 : List (Fin 84) := [5, 0, 46, 52, 41, 36, 31, 26, 21, 16, 11, 6]
def boundary144 : List (Fin 19) := [8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 10, 9]
theorem cpring144 : table144.map.cpring 0 = ring144 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace144 (et : List Color) :
    (cfmap selected144).map.RingTrace (cfring selected144).reverse et ↔
      KempeBoundarySplit.GraphTrace graph144 boundary144.reverse et := by
  rw [cfring, List.reverse_reverse, realization144.forwardRingTrace,
    cpring144, faces144.ringTrace_iff]
  rfl
def darts144 : List (Fin 84) := [81]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration144 : (ctrenum selected144.prog).map realization144.numbering =
    numberedKernelEdges program144 :=
  Realization.map_numbering_of_heq (n := 84) (t := table144) (p := 0)
    {
      numbering := (index program144).symm
      map_eq := numbered144
      point_eq := by decide +kernel } reference144 (kernelEdges_heq program144)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract144 : (cfcontract selected144).map realization144.numbering =
    darts144 := by
  unfold cfcontract
  erw [← listMask_map, enumeration144]
  decide +kernel
theorem contractTrace144 (et : List Color) :
    (cfmap selected144).map.CcRingTrace (cfcontract selected144)
      (cfring selected144).reverse et ↔
      ∃ k : faces144.ContractAssignment darts144,
        et = trace (boundary144.reverse.map k.val) := by
  rw [realization144.ccRingTrace, contract144, cfring, List.reverse_reverse,
    realization144.ring, cpring144, faces144.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid144 : (cfmap selected144).map.ValidContract
    (cfring selected144) (cfcontract selected144) := by
  have hs : (contractCtree selected144).isSome = true := by decide +kernel
  cases hc : contractCtree selected144 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected145 : Config := { cf145 with contract := [5, 19, 27, 29] }
def program145 : List Step := [
  .join, .rotate 3, .join, .rotate 11, .join, .rotate 11,
  .fork, .rotate 9, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 2, .join, .rotate 9, .fork, .rotate 7,
  .join, .rotate 1, .fork, .rotate 7, .fork, .rotate 5,
  .fork, .fork, .fork, .rotate 3, .fork, .fork]
theorem reference145 : evaluate program145 = cfmap selected145 := evaluate_eq _
def table145 : Data 84 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsr"
  nodes := "%?!2#,+1'Z)P&5-n/($a3.;K7<9 :^=\"EYALCF6OGbI8DfMHU]QVS@TmWB*j[R>e_4Jic`Nsgd\\qkX0rolph"
  faces := "\";$? 2(,*1&Z.%05'n4#-a8F:K6<>9!^BUDY@LHEJO7bNCGfR+T]PVXSAm\\)Qj`=3edI_ihMcsl[Wqp/krgo"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered145 : numbered program145 = table145.map := by
  apply table145.eq_of_tables
  decide +kernel
def vertex145 : Fin 84 → Fin 19 := lookup ("KJKNKLBABRBCALAMARLNLMIHIOIJJOJNFEFQFGHGHPHOGQGP" ++
    "DCDSDEESEQCRCSNONMOPOMPQPMSRSQRMRQQM")
def representative145 : Fin 19 → Fin 84 := lookupBase 32 "'&+PA@E76! %/#9IC)S"
def graph145 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table145.map vertex145
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph145.Adj := by unfold graph145; infer_instance
def faces145 : ConfigurationFaceGraph.Presentation table145.map graph145 where
  vertex := vertex145
  representative := representative145
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization145 : Realization (cfmap selected145) table145 0 :=
  reference145 ▸
    ({
      numbering := (index program145).symm
      map_eq := numbered145
      point_eq := by decide +kernel } : Realization (evaluate program145) table145 0)
def ring145 : List (Fin 84) := [5, 0, 27, 22, 38, 37, 32, 53, 48, 11, 6, 12]
def boundary145 : List (Fin 19) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
theorem cpring145 : table145.map.cpring 0 = ring145 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace145 (et : List Color) :
    (cfmap selected145).map.RingTrace (cfring selected145).reverse et ↔
      KempeBoundarySplit.GraphTrace graph145 boundary145.reverse et := by
  rw [cfring, List.reverse_reverse, realization145.forwardRingTrace,
    cpring145, faces145.ringTrace_iff]
  rfl
def darts145 : List (Fin 84) := [17, 47, 73, 81]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration145 : (ctrenum selected145.prog).map realization145.numbering =
    numberedKernelEdges program145 :=
  Realization.map_numbering_of_heq (n := 84) (t := table145) (p := 0)
    {
      numbering := (index program145).symm
      map_eq := numbered145
      point_eq := by decide +kernel } reference145 (kernelEdges_heq program145)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract145 : (cfcontract selected145).map realization145.numbering =
    darts145 := by
  unfold cfcontract
  erw [← listMask_map, enumeration145]
  decide +kernel
theorem contractTrace145 (et : List Color) :
    (cfmap selected145).map.CcRingTrace (cfcontract selected145)
      (cfring selected145).reverse et ↔
      ∃ k : faces145.ContractAssignment darts145,
        et = trace (boundary145.reverse.map k.val) := by
  rw [realization145.ccRingTrace, contract145, cfring, List.reverse_reverse,
    realization145.ring, cpring145, faces145.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid145 : (cfmap selected145).map.ValidContract
    (cfring selected145) (cfcontract selected145) := by
  have hs : (contractCtree selected145).isSome = true := by decide +kernel
  cases hc : contractCtree selected145 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected329 : Config := { cf329 with contract := [6] }
def program329 : List Step := [
  .join, .rotate 2, .join, .rotate 9, .fork, .rotate 7,
  .join, .rotate 1, .fork, .rotate 4, .join, .rotate 7,
  .fork, .rotate 4, .join, .rotate 1, .fork, .rotate 5,
  .join, .rotate 1, .fork, .rotate 4, .join, .rotate 1,
  .fork, .rotate 3, .fork, .rotate 1, .fork]
theorem reference329 : evaluate program329 = cfmap selected329 := evaluate_eq _
def table329 : Data 76 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfihkj"
  nodes := "%9!,#&+/'@):$k-(5I163 4M7\"?C;X=N*bA<0SEJG2HWK8D]OTQFRaUL>eY^[P\\i_VBfcZdjg`h."
  faces := "\"5$9 ,(%*/&@.#'k2D4I0683!M<+>C:XB);bFNHS1JLG7WP?R]ETVQKaZ=\\eO^`[UidAYfhc_j-g"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered329 : numbered program329 = table329.map := by
  apply table329.eq_of_tables
  decide +kernel
def vertex329 : Fin 76 → Fin 17 := lookup ("JIJKJABABPBCAKAPHGHLHIILIKDCDQDECPCQGFGMGLLMLKFE" ++
    "FNFMMNMKEQEOENNONKQPQOOPOKKP")
def representative329 : Fin 17 → Fin 76 := lookupBase 32 "%&+:?E10! #3GQ[)="
def graph329 : SimpleGraph (Fin 17) :=
  ConfigurationFaceGraph.graph table329.map vertex329
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph329.Adj := by unfold graph329; infer_instance
def faces329 : ConfigurationFaceGraph.Presentation table329.map graph329 where
  vertex := vertex329
  representative := representative329
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization329 : Realization (cfmap selected329) table329 0 :=
  reference329 ▸
    ({
      numbering := (index program329).symm
      map_eq := numbered329
      point_eq := by decide +kernel } : Realization (evaluate program329) table329 0)
def ring329 : List (Fin 76) := [5, 0, 21, 16, 36, 46, 31, 26, 11, 6]
def boundary329 : List (Fin 17) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 0]
theorem cpring329 : table329.map.cpring 0 = ring329 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace329 (et : List Color) :
    (cfmap selected329).map.RingTrace (cfring selected329).reverse et ↔
      KempeBoundarySplit.GraphTrace graph329 boundary329.reverse et := by
  rw [cfring, List.reverse_reverse, realization329.forwardRingTrace,
    cpring329, faces329.ringTrace_iff]
  rfl
def darts329 : List (Fin 76) := [75]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration329 : (ctrenum selected329.prog).map realization329.numbering =
    numberedKernelEdges program329 :=
  Realization.map_numbering_of_heq (n := 76) (t := table329) (p := 0)
    {
      numbering := (index program329).symm
      map_eq := numbered329
      point_eq := by decide +kernel } reference329 (kernelEdges_heq program329)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract329 : (cfcontract selected329).map realization329.numbering =
    darts329 := by
  unfold cfcontract
  erw [← listMask_map, enumeration329]
  decide +kernel
theorem contractTrace329 (et : List Color) :
    (cfmap selected329).map.CcRingTrace (cfcontract selected329)
      (cfring selected329).reverse et ↔
      ∃ k : faces329.ContractAssignment darts329,
        et = trace (boundary329.reverse.map k.val) := by
  rw [realization329.ccRingTrace, contract329, cfring, List.reverse_reverse,
    realization329.ring, cpring329, faces329.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid329 : (cfmap selected329).map.ValidContract
    (cfring selected329) (cfcontract selected329) := by
  have hs : (contractCtree selected329).isSome = true := by decide +kernel
  cases hc : contractCtree selected329 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected336 : Config := { cf336 with contract := [8, 9, 26] }
def program336 : List Step := [
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 2, .join, .rotate 9, .fork, .rotate 6,
  .join, .rotate 2, .join, .rotate 8, .fork, .rotate 6,
  .join, .rotate 1, .fork, .rotate 5, .fork, .fork,
  .rotate 3, .fork, .fork, .rotate 2, .fork]
theorem reference336 : evaluate program336 = cfmap selected336 := evaluate_eq _
def table336 : Data 80 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfihkjmlon"
  nodes := "%/!P#U+;',) *]-\"5K1<36&?7Z9(4^=8EYALCF0OGjI2DeMH$fQVS@TbWB:a[.>m_\\XicNRogdJnk`lh"
  faces := "\"+$/ P(6*;&,.)!]2F4K0<85:?'Z>37^BUDY@LHEJO1jNCGeR#Tf%VXSAb\\9-a`=[mdWMihQcolI_ngk"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered336 : numbered program336 = table336.map := by
  apply table336.eq_of_tables
  decide +kernel
def vertex336 : Fin 80 → Fin 18 := lookup ("KJKLKAIHIMIJJMJLFEFOFGHGHNHMGOGNCBCRCDEDEPEODRDP" ++
    "ALAQABBQBRMNMLNONLRQRPQLQPOPOLLP")
def representative336 : Fin 18 → Fin 80 := lookupBase 32 "%A@E105'&! #)93ISC"
def graph336 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table336.map vertex336
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph336.Adj := by unfold graph336; infer_instance
def faces336 : ConfigurationFaceGraph.Presentation table336.map graph336 where
  vertex := vertex336
  representative := representative336
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization336 : Realization (cfmap selected336) table336 0 :=
  reference336 ▸
    ({
      numbering := (index program336).symm
      map_eq := numbered336
      point_eq := by decide +kernel } : Realization (evaluate program336) table336 0)
def ring336 : List (Fin 80) := [5, 0, 11, 6, 22, 21, 16, 38, 37, 32, 53]
def boundary336 : List (Fin 18) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]
theorem cpring336 : table336.map.cpring 0 = ring336 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace336 (et : List Color) :
    (cfmap selected336).map.RingTrace (cfring selected336).reverse et ↔
      KempeBoundarySplit.GraphTrace graph336 boundary336.reverse et := by
  rw [cfring, List.reverse_reverse, realization336.forwardRingTrace,
    cpring336, faces336.ringTrace_iff]
  rfl
def darts336 : List (Fin 80) := [28, 43, 77]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration336 : (ctrenum selected336.prog).map realization336.numbering =
    numberedKernelEdges program336 :=
  Realization.map_numbering_of_heq (n := 80) (t := table336) (p := 0)
    {
      numbering := (index program336).symm
      map_eq := numbered336
      point_eq := by decide +kernel } reference336 (kernelEdges_heq program336)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract336 : (cfcontract selected336).map realization336.numbering =
    darts336 := by
  unfold cfcontract
  erw [← listMask_map, enumeration336]
  decide +kernel
theorem contractTrace336 (et : List Color) :
    (cfmap selected336).map.CcRingTrace (cfcontract selected336)
      (cfring selected336).reverse et ↔
      ∃ k : faces336.ContractAssignment darts336,
        et = trace (boundary336.reverse.map k.val) := by
  rw [realization336.ccRingTrace, contract336, cfring, List.reverse_reverse,
    realization336.ring, cpring336, faces336.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid336 : (cfmap selected336).map.ValidContract
    (cfring selected336) (cfcontract selected336) := by
  have hs : (contractCtree selected336).isSome = true := by decide +kernel
  cases hc : contractCtree selected336 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected337 : Config := { cf337 with contract := [12, 13, 23] }
def program337 : List Step := [
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 6, .join, .rotate 2,
  .join, .rotate 8, .fork, .rotate 6, .join, .rotate 7,
  .fork, .rotate 5, .fork, .fork, .rotate 4, .join,
  .rotate 4, .fork, .rotate 2, .fork, .fork]
theorem reference337 : evaluate program337 = cfmap selected337 := evaluate_eq _
def table337 : Data 80 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfihkjmlon"
  nodes := "%9!,#&+/'P)J$o-(5E163 4W7\"?a;F=@0IATC2>XGBOSK\\M:*bQLD[U8HiYVNe]f_<Rjc^`mgZdnkhl."
  faces := "\"5$9 ,(%*/&P.#'o2@4E0683!W<O>a:FB?DI1TH=AXL+NSJ\\R)KbVC7[ZGUi^M`e;fdQ]jh_Ymlcgn-k"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered337 : numbered program337 = table337.map := by
  apply table337.eq_of_tables
  decide +kernel
def vertex337 : Fin 80 → Fin 18 := lookup ("KJKLKABABQBCALAQIHIMIJJMJLFEFOFGHGHNHMGOGNDCDRDE" ++
    "CQCRMNMLNONLEREPEORQRPOPOLPQPLLQ")
def representative337 : Fin 18 → Fin 80 := lookupBase 32 "%&+J;:?10! #3C=_)M"
def graph337 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table337.map vertex337
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph337.Adj := by unfold graph337; infer_instance
def faces337 : ConfigurationFaceGraph.Presentation table337.map graph337 where
  vertex := vertex337
  representative := representative337
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization337 : Realization (cfmap selected337) table337 0 :=
  reference337 ▸
    ({
      numbering := (index program337).symm
      map_eq := numbered337
      point_eq := by decide +kernel } : Realization (evaluate program337) table337 0)
def ring337 : List (Fin 80) := [5, 0, 21, 16, 32, 31, 26, 47, 42, 11, 6]
def boundary337 : List (Fin 18) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]
theorem cpring337 : table337.map.cpring 0 = ring337 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace337 (et : List Color) :
    (cfmap selected337).map.RingTrace (cfring selected337).reverse et ↔
      KempeBoundarySplit.GraphTrace graph337 boundary337.reverse et := by
  rw [cfring, List.reverse_reverse, realization337.forwardRingTrace,
    cpring337, faces337.ringTrace_iff]
  rfl
def darts337 : List (Fin 80) := [38, 65, 73]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration337 : (ctrenum selected337.prog).map realization337.numbering =
    numberedKernelEdges program337 :=
  Realization.map_numbering_of_heq (n := 80) (t := table337) (p := 0)
    {
      numbering := (index program337).symm
      map_eq := numbered337
      point_eq := by decide +kernel } reference337 (kernelEdges_heq program337)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract337 : (cfcontract selected337).map realization337.numbering =
    darts337 := by
  unfold cfcontract
  erw [← listMask_map, enumeration337]
  decide +kernel
theorem contractTrace337 (et : List Color) :
    (cfmap selected337).map.CcRingTrace (cfcontract selected337)
      (cfring selected337).reverse et ↔
      ∃ k : faces337.ContractAssignment darts337,
        et = trace (boundary337.reverse.map k.val) := by
  rw [realization337.ccRingTrace, contract337, cfring, List.reverse_reverse,
    realization337.ring, cpring337, faces337.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid337 : (cfmap selected337).map.ValidContract
    (cfring selected337) (cfcontract selected337) := by
  have hs : (contractCtree selected337).isSome = true := by decide +kernel
  cases hc : contractCtree selected337 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected340 : Config := { cf340 with contract := [6] }
def program340 : List Step := [
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 1,
  .fork, .rotate 5, .join, .rotate 7, .fork, .rotate 5,
  .fork, .rotate 5, .join, .rotate 1, .fork, .rotate 4,
  .join, .rotate 1, .fork, .rotate 3, .fork, .rotate 1,
  .fork]
theorem reference340 : evaluate program340 = cfmap selected340 := evaluate_eq _
def table340 : Data 80 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfihkjmlon"
  nodes := "%9!,#&+/'J)D$o-(5C163 4Q7\"?W;@=0>NA2IME\\GR*fKFB[O8:aSXU<VeYPHi]b_T`mcZLjg^hnkdl."
  faces := "\"5$9 ,(%*/&J.#'o2?4C0683!Q<R>W:@B=1NF+HMD\\L)EfPA7[TIVa;XZUOe^G`iSbd_YmhK]jlgcn-k"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered340 : numbered program340 = table340.map := by
  apply table340.eq_of_tables
  decide +kernel
def vertex340 : Fin 80 → Fin 18 := lookup ("KJKLKABABQBCALAQIHIMIJJMJLGFGNGHHNHMDCDRDECQCRMN" ++
    "MLFEFOFNNONLEREPEOOPOLRQRPPQPLLQ")
def representative340 : Fin 18 → Fin 80 := lookupBase 32 "%&+DI;:10! #3=U_)G"
def graph340 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table340.map vertex340
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph340.Adj := by unfold graph340; infer_instance
def faces340 : ConfigurationFaceGraph.Presentation table340.map graph340 where
  vertex := vertex340
  representative := representative340
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization340 : Realization (cfmap selected340) table340 0 :=
  reference340 ▸
    ({
      numbering := (index program340).symm
      map_eq := numbered340
      point_eq := by decide +kernel } : Realization (evaluate program340) table340 0)
def ring340 : List (Fin 80) := [5, 0, 21, 16, 31, 26, 50, 41, 36, 11, 6]
def boundary340 : List (Fin 18) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]
theorem cpring340 : table340.map.cpring 0 = ring340 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace340 (et : List Color) :
    (cfmap selected340).map.RingTrace (cfring selected340).reverse et ↔
      KempeBoundarySplit.GraphTrace graph340 boundary340.reverse et := by
  rw [cfring, List.reverse_reverse, realization340.forwardRingTrace,
    cpring340, faces340.ringTrace_iff]
  rfl
def darts340 : List (Fin 80) := [79]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration340 : (ctrenum selected340.prog).map realization340.numbering =
    numberedKernelEdges program340 :=
  Realization.map_numbering_of_heq (n := 80) (t := table340) (p := 0)
    {
      numbering := (index program340).symm
      map_eq := numbered340
      point_eq := by decide +kernel } reference340 (kernelEdges_heq program340)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract340 : (cfcontract selected340).map realization340.numbering =
    darts340 := by
  unfold cfcontract
  erw [← listMask_map, enumeration340]
  decide +kernel
theorem contractTrace340 (et : List Color) :
    (cfmap selected340).map.CcRingTrace (cfcontract selected340)
      (cfring selected340).reverse et ↔
      ∃ k : faces340.ContractAssignment darts340,
        et = trace (boundary340.reverse.map k.val) := by
  rw [realization340.ccRingTrace, contract340, cfring, List.reverse_reverse,
    realization340.ring, cpring340, faces340.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid340 : (cfmap selected340).map.ValidContract
    (cfring selected340) (cfcontract selected340) := by
  have hs : (contractCtree selected340).isSome = true := by decide +kernel
  cases hc : contractCtree selected340 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected342 : Config := { cf342 with contract := [12, 13, 28] }
def program342 : List Step := [
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 1,
  .fork, .rotate 6, .join, .rotate 6, .join, .rotate 1,
  .fork, .rotate 5, .fork, .rotate 4, .join, .rotate 5,
  .fork, .fork, .rotate 1, .fork, .rotate 2, .fork]
theorem reference342 : evaluate program342 = cfmap selected342 := evaluate_eq _
def table342 : Data 80 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfihkjmlon"
  nodes := "%/!J#O+9',) *W-\"5C163&4T7(?];@=0>jA2ISEXG:$bKPMDN^QF8mU.HaYi[<Re_ZLfc`dog\\BnkVlh"
  faces := "\"+$/ J(5*9&,.)!W2?4C0683'T<I>]:@B=1jFOHSDXL#Nb%PRME^V7-mZG\\a;i`QYedK_fhc[olAUngk"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered342 : numbered program342 = table342.map := by
  apply table342.eq_of_tables
  decide +kernel
def vertex342 : Fin 80 → Fin 18 := lookup ("KJKLKAIHIMIJJMJLGFGNGHHNHMEDEOEFFOFNCBCRCDALAQAB" ++
    "BQBRMNMLDRDPDORQRPQLQPPLPONONLLO")
def representative342 : Fin 18 → Fin 80 := lookupBase 32 "%ED;:10'&! #)3=[MG"
def graph342 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table342.map vertex342
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph342.Adj := by unfold graph342; infer_instance
def faces342 : ConfigurationFaceGraph.Presentation table342.map graph342 where
  vertex := vertex342
  representative := representative342
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization342 : Realization (cfmap selected342) table342 0 :=
  reference342 ▸
    ({
      numbering := (index program342).symm
      map_eq := numbered342
      point_eq := by decide +kernel } : Realization (evaluate program342) table342 0)
def ring342 : List (Fin 80) := [5, 0, 11, 6, 21, 16, 31, 26, 41, 36, 47]
def boundary342 : List (Fin 18) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]
theorem cpring342 : table342.map.cpring 0 = ring342 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace342 (et : List Color) :
    (cfmap selected342).map.RingTrace (cfring selected342).reverse et ↔
      KempeBoundarySplit.GraphTrace graph342 boundary342.reverse et := by
  rw [cfring, List.reverse_reverse, realization342.forwardRingTrace,
    cpring342, faces342.ringTrace_iff]
  rfl
def darts342 : List (Fin 80) := [32, 61, 79]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration342 : (ctrenum selected342.prog).map realization342.numbering =
    numberedKernelEdges program342 :=
  Realization.map_numbering_of_heq (n := 80) (t := table342) (p := 0)
    {
      numbering := (index program342).symm
      map_eq := numbered342
      point_eq := by decide +kernel } reference342 (kernelEdges_heq program342)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract342 : (cfcontract selected342).map realization342.numbering =
    darts342 := by
  unfold cfcontract
  erw [← listMask_map, enumeration342]
  decide +kernel
theorem contractTrace342 (et : List Color) :
    (cfmap selected342).map.CcRingTrace (cfcontract selected342)
      (cfring selected342).reverse et ↔
      ∃ k : faces342.ContractAssignment darts342,
        et = trace (boundary342.reverse.map k.val) := by
  rw [realization342.ccRingTrace, contract342, cfring, List.reverse_reverse,
    realization342.ring, cpring342, faces342.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid342 : (cfmap selected342).map.ValidContract
    (cfring selected342) (cfcontract selected342) := by
  have hs : (contractCtree selected342).isSome = true := by decide +kernel
  cases hc : contractCtree selected342 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected357 : Config := { cf357 with contract := [12, 13, 29] }
def program357 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 1,
  .fork, .rotate 6, .join, .rotate 2, .join, .rotate 8,
  .fork, .rotate 6, .join, .rotate 1, .fork, .rotate 5,
  .fork, .rotate 3, .fork, .fork, .rotate 3, .fork,
  .fork]
theorem reference357 : evaluate program357 = cfmap selected357 := evaluate_eq _
def table357 : Data 84 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsr"
  nodes := "%/!T#Y+9',) *a-\"5C163&4^7(?O;@=0>jA2I]EPGJ:SKnM<HeQL$fUZWDXb[F8m_.\\icRVsgdBqk`Nrolph"
  faces := "\"+$/ T(5*9&,.)!a2?4C0683'^<J>O:@B=1jFYH]DPLINS;nRGKeV#Xf%Z\\WEb`7-md[QihUcslA_qpMkrgo"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered357 : numbered program357 = table357.map := by
  apply table357.eq_of_tables
  decide +kernel
def vertex357 : Fin 84 → Fin 19 := lookup ("LKLMLAJIJNJKKNKMHGHOHIIOINFEFPFGGPGOCBCSCDEDEQEP" ++
    "DSDQAMARABBRBSNONMSRSQRMRQOPOMPQPMMQ")
def representative357 : Fin 19 → Fin 84 := lookupBase 32 "%EDI;:10'&! #)3=MWG"
def graph357 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table357.map vertex357
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph357.Adj := by unfold graph357; infer_instance
def faces357 : ConfigurationFaceGraph.Presentation table357.map graph357 where
  vertex := vertex357
  representative := representative357
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization357 : Realization (cfmap selected357) table357 0 :=
  reference357 ▸
    ({
      numbering := (index program357).symm
      map_eq := numbered357
      point_eq := by decide +kernel } : Realization (evaluate program357) table357 0)
def ring357 : List (Fin 84) := [5, 0, 11, 6, 21, 16, 31, 26, 42, 41, 36, 57]
def boundary357 : List (Fin 19) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]
theorem cpring357 : table357.map.cpring 0 = ring357 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace357 (et : List Color) :
    (cfmap selected357).map.RingTrace (cfring selected357).reverse et ↔
      KempeBoundarySplit.GraphTrace graph357 boundary357.reverse et := by
  rw [cfring, List.reverse_reverse, realization357.forwardRingTrace,
    cpring357, faces357.ringTrace_iff]
  rfl
def darts357 : List (Fin 84) := [32, 47, 81]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration357 : (ctrenum selected357.prog).map realization357.numbering =
    numberedKernelEdges program357 :=
  Realization.map_numbering_of_heq (n := 84) (t := table357) (p := 0)
    {
      numbering := (index program357).symm
      map_eq := numbered357
      point_eq := by decide +kernel } reference357 (kernelEdges_heq program357)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract357 : (cfcontract selected357).map realization357.numbering =
    darts357 := by
  unfold cfcontract
  erw [← listMask_map, enumeration357]
  decide +kernel
theorem contractTrace357 (et : List Color) :
    (cfmap selected357).map.CcRingTrace (cfcontract selected357)
      (cfring selected357).reverse et ↔
      ∃ k : faces357.ContractAssignment darts357,
        et = trace (boundary357.reverse.map k.val) := by
  rw [realization357.ccRingTrace, contract357, cfring, List.reverse_reverse,
    realization357.ring, cpring357, faces357.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid357 : (cfmap selected357).map.ValidContract
    (cfring selected357) (cfcontract selected357) := by
  have hs : (contractCtree selected357).isSome = true := by decide +kernel
  cases hc : contractCtree selected357 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected358 : Config := { cf358 with contract := [16, 17, 28] }
def program358 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 1,
  .fork, .rotate 7, .join, .rotate 1, .fork, .rotate 6,
  .join, .rotate 7, .fork, .rotate 5, .fork, .rotate 4,
  .join, .rotate 5, .fork, .rotate 3, .fork, .fork,
  .fork]
theorem reference358 : evaluate program358 = cfmap selected358 := evaluate_eq _
def table358 : Data 84 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsr"
  nodes := "%9!,#&+/'T)N$s-(5C163 4[7\"?M;@=0>XA2IaEJG:HfK<SWO\\QD*bUPBiY8Re]j_FVnc^LmgZ`qkhdrolp."
  faces := "\"5$9 ,(%*/&T.#'s2?4C0683![<I>M:@B=1XFSHaDJLG;fP+RWN\\V)ObZA7i^Q`eEjdU]nhKYml_gqpckr-o"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered358 : numbered program358 = table358.map := by
  apply table358.eq_of_tables
  decide +kernel
def vertex358 : Fin 84 → Fin 19 := lookup ("LKLMLABABRBCAMARJIJNJKKNKMHGHOHIIOINFEFPFGGPGODC" ++
    "DSDECRCSNONMESEQEPSRSQOPOMPQPMQRQMMR")
def representative358 : Fin 19 → Fin 84 := lookupBase 32 "%&+NED;:10! #3=G_)Q"
def graph358 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table358.map vertex358
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph358.Adj := by unfold graph358; infer_instance
def faces358 : ConfigurationFaceGraph.Presentation table358.map graph358 where
  vertex := vertex358
  representative := representative358
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization358 : Realization (cfmap selected358) table358 0 :=
  reference358 ▸
    ({
      numbering := (index program358).symm
      map_eq := numbered358
      point_eq := by decide +kernel } : Realization (evaluate program358) table358 0)
def ring358 : List (Fin 84) := [5, 0, 21, 16, 31, 26, 41, 36, 51, 46, 11, 6]
def boundary358 : List (Fin 19) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]
theorem cpring358 : table358.map.cpring 0 = ring358 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace358 (et : List Color) :
    (cfmap selected358).map.RingTrace (cfring selected358).reverse et ↔
      KempeBoundarySplit.GraphTrace graph358 boundary358.reverse et := by
  rw [cfring, List.reverse_reverse, realization358.forwardRingTrace,
    cpring358, faces358.ringTrace_iff]
  rfl
def darts358 : List (Fin 84) := [42, 65, 77]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration358 : (ctrenum selected358.prog).map realization358.numbering =
    numberedKernelEdges program358 :=
  Realization.map_numbering_of_heq (n := 84) (t := table358) (p := 0)
    {
      numbering := (index program358).symm
      map_eq := numbered358
      point_eq := by decide +kernel } reference358 (kernelEdges_heq program358)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract358 : (cfcontract selected358).map realization358.numbering =
    darts358 := by
  unfold cfcontract
  erw [← listMask_map, enumeration358]
  decide +kernel
theorem contractTrace358 (et : List Color) :
    (cfmap selected358).map.CcRingTrace (cfcontract selected358)
      (cfring selected358).reverse et ↔
      ∃ k : faces358.ContractAssignment darts358,
        et = trace (boundary358.reverse.map k.val) := by
  rw [realization358.ccRingTrace, contract358, cfring, List.reverse_reverse,
    realization358.ring, cpring358, faces358.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid358 : (cfmap selected358).map.ValidContract
    (cfring selected358) (cfcontract selected358) := by
  have hs : (contractCtree selected358).isSome = true := by decide +kernel
  cases hc : contractCtree selected358 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected402 : Config := { cf402 with contract := [1, 2, 27] }
def program402 : List Step := [
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 5,
  .join, .rotate 7, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 3, .join, .rotate 8, .fork, .rotate 3,
  .join, .rotate 7, .fork, .rotate 3, .fork, .rotate 1,
  .fork, .rotate 1, .fork, .rotate 2, .fork, .rotate 1,
  .fork]
theorem reference402 : evaluate program402 = cfmap selected402 := evaluate_eq _
def table402 : Data 80 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfihkjmlon"
  nodes := "%U!,#&+/'6);$Z-(5E1L3F*]7<9A:a=B?0@eC2KOGVIP4fMH YQmS\"JiWR.^[8\\b_>`ocDNjgXhnkTld"
  faces := "\"P$U ,(%*/&6.#'Z2A4E0L8):]+<>9@a;BD?1eH5JOFVN3GfRKTY!mXIQi\\-7^`[=bd_CohMWjlgSnck"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered402 : numbered program402 = table402.map := by
  apply table402.eq_of_tables
  decide +kernel
def vertex402 : Fin 80 → Fin 18 := lookup ("KAKLKJIJIMIHJLJMEFEPEDHMHNHGGNGOGFFOFPCDCRCBDPDR" ++
    "ABAQALBRBQMLMNNLNOOLOPRPRQQPQLLP")
def representative402 : Fin 18 → Fin 80 := lookupBase 32 "!KF501;+&% #)9?3SI"
def graph402 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table402.map vertex402
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph402.Adj := by unfold graph402; infer_instance
def faces402 : ConfigurationFaceGraph.Presentation table402.map graph402 where
  vertex := vertex402
  representative := representative402
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization402 : Realization (cfmap selected402) table402 0 :=
  reference402 ▸
    ({
      numbering := (index program402).symm
      map_eq := numbered402
      point_eq := by decide +kernel } : Realization (evaluate program402) table402 0)
def ring402 : List (Fin 80) := [5, 0, 48, 43, 38, 21, 16, 33, 27, 11, 6]
def boundary402 : List (Fin 18) := [8, 7, 6, 5, 4, 3, 2, 1, 0, 10, 9]
theorem cpring402 : table402.map.cpring 0 = ring402 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace402 (et : List Color) :
    (cfmap selected402).map.RingTrace (cfring selected402).reverse et ↔
      KempeBoundarySplit.GraphTrace graph402 boundary402.reverse et := by
  rw [cfring, List.reverse_reverse, realization402.forwardRingTrace,
    cpring402, faces402.ringTrace_iff]
  rfl
def darts402 : List (Fin 80) := [12, 53, 79]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration402 : (ctrenum selected402.prog).map realization402.numbering =
    numberedKernelEdges program402 :=
  Realization.map_numbering_of_heq (n := 80) (t := table402) (p := 0)
    {
      numbering := (index program402).symm
      map_eq := numbered402
      point_eq := by decide +kernel } reference402 (kernelEdges_heq program402)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract402 : (cfcontract selected402).map realization402.numbering =
    darts402 := by
  unfold cfcontract
  erw [← listMask_map, enumeration402]
  decide +kernel
theorem contractTrace402 (et : List Color) :
    (cfmap selected402).map.CcRingTrace (cfcontract selected402)
      (cfring selected402).reverse et ↔
      ∃ k : faces402.ContractAssignment darts402,
        et = trace (boundary402.reverse.map k.val) := by
  rw [realization402.ccRingTrace, contract402, cfring, List.reverse_reverse,
    realization402.ring, cpring402, faces402.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid402 : (cfmap selected402).map.ValidContract
    (cfring selected402) (cfcontract selected402) := by
  have hs : (contractCtree selected402).isSome = true := by decide +kernel
  cases hc : contractCtree selected402 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected410 : Config := { cf410 with contract := [1, 2, 28] }
def program410 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 10, .fork, .rotate 5, .join, .rotate 7,
  .join, .rotate 1, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 8, .fork, .rotate 2, .fork, .rotate 3,
  .fork, .rotate 1, .fork, .rotate 1, .fork, .rotate 2,
  .fork, .rotate 1, .fork]
theorem reference410 : evaluate program410 = cfmap selected410 := evaluate_eq _
def table410 : Data 84 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsr"
  nodes := "%/!6#0+]',) *q-\"591@3E$^72?O;V=P4aAFCKDeGLI:JiM<UYQZS&>jWRTm[(8b_B`fcHdsgNXnk\\lro.ph"
  faces := "\"+$/ 6(U*]&,.)!q2%490@8#1^<K>O:VB3Da5FHCJeELNI;iR?TYPZX=Qj\\S'm`7Abd_GfhcMslW[npk-rgo"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered410 : numbered program410 = table410.map := by
  apply table410.eq_of_tables
  decide +kernel
def vertex410 : Fin 84 → Fin 19 := lookup ("LALMLKBCBRBAARAMJKJNJIKMKNFGFQFEINIOIHHOHPHGGPGQ" ++
    "DEDSDCEQESCSCRNMNOOMOPPMPQSQSRRQRMMQ")
def representative410 : Fin 19 → Fin 84 := lookupBase 32 "!&'P?:;E50% #3CI=)S"
def graph410 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table410.map vertex410
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph410.Adj := by unfold graph410; infer_instance
def faces410 : ConfigurationFaceGraph.Presentation table410.map graph410 where
  vertex := vertex410
  representative := representative410
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization410 : Realization (cfmap selected410) table410 0 :=
  reference410 ▸
    ({
      numbering := (index program410).symm
      map_eq := numbered410
      point_eq := by decide +kernel } : Realization (evaluate program410) table410 0)
def ring410 : List (Fin 84) := [5, 0, 11, 6, 53, 48, 31, 26, 43, 37, 21, 16]
def boundary410 : List (Fin 19) := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 10]
theorem cpring410 : table410.map.cpring 0 = ring410 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace410 (et : List Color) :
    (cfmap selected410).map.RingTrace (cfring selected410).reverse et ↔
      KempeBoundarySplit.GraphTrace graph410 boundary410.reverse et := by
  rw [cfring, List.reverse_reverse, realization410.forwardRingTrace,
    cpring410, faces410.ringTrace_iff]
  rfl
def darts410 : List (Fin 84) := [22, 15, 83]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration410 : (ctrenum selected410.prog).map realization410.numbering =
    numberedKernelEdges program410 :=
  Realization.map_numbering_of_heq (n := 84) (t := table410) (p := 0)
    {
      numbering := (index program410).symm
      map_eq := numbered410
      point_eq := by decide +kernel } reference410 (kernelEdges_heq program410)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract410 : (cfcontract selected410).map realization410.numbering =
    darts410 := by
  unfold cfcontract
  erw [← listMask_map, enumeration410]
  decide +kernel
theorem contractTrace410 (et : List Color) :
    (cfmap selected410).map.CcRingTrace (cfcontract selected410)
      (cfring selected410).reverse et ↔
      ∃ k : faces410.ContractAssignment darts410,
        et = trace (boundary410.reverse.map k.val) := by
  rw [realization410.ccRingTrace, contract410, cfring, List.reverse_reverse,
    realization410.ring, cpring410, faces410.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid410 : (cfmap selected410).map.ValidContract
    (cfring selected410) (cfcontract selected410) := by
  have hs : (contractCtree selected410).isSome = true := by decide +kernel
  cases hc : contractCtree selected410 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.SkeletonSecondInputs
