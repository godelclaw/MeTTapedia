import MettapediaFourColor.ConfigurationContract
import MettapediaFourColor.ExecutableContract
import MettapediaFourColor.BoundaryTriangleContractRepair
import FourColor.Configurations

/-!
# Two prescribed-degree members of one embedded skeleton

The complete permutation tables are checked against the pinned reference
programs. Face presentations retain all adjacency and ordered ring data.
The classical configurations are due to Robertson, Sanders, Seymour and
Thomas; these executable maps reuse the Gonthier/Werner and Emery development.
-/

namespace FourColor.SkeletonDegreeInputs

open ExecutableConfiguration ConfigurationTable

set_option maxRecDepth 32768


def program080 : List Step :=
  [.join, .rotate 3, .join, .rotate 10, .join, .rotate 1,
    .fork, .rotate 3, .join, .rotate 10, .fork, .rotate 3,
    .join, .rotate 9, .fork, .rotate 3, .join, .rotate 8,
    .fork, .rotate 2, .join, .rotate 1, .join, .rotate 1,
    .fork, .rotate 1, .fork, .rotate 4, .fork, .rotate 3,
    .fork, .fork, .fork]
theorem reference080 : evaluate program080 = cfmap cf080 := evaluate_eq _
def table080 : Data 90 where
  base := 32
  edges :=
    "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwvyx"
  nodes :=
    "%_!,#1+5'<)6$c-2/&0g3(;?7F9@*o=8EIAPCJ:yGBOSKTMY" ++
    "DhQLNkUZW Xp[`]\"^da.ble4RtiVfsm>\\wqnjxurvH"
  faces :=
    "\"Y$_ ,(1*5&<.#0c%24/'g8+:?6F>)7oB;DI@PH9AyLENSJT" ++
    "RCKhVMXkOZ\\W^p!`b]-dfa3ljQUtne=sr[mwviqxGu"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Reduce the complete nested construction once to its finite permutation table.
theorem numbered080 : numbered program080 = table080.map := by
  apply table080.eq_of_tables
  decide +kernel
def vertex080 : Fin 90 → Fin 20 := lookup
  ("LALNLKIJIPIHKNKOKJJOJPGHGQGFHPHQEFESEDFQFSCDCTCBDSDT" ++
    "BTBRBAARAMANNMNOOMOPTSTRPMPQMRMQRSRQQS")
def representative080 : Fin 20 → Fin 90 := lookupBase 32 "!OJE@;6+&'% ]#/)9WCM"
def graph080 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table080.map vertex080
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph080.Adj := by unfold graph080; infer_instance
def faces080 : ConfigurationFaceGraph.Presentation table080.map graph080 where
  vertex := vertex080
  representative := representative080
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization080 : Realization (cfmap cf080) table080 0 :=
  reference080 ▸
    ({
      numbering := (index program080).symm
      map_eq := numbered080
      point_eq := by decide +kernel } : Realization (evaluate program080) table080 0)
def ring080 : List (Fin 90) := [5, 0, 57, 47, 42, 37, 32, 27, 22, 11, 6, 17]
def boundary080 : List (Fin 20) := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 10]
theorem cpring080 : table080.map.cpring 0 = ring080 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace080 (et : List Color) :
    (cfmap cf080).map.RingTrace (cfring cf080).reverse et ↔
      KempeBoundarySplit.GraphTrace graph080 boundary080.reverse et := by
  rw [cfring, List.reverse_reverse, realization080.forwardRingTrace,
    cpring080, faces080.ringTrace_iff]
  rfl
def darts080 : List (Fin 90) := [80]
set_option maxHeartbeats 4000000 in
-- Transport the actual contract enumeration through the construction numbering.
theorem enumeration080 : (ctrenum cf080.prog).map realization080.numbering =
    numberedKernelEdges program080 :=
  Realization.map_numbering_of_heq (n := 90) (t := table080) (p := 0)
    {
      numbering := (index program080).symm
      map_eq := numbered080
      point_eq := by decide +kernel } reference080 (kernelEdges_heq program080)
set_option maxHeartbeats 4000000 in
-- Decode the selected contract positions without a reducibility certificate.
theorem contract080 : (cfcontract cf080).map realization080.numbering = darts080 := by
  unfold cfcontract
  erw [← listMask_map, enumeration080]
  decide +kernel
theorem contractTrace080 (et : List Color) :
    (cfmap cf080).map.CcRingTrace (cfcontract cf080) (cfring cf080).reverse et ↔
      ∃ k : faces080.ContractAssignment darts080,
        et = trace (boundary080.reverse.map k.val) := by
  rw [realization080.ccRingTrace, contract080, cfring, List.reverse_reverse,
    realization080.ring, cpring080, faces080.ccRingTrace_iff]
  rfl


def program095 : List Step :=
  [.join, .rotate 2, .join, .rotate 12, .fork, .rotate 3,
    .join, .rotate 11, .fork, .rotate 3, .join, .rotate 10,
    .fork, .rotate 3, .join, .rotate 9, .fork, .rotate 3,
    .join, .rotate 8, .fork, .rotate 2, .join, .rotate 1,
    .join, .rotate 1, .fork, .rotate 5, .fork, .rotate 3,
    .fork, .rotate 1, .fork, .fork, .fork]
theorem reference095 : evaluate program095 = cfmap cf095 := evaluate_eq _
def table095 : Data 94 where
  base := 32
  edges :=
    "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwvyx{z}|"
  nodes :=
    "%c!,#&+/'6)0$g-(591@3:*o72?C;J=D4sA<IMETGN>}KFSW" ++
    "OXQ]HhUPRkY^[ \\t_da\"ble.VxiZfpm8nwqB`{urj|yvzL"
  faces :=
    "\"]$c ,(%*/&6.#'g2+490@8)1o<5>C:JB3;sF?HMDTL=E}PI" ++
    "RWNXVGOhZQ\\kS^`[bt!dfa-ljUYxne7prmAwv_q{ziu|Ky"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Reduce the complete nested construction once to its finite permutation table.
theorem numbered095 : numbered program095 = table095.map := by
  apply table095.eq_of_tables
  decide +kernel
def vertex095 : Fin 94 → Fin 21 := lookup
  ("MAMOMLKLKPKJLOLPIJIQIHJPJQGHGRGFHQHREFETEDFRFTCD" ++
    "CUCBDTDUBUBSBAASANAOONOPUTUSPNPQQNQRNSNRSTSRRT")
def representative095 : Fin 21 → Fin 94 := lookupBase 32 "!SNID?:50+&% a#)3=[GQ"
def graph095 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table095.map vertex095
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph095.Adj := by unfold graph095; infer_instance
def faces095 : ConfigurationFaceGraph.Presentation table095.map graph095 where
  vertex := vertex095
  representative := representative095
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization095 : Realization (cfmap cf095) table095 0 :=
  reference095 ▸
    ({
      numbering := (index program095).symm
      map_eq := numbered095
      point_eq := by decide +kernel } : Realization (evaluate program095) table095 0)
def ring095 : List (Fin 94) := [5, 0, 61, 51, 46, 41, 36, 31, 26, 21, 16, 11, 6]
def boundary095 : List (Fin 21) := [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 12, 11]
theorem cpring095 : table095.map.cpring 0 = ring095 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace095 (et : List Color) :
    (cfmap cf095).map.RingTrace (cfring cf095).reverse et ↔
      KempeBoundarySplit.GraphTrace graph095 boundary095.reverse et := by
  rw [cfring, List.reverse_reverse, realization095.forwardRingTrace,
    cpring095, faces095.ringTrace_iff]
  rfl
def darts095 : List (Fin 94) := [84]
set_option maxHeartbeats 4000000 in
-- Transport the actual contract enumeration through the construction numbering.
theorem enumeration095 : (ctrenum cf095.prog).map realization095.numbering =
    numberedKernelEdges program095 :=
  Realization.map_numbering_of_heq (n := 94) (t := table095) (p := 0)
    {
      numbering := (index program095).symm
      map_eq := numbered095
      point_eq := by decide +kernel } reference095 (kernelEdges_heq program095)
set_option maxHeartbeats 4000000 in
-- Decode the selected contract positions without a reducibility certificate.
theorem contract095 : (cfcontract cf095).map realization095.numbering = darts095 := by
  unfold cfcontract
  erw [← listMask_map, enumeration095]
  decide +kernel
theorem contractTrace095 (et : List Color) :
    (cfmap cf095).map.CcRingTrace (cfcontract cf095) (cfring cf095).reverse et ↔
      ∃ k : faces095.ContractAssignment darts095,
        et = trace (boundary095.reverse.map k.val) := by
  rw [realization095.ccRingTrace, contract095, cfring, List.reverse_reverse,
    realization095.ring, cpring095, faces095.ccRingTrace_iff]
  rfl


end FourColor.SkeletonDegreeInputs
