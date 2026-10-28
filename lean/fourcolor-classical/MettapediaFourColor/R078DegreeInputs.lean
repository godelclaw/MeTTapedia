import MettapediaFourColor.ConfigurationContract
import MettapediaFourColor.ExecutableContract
import MettapediaFourColor.BoundaryTriangleContractRepair
import FourColor.Configurations

/-!
# Native prescribed-degree family on the R078 embedded core

The flat tables retain one ASCII byte per entry. Every complete
permutation table is checked against its native reference
construction. The selected contraction comes from the retained upper
member; it may differ from the lower member's published reducer. No new
colouring table or independent lower-member repair is supplied here.

The reference mathematics is due to Robertson, Sanders, Seymour and
Thomas, Gonthier and Werner, and Chris Emery.
-/

namespace FourColor.R078DegreeInputs

open ExecutableConfiguration ConfigurationTable

set_option maxRecDepth 32768


def selected344 : Config := { cf344 with contract := [6] }
def program344 : List Step := [
  .join, .rotate 2, .join, .rotate 9, .fork, .rotate 7,
  .join, .rotate 1, .fork, .rotate 4, .join, .rotate 7,
  .fork, .rotate 4, .join, .rotate 1, .fork, .rotate 4,
  .join, .rotate 1, .join, .rotate 1, .fork, .join,
  .rotate 4, .fork, .fork, .rotate 1, .fork]
theorem reference344 : evaluate program344 = cfmap selected344 := evaluate_eq _
def table344 : Data 82 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`"
  nodes :=
    "\u0015)\u0011\u001c\u0013\u0016\u001b\u001f\u00170\u0019*\u0014a\u001d\u0018" ++
    "%9!&#\u0010$='\u0012/3+>-C\u001aX1, I5:7\"8M;(.T?DA4BNEJG6HSK<FWO_QL@[UP2\\Y" ++
    "VZ`]R^\u001e"
  faces :=
    "\u0012%\u0014)\u0010\u001c\u0018\u0015\u001a\u001f\u00160\u001e\u0013\u0017a" ++
    "\"4$9 &(#\u0011=,\u001b.3*>2\u0019+X6C8I!:<7'M@-BT/DFAHN5JLG;SPERWK_V?O[Z1U" ++
    "\\^YQ`\u001d]"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered344 : numbered program344 = table344.map := by
  apply table344.eq_of_tables
  decide +kernel
def vertex344 : Fin 82 → Fin 18 := lookup
  ("JIJKJABABPBCAKAPHGHLHIILIKDCDRDECPCRGFGMGLLMLKEREQEFFQFNFMMNMKNQNONKQRQORPRO" ++
  "OPOKKP")
def representative344 : Fin 18 → Fin 82 := lookupBase 16
  ("\u0015\u0016\u001b*/5! \u0011\u0010\u0013#7GQ\u0019A-")
def graph344 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table344.map vertex344
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph344.Adj := by unfold graph344; infer_instance
def faces344 : ConfigurationFaceGraph.Presentation table344.map graph344 where
  vertex := vertex344
  representative := representative344
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization344 : Realization (cfmap selected344) table344 0 :=
  reference344 ▸
    ({
      numbering := (index program344).symm
      map_eq := numbered344
      point_eq := by decide +kernel } : Realization (evaluate program344) table344 0)
def ring344 : List (Fin 82) := [5, 0, 21, 16, 36, 51, 31, 26, 11, 6]
def boundary344 : List (Fin 18) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 0]
theorem cpring344 : table344.map.cpring 0 = ring344 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace344 (et : List Color) :
    (cfmap selected344).map.RingTrace (cfring selected344).reverse et ↔
      KempeBoundarySplit.GraphTrace graph344 boundary344.reverse et := by
  rw [cfring, List.reverse_reverse, realization344.forwardRingTrace,
    cpring344, faces344.ringTrace_iff]
  rfl
def darts344 : List (Fin 82) := [81]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration344 : (ctrenum selected344.prog).map realization344.numbering =
    numberedKernelEdges program344 :=
  Realization.map_numbering_of_heq (n := 82) (t := table344) (p := 0)
    {
      numbering := (index program344).symm
      map_eq := numbered344
      point_eq := by decide +kernel } reference344 (kernelEdges_heq program344)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract344 : (cfcontract selected344).map realization344.numbering =
    darts344 := by
  unfold cfcontract
  erw [← listMask_map, enumeration344]
  decide +kernel
theorem contractTrace344 (et : List Color) :
    (cfmap selected344).map.CcRingTrace (cfcontract selected344)
      (cfring selected344).reverse et ↔
      ∃ k : faces344.ContractAssignment darts344,
        et = trace (boundary344.reverse.map k.val) := by
  rw [realization344.ccRingTrace, contract344, cfring, List.reverse_reverse,
    realization344.ring, cpring344, faces344.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid344 : (cfmap selected344).map.ValidContract
    (cfring selected344) (cfcontract selected344) := by
  have hs : (contractCtree selected344).isSome = true := by decide +kernel
  cases hc : contractCtree selected344 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected363 : Config := { cf363 with contract := [26] }
def program363 : List Step := [
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 4, .join, .rotate 4,
  .join, .rotate 8, .join, .rotate 8, .join, .rotate 8,
  .fork, .rotate 7, .fork, .rotate 5, .fork, .fork,
  .rotate 4, .join, .rotate 1, .fork, .rotate 3, .fork,
  .rotate 1, .fork]
theorem reference363 : evaluate program363 = cfmap selected363 := evaluate_eq _
def table363 : Data 86 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbed"
  nodes :=
    "\u0015)\u0011\u001c\u0013\u0016\u001b\u001f\u0017F\u0019*\u0014e\u001d\u0018" ++
    "%5!&#\u0010$M'\u0012/I+B-< ;1J3\"0A7N926E=W?8.RC>\u001a\\G,4QK(:[OLD_SXU@VcY" ++
    "PH`]T^daZb\u001e"
  faces :=
    "\u0012%\u0014)\u0010\u001c\u0018\u0015\u001a\u001f\u0016F\u001e\u0013\u0017e" ++
    "\"0$5 &(#\u0011M,\u001b.I*B264;!J8<:A1N>/@E7WD-=RH\u0019+\\L3'QP9K[TCV_?XZUO" ++
    "c^GS`b]Yd\u001da"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered363 : numbered program363 = table363.map := by
  apply table363.eq_of_tables
  decide +kernel
def vertex363 : Fin 86 → Fin 19 := lookup
  ("KJKLKABABQBCALAQIHIMIJJMJLDCDSDEHGHNHMGFGOGNFEFRFOESERCQCSMNMLNONLRSRPROOPOL" ++
  "SQSPPQPLLQ")
def representative363 : Fin 19 → Fin 86 := lookupBase 16
  ("\u0015\u0016\u001b*/71! \u0011\u0010\u0013#39U\u0019?-")
def graph363 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table363.map vertex363
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph363.Adj := by unfold graph363; infer_instance
def faces363 : ConfigurationFaceGraph.Presentation table363.map graph363 where
  vertex := vertex363
  representative := representative363
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization363 : Realization (cfmap selected363) table363 0 :=
  reference363 ▸
    ({
      numbering := (index program363).symm
      map_eq := numbered363
      point_eq := by decide +kernel } : Realization (evaluate program363) table363 0)
def ring363 : List (Fin 86) := [5, 0, 21, 16, 32, 38, 44, 31, 26, 11, 6]
def boundary363 : List (Fin 19) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]
theorem cpring363 : table363.map.cpring 0 = ring363 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace363 (et : List Color) :
    (cfmap selected363).map.RingTrace (cfring selected363).reverse et ↔
      KempeBoundarySplit.GraphTrace graph363 boundary363.reverse et := by
  rw [cfring, List.reverse_reverse, realization363.forwardRingTrace,
    cpring363, faces363.ringTrace_iff]
  rfl
def darts363 : List (Fin 86) := [75]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration363 : (ctrenum selected363.prog).map realization363.numbering =
    numberedKernelEdges program363 :=
  Realization.map_numbering_of_heq (n := 86) (t := table363) (p := 0)
    {
      numbering := (index program363).symm
      map_eq := numbered363
      point_eq := by decide +kernel } reference363 (kernelEdges_heq program363)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract363 : (cfcontract selected363).map realization363.numbering =
    darts363 := by
  unfold cfcontract
  erw [← listMask_map, enumeration363]
  decide +kernel
theorem contractTrace363 (et : List Color) :
    (cfmap selected363).map.CcRingTrace (cfcontract selected363)
      (cfring selected363).reverse et ↔
      ∃ k : faces363.ContractAssignment darts363,
        et = trace (boundary363.reverse.map k.val) := by
  rw [realization363.ccRingTrace, contract363, cfring, List.reverse_reverse,
    realization363.ring, cpring363, faces363.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid363 : (cfmap selected363).map.ValidContract
    (cfring selected363) (cfcontract selected363) := by
  have hs : (contractCtree selected363).isSome = true := by decide +kernel
  cases hc : contractCtree selected363 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected368 : Config := { cf368 with contract := [6] }
def program368 : List Step := [
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 1,
  .fork, .rotate 5, .join, .rotate 7, .fork, .rotate 5,
  .fork, .rotate 4, .join, .rotate 1, .join, .rotate 1,
  .fork, .join, .rotate 4, .fork, .fork, .rotate 1,
  .fork]
theorem reference368 : evaluate program368 = cfmap selected368 := evaluate_eq _
def table368 : Data 86 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbed"
  nodes :=
    "\u0015)\u0011\u001c\u0013\u0016\u001b\u001f\u0017:\u00194\u0014e\u001d\u0018" ++
    "%3!&#\u0010$A'\u0012/M+0- .>1\"9=5B7G\u001a\\;62Q?(8XCHE*FRINK,LWO@J[ScUPD_Y" ++
    "T<`]Z^daVb\u001e"
  faces :=
    "\u0012%\u0014)\u0010\u001c\u0018\u0015\u001a\u001f\u0016:\u001e\u0013\u0017e" ++
    "\"/$3 &(#\u0011A,G.M*02-!>6\u001b8=4B<\u00195\\@1'QD7FX9HJELR+NPK?WTIV[OcZCS" ++
    "_^;Y`b]Ud\u001da"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered368 : numbered program368 = table368.map := by
  apply table368.eq_of_tables
  decide +kernel
def vertex368 : Fin 86 → Fin 19 := lookup
  ("KJKLKABABQBCALAQIHIMIJJMJLGFGNGHHNHMDCDSDECQCSMNMLESEREFFRFOFNNONLOROPOLRSRP" ++
  "SQSPPQPLLQ")
def representative368 : Fin 19 → Fin 86 := lookupBase 16
  ("\u0015\u0016\u001b49+*! \u0011\u0010\u0013#-KU\u0019E7")
def graph368 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table368.map vertex368
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph368.Adj := by unfold graph368; infer_instance
def faces368 : ConfigurationFaceGraph.Presentation table368.map graph368 where
  vertex := vertex368
  representative := representative368
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization368 : Realization (cfmap selected368) table368 0 :=
  reference368 ▸
    ({
      numbering := (index program368).symm
      map_eq := numbered368
      point_eq := by decide +kernel } : Realization (evaluate program368) table368 0)
def ring368 : List (Fin 86) := [5, 0, 21, 16, 31, 26, 55, 41, 36, 11, 6]
def boundary368 : List (Fin 19) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]
theorem cpring368 : table368.map.cpring 0 = ring368 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace368 (et : List Color) :
    (cfmap selected368).map.RingTrace (cfring selected368).reverse et ↔
      KempeBoundarySplit.GraphTrace graph368 boundary368.reverse et := by
  rw [cfring, List.reverse_reverse, realization368.forwardRingTrace,
    cpring368, faces368.ringTrace_iff]
  rfl
def darts368 : List (Fin 86) := [85]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration368 : (ctrenum selected368.prog).map realization368.numbering =
    numberedKernelEdges program368 :=
  Realization.map_numbering_of_heq (n := 86) (t := table368) (p := 0)
    {
      numbering := (index program368).symm
      map_eq := numbered368
      point_eq := by decide +kernel } reference368 (kernelEdges_heq program368)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract368 : (cfcontract selected368).map realization368.numbering =
    darts368 := by
  unfold cfcontract
  erw [← listMask_map, enumeration368]
  decide +kernel
theorem contractTrace368 (et : List Color) :
    (cfmap selected368).map.CcRingTrace (cfcontract selected368)
      (cfring selected368).reverse et ↔
      ∃ k : faces368.ContractAssignment darts368,
        et = trace (boundary368.reverse.map k.val) := by
  rw [realization368.ccRingTrace, contract368, cfring, List.reverse_reverse,
    realization368.ring, cpring368, faces368.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid368 : (cfmap selected368).map.ValidContract
    (cfring selected368) (cfcontract selected368) := by
  have hs : (contractCtree selected368).isSome = true := by decide +kernel
  cases hc : contractCtree selected368 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected424 : Config := { cf424 with contract := [26] }
def program424 : List Step := [
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 9, .fork, .rotate 4, .join, .rotate 7,
  .join, .rotate 1, .fork, .rotate 2, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 3, .fork, .rotate 1,
  .fork, .rotate 2, .join, .rotate 1, .fork, .rotate 1,
  .fork, .fork]
theorem reference424 : evaluate program424 = cfmap selected424 := evaluate_eq _
def table424 : Data 86 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbed"
  nodes :=
    "\u0015\u001f\u0011&\u0013 \u001bI\u0017\u001c\u0019\u0010\u001a_\u001d\u0012" ++
    "%)!0#5\u0014J'\"/9+:-?$M163*4Q7,.R;@=E>WAFC\u0016D[G\u0018(NK2LeO8<`SXUBV\\Y" ++
    "HZc]\u001eTda^bP"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010&\u0018E\u001aI\u0016\u001c\u001e\u0019\u0011_" ++
    "\"\u0015$) 0(\u0013!J,5.9*:2#4M%683+Q<->R/@B=DW?FHC\u0017[L'1NPK7eT;V`AXZUG" ++
    "\\^Y\u001dcbS]dOa"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered424 : numbered program424 = table424.map := by
  apply table424.eq_of_tables
  decide +kernel
def vertex424 : Fin 86 → Fin 19 := lookup
  ("KAKLKJBCBQBAAQALIJIMIHJLJMFGFOFEHMHNHGGNGOEOEREDDRDSDCCSCQMLMNNLNORORPRSSPSQ" ++
  "QPQLPOPLLO")
def representative424 : Fin 19 → Fin 86 := lookupBase 16
  ("\u0011\u0016\u0017?/*+% \u0015\u0010\u0013#3-U\u0019=C")
def graph424 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table424.map vertex424
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph424.Adj := by unfold graph424; infer_instance
def faces424 : ConfigurationFaceGraph.Presentation table424.map graph424 where
  vertex := vertex424
  representative := representative424
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization424 : Realization (cfmap selected424) table424 0 :=
  reference424 ▸
    ({
      numbering := (index program424).symm
      map_eq := numbered424
      point_eq := by decide +kernel } : Realization (evaluate program424) table424 0)
def ring424 : List (Fin 86) := [5, 0, 11, 6, 53, 47, 31, 26, 37, 21, 16]
def boundary424 : List (Fin 19) := [8, 7, 6, 5, 4, 3, 2, 1, 0, 10, 9]
theorem cpring424 : table424.map.cpring 0 = ring424 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace424 (et : List Color) :
    (cfmap selected424).map.RingTrace (cfring selected424).reverse et ↔
      KempeBoundarySplit.GraphTrace graph424 boundary424.reverse et := by
  rw [cfring, List.reverse_reverse, realization424.forwardRingTrace,
    cpring424, faces424.ringTrace_iff]
  rfl
def darts424 : List (Fin 86) := [85]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration424 : (ctrenum selected424.prog).map realization424.numbering =
    numberedKernelEdges program424 :=
  Realization.map_numbering_of_heq (n := 86) (t := table424) (p := 0)
    {
      numbering := (index program424).symm
      map_eq := numbered424
      point_eq := by decide +kernel } reference424 (kernelEdges_heq program424)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract424 : (cfcontract selected424).map realization424.numbering =
    darts424 := by
  unfold cfcontract
  erw [← listMask_map, enumeration424]
  decide +kernel
theorem contractTrace424 (et : List Color) :
    (cfmap selected424).map.CcRingTrace (cfcontract selected424)
      (cfring selected424).reverse et ↔
      ∃ k : faces424.ContractAssignment darts424,
        et = trace (boundary424.reverse.map k.val) := by
  rw [realization424.ccRingTrace, contract424, cfring, List.reverse_reverse,
    realization424.ring, cpring424, faces424.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid424 : (cfmap selected424).map.ValidContract
    (cfring selected424) (cfcontract selected424) := by
  have hs : (contractCtree selected424).isSome = true := by decide +kernel
  cases hc : contractCtree selected424 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected425 : Config := { cf425 with contract := [26] }
def program425 : List Step := [
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 4,
  .join, .rotate 8, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 8, .fork, .rotate 4, .join, .rotate 6,
  .join, .rotate 1, .fork, .rotate 3, .fork, .rotate 1,
  .fork, .rotate 4, .join, .rotate 4, .fork, .fork,
  .rotate 1, .fork]
theorem reference425 : evaluate program425 = cfmap selected425 := evaluate_eq _
def table425 : Data 86 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbed"
  nodes :=
    "\u0015?\u0011\u001c\u0013\u0016\u001b\u001f\u0017&\u0019+\u0014J\u001d\u0018" ++
    "%/!6#0\u001aM',) *Q-\"591@3E$\\72\u0010I;W=\u00124XAFC:DRG<\u001eNK(LeO.H[Sc" ++
    "U>B_YT8`]Z^daVbP"
  faces :=
    "\u0012:\u0014?\u0010\u001c\u0018\u0015\u001a\u001f\u0016&\u001e\u0013\u0017J" ++
    "\"+$/ 6(\u0019*M\u001b,.)!Q2%490@8#1\\<E>I\u0011WB3DX5FHC;RL\u001d'NPK-eTGV[" ++
    "=cZAS_^7Y`b]UdOa"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered425 : numbered program425 = table425.map := by
  apply table425.eq_of_tables
  decide +kernel
def vertex425 : Fin 86 → Fin 19 := lookup
  ("KAKLKJIJIMIHJLJMFGFOFEHMHNHGGNGODEDRDCEOERABAQALCRCSCBBSBQMLMNNLNOQSQPQLSRSP" ++
  "RORPPOPLLO")
def representative425 : Fin 19 → Fin 86 := lookupBase 16
  ("\u0011;50% !\u001b\u0016\u0015\u0010\u0013\u0019)#U=3C")
def graph425 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table425.map vertex425
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph425.Adj := by unfold graph425; infer_instance
def faces425 : ConfigurationFaceGraph.Presentation table425.map graph425 where
  vertex := vertex425
  representative := representative425
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization425 : Realization (cfmap selected425) table425 0 :=
  reference425 ▸
    ({
      numbering := (index program425).symm
      map_eq := numbered425
      point_eq := by decide +kernel } : Realization (evaluate program425) table425 0)
def ring425 : List (Fin 86) := [5, 0, 42, 53, 37, 32, 21, 16, 27, 11, 6]
def boundary425 : List (Fin 19) := [8, 7, 6, 5, 4, 3, 2, 1, 0, 10, 9]
theorem cpring425 : table425.map.cpring 0 = ring425 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace425 (et : List Color) :
    (cfmap selected425).map.RingTrace (cfring selected425).reverse et ↔
      KempeBoundarySplit.GraphTrace graph425 boundary425.reverse et := by
  rw [cfring, List.reverse_reverse, realization425.forwardRingTrace,
    cpring425, faces425.ringTrace_iff]
  rfl
def darts425 : List (Fin 86) := [85]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration425 : (ctrenum selected425.prog).map realization425.numbering =
    numberedKernelEdges program425 :=
  Realization.map_numbering_of_heq (n := 86) (t := table425) (p := 0)
    {
      numbering := (index program425).symm
      map_eq := numbered425
      point_eq := by decide +kernel } reference425 (kernelEdges_heq program425)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract425 : (cfcontract selected425).map realization425.numbering =
    darts425 := by
  unfold cfcontract
  erw [← listMask_map, enumeration425]
  decide +kernel
theorem contractTrace425 (et : List Color) :
    (cfmap selected425).map.CcRingTrace (cfcontract selected425)
      (cfring selected425).reverse et ↔
      ∃ k : faces425.ContractAssignment darts425,
        et = trace (boundary425.reverse.map k.val) := by
  rw [realization425.ccRingTrace, contract425, cfring, List.reverse_reverse,
    realization425.ring, cpring425, faces425.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid425 : (cfmap selected425).map.ValidContract
    (cfring selected425) (cfcontract selected425) := by
  have hs : (contractCtree selected425).isSome = true := by decide +kernel
  cases hc : contractCtree selected425 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected451 : Config := { cf451 with contract := [27] }
def program451 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 10, .fork, .rotate 4, .join, .rotate 8,
  .join, .rotate 1, .fork, .rotate 4, .join, .rotate 7,
  .join, .rotate 1, .fork, .rotate 2, .fork, .rotate 3,
  .fork, .rotate 1, .fork, .rotate 2, .join, .rotate 1,
  .fork, .rotate 1, .fork, .fork]
theorem reference451 : evaluate program451 = cfmap selected451 := evaluate_eq _
def table451 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015\u001f\u0011&\u0013 \u001bM\u0017\u001c\u0019\u0010\u001ac\u001d\u0012" ++
    "%)!0#5\u0014N'\"/9+@-E$Q163*4U7,?I;J=\u0016.VAFC:D[G<>_K\u0018(RO2PiS8BdW\\Y" ++
    "HZ`]L^ga\u001eXhebfT"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010&\u0018?\u001aM\u0016\u001c\u001e\u0019\u0011c" ++
    "\"\u0015$) 0(\u0013!N,5.9*@2#4Q%683+U<E>I:JB-DV/FHC;[L=\u0017_P'1RTO7iXAZdG" ++
    "\\^YK`b]\u001dgfWahSe"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered451 : numbered program451 = table451.map := by
  apply table451.eq_of_tables
  decide +kernel
def vertex451 : Fin 90 → Fin 20 := lookup
  ("LALMLKBCBRBAARAMJKJNJIKMKNGHGPGFINIOIHHOHPDEDTDCFPFSFEESETCTCRNMNOOMOPSPSQST" ++
  "TQTRRQRMQPQMMP")
def representative451 : Fin 20 → Fin 90 := lookupBase 16
  ("\u0011\u0016\u0017:;/*+% \u0015\u0010\u0013#3-Y\u0019C=")
def graph451 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table451.map vertex451
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph451.Adj := by unfold graph451; infer_instance
def faces451 : ConfigurationFaceGraph.Presentation table451.map graph451 where
  vertex := vertex451
  representative := representative451
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization451 : Realization (cfmap selected451) table451 0 :=
  reference451 ▸
    ({
      numbering := (index program451).symm
      map_eq := numbered451
      point_eq := by decide +kernel } : Realization (evaluate program451) table451 0)
def ring451 : List (Fin 90) := [5, 0, 11, 6, 47, 42, 53, 31, 26, 37, 21, 16]
def boundary451 : List (Fin 20) := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 10]
theorem cpring451 : table451.map.cpring 0 = ring451 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace451 (et : List Color) :
    (cfmap selected451).map.RingTrace (cfring selected451).reverse et ↔
      KempeBoundarySplit.GraphTrace graph451 boundary451.reverse et := by
  rw [cfring, List.reverse_reverse, realization451.forwardRingTrace,
    cpring451, faces451.ringTrace_iff]
  rfl
def darts451 : List (Fin 90) := [89]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration451 : (ctrenum selected451.prog).map realization451.numbering =
    numberedKernelEdges program451 :=
  Realization.map_numbering_of_heq (n := 90) (t := table451) (p := 0)
    {
      numbering := (index program451).symm
      map_eq := numbered451
      point_eq := by decide +kernel } reference451 (kernelEdges_heq program451)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract451 : (cfcontract selected451).map realization451.numbering =
    darts451 := by
  unfold cfcontract
  erw [← listMask_map, enumeration451]
  decide +kernel
theorem contractTrace451 (et : List Color) :
    (cfmap selected451).map.CcRingTrace (cfcontract selected451)
      (cfring selected451).reverse et ↔
      ∃ k : faces451.ContractAssignment darts451,
        et = trace (boundary451.reverse.map k.val) := by
  rw [realization451.ccRingTrace, contract451, cfring, List.reverse_reverse,
    realization451.ring, cpring451, faces451.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid451 : (cfmap selected451).map.ValidContract
    (cfring selected451) (cfcontract selected451) := by
  have hs : (contractCtree selected451).isSome = true := by decide +kernel
  cases hc : contractCtree selected451 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected453 : Config := { cf453 with contract := [27] }
def program453 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 10, .fork, .rotate 4, .join, .rotate 8,
  .join, .rotate 1, .fork, .rotate 3, .join, .rotate 8,
  .fork, .rotate 2, .join, .rotate 1, .fork, .rotate 3,
  .fork, .rotate 1, .fork, .rotate 3, .join, .rotate 1,
  .fork, .rotate 3, .fork, .rotate 1, .fork]
theorem reference453 : evaluate program453 = cfmap selected453 := evaluate_eq _
def table453 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015\u001f\u0011&\u0013 \u001bM\u0017\u001c\u0019\u0010\u001a_\u001d\u0012" ++
    "%)!0#5\u0014N'\"/9+@-:$Q163*4U7,?C;D=I.`A<>VEJG\u0016H[K\u0018(RO2PiS8FcW\\Y" ++
    "LZg]\u001eBdaXbhe^fT"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010&\u0018I\u001aM\u0016\u001c\u001e\u0019\u0011_" ++
    "\"\u0015$) 0(\u0013!N,5.9*@2#4Q%683+U</>C:DB-;`F=HV?JLG\u0017[P'1RTO7iXEZcK" ++
    "\\^Y\u001dgbAWdfa]hSe"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered453 : numbered program453 = table453.map := by
  apply table453.eq_of_tables
  decide +kernel
def vertex453 : Fin 90 → Fin 20 := lookup
  ("LALMLKBCBRBAARAMJKJNJIKMKNGHGPGFINIOIHHOHPEFESEDFPFSDSDTDCCTCRNMNOOMOPTSTQTR" ++
  "RQRMSPSQQPQMMP")
def representative453 : Fin 20 → Fin 90 := lookupBase 16
  ("\u0011\u0016\u0017?:/*+% \u0015\u0010\u0013#3-Y\u0019=G")
def graph453 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table453.map vertex453
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph453.Adj := by unfold graph453; infer_instance
def faces453 : ConfigurationFaceGraph.Presentation table453.map graph453 where
  vertex := vertex453
  representative := representative453
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization453 : Realization (cfmap selected453) table453 0 :=
  reference453 ▸
    ({
      numbering := (index program453).symm
      map_eq := numbered453
      point_eq := by decide +kernel } : Realization (evaluate program453) table453 0)
def ring453 : List (Fin 90) := [5, 0, 11, 6, 57, 47, 42, 31, 26, 37, 21, 16]
def boundary453 : List (Fin 20) := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 10]
theorem cpring453 : table453.map.cpring 0 = ring453 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace453 (et : List Color) :
    (cfmap selected453).map.RingTrace (cfring selected453).reverse et ↔
      KempeBoundarySplit.GraphTrace graph453 boundary453.reverse et := by
  rw [cfring, List.reverse_reverse, realization453.forwardRingTrace,
    cpring453, faces453.ringTrace_iff]
  rfl
def darts453 : List (Fin 90) := [89]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration453 : (ctrenum selected453.prog).map realization453.numbering =
    numberedKernelEdges program453 :=
  Realization.map_numbering_of_heq (n := 90) (t := table453) (p := 0)
    {
      numbering := (index program453).symm
      map_eq := numbered453
      point_eq := by decide +kernel } reference453 (kernelEdges_heq program453)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract453 : (cfcontract selected453).map realization453.numbering =
    darts453 := by
  unfold cfcontract
  erw [← listMask_map, enumeration453]
  decide +kernel
theorem contractTrace453 (et : List Color) :
    (cfmap selected453).map.CcRingTrace (cfcontract selected453)
      (cfring selected453).reverse et ↔
      ∃ k : faces453.ContractAssignment darts453,
        et = trace (boundary453.reverse.map k.val) := by
  rw [realization453.ccRingTrace, contract453, cfring, List.reverse_reverse,
    realization453.ring, cpring453, faces453.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid453 : (cfmap selected453).map.ValidContract
    (cfring selected453) (cfcontract selected453) := by
  have hs : (contractCtree selected453).isSome = true := by decide +kernel
  cases hc : contractCtree selected453 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.R078DegreeInputs
