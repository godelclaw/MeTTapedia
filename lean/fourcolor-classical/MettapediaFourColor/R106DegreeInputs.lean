import MettapediaFourColor.ConfigurationContract
import MettapediaFourColor.ExecutableContract
import MettapediaFourColor.BoundaryTriangleContractRepair
import FourColor.Configurations

/-!
# Native prescribed-degree family on the R106 embedded core

The flat tables retain one ASCII byte per entry. Every complete
permutation table is checked against its native reference
construction. The selected contraction comes from the retained upper
member; it may differ from the lower member's published reducer. No new
colouring table or independent lower-member repair is supplied here.

The reference mathematics is due to Robertson, Sanders, Seymour and
Thomas, Gonthier and Werner, and Chris Emery.
-/

namespace FourColor.R106DegreeInputs

open ExecutableConfiguration ConfigurationTable

set_option maxRecDepth 32768


def selected210 : Config := { cf210 with contract := [15, 16, 33, 35] }
def program210 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 1,
  .fork, .rotate 6, .join, .rotate 8, .join, .rotate 8,
  .join, .rotate 8, .fork, .fork, .rotate 1, .fork,
  .rotate 4, .fork, .fork, .fork, .fork]
theorem reference210 : evaluate program210 = cfmap selected210 := evaluate_eq _
def table210 : Data 100 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsr"
  nodes :=
    "\u0015\u001f\u0011:\u0013?\u001bI\u0017\u001c\u0019\u0010\u001ab\u001d\u0012" ++
    "%/!P#J+9',) *V-\"5C163&4Z7(\u0014e;@=0>sA2\u0016OEfG\u0018DUKjMF$YQaSL.]WR8^" ++
    "[X\\n_T\u001eic<HmgdNqkh`rolpB"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010:\u0018D\u001aI\u0016\u001c\u001e\u0019\u0011b" ++
    "\"+$/ P(5*9&,.)!V2?4C0683'Z<\u0013>e\u0015@B=1sFJHO\u0017fL%NUEjR#TYKaX-Q]\\" ++
    "7W^`[Snd\u001d;ihGcmlMgqp_krAo"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered210 : numbered program210 = table210.map := by
  apply table210.eq_of_tables
  decide +kernel
def vertex210 : Fin 100 → Fin 22 := lookup
  ("CDCUCBEFEVEDDVDUIJISIHKLKOKJJOJSMAMNMLLNLOBUBRBAARANFGFTFVGHGQGTHSHPHQSOSPON" ++
  "OPPNPQUVURVTVRTQTRQNQRRN")
def representative210 : Fin 22 → Fin 100 := lookupBase 16
  ("1\u0015\u0010\u0011\u0016\u0017E% !&'03)SM=#G\u0013\u0019")
def graph210 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table210.map vertex210
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph210.Adj := by unfold graph210; infer_instance
def faces210 : ConfigurationFaceGraph.Presentation table210.map graph210 where
  vertex := vertex210
  representative := representative210
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization210 : Realization (cfmap selected210) table210 0 :=
  reference210 ▸
    ({
      numbering := (index program210).symm
      map_eq := numbered210
      point_eq := by decide +kernel } : Realization (evaluate program210) table210 0)
def ring210 : List (Fin 100) := [5, 0, 11, 6, 52, 58, 21, 16, 27, 22, 37, 32, 47]
def boundary210 : List (Fin 22) := [0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]
theorem cpring210 : table210.map.cpring 0 = ring210 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace210 (et : List Color) :
    (cfmap selected210).map.RingTrace (cfring selected210).reverse et ↔
      KempeBoundarySplit.GraphTrace graph210 boundary210.reverse et := by
  rw [cfring, List.reverse_reverse, realization210.forwardRingTrace,
    cpring210, faces210.ringTrace_iff]
  rfl
def darts210 : List (Fin 100) := [38, 51, 94, 93]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration210 : (ctrenum selected210.prog).map realization210.numbering =
    numberedKernelEdges program210 :=
  Realization.map_numbering_of_heq (n := 100) (t := table210) (p := 0)
    {
      numbering := (index program210).symm
      map_eq := numbered210
      point_eq := by decide +kernel } reference210 (kernelEdges_heq program210)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract210 : (cfcontract selected210).map realization210.numbering =
    darts210 := by
  unfold cfcontract
  erw [← listMask_map, enumeration210]
  decide +kernel
theorem contractTrace210 (et : List Color) :
    (cfmap selected210).map.CcRingTrace (cfcontract selected210)
      (cfring selected210).reverse et ↔
      ∃ k : faces210.ContractAssignment darts210,
        et = trace (boundary210.reverse.map k.val) := by
  rw [realization210.ccRingTrace, contract210, cfring, List.reverse_reverse,
    realization210.ring, cpring210, faces210.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid210 : (cfmap selected210).map.ValidContract
    (cfring selected210) (cfcontract selected210) := by
  have hs : (contractCtree selected210).isSome = true := by decide +kernel
  cases hc : contractCtree selected210 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected297 : Config := { cf297 with contract := [8, 9, 30, 37] }
def program297 : List Step := [
  .join, .rotate 2, .join, .rotate 13, .fork, .rotate 3,
  .join, .rotate 12, .fork, .rotate 4, .join, .rotate 10,
  .join, .rotate 1, .fork, .rotate 3, .join, .rotate 10,
  .fork, .rotate 4, .join, .rotate 8, .join, .rotate 1,
  .fork, .rotate 7, .fork, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 2, .join, .rotate 1, .fork, .rotate 1,
  .fork, .fork, .fork]
theorem reference297 : evaluate program297 = cfmap selected297 := evaluate_eq _
def table297 : Data 104 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwv"
  nodes :=
    "\u0015e\u0011\u001c\u0013\u0016\u001b\u001f\u0017&\u0019 \u0014i\u001d\u0018" ++
    "%)!0#5\u001am'\"/9+@-:$w163*4T7,?C;J=O.WA<ISE`G\u0010>[KPMDN_QF8XUBV\\YLZr]R" ++
    "Hnafc\u0012djg\u001ehqk(buol^vspt2"
  faces :=
    "\u0012I\u0014e\u0010\u001c\u0018\u0015\u001a\u001f\u0016&\u001e\u0013\u0017i" ++
    "\"\u001b$) 0(\u0019!m,5.9*@2#4w%683+T</>C:JB-;WFOHSD`L=N[?PRME_V7AXZUK\\^YQr" ++
    "bGdn\u0011fhc\u001djlg'qpakut]ov1s"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered297 : numbered program297 = table297.map := by
  apply table297.eq_of_tables
  decide +kernel
def vertex297 : Fin 104 → Fin 23 := lookup
  ("JIJTJKLKLPLMKTKPNMNONAMPMOCBCVCDAOASABBSBVEDEWEFDVDWHGHRHIFWFUFGGUGRVSVWWSWU" ++
  "USURIRIQITTQTPPQPOQRQORSROOS")
def representative297 : Fin 23 → Fin 104 := lookupBase 16
  ("%+*/:?ED\u0011\u0010\u0015\u0016\u001b #\u0019cG3\u0013M-=")
def graph297 : SimpleGraph (Fin 23) :=
  ConfigurationFaceGraph.graph table297.map vertex297
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph297.Adj := by unfold graph297; infer_instance
def faces297 : ConfigurationFaceGraph.Presentation table297.map graph297 where
  vertex := vertex297
  representative := representative297
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization297 : Realization (cfmap selected297) table297 0 :=
  reference297 ▸
    ({
      numbering := (index program297).symm
      map_eq := numbered297
      point_eq := by decide +kernel } : Realization (evaluate program297) table297 0)
def ring297 : List (Fin 104) := [5, 0, 57, 52, 63, 47, 42, 31, 26, 37, 21, 16, 11, 6]
def boundary297 : List (Fin 23) := [11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
theorem cpring297 : table297.map.cpring 0 = ring297 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace297 (et : List Color) :
    (cfmap selected297).map.RingTrace (cfring selected297).reverse et ↔
      KempeBoundarySplit.GraphTrace graph297 boundary297.reverse et := by
  rw [cfring, List.reverse_reverse, realization297.forwardRingTrace,
    cpring297, faces297.ringTrace_iff]
  rfl
def darts297 : List (Fin 104) := [32, 25, 76, 101]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration297 : (ctrenum selected297.prog).map realization297.numbering =
    numberedKernelEdges program297 :=
  Realization.map_numbering_of_heq (n := 104) (t := table297) (p := 0)
    {
      numbering := (index program297).symm
      map_eq := numbered297
      point_eq := by decide +kernel } reference297 (kernelEdges_heq program297)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract297 : (cfcontract selected297).map realization297.numbering =
    darts297 := by
  unfold cfcontract
  erw [← listMask_map, enumeration297]
  decide +kernel
theorem contractTrace297 (et : List Color) :
    (cfmap selected297).map.CcRingTrace (cfcontract selected297)
      (cfring selected297).reverse et ↔
      ∃ k : faces297.ContractAssignment darts297,
        et = trace (boundary297.reverse.map k.val) := by
  rw [realization297.ccRingTrace, contract297, cfring, List.reverse_reverse,
    realization297.ring, cpring297, faces297.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid297 : (cfmap selected297).map.ValidContract
    (cfring selected297) (cfcontract selected297) := by
  have hs : (contractCtree selected297).isSome = true := by decide +kernel
  cases hc : contractCtree selected297 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.R106DegreeInputs
