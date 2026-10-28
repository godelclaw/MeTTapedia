import MettapediaFourColor.ConfigurationContract
import MettapediaFourColor.ExecutableContract
import MettapediaFourColor.BoundaryTriangleContractRepair
import FourColor.Configurations

/-!
# Native degree family for the R084 interior skeleton

The flat tables retain one ASCII byte per entry. Every complete
permutation table is checked against its native reference
construction. The selected contraction comes from the retained upper
member; it may differ from the lower member's published reducer. No new
colouring table or independent lower-member repair is supplied here.

The reference mathematics is due to Robertson, Sanders, Seymour and
Thomas, Gonthier and Werner, and Chris Emery.
-/

namespace FourColor.SkeletonFifthInputs

open ExecutableConfiguration ConfigurationTable

set_option maxRecDepth 32768


def selected086 : Config := { cf086 with contract := [1, 2, 31] }
def program086 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 5, .join, .rotate 4,
  .join, .rotate 9, .join, .rotate 9, .join, .rotate 9,
  .fork, .rotate 7, .join, .rotate 1, .fork, .rotate 5,
  .fork, .rotate 4, .fork, .rotate 1, .fork, .rotate 3,
  .fork, .fork, .fork]
theorem reference086 : evaluate program086 = cfmap selected086 := evaluate_eq _
def table086 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015\u001f\u0011F\u0013K\u001b)\u0017\u001c\u0019\u0010\u001a_\u001d\u0012" ++
    "%5!&#\u0016$S'\u0018/O+B-< ;1P3\"0A7`926E=[?8.WC>\u0014iGLI*JTM,4\\Q(NXUDVdY" ++
    "@Rc]\u001e:ga^ZhebfH"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010F\u0018%\u001a)\u0016\u001c\u001e\u0019\u0011_" ++
    "\"0$5 &(#\u0017S,K.O*B264;!P8<:A1`>/@E7[D-=WH\u0013Ji\u0015LNI+TR3'\\VMCXZU?" ++
    "d^Q\u001dcb9]gfYahGe"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered086 : numbered program086 = table086.map := by
  apply table086.eq_of_tables
  decide +kernel
def vertex086 : Fin 90 → Fin 20 := lookup
  ("GFGPGHEDESEFFSFPCBCTCDDTDSJIJRJKBABQBTALAMAQLKLNLMKRKNHPHOHIIOIRTQTSRORNNONM" ++
  "SQSPQMQPMOMPPO")
def representative086 : Fin 20 → Fin 90 := lookupBase 16
  ("1! \u0017\u0016\u0011\u0010\u0015+*/79?I\u00133-\u0019#")
def graph086 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table086.map vertex086
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph086.Adj := by unfold graph086; infer_instance
def faces086 : ConfigurationFaceGraph.Presentation table086.map graph086 where
  vertex := vertex086
  representative := representative086
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization086 : Realization (cfmap selected086) table086 0 :=
  reference086 ▸
    ({
      numbering := (index program086).symm
      map_eq := numbered086
      point_eq := by decide +kernel } : Realization (evaluate program086) table086 0)
def ring086 : List (Fin 90) := [5, 0, 11, 6, 21, 16, 32, 38, 44, 31, 26, 59]
def boundary086 : List (Fin 20) := [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7]
theorem cpring086 : table086.map.cpring 0 = ring086 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace086 (et : List Color) :
    (cfmap selected086).map.RingTrace (cfring selected086).reverse et ↔
      KempeBoundarySplit.GraphTrace graph086 boundary086.reverse et := by
  rw [cfring, List.reverse_reverse, realization086.forwardRingTrace,
    cpring086, faces086.ringTrace_iff]
  rfl
def darts086 : List (Fin 90) := [54, 15, 83]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration086 : (ctrenum selected086.prog).map realization086.numbering =
    numberedKernelEdges program086 :=
  Realization.map_numbering_of_heq (n := 90) (t := table086) (p := 0)
    {
      numbering := (index program086).symm
      map_eq := numbered086
      point_eq := by decide +kernel } reference086 (kernelEdges_heq program086)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract086 : (cfcontract selected086).map realization086.numbering =
    darts086 := by
  unfold cfcontract
  erw [← listMask_map, enumeration086]
  decide +kernel
theorem contractTrace086 (et : List Color) :
    (cfmap selected086).map.CcRingTrace (cfcontract selected086)
      (cfring selected086).reverse et ↔
      ∃ k : faces086.ContractAssignment darts086,
        et = trace (boundary086.reverse.map k.val) := by
  rw [realization086.ccRingTrace, contract086, cfring, List.reverse_reverse,
    realization086.ring, cpring086, faces086.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid086 : (cfmap selected086).map.ValidContract
    (cfring selected086) (cfcontract selected086) := by
  have hs : (contractCtree selected086).isSome = true := by decide +kernel
  cases hc : contractCtree selected086 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected154 : Config := { cf154 with contract := [1, 2, 29] }
def program154 : List Step := [
  .join, .rotate 9, .join, .rotate 2, .join, .rotate 11,
  .fork, .rotate 9, .join, .rotate 1, .fork, .rotate 6,
  .join, .rotate 3, .join, .rotate 9, .join, .rotate 9,
  .fork, .rotate 7, .join, .rotate 1, .fork, .rotate 5,
  .fork, .rotate 1, .fork, .rotate 3, .fork, .rotate 1,
  .fork, .fork, .rotate 1, .fork]
theorem reference154 : evaluate program154 = cfmap selected154 := evaluate_eq _
def table154 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015!\u0011F\u0013K\u001b/\u0017\"\u0019\u001c\u0010%\u001dW\u001f\u0012" ++
    "\u001aS#\u001e+;',)\u0016*P-\u00185O1B3<&A7g9(6E=_?84[C>\u0014`GLI0JXM2.TQ$R" ++
    "iU N\\YDZc]@Hda^bhe:fV"
  faces :=
    "\u0012\u001c\u0014!\u0010F\u0018+\u001a/\u0016\"\u001e\u001b %\u0011W$\u0019" ++
    "\u001dS(6*;&,.)\u0017P2K4O0B8<:A'g>5@E7_D3=[H\u0013J`\u0015LNI1XR-#TVQ\u001f" ++
    "iZMC\\^Y?cbG]dfa9hUe"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered154 : numbered program154 = table154.map := by
  apply table154.eq_of_tables
  decide +kernel
def vertex154 : Fin 90 → Fin 20 := lookup
  ("GFGPGHDCDTDEFEFSFPETESBABQBCCQCTJIJRJKALAMAQLKLNLMKRKNHPHOHIIOIRTQTSSQSPRORN" ++
  "NONMOPOMMPMQQP")
def representative154 : Fin 20 → Fin 90 := lookupBase 16
  ("'&\u0017\u0016\u001b\u0011\u0010\u001510579?I\u0013)3\u001f\u0019")
def graph154 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table154.map vertex154
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph154.Adj := by unfold graph154; infer_instance
def faces154 : ConfigurationFaceGraph.Presentation table154.map graph154 where
  vertex := vertex154
  representative := representative154
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization154 : Realization (cfmap selected154) table154 0 :=
  reference154 ▸
    ({
      numbering := (index program154).symm
      map_eq := numbered154
      point_eq := by decide +kernel } : Realization (evaluate program154) table154 0)
def ring154 : List (Fin 90) := [5, 0, 12, 11, 6, 27, 22, 38, 44, 37, 32, 59]
def boundary154 : List (Fin 20) := [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7]
theorem cpring154 : table154.map.cpring 0 = ring154 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace154 (et : List Color) :
    (cfmap selected154).map.RingTrace (cfring selected154).reverse et ↔
      KempeBoundarySplit.GraphTrace graph154 boundary154.reverse et := by
  rw [cfring, List.reverse_reverse, realization154.forwardRingTrace,
    cpring154, faces154.ringTrace_iff]
  rfl
def darts154 : List (Fin 90) := [54, 17, 89]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration154 : (ctrenum selected154.prog).map realization154.numbering =
    numberedKernelEdges program154 :=
  Realization.map_numbering_of_heq (n := 90) (t := table154) (p := 0)
    {
      numbering := (index program154).symm
      map_eq := numbered154
      point_eq := by decide +kernel } reference154 (kernelEdges_heq program154)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract154 : (cfcontract selected154).map realization154.numbering =
    darts154 := by
  unfold cfcontract
  erw [← listMask_map, enumeration154]
  decide +kernel
theorem contractTrace154 (et : List Color) :
    (cfmap selected154).map.CcRingTrace (cfcontract selected154)
      (cfring selected154).reverse et ↔
      ∃ k : faces154.ContractAssignment darts154,
        et = trace (boundary154.reverse.map k.val) := by
  rw [realization154.ccRingTrace, contract154, cfring, List.reverse_reverse,
    realization154.ring, cpring154, faces154.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid154 : (cfmap selected154).map.ValidContract
    (cfring selected154) (cfcontract selected154) := by
  have hs : (contractCtree selected154).isSome = true := by decide +kernel
  cases hc : contractCtree selected154 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected157 : Config := { cf157 with contract := [23] }
def program157 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 10, .fork, .rotate 3, .join, .rotate 9,
  .fork, .rotate 5, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 7, .join, .rotate 7, .join, .rotate 7,
  .fork, .fork, .rotate 1, .fork, .rotate 3, .fork,
  .fork, .fork]
theorem reference157 : evaluate program157 = cfmap selected157 := evaluate_eq _
def table157 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015\u001f\u0011&\u0013 \u001b=\u0017\u001c\u0019\u0010\u001ai\u001d\u0012" ++
    "%)!0#*\u0014T'\"/3+J-D$P1,9C5:7\u00168_;\u00184I?\\A6>OE`G@.SK[MF2WQL(XURVdY" ++
    "NBc]<Hga^Zhebf\u001e"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010&\u00189\u001a=\u0016\u001c\u001e\u0019\u0011i" ++
    "\"\u0015$) 0(\u0013!T,%.3*J2#+P6>8C4:<7\u0017_@DBI5\\F/HO?`L-NSE[R1KWV'QXZUM" ++
    "d^A;cbG]gfYah\u001de"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered157 : numbered program157 = table157.map := by
  apply table157.eq_of_tables
  decide +kernel
def vertex157 : Fin 90 → Fin 20 := lookup
  ("FGFPFEHIHOHGGOGPDEDSDCEPESBCBTBACSCTJKJRJIIRIOKLKNKRLALMLNATAQAMTSTQSPSQQPQM" ++
  "RNRONMNOMPMOOP")
def representative157 : Fin 20 → Fin 90 := lookupBase 16
  ("/*% \u0015\u0010\u0011\u0016\u001745?GA\u0019\u0013M7#-")
def graph157 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table157.map vertex157
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph157.Adj := by unfold graph157; infer_instance
def faces157 : ConfigurationFaceGraph.Presentation table157.map graph157 where
  vertex := vertex157
  representative := representative157
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization157 : Realization (cfmap selected157) table157 0 :=
  reference157 ▸
    ({
      numbering := (index program157).symm
      map_eq := numbered157
      point_eq := by decide +kernel } : Realization (evaluate program157) table157 0)
def ring157 : List (Fin 90) := [5, 0, 11, 6, 41, 36, 46, 52, 31, 26, 21, 16]
def boundary157 : List (Fin 20) := [3, 2, 1, 0, 11, 10, 9, 8, 7, 6, 5, 4]
theorem cpring157 : table157.map.cpring 0 = ring157 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace157 (et : List Color) :
    (cfmap selected157).map.RingTrace (cfring selected157).reverse et ↔
      KempeBoundarySplit.GraphTrace graph157 boundary157.reverse et := by
  rw [cfring, List.reverse_reverse, realization157.forwardRingTrace,
    cpring157, faces157.ringTrace_iff]
  rfl
def darts157 : List (Fin 90) := [80]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration157 : (ctrenum selected157.prog).map realization157.numbering =
    numberedKernelEdges program157 :=
  Realization.map_numbering_of_heq (n := 90) (t := table157) (p := 0)
    {
      numbering := (index program157).symm
      map_eq := numbered157
      point_eq := by decide +kernel } reference157 (kernelEdges_heq program157)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract157 : (cfcontract selected157).map realization157.numbering =
    darts157 := by
  unfold cfcontract
  erw [← listMask_map, enumeration157]
  decide +kernel
theorem contractTrace157 (et : List Color) :
    (cfmap selected157).map.CcRingTrace (cfcontract selected157)
      (cfring selected157).reverse et ↔
      ∃ k : faces157.ContractAssignment darts157,
        et = trace (boundary157.reverse.map k.val) := by
  rw [realization157.ccRingTrace, contract157, cfring, List.reverse_reverse,
    realization157.ring, cpring157, faces157.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid157 : (cfmap selected157).map.ValidContract
    (cfring selected157) (cfcontract selected157) := by
  have hs : (contractCtree selected157).isSome = true := by decide +kernel
  cases hc : contractCtree selected157 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected158 : Config := { cf158 with contract := [1, 2, 31] }
def program158 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 10, .fork, .rotate 3, .join, .rotate 9,
  .fork, .rotate 5, .join, .rotate 1, .fork, .rotate 5,
  .join, .rotate 7, .fork, .rotate 3, .join, .rotate 1,
  .fork, .rotate 5, .join, .rotate 1, .fork, .rotate 3,
  .fork, .rotate 1, .fork, .rotate 1, .fork]
theorem reference158 : evaluate program158 = cfmap selected158 := evaluate_eq _
def table158 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015\u001f\u0011&\u0013 \u001b=\u0017\u001c\u0019\u0010\u001ai\u001d\u0012" ++
    "%)!0#*\u0014\\'\"/3+>-C$D1,9M5:7\u00168Q;\u0018.G?RAH2_E@4WINK6L[O<BcSXUJVgY" ++
    "P(`]F^daTbheZf\u001e"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010&\u00189\u001a=\u0016\u001c\u001e\u0019\u0011i" ++
    "\"\u0015$) 0(\u0013!\\,%.3*>2#+D6H8M4:<7\u0017Q@-BG/RF1?_JCLW5NPK;[TAVcIXZUO" ++
    "g^'E`b]SdfaYh\u001de"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered158 : numbered program158 = table158.map := by
  apply table158.eq_of_tables
  decide +kernel
def vertex158 : Fin 90 → Fin 20 := lookup
  ("GHGPGFIJIOIHHOHPEFESEDFPFSCDCTCBDSDTKLKRKJJRJOBTBQBATSTQLALNLRRNROAQAMANNMNO" ++
  "SPSQQPQMMPMOOP")
def representative158 : Fin 20 → Fin 90 := lookupBase 16
  ("C/*% \u0015\u0010\u0011\u0016\u001745UK\u0019\u0013A7#-")
def graph158 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table158.map vertex158
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph158.Adj := by unfold graph158; infer_instance
def faces158 : ConfigurationFaceGraph.Presentation table158.map graph158 where
  vertex := vertex158
  representative := representative158
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization158 : Realization (cfmap selected158) table158 0 :=
  reference158 ▸
    ({
      numbering := (index program158).symm
      map_eq := numbered158
      point_eq := by decide +kernel } : Realization (evaluate program158) table158 0)
def ring158 : List (Fin 90) := [5, 0, 11, 6, 41, 36, 56, 51, 31, 26, 21, 16]
def boundary158 : List (Fin 20) := [4, 3, 2, 1, 0, 11, 10, 9, 8, 7, 6, 5]
theorem cpring158 : table158.map.cpring 0 = ring158 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace158 (et : List Color) :
    (cfmap selected158).map.RingTrace (cfring selected158).reverse et ↔
      KempeBoundarySplit.GraphTrace graph158 boundary158.reverse et := by
  rw [cfring, List.reverse_reverse, realization158.forwardRingTrace,
    cpring158, faces158.ringTrace_iff]
  rfl
def darts158 : List (Fin 90) := [22, 15, 80]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration158 : (ctrenum selected158.prog).map realization158.numbering =
    numberedKernelEdges program158 :=
  Realization.map_numbering_of_heq (n := 90) (t := table158) (p := 0)
    {
      numbering := (index program158).symm
      map_eq := numbered158
      point_eq := by decide +kernel } reference158 (kernelEdges_heq program158)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract158 : (cfcontract selected158).map realization158.numbering =
    darts158 := by
  unfold cfcontract
  erw [← listMask_map, enumeration158]
  decide +kernel
theorem contractTrace158 (et : List Color) :
    (cfmap selected158).map.CcRingTrace (cfcontract selected158)
      (cfring selected158).reverse et ↔
      ∃ k : faces158.ContractAssignment darts158,
        et = trace (boundary158.reverse.map k.val) := by
  rw [realization158.ccRingTrace, contract158, cfring, List.reverse_reverse,
    realization158.ring, cpring158, faces158.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid158 : (cfmap selected158).map.ValidContract
    (cfring selected158) (cfcontract selected158) := by
  have hs : (contractCtree selected158).isSome = true := by decide +kernel
  cases hc : contractCtree selected158 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected197 : Config := { cf197 with contract := [24] }
def program197 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 11, .fork, .rotate 3, .join, .rotate 10,
  .fork, .rotate 4, .join, .rotate 2, .join, .rotate 9,
  .fork, .rotate 2, .fork, .rotate 6, .join, .rotate 7,
  .join, .rotate 7, .fork, .fork, .rotate 1, .fork,
  .rotate 3, .fork, .fork, .fork]
theorem reference197 : evaluate program197 = cfmap selected197 := evaluate_eq _
def table197 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u0015\u001f\u0011&\u0013 \u001bG\u0017\u001c\u0019\u0010\u001am\u001d\u0012" ++
    "%)!0#*\u0014X'\"/3+N-H$T1,9M5@7:?C;D=\u00168`A<>cE\u00184SIdK6.WO_QJ2[UP(\\Y" ++
    "VZh]RBgaFLkeb^lifj\u001e"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010&\u0018?\u001aG\u0016\u001c\u001e\u0019\u0011m" ++
    "\"\u0015$) 0(\u0013!X,%.3*N2#+T6H8M4@<9>C:DB7;`F=\u0017cJ/LS5dP-RWI_V1O[Z'U" ++
    "\\^YQhbAEgfKakj]el\u001di"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered197 : numbered program197 = table197.map := by
  apply table197.eq_of_tables
  decide +kernel
def vertex197 : Fin 94 → Fin 21 := lookup
  ("FGFQFEHIHPHGGPGQDEDTDCEQETBCBUBACTCULMLOLKJKJSJIKOKSISIPMAMNMOAUARANUTURTQTR" ++
  "RQRNSOSPONOPNQNPPQ")
def representative197 : Fin 21 → Fin 94 := lookupBase 16
  ("/*% \u0015\u0010\u0011\u0016\u0017:945K7\u0019\u0013Q=#-")
def graph197 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table197.map vertex197
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph197.Adj := by unfold graph197; infer_instance
def faces197 : ConfigurationFaceGraph.Presentation table197.map graph197 where
  vertex := vertex197
  representative := representative197
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization197 : Realization (cfmap selected197) table197 0 :=
  reference197 ▸
    ({
      numbering := (index program197).symm
      map_eq := numbered197
      point_eq := by decide +kernel } : Realization (evaluate program197) table197 0)
def ring197 : List (Fin 94) := [5, 0, 11, 6, 47, 42, 41, 36, 56, 31, 26, 21, 16]
def boundary197 : List (Fin 21) := [3, 2, 1, 0, 12, 11, 10, 9, 8, 7, 6, 5, 4]
theorem cpring197 : table197.map.cpring 0 = ring197 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace197 (et : List Color) :
    (cfmap selected197).map.RingTrace (cfring selected197).reverse et ↔
      KempeBoundarySplit.GraphTrace graph197 boundary197.reverse et := by
  rw [cfring, List.reverse_reverse, realization197.forwardRingTrace,
    cpring197, faces197.ringTrace_iff]
  rfl
def darts197 : List (Fin 94) := [84]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration197 : (ctrenum selected197.prog).map realization197.numbering =
    numberedKernelEdges program197 :=
  Realization.map_numbering_of_heq (n := 94) (t := table197) (p := 0)
    {
      numbering := (index program197).symm
      map_eq := numbered197
      point_eq := by decide +kernel } reference197 (kernelEdges_heq program197)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract197 : (cfcontract selected197).map realization197.numbering =
    darts197 := by
  unfold cfcontract
  erw [← listMask_map, enumeration197]
  decide +kernel
theorem contractTrace197 (et : List Color) :
    (cfmap selected197).map.CcRingTrace (cfcontract selected197)
      (cfring selected197).reverse et ↔
      ∃ k : faces197.ContractAssignment darts197,
        et = trace (boundary197.reverse.map k.val) := by
  rw [realization197.ccRingTrace, contract197, cfring, List.reverse_reverse,
    realization197.ring, cpring197, faces197.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid197 : (cfmap selected197).map.ValidContract
    (cfring selected197) (cfcontract selected197) := by
  have hs : (contractCtree selected197).isSome = true := by decide +kernel
  cases hc : contractCtree selected197 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected201 : Config := { cf201 with contract := [1, 2, 32] }
def program201 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 10,
  .join, .rotate 1, .fork, .rotate 9, .join, .rotate 1,
  .fork, .rotate 6, .join, .rotate 3, .join, .rotate 9,
  .join, .rotate 9, .fork, .rotate 7, .join, .rotate 1,
  .fork, .rotate 5, .fork, .rotate 4, .fork, .rotate 1,
  .fork, .rotate 3, .fork, .rotate 2, .fork, .rotate 1,
  .fork]
theorem reference201 : evaluate program201 = cfmap selected201 := evaluate_eq _
def table201 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u0015\u001f\u0011J\u0013O\u001b)\u0017\u001c\u0019\u0010\u001ac\u001d\u0012" ++
    "%3!&#\u0016$W'\u0018/?+0- .T1\"9S5F7@*E;k=,:IA_C<8[GB\u0014dKPM4NXQ62`U(R\\Y" ++
    "HZg]DVma\u001eLhe^fli>jb"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010J\u0018%\u001a)\u0016\u001c\u001e\u0019\u0011c" ++
    "\"/$3 &(#\u0017W,:.?*02-!T6O8S4F<@>E+kB9DI;_H7A[L\u0013Nd\u0015PRM5XV1'`ZQG" ++
    "\\^YCgbU\u001dmfK]hje=lai"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered201 : numbered program201 = table201.map := by
  apply table201.eq_of_tables
  decide +kernel
def vertex201 : Fin 94 → Fin 21 := lookup
  ("HGHQHIFEFTFGGTGQDCDUDEEUETBABRBCCRCUKJKSKLAMANARMLMOMNLSLOIQIPIJJPJSURUTSPSO" ++
  "OPONTRTQPQPNNQNRRQ")
def representative201 : Fin 21 → Fin 94 := lookupBase 16
  ("+*! \u0017\u0016\u0011\u0010\u0015549;=CM\u0013-7\u0019#")
def graph201 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table201.map vertex201
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph201.Adj := by unfold graph201; infer_instance
def faces201 : ConfigurationFaceGraph.Presentation table201.map graph201 where
  vertex := vertex201
  representative := representative201
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization201 : Realization (cfmap selected201) table201 0 :=
  reference201 ▸
    ({
      numbering := (index program201).symm
      map_eq := numbered201
      point_eq := by decide +kernel } : Realization (evaluate program201) table201 0)
def ring201 : List (Fin 94) := [5, 0, 11, 6, 21, 16, 31, 26, 42, 48, 41, 36, 63]
def boundary201 : List (Fin 21) := [9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8]
theorem cpring201 : table201.map.cpring 0 = ring201 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace201 (et : List Color) :
    (cfmap selected201).map.RingTrace (cfring selected201).reverse et ↔
      KempeBoundarySplit.GraphTrace graph201 boundary201.reverse et := by
  rw [cfring, List.reverse_reverse, realization201.forwardRingTrace,
    cpring201, faces201.ringTrace_iff]
  rfl
def darts201 : List (Fin 94) := [58, 15, 93]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration201 : (ctrenum selected201.prog).map realization201.numbering =
    numberedKernelEdges program201 :=
  Realization.map_numbering_of_heq (n := 94) (t := table201) (p := 0)
    {
      numbering := (index program201).symm
      map_eq := numbered201
      point_eq := by decide +kernel } reference201 (kernelEdges_heq program201)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract201 : (cfcontract selected201).map realization201.numbering =
    darts201 := by
  unfold cfcontract
  erw [← listMask_map, enumeration201]
  decide +kernel
theorem contractTrace201 (et : List Color) :
    (cfmap selected201).map.CcRingTrace (cfcontract selected201)
      (cfring selected201).reverse et ↔
      ∃ k : faces201.ContractAssignment darts201,
        et = trace (boundary201.reverse.map k.val) := by
  rw [realization201.ccRingTrace, contract201, cfring, List.reverse_reverse,
    realization201.ring, cpring201, faces201.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid201 : (cfmap selected201).map.ValidContract
    (cfring selected201) (cfcontract selected201) := by
  have hs : (contractCtree selected201).isSome = true := by decide +kernel
  cases hc : contractCtree selected201 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected247 : Config := { cf247 with contract := [1, 2, 23] }
def program247 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 4,
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 9, .fork, .rotate 4, .join, .rotate 1,
  .fork, .rotate 4, .fork, .fork, .rotate 3, .join,
  .rotate 1, .fork, .rotate 4, .join, .rotate 1, .fork,
  .rotate 3, .fork, .rotate 1, .fork]
theorem reference247 : evaluate program247 = cfmap selected247 := evaluate_eq _
def table247 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015\u001f\u0011&\u0013+\u001bC\u0017\u001c\u0019\u0010\u001ai\u001d\u0012" ++
    "%/!6#0\u0014H',) *D-\"591V3L$G72?Q;@=\u0016>UA\u0018.KE8(`IF:[MRO<P_SB4cW\\Y" ++
    "NZg]TJdaXbhe^f\u001e"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010&\u0018?\u001aC\u0016\u001c\u001e\u0019\u0011i" ++
    "\"+$/ 6(\u0013*H\u0015,.)!D2%490V8#1G<L>Q:@B=\u0017UF-7KJ'E`N5P[;RTOA_X3ZcM" ++
    "\\^YSgbIWdfa]h\u001de"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered247 : numbered program247 = table247.map := by
  apply table247.eq_of_tables
  decide +kernel
def vertex247 : Fin 90 → Fin 20 := lookup
  ("GHGPGFIJIOIHHOHPDEDTDCFPFSFEESETBCBQBACTCQKLKRKJJRJOTSTQSPSQLALNLRRNROAQAMAN" ++
  "NMNOQPQMMPMOOP")
def representative247 : Fin 20 → Fin 90 := lookupBase 16
  ("50% !\u0015\u0010\u0011\u0016\u0017:;YO\u0019\u00133=)#")
def graph247 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table247.map vertex247
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph247.Adj := by unfold graph247; infer_instance
def faces247 : ConfigurationFaceGraph.Presentation table247.map graph247 where
  vertex := vertex247
  representative := representative247
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization247 : Realization (cfmap selected247) table247 0 :=
  reference247 ▸
    ({
      numbering := (index program247).symm
      map_eq := numbered247
      point_eq := by decide +kernel } : Realization (evaluate program247) table247 0)
def ring247 : List (Fin 90) := [5, 0, 11, 6, 47, 42, 60, 37, 32, 21, 16, 27]
def boundary247 : List (Fin 20) := [4, 3, 2, 1, 0, 11, 10, 9, 8, 7, 6, 5]
theorem cpring247 : table247.map.cpring 0 = ring247 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace247 (et : List Color) :
    (cfmap selected247).map.RingTrace (cfring selected247).reverse et ↔
      KempeBoundarySplit.GraphTrace graph247 boundary247.reverse et := by
  rw [cfring, List.reverse_reverse, realization247.forwardRingTrace,
    cpring247, faces247.ringTrace_iff]
  rfl
def darts247 : List (Fin 90) := [22, 15, 80]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration247 : (ctrenum selected247.prog).map realization247.numbering =
    numberedKernelEdges program247 :=
  Realization.map_numbering_of_heq (n := 90) (t := table247) (p := 0)
    {
      numbering := (index program247).symm
      map_eq := numbered247
      point_eq := by decide +kernel } reference247 (kernelEdges_heq program247)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract247 : (cfcontract selected247).map realization247.numbering =
    darts247 := by
  unfold cfcontract
  erw [← listMask_map, enumeration247]
  decide +kernel
theorem contractTrace247 (et : List Color) :
    (cfmap selected247).map.CcRingTrace (cfcontract selected247)
      (cfring selected247).reverse et ↔
      ∃ k : faces247.ContractAssignment darts247,
        et = trace (boundary247.reverse.map k.val) := by
  rw [realization247.ccRingTrace, contract247, cfring, List.reverse_reverse,
    realization247.ring, cpring247, faces247.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid247 : (cfmap selected247).map.ValidContract
    (cfring selected247) (cfcontract selected247) := by
  have hs : (contractCtree selected247).isSome = true := by decide +kernel
  cases hc : contractCtree selected247 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected266 : Config := { cf266 with contract := [1, 2, 32] }
def program266 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 11, .fork, .rotate 3, .join, .rotate 10,
  .fork, .rotate 3, .join, .rotate 9, .fork, .rotate 4,
  .join, .rotate 1, .fork, .rotate 4, .fork, .rotate 3,
  .join, .rotate 1, .fork, .rotate 5, .join, .rotate 1,
  .fork, .rotate 3, .fork, .rotate 1, .fork, .rotate 1,
  .fork]
theorem reference266 : evaluate program266 = cfmap selected266 := evaluate_eq _
def table266 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u0015\u001f\u0011&\u0013 \u001bG\u0017\u001c\u0019\u0010\u001am\u001d\u0012" ++
    "%)!0#*\u0014`'\"/3+:-4$H1,9=5V7L.K;6CQ?DA\u0016BUE\u00182cI<>[MRO@P_SF8gW\\Y" ++
    "NZk]T(daJbheXfli^j\u001e"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010&\u0018C\u001aG\u0016\u001c\u001e\u0019\u0011m" ++
    "\"\u0015$) 0(\u0013!`,%.3*:2#+H6/8=4V<-5K@LBQ>DFA\u0017UJ1;cN9P[?RTOE_X7ZgM" ++
    "\\^YSkb'IdfaWhje]l\u001di"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered266 : numbered program266 = table266.map := by
  apply table266.eq_of_tables
  decide +kernel
def vertex266 : Fin 94 → Fin 21 := lookup
  ("HIHQHGJKJPJIIPIQFGFTFEGQGTDEDUDCETEUBCBRBACUCRLMLSLKKSKPUTURMAMOMSSOSPARANAO" ++
  "ONOPTQTRRQRNNQNPPQ")
def representative266 : Fin 21 → Fin 94 := lookupBase 16
  ("94/*% \u0015\u0010\u0011\u0016\u0017>?YO\u0019\u00137A#-")
def graph266 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table266.map vertex266
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph266.Adj := by unfold graph266; infer_instance
def faces266 : ConfigurationFaceGraph.Presentation table266.map graph266 where
  vertex := vertex266
  representative := representative266
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization266 : Realization (cfmap selected266) table266 0 :=
  reference266 ▸
    ({
      numbering := (index program266).symm
      map_eq := numbered266
      point_eq := by decide +kernel } : Realization (evaluate program266) table266 0)
def ring266 : List (Fin 94) := [5, 0, 11, 6, 51, 46, 60, 41, 36, 31, 26, 21, 16]
def boundary266 : List (Fin 21) := [5, 4, 3, 2, 1, 0, 12, 11, 10, 9, 8, 7, 6]
theorem cpring266 : table266.map.cpring 0 = ring266 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace266 (et : List Color) :
    (cfmap selected266).map.RingTrace (cfring selected266).reverse et ↔
      KempeBoundarySplit.GraphTrace graph266 boundary266.reverse et := by
  rw [cfring, List.reverse_reverse, realization266.forwardRingTrace,
    cpring266, faces266.ringTrace_iff]
  rfl
def darts266 : List (Fin 94) := [22, 15, 84]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration266 : (ctrenum selected266.prog).map realization266.numbering =
    numberedKernelEdges program266 :=
  Realization.map_numbering_of_heq (n := 94) (t := table266) (p := 0)
    {
      numbering := (index program266).symm
      map_eq := numbered266
      point_eq := by decide +kernel } reference266 (kernelEdges_heq program266)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract266 : (cfcontract selected266).map realization266.numbering =
    darts266 := by
  unfold cfcontract
  erw [← listMask_map, enumeration266]
  decide +kernel
theorem contractTrace266 (et : List Color) :
    (cfmap selected266).map.CcRingTrace (cfcontract selected266)
      (cfring selected266).reverse et ↔
      ∃ k : faces266.ContractAssignment darts266,
        et = trace (boundary266.reverse.map k.val) := by
  rw [realization266.ccRingTrace, contract266, cfring, List.reverse_reverse,
    realization266.ring, cpring266, faces266.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid266 : (cfmap selected266).map.ValidContract
    (cfring selected266) (cfcontract selected266) := by
  have hs : (contractCtree selected266).isSome = true := by decide +kernel
  cases hc : contractCtree selected266 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.SkeletonFifthInputs
