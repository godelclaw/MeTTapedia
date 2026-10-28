import MettapediaFourColor.ConfigurationContract
import MettapediaFourColor.ExecutableContract
import MettapediaFourColor.BoundaryTriangleContractRepair
import FourColor.Configurations

/-!
# Native prescribed-degree family on the R017 embedded core

The flat tables retain one ASCII byte per entry. Every complete
permutation table is checked against its native reference
construction. R055 records a rejected inheritance and has no validity
theorem here. Each other selected contraction comes from its proved upper
member; it may differ from the lower member's published reducer. No new
colouring table or independent lower-member repair is supplied here.

The reference mathematics is due to Robertson, Sanders, Seymour and
Thomas, Gonthier and Werner, and Chris Emery.
-/

namespace FourColor.R017DegreeInputs

open ExecutableConfiguration ConfigurationTable

set_option maxRecDepth 32768


def selected017 : Config := { cf017 with contract := [13] }
def program017 : List Step := [
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 4,
  .join, .rotate 8, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 8, .fork, .rotate 4, .join, .rotate 7,
  .join, .rotate 7, .fork, .rotate 3, .fork, .rotate 4,
  .fork, .rotate 3, .fork, .fork, .rotate 1, .fork]
theorem reference017 : evaluate program017 = cfmap selected017 := evaluate_eq _
def table017 : Data 80 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^"
  nodes :=
    "\u0015?\u0011\u001c\u0013\u0016\u001b\u001f\u0017&\u0019+\u0014M\u001d\u0018" ++
    "%/!6#0\u001aU',) *]-\"591F3@$N72\u0010E;J=\u0012:IAVC<4QGB>RK\u001e8_OHLYS(D" ++
    "ZWTX^[.\\P"
  faces :=
    "\u0012:\u0014?\u0010\u001c\u0018\u0015\u001a\u001f\u0016&\u001e\u0013\u0017M" ++
    "\"+$/ 6(\u0019*U\u001b,.)!]2%490F8#1N<@>E\u0011JB5DI;VH3AQL=\u001dRP7G_TK'YX" ++
    "CSZ\\W-^O["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered017 : numbered program017 = table017.map := by
  apply table017.eq_of_tables
  decide +kernel
def vertex017 : Fin 80 → Fin 18 := lookup
  ("JKJMJIHIHNHGIMINEFEQEDGNGOGFFOFQCDCRCBDQDRKAKLKMABAPALBRBPMLMNRQRPNLNOLPLOOP" ++
  "OQQP")
def representative017 : Fin 18 → Fin 80 := lookupBase 16
  (";50% !\u001b\u0016\u0015\u0010\u0011=\u0013\u0019)C#3")
def graph017 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table017.map vertex017
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph017.Adj := by unfold graph017; infer_instance
def faces017 : ConfigurationFaceGraph.Presentation table017.map graph017 where
  vertex := vertex017
  representative := representative017
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 6) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization017 : Realization (cfmap selected017) table017 0 :=
  reference017 ▸
    ({
      numbering := (index program017).symm
      map_eq := numbered017
      point_eq := by decide +kernel } : Realization (evaluate program017) table017 0)
def ring017 : List (Fin 80) := [5, 0, 42, 48, 37, 32, 21, 16, 27, 11, 6]
def boundary017 : List (Fin 18) := [7, 6, 5, 4, 3, 2, 1, 0, 10, 9, 8]
theorem cpring017 : table017.map.cpring 0 = ring017 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace017 (et : List Color) :
    (cfmap selected017).map.RingTrace (cfring selected017).reverse et ↔
      KempeBoundarySplit.GraphTrace graph017 boundary017.reverse et := by
  rw [cfring, List.reverse_reverse, realization017.forwardRingTrace,
    cpring017, faces017.ringTrace_iff]
  rfl
def darts017 : List (Fin 80) := [77]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration017 : (ctrenum selected017.prog).map realization017.numbering =
    numberedKernelEdges program017 :=
  Realization.map_numbering_of_heq (n := 80) (t := table017) (p := 0)
    {
      numbering := (index program017).symm
      map_eq := numbered017
      point_eq := by decide +kernel } reference017 (kernelEdges_heq program017)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract017 : (cfcontract selected017).map realization017.numbering =
    darts017 := by
  unfold cfcontract
  erw [← listMask_map, enumeration017]
  decide +kernel
theorem contractTrace017 (et : List Color) :
    (cfmap selected017).map.CcRingTrace (cfcontract selected017)
      (cfring selected017).reverse et ↔
      ∃ k : faces017.ContractAssignment darts017,
        et = trace (boundary017.reverse.map k.val) := by
  rw [realization017.ccRingTrace, contract017, cfring, List.reverse_reverse,
    realization017.ring, cpring017, faces017.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid017 : (cfmap selected017).map.ValidContract
    (cfring selected017) (cfcontract selected017) := by
  have hs : (contractCtree selected017).isSome = true := by decide +kernel
  cases hc : contractCtree selected017 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected053 : Config := { cf053 with contract := [14] }
def program053 : List Step := [
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 6,
  .join, .rotate 3, .join, .rotate 9, .join, .rotate 9,
  .fork, .rotate 7, .join, .rotate 1, .fork, .rotate 6,
  .join, .rotate 1, .fork, .rotate 5, .fork, .fork,
  .rotate 3, .fork, .rotate 1, .fork, .rotate 1, .fork]
theorem reference053 : evaluate program053 = cfmap selected053 := evaluate_eq _
def table053 : Data 80 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^"
  nodes :=
    "\u0015\u001f\u0011@\u0013E\u001b+\u0017\u001c\u0019\u0010\u001aM\u001d\u0012" ++
    "%?!2#,\u00161'J)\u0018&5-N/($Y3.;I7<9 :U=\"\u0014_AFC6DRG8*QK\u001e0]OLHVS>T" ++
    "ZW4X^[P\\B"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010@\u0018&\u001a+\u0016\u001c\u001e\u0019\u0011M" ++
    "\";$? 2(,*1\u0017J.%05'N4#-Y8E:I6<>9!UB\u0013D_\u0015FHC7RL)\u001dQP/K]TG=VX" ++
    "S3Z\\WO^A["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered053 : numbered program053 = table053.map := by
  apply table053.eq_of_tables
  decide +kernel
def vertex053 : Fin 80 → Fin 18 := lookup
  ("BCBPBADEDRDCCRCPHIHNHGEFEQERFGFOFQGNGOJKJMJIIMINAPALAKKLKMRQRPQOQPMLMNNLNOOL" ++
  "OPPL")
def representative053 : Fin 18 → Fin 80 := lookupBase 16
  ("\u0015\u0010\u0011\u0016\u0017'% !67C9#/\u0013)\u0019")
def graph053 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table053.map vertex053
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph053.Adj := by unfold graph053; infer_instance
def faces053 : ConfigurationFaceGraph.Presentation table053.map graph053 where
  vertex := vertex053
  representative := representative053
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization053 : Realization (cfmap selected053) table053 0 :=
  reference053 ▸
    ({
      numbering := (index program053).symm
      map_eq := numbered053
      point_eq := by decide +kernel } : Realization (evaluate program053) table053 0)
def ring053 : List (Fin 80) := [5, 0, 11, 6, 22, 28, 21, 16, 43, 38, 53]
def boundary053 : List (Fin 18) := [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring053 : table053.map.cpring 0 = ring053 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace053 (et : List Color) :
    (cfmap selected053).map.RingTrace (cfring selected053).reverse et ↔
      KempeBoundarySplit.GraphTrace graph053 boundary053.reverse et := by
  rw [cfring, List.reverse_reverse, realization053.forwardRingTrace,
    cpring053, faces053.ringTrace_iff]
  rfl
def darts053 : List (Fin 80) := [62]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration053 : (ctrenum selected053.prog).map realization053.numbering =
    numberedKernelEdges program053 :=
  Realization.map_numbering_of_heq (n := 80) (t := table053) (p := 0)
    {
      numbering := (index program053).symm
      map_eq := numbered053
      point_eq := by decide +kernel } reference053 (kernelEdges_heq program053)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract053 : (cfcontract selected053).map realization053.numbering =
    darts053 := by
  unfold cfcontract
  erw [← listMask_map, enumeration053]
  decide +kernel
theorem contractTrace053 (et : List Color) :
    (cfmap selected053).map.CcRingTrace (cfcontract selected053)
      (cfring selected053).reverse et ↔
      ∃ k : faces053.ContractAssignment darts053,
        et = trace (boundary053.reverse.map k.val) := by
  rw [realization053.ccRingTrace, contract053, cfring, List.reverse_reverse,
    realization053.ring, cpring053, faces053.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid053 : (cfmap selected053).map.ValidContract
    (cfring selected053) (cfcontract selected053) := by
  have hs : (contractCtree selected053).isSome = true := by decide +kernel
  cases hc : contractCtree selected053 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected055 : Config := { cf055 with contract := [14, 16, 28] }
def program055 : List Step := [
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 6, .join, .rotate 2,
  .join, .rotate 8, .fork, .rotate 6, .join, .rotate 1,
  .fork, .rotate 4, .fork, .rotate 2, .join, .rotate 1,
  .fork, .rotate 1, .fork, .fork, .rotate 2, .fork]
theorem reference055 : evaluate program055 = cfmap selected055 := evaluate_eq _
def table055 : Data 80 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^"
  nodes :=
    "\u0015\u001f\u0011H\u0013:\u001b)\u0017\u001c\u0019\u0010\u001aG\u001d\u0012" ++
    "%5!&#\u0016$D'\u0018/C+6-0 91Z3\".U72?M;@=*>QA,(]E\u001e\u0014VINK<LROBPYS8J" ++
    "_WT4^[F\\X"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010H\u0018%\u001a)\u0016\u001c\u001e\u0019\u0011G" ++
    "\"0$5 &(#\u0017D,?.C*62/49!Z8-1U<\u0015>M:@B=+QF'\u001d]J\u0013LV;NPKARTO7YX" ++
    "IS_\\3E^W["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered055 : numbered program055 = table055.map := by
  apply table055.eq_of_tables
  decide +kernel
def vertex055 : Fin 80 → Fin 18 := lookup
  ("BCBPBADEDRDCCRCPFGFQFEEQERIJINIHGHGOGQHNHOKAKMKJJMJNRQRPAPALAMMLMNNLNOLPLOQO" ++
  "QPPO")
def representative055 : Fin 18 → Fin 80 := lookupBase 16
  ("\u0015\u0010\u0011\u0016\u0017 !/*+:K=-3\u0013#\u0019")
def graph055 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table055.map vertex055
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph055.Adj := by unfold graph055; infer_instance
def faces055 : ConfigurationFaceGraph.Presentation table055.map graph055 where
  vertex := vertex055
  representative := representative055
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization055 : Realization (cfmap selected055) table055 0 :=
  reference055 ▸
    ({
      numbering := (index program055).symm
      map_eq := numbered055
      point_eq := by decide +kernel } : Realization (evaluate program055) table055 0)
def ring055 : List (Fin 80) := [5, 0, 11, 6, 21, 16, 32, 31, 26, 47, 42]
def boundary055 : List (Fin 18) := [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring055 : table055.map.cpring 0 = ring055 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace055 (et : List Color) :
    (cfmap selected055).map.RingTrace (cfring selected055).reverse et ↔
      KempeBoundarySplit.GraphTrace graph055 boundary055.reverse et := by
  rw [cfring, List.reverse_reverse, realization055.forwardRingTrace,
    cpring055, faces055.ringTrace_iff]
  rfl
def darts055 : List (Fin 80) := [34, 41, 79]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration055 : (ctrenum selected055.prog).map realization055.numbering =
    numberedKernelEdges program055 :=
  Realization.map_numbering_of_heq (n := 80) (t := table055) (p := 0)
    {
      numbering := (index program055).symm
      map_eq := numbered055
      point_eq := by decide +kernel } reference055 (kernelEdges_heq program055)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract055 : (cfcontract selected055).map realization055.numbering =
    darts055 := by
  unfold cfcontract
  erw [← listMask_map, enumeration055]
  decide +kernel
theorem contractTrace055 (et : List Color) :
    (cfmap selected055).map.CcRingTrace (cfcontract selected055)
      (cfring selected055).reverse et ↔
      ∃ k : faces055.ContractAssignment darts055,
        et = trace (boundary055.reverse.map k.val) := by
  rw [realization055.ccRingTrace, contract055, cfring, List.reverse_reverse,
    realization055.ring, cpring055, faces055.ccRingTrace_iff]
  rfl


def selected056 : Config := { cf056 with contract := [15] }
def program056 : List Step := [
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 5, .join, .rotate 3,
  .join, .rotate 8, .join, .rotate 8, .fork, .rotate 6,
  .join, .rotate 1, .fork, .rotate 5, .fork, .rotate 3,
  .fork, .rotate 1, .fork, .rotate 2, .fork, .fork]
theorem reference056 : evaluate program056 = cfmap selected056 := evaluate_eq _
def table056 : Data 80 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^"
  nodes :=
    "\u0015\u001f\u0011@\u0013E\u001b)\u0017\u001c\u0019\u0010\u001aM\u001d\u0012" ++
    "%5!&#\u0016$J'\u0018/I+<-6 ;1V3\"0?7U92.Q=8\u0014_AFC*DNG,(YK\u001eHRO>PZS:4" ++
    "]WLT^[X\\B"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010@\u0018%\u001a)\u0016\u001c\u001e\u0019\u0011M" ++
    "\"0$5 &(#\u0017J,E.I*<264;!V8/:?1U>-7QB\u0013D_\u0015FHC+NL'\u001dYPG=RTO9ZX" ++
    "3K]\\SW^A["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered056 : numbered program056 = table056.map := by
  apply table056.eq_of_tables
  decide +kernel
def vertex056 : Fin 80 → Fin 18 := lookup
  ("BCBPBADEDRDCCRCPFGFQFEEQERJKJMJIGHGOGQHIHNHOIMINAPALAKKLKMRQRPMLMNNLNOQOQPOL" ++
  "OPPL")
def representative056 : Fin 18 → Fin 80 := lookupBase 16
  ("\u0015\u0010\u0011\u0016\u0017 !1/*+C-93\u0013#\u0019")
def graph056 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table056.map vertex056
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph056.Adj := by unfold graph056; infer_instance
def faces056 : ConfigurationFaceGraph.Presentation table056.map graph056 where
  vertex := vertex056
  representative := representative056
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization056 : Realization (cfmap selected056) table056 0 :=
  reference056 ▸
    ({
      numbering := (index program056).symm
      map_eq := numbered056
      point_eq := by decide +kernel } : Realization (evaluate program056) table056 0)
def ring056 : List (Fin 80) := [5, 0, 11, 6, 21, 16, 32, 38, 31, 26, 53]
def boundary056 : List (Fin 18) := [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring056 : table056.map.cpring 0 = ring056 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace056 (et : List Color) :
    (cfmap selected056).map.RingTrace (cfring selected056).reverse et ↔
      KempeBoundarySplit.GraphTrace graph056 boundary056.reverse et := by
  rw [cfring, List.reverse_reverse, realization056.forwardRingTrace,
    cpring056, faces056.ringTrace_iff]
  rfl
def darts056 : List (Fin 80) := [70]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration056 : (ctrenum selected056.prog).map realization056.numbering =
    numberedKernelEdges program056 :=
  Realization.map_numbering_of_heq (n := 80) (t := table056) (p := 0)
    {
      numbering := (index program056).symm
      map_eq := numbered056
      point_eq := by decide +kernel } reference056 (kernelEdges_heq program056)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract056 : (cfcontract selected056).map realization056.numbering =
    darts056 := by
  unfold cfcontract
  erw [← listMask_map, enumeration056]
  decide +kernel
theorem contractTrace056 (et : List Color) :
    (cfmap selected056).map.CcRingTrace (cfcontract selected056)
      (cfring selected056).reverse et ↔
      ∃ k : faces056.ContractAssignment darts056,
        et = trace (boundary056.reverse.map k.val) := by
  rw [realization056.ccRingTrace, contract056, cfring, List.reverse_reverse,
    realization056.ring, cpring056, faces056.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid056 : (cfmap selected056).map.ValidContract
    (cfring selected056) (cfcontract selected056) := by
  have hs : (contractCtree selected056).isSome = true := by decide +kernel
  cases hc : contractCtree selected056 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected061 : Config := { cf061 with contract := [1, 2, 27] }
def program061 : List Step := [
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 1,
  .fork, .rotate 5, .join, .rotate 7, .fork, .rotate 2,
  .join, .rotate 1, .join, .rotate 1, .fork, .rotate 1,
  .fork, .fork, .rotate 3, .fork, .rotate 1, .fork]
theorem reference061 : evaluate program061 = cfmap selected061 := evaluate_eq _
def table061 : Data 80 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^"
  nodes :=
    "\u0015)\u0011\u001c\u0013\u0016\u001b\u001f\u0017:\u00194\u0014_\u001d\u0018" ++
    "%3!&#\u0010$Q'\u0012/I+0- .M1\"9=5>7C\u001aV;68Y?DA*BREJG,HNK2LUO(F]SP<ZW@X^" ++
    "[T\\\u001e"
  faces :=
    "\u0012%\u0014)\u0010\u001c\u0018\u0015\u001a\u001f\u0016:\u001e\u0013\u0017_" ++
    "\"/$3 &(#\u0011Q,C.I*02-!M6\u001b8=4><\u00195V@7BY9DFAHR+JLG1NPK'UTEO]X;?Z\\" ++
    "WS^\u001d["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered061 : numbered program061 = table061.map := by
  apply table061.eq_of_tables
  decide +kernel
def vertex061 : Fin 80 → Fin 18 := lookup
  ("GHGOGFEFEQEDFOFQIJINIHHNHOKAKMKJJMJNCDCRCBDQDRBRBPBAAPALAMMLMNNLNOLPLORQRPPQ" ++
  "POOQ")
def representative061 : Fin 18 → Fin 80 := lookupBase 16
  ("+94\u001b\u0016\u0015\u0010\u0011 !*G-#\u0013A\u00197")
def graph061 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table061.map vertex061
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph061.Adj := by unfold graph061; infer_instance
def faces061 : ConfigurationFaceGraph.Presentation table061.map graph061 where
  vertex := vertex061
  representative := representative061
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization061 : Realization (cfmap selected061) table061 0 :=
  reference061 ▸
    ({
      numbering := (index program061).symm
      map_eq := numbered061
      point_eq := by decide +kernel } : Realization (evaluate program061) table061 0)
def ring061 : List (Fin 80) := [5, 0, 21, 16, 31, 26, 51, 41, 36, 11, 6]
def boundary061 : List (Fin 18) := [4, 3, 2, 1, 0, 10, 9, 8, 7, 6, 5]
theorem cpring061 : table061.map.cpring 0 = ring061 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace061 (et : List Color) :
    (cfmap selected061).map.RingTrace (cfring selected061).reverse et ↔
      KempeBoundarySplit.GraphTrace graph061 boundary061.reverse et := by
  rw [cfring, List.reverse_reverse, realization061.forwardRingTrace,
    cpring061, faces061.ringTrace_iff]
  rfl
def darts061 : List (Fin 80) := [12, 25, 77]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration061 : (ctrenum selected061.prog).map realization061.numbering =
    numberedKernelEdges program061 :=
  Realization.map_numbering_of_heq (n := 80) (t := table061) (p := 0)
    {
      numbering := (index program061).symm
      map_eq := numbered061
      point_eq := by decide +kernel } reference061 (kernelEdges_heq program061)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract061 : (cfcontract selected061).map realization061.numbering =
    darts061 := by
  unfold cfcontract
  erw [← listMask_map, enumeration061]
  decide +kernel
theorem contractTrace061 (et : List Color) :
    (cfmap selected061).map.CcRingTrace (cfcontract selected061)
      (cfring selected061).reverse et ↔
      ∃ k : faces061.ContractAssignment darts061,
        et = trace (boundary061.reverse.map k.val) := by
  rw [realization061.ccRingTrace, contract061, cfring, List.reverse_reverse,
    realization061.ring, cpring061, faces061.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid061 : (cfmap selected061).map.ValidContract
    (cfring selected061) (cfcontract selected061) := by
  have hs : (contractCtree selected061).isSome = true := by decide +kernel
  cases hc : contractCtree selected061 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected074 : Config := { cf074 with contract := [15] }
def program074 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 2,
  .join, .rotate 9, .fork, .rotate 7, .join, .rotate 1,
  .fork, .rotate 6, .join, .rotate 1, .fork, .rotate 5,
  .fork, .rotate 3, .fork, .rotate 3, .fork, .rotate 3,
  .fork, .rotate 1, .fork]
theorem reference074 : evaluate program074 = cfmap selected074 := evaluate_eq _
def table074 : Data 84 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cb"
  nodes :=
    "\u0015\u001f\u0011D\u0013I\u001b)\u0017\u001c\u0019\u0010\u001aQ\u001d\u0012" ++
    "%5!&#\u0016$N'\u0018/C+6-0 91V3\".]72?M;@=*>UA,\u0014cEJG:HRK<(YO\u001eLZSB4" ++
    "aWPT^[8\\b_X`F"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010D\u0018%\u001a)\u0016\u001c\u001e\u0019\u0011Q" ++
    "\"0$5 &(#\u0017N,?.C*62/49!V8-1]<I>M:@B=+UF\u0013Hc\u0015JLG;RP'\u001dYTKAZX" ++
    "3Oa\\S7^`[WbE_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered074 : numbered program074 = table074.map := by
  apply table074.eq_of_tables
  decide +kernel
def vertex074 : Fin 84 → Fin 19 := lookup
  ("BCBQBADEDSDCCSCQFGFRFEERESIJIOIHGHGPGRHOHPKLKNKJJNJOAQAMALLMLNSRSQNMNORPRQOM" ++
  "OPPMPQQM")
def representative074 : Fin 19 → Fin 84 := lookupBase 16
  ("\u0015\u0010\u0011\u0016\u0017 !/*+:;G=-3\u0013#\u0019")
def graph074 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table074.map vertex074
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph074.Adj := by unfold graph074; infer_instance
def faces074 : ConfigurationFaceGraph.Presentation table074.map graph074 where
  vertex := vertex074
  representative := representative074
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization074 : Realization (cfmap selected074) table074 0 :=
  reference074 ▸
    ({
      numbering := (index program074).symm
      map_eq := numbered074
      point_eq := by decide +kernel } : Realization (evaluate program074) table074 0)
def ring074 : List (Fin 84) := [5, 0, 11, 6, 21, 16, 32, 31, 26, 47, 42, 57]
def boundary074 : List (Fin 19) := [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring074 : table074.map.cpring 0 = ring074 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace074 (et : List Color) :
    (cfmap selected074).map.RingTrace (cfring selected074).reverse et ↔
      KempeBoundarySplit.GraphTrace graph074 boundary074.reverse et := by
  rw [cfring, List.reverse_reverse, realization074.forwardRingTrace,
    cpring074, faces074.ringTrace_iff]
  rfl
def darts074 : List (Fin 84) := [70]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration074 : (ctrenum selected074.prog).map realization074.numbering =
    numberedKernelEdges program074 :=
  Realization.map_numbering_of_heq (n := 84) (t := table074) (p := 0)
    {
      numbering := (index program074).symm
      map_eq := numbered074
      point_eq := by decide +kernel } reference074 (kernelEdges_heq program074)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract074 : (cfcontract selected074).map realization074.numbering =
    darts074 := by
  unfold cfcontract
  erw [← listMask_map, enumeration074]
  decide +kernel
theorem contractTrace074 (et : List Color) :
    (cfmap selected074).map.CcRingTrace (cfcontract selected074)
      (cfring selected074).reverse et ↔
      ∃ k : faces074.ContractAssignment darts074,
        et = trace (boundary074.reverse.map k.val) := by
  rw [realization074.ccRingTrace, contract074, cfring, List.reverse_reverse,
    realization074.ring, cpring074, faces074.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid074 : (cfmap selected074).map.ValidContract
    (cfring selected074) (cfcontract selected074) := by
  have hs : (contractCtree selected074).isSome = true := by decide +kernel
  cases hc : contractCtree selected074 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected113 : Config := { cf113 with contract := [25] }
def program113 : List Step := [
  .join, .rotate 8, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 8, .fork, .rotate 5, .join, .rotate 1,
  .fork, .rotate 4, .join, .rotate 6, .fork, .rotate 3,
  .join, .rotate 5, .join, .rotate 5, .fork, .rotate 3,
  .fork, .fork, .fork]
theorem reference113 : evaluate program113 = cfmap selected113 := evaluate_eq _
def table113 : Data 76 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z"
  nodes :=
    "\u0015\u001f\u0011&\u0013 \u001b3\u0017\u001c\u0019\u0010\u001a[\u001d\u0012" ++
    "%)!4#9\u0014:'\"/C+0-\u0016.Q1\u0018$=5D7>(J;6*I?NA,8MERG@<VKFBUO2HYSPLZWTX" ++
    "\u001e"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010&\u0018/\u001a3\u0016\u001c\u001e\u0019\u0011[" ++
    "\"\u0015$) 4(\u0013!:,>.C*02-\u0017Q6#8=%D<'5J@9BI+NF7HM?RL;EVPA1UTGOYXKSZ" ++
    "\u001dW"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered113 : numbered program113 = table113.map := by
  apply table113.eq_of_tables
  decide +kernel
def vertex113 : Fin 76 → Fin 17 := lookup
  ("JAJKJIBCBOBAAOAKHIHLHGIKILDEDQDCCQCOGLGMGFLKLMEFEPEQFMFNFPMKMNQPQOPNPONKNOOK")
def representative113 : Fin 17 → Fin 76 := lookupBase 16
  ("\u0011\u0016\u0017*+9% \u0015\u0010\u0013#7G\u0019A-")
def graph113 : SimpleGraph (Fin 17) :=
  ConfigurationFaceGraph.graph table113.map vertex113
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph113.Adj := by unfold graph113; infer_instance
def faces113 : ConfigurationFaceGraph.Presentation table113.map graph113 where
  vertex := vertex113
  representative := representative113
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization113 : Realization (cfmap selected113) table113 0 :=
  reference113 ▸
    ({
      numbering := (index program113).symm
      map_eq := numbered113
      point_eq := by decide +kernel } : Realization (evaluate program113) table113 0)
def ring113 : List (Fin 76) := [5, 0, 11, 6, 31, 26, 46, 41, 21, 16]
def boundary113 : List (Fin 17) := [7, 6, 5, 4, 3, 2, 1, 0, 9, 8]
theorem cpring113 : table113.map.cpring 0 = ring113 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace113 (et : List Color) :
    (cfmap selected113).map.RingTrace (cfring selected113).reverse et ↔
      KempeBoundarySplit.GraphTrace graph113 boundary113.reverse et := by
  rw [cfring, List.reverse_reverse, realization113.forwardRingTrace,
    cpring113, faces113.ringTrace_iff]
  rfl
def darts113 : List (Fin 76) := [70]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration113 : (ctrenum selected113.prog).map realization113.numbering =
    numberedKernelEdges program113 :=
  Realization.map_numbering_of_heq (n := 76) (t := table113) (p := 0)
    {
      numbering := (index program113).symm
      map_eq := numbered113
      point_eq := by decide +kernel } reference113 (kernelEdges_heq program113)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract113 : (cfcontract selected113).map realization113.numbering =
    darts113 := by
  unfold cfcontract
  erw [← listMask_map, enumeration113]
  decide +kernel
theorem contractTrace113 (et : List Color) :
    (cfmap selected113).map.CcRingTrace (cfcontract selected113)
      (cfring selected113).reverse et ↔
      ∃ k : faces113.ContractAssignment darts113,
        et = trace (boundary113.reverse.map k.val) := by
  rw [realization113.ccRingTrace, contract113, cfring, List.reverse_reverse,
    realization113.ring, cpring113, faces113.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid113 : (cfmap selected113).map.ValidContract
    (cfring selected113) (cfcontract selected113) := by
  have hs : (contractCtree selected113).isSome = true := by decide +kernel
  cases hc : contractCtree selected113 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected118 : Config := { cf118 with contract := [8, 9, 23] }
def program118 : List Step := [
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 2, .join, .rotate 9, .fork, .rotate 7,
  .join, .rotate 1, .fork, .rotate 6, .join, .rotate 1,
  .fork, .rotate 4, .fork, .fork, .rotate 2, .join,
  .rotate 1, .fork, .rotate 1, .fork, .fork]
theorem reference118 : evaluate program118 = cfmap selected118 := evaluate_eq _
def table118 : Data 80 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^"
  nodes :=
    "\u0015\u001f\u0011L\u0013:\u001b+\u0017\u001c\u0019\u0010\u001aG\u001d\u0012" ++
    "%9!,#&\u0016/'D)\u0018$H-(5C163 4Y7\"?Q;@=0>UA2*KE\u001e._IF\u0014ZMRO<PVSBT" ++
    "]W8N^[X\\J"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010L\u0018&\u001a+\u0016\u001c\u001e\u0019\u0011G" ++
    "\"5$9 ,(%*/\u0017D.#'H2?4C0683!Y<\u0015>Q:@B=1UF)\u001dKJ-E_N\u0013PZ;RTOAVX" ++
    "S7]\\MW^I["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered118 : numbered program118 = table118.map := by
  apply table118.eq_of_tables
  decide +kernel
def vertex118 : Fin 80 → Fin 18 := lookup
  ("BCBPBADEDRDCCRCPGHGOGFEFEQERFOFQIJINIHHNHOKAKMKJJMJNRQRPQOQPAPALAMMLMNNLNOLP" ++
  "LOOP")
def representative118 : Fin 18 → Fin 80 := lookupBase 16
  ("\u0015\u0010\u0011\u0016\u0017% !01:O=3#\u0013)\u0019")
def graph118 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table118.map vertex118
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph118.Adj := by unfold graph118; infer_instance
def faces118 : ConfigurationFaceGraph.Presentation table118.map graph118 where
  vertex := vertex118
  representative := representative118
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization118 : Realization (cfmap selected118) table118 0 :=
  reference118 ▸
    ({
      numbering := (index program118).symm
      map_eq := numbered118
      point_eq := by decide +kernel } : Realization (evaluate program118) table118 0)
def ring118 : List (Fin 80) := [5, 0, 11, 6, 22, 21, 16, 37, 32, 47, 42]
def boundary118 : List (Fin 18) := [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cpring118 : table118.map.cpring 0 = ring118 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace118 (et : List Color) :
    (cfmap selected118).map.RingTrace (cfring selected118).reverse et ↔
      KempeBoundarySplit.GraphTrace graph118 boundary118.reverse et := by
  rw [cfring, List.reverse_reverse, realization118.forwardRingTrace,
    cpring118, faces118.ringTrace_iff]
  rfl
def darts118 : List (Fin 80) := [28, 41, 79]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration118 : (ctrenum selected118.prog).map realization118.numbering =
    numberedKernelEdges program118 :=
  Realization.map_numbering_of_heq (n := 80) (t := table118) (p := 0)
    {
      numbering := (index program118).symm
      map_eq := numbered118
      point_eq := by decide +kernel } reference118 (kernelEdges_heq program118)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract118 : (cfcontract selected118).map realization118.numbering =
    darts118 := by
  unfold cfcontract
  erw [← listMask_map, enumeration118]
  decide +kernel
theorem contractTrace118 (et : List Color) :
    (cfmap selected118).map.CcRingTrace (cfcontract selected118)
      (cfring selected118).reverse et ↔
      ∃ k : faces118.ContractAssignment darts118,
        et = trace (boundary118.reverse.map k.val) := by
  rw [realization118.ccRingTrace, contract118, cfring, List.reverse_reverse,
    realization118.ring, cpring118, faces118.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid118 : (cfmap selected118).map.ValidContract
    (cfring selected118) (cfcontract selected118) := by
  have hs : (contractCtree selected118).isSome = true := by decide +kernel
  cases hc : contractCtree selected118 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected119 : Config := { cf119 with contract := [26] }
def program119 : List Step := [
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 9, .fork, .rotate 4, .join, .rotate 2,
  .join, .rotate 8, .fork, .rotate 2, .fork, .rotate 4,
  .join, .rotate 6, .fork, .rotate 2, .join, .rotate 5,
  .fork, .rotate 3, .fork, .fork, .fork]
theorem reference119 : evaluate program119 = cfmap selected119 := evaluate_eq _
def table119 : Data 80 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^"
  nodes :=
    "\u0015\u001f\u0011&\u0013 \u001b=\u0017\u001c\u0019\u0010\u001a_\u001d\u0012" ++
    "%)!>#C\u0014D'\"/M+6-0591:3\u0016.R724U;\u0018$G?HA*(NE@BQIVK,FZOJ8YS<L]WTP^" ++
    "[X\\\u001e"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010&\u00185\u001a=\u0016\u001c\u001e\u0019\u0011_" ++
    "\"\u0015$) >(\u0013!D,C.M*62/490:8-1R<3\u0017U@#BG%HF'?NJALQ+VPEIZT7;YXKS]\\" ++
    "OW^\u001d["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered119 : numbered program119 = table119.map := by
  apply table119.eq_of_tables
  decide +kernel
def vertex119 : Fin 80 → Fin 18 := lookup
  ("KAKLKJBCBPBAAPALIJIMIHJLJMFGFQFEDEDRDCEQERCRCPHMHNHGMLMNGNGOGQNLNORQRPQOQPOL" ++
  "OPPL")
def representative119 : Fin 18 → Fin 80 := lookupBase 16
  ("\u0011\u0016\u00170/*+% \u0015\u0010\u0013#AK\u0019-3")
def graph119 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table119.map vertex119
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph119.Adj := by unfold graph119; infer_instance
def faces119 : ConfigurationFaceGraph.Presentation table119.map graph119 where
  vertex := vertex119
  representative := representative119
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization119 : Realization (cfmap selected119) table119 0 :=
  reference119 ▸
    ({
      numbering := (index program119).symm
      map_eq := numbered119
      point_eq := by decide +kernel } : Realization (evaluate program119) table119 0)
def ring119 : List (Fin 80) := [5, 0, 11, 6, 37, 32, 31, 26, 51, 21, 16]
def boundary119 : List (Fin 18) := [8, 7, 6, 5, 4, 3, 2, 1, 0, 10, 9]
theorem cpring119 : table119.map.cpring 0 = ring119 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace119 (et : List Color) :
    (cfmap selected119).map.RingTrace (cfring selected119).reverse et ↔
      KempeBoundarySplit.GraphTrace graph119 boundary119.reverse et := by
  rw [cfring, List.reverse_reverse, realization119.forwardRingTrace,
    cpring119, faces119.ringTrace_iff]
  rfl
def darts119 : List (Fin 80) := [74]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration119 : (ctrenum selected119.prog).map realization119.numbering =
    numberedKernelEdges program119 :=
  Realization.map_numbering_of_heq (n := 80) (t := table119) (p := 0)
    {
      numbering := (index program119).symm
      map_eq := numbered119
      point_eq := by decide +kernel } reference119 (kernelEdges_heq program119)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract119 : (cfcontract selected119).map realization119.numbering =
    darts119 := by
  unfold cfcontract
  erw [← listMask_map, enumeration119]
  decide +kernel
theorem contractTrace119 (et : List Color) :
    (cfmap selected119).map.CcRingTrace (cfcontract selected119)
      (cfring selected119).reverse et ↔
      ∃ k : faces119.ContractAssignment darts119,
        et = trace (boundary119.reverse.map k.val) := by
  rw [realization119.ccRingTrace, contract119, cfring, List.reverse_reverse,
    realization119.ring, cpring119, faces119.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid119 : (cfmap selected119).map.ValidContract
    (cfring selected119) (cfcontract selected119) := by
  have hs : (contractCtree selected119).isSome = true := by decide +kernel
  cases hc : contractCtree selected119 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected120 : Config := { cf120 with contract := [18, 19, 28] }
def program120 : List Step := [
  .join, .rotate 9, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 9, .fork, .rotate 6, .join, .rotate 5,
  .join, .rotate 1, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 2, .fork, .rotate 3, .fork, .rotate 1,
  .fork, .rotate 3, .fork, .fork, .fork]
theorem reference120 : evaluate program120 = cfmap selected120 := evaluate_eq _
def table120 : Data 80 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^"
  nodes :=
    "\u0015\u001f\u0011&\u0013 \u001bI\u0017\u001c\u0019\u0010\u001a_\u001d\u0012" ++
    "%)!0#5\u0014J'\"/E+F-\u0016$M163;4Q7<9A:V=B?*@RC,.UG\u0018(NK2LZO8DYSH>]WTP^" ++
    "[X\\\u001e"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010&\u0018/\u001aI\u0016\u001c\u001e\u0019\u0011_" ++
    "\"\u0015$) 0(\u0013!J,A.E*F2#4M%683:Q5<>9@V;BD?+RH-\u0017UL'1NPK7ZTCGYX=S]\\" ++
    "OW^\u001d["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered120 : numbered program120 = table120.map := by
  apply table120.eq_of_tables
  decide +kernel
def vertex120 : Fin 80 → Fin 18 := lookup
  ("KAKLKJBCBPBAAPALIJIMIHJLJMDEDRDCHMHNHGGNGOGFFOFQFEEQERCRCPMLMNNLNORQRPQOQPOL" ++
  "OPPL")
def representative120 : Fin 18 → Fin 80 := lookupBase 16
  ("\u0011\u0016\u0017*+;5% \u0015\u0010\u0013#39\u0019?-")
def graph120 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table120.map vertex120
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph120.Adj := by unfold graph120; infer_instance
def faces120 : ConfigurationFaceGraph.Presentation table120.map graph120 where
  vertex := vertex120
  representative := representative120
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization120 : Realization (cfmap selected120) table120 0 :=
  reference120 ▸
    ({
      numbering := (index program120).symm
      map_eq := numbered120
      point_eq := by decide +kernel } : Realization (evaluate program120) table120 0)
def ring120 : List (Fin 80) := [5, 0, 11, 6, 31, 26, 49, 43, 37, 21, 16]
def boundary120 : List (Fin 18) := [8, 7, 6, 5, 4, 3, 2, 1, 0, 10, 9]
theorem cpring120 : table120.map.cpring 0 = ring120 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace120 (et : List Color) :
    (cfmap selected120).map.RingTrace (cfring selected120).reverse et ↔
      KempeBoundarySplit.GraphTrace graph120 boundary120.reverse et := by
  rw [cfring, List.reverse_reverse, realization120.forwardRingTrace,
    cpring120, faces120.ringTrace_iff]
  rfl
def darts120 : List (Fin 80) := [44, 65, 77]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration120 : (ctrenum selected120.prog).map realization120.numbering =
    numberedKernelEdges program120 :=
  Realization.map_numbering_of_heq (n := 80) (t := table120) (p := 0)
    {
      numbering := (index program120).symm
      map_eq := numbered120
      point_eq := by decide +kernel } reference120 (kernelEdges_heq program120)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract120 : (cfcontract selected120).map realization120.numbering =
    darts120 := by
  unfold cfcontract
  erw [← listMask_map, enumeration120]
  decide +kernel
theorem contractTrace120 (et : List Color) :
    (cfmap selected120).map.CcRingTrace (cfcontract selected120)
      (cfring selected120).reverse et ↔
      ∃ k : faces120.ContractAssignment darts120,
        et = trace (boundary120.reverse.map k.val) := by
  rw [realization120.ccRingTrace, contract120, cfring, List.reverse_reverse,
    realization120.ring, cpring120, faces120.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid120 : (cfmap selected120).map.ValidContract
    (cfring selected120) (cfcontract selected120) := by
  have hs : (contractCtree selected120).isSome = true := by decide +kernel
  cases hc : contractCtree selected120 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected124 : Config := { cf124 with contract := [12, 13, 28] }
def program124 : List Step := [
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 3,
  .join, .rotate 9, .fork, .rotate 3, .join, .rotate 8,
  .fork, .rotate 4, .join, .rotate 6, .join, .rotate 1,
  .fork, .rotate 4, .fork, .rotate 5, .join, .rotate 5,
  .fork, .fork, .rotate 1, .fork, .rotate 2, .fork]
theorem reference124 : evaluate program124 = cfmap selected124 := evaluate_eq _
def table124 : Data 80 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^"
  nodes :=
    "\u0015M\u0011\u001c\u0013\u0016\u001b\u001f\u0017&\u0019 \u0014D\u001d\u0018" ++
    "%)!0#*\u001aG'\"/3+:-?$]1,9C5H7\u0010.R;@=4>NA6\u001eZE(8QIYK\u0012BUOJ<VSPT" ++
    "_WLF^[2\\X"
  faces :=
    "\u00129\u0014M\u0010\u001c\u0018\u0015\u001a\u001f\u0016&\u001e\u0013\u0017D" ++
    "\"\u001b$) 0(\u0019!G,%.3*:2#+]6?8C4H<->R/@B=5NF\u001d'ZJ7LQ\u0011YPAIUT;OVX" ++
    "SK_\\E1^W["
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered124 : numbered program124 = table124.map := by
  apply table124.eq_of_tables
  decide +kernel
def vertex124 : Fin 80 → Fin 18 := lookup
  ("BABPBCDCDRDECPCRFEFQFGEREQHGHOHIGQGOKJKMKAIOINIJJNJMRPRQAMALAPMNMLNONLLOLPQP" ++
  "QOOP")
def representative124 : Fin 18 → Fin 80 := lookupBase 16
  ("\u0011\u0010\u0015\u0016\u001b %*/54K7=-\u0013#\u0019")
def graph124 : SimpleGraph (Fin 18) :=
  ConfigurationFaceGraph.graph table124.map vertex124
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph124.Adj := by unfold graph124; infer_instance
def faces124 : ConfigurationFaceGraph.Presentation table124.map graph124 where
  vertex := vertex124
  representative := representative124
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization124 : Realization (cfmap selected124) table124 0 :=
  reference124 ▸
    ({
      numbering := (index program124).symm
      map_eq := numbered124
      point_eq := by decide +kernel } : Realization (evaluate program124) table124 0)
def ring124 : List (Fin 80) := [5, 0, 41, 36, 47, 31, 26, 21, 16, 11, 6]
def boundary124 : List (Fin 18) := [3, 4, 5, 6, 7, 8, 9, 10, 0, 1, 2]
theorem cpring124 : table124.map.cpring 0 = ring124 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace124 (et : List Color) :
    (cfmap selected124).map.RingTrace (cfring selected124).reverse et ↔
      KempeBoundarySplit.GraphTrace graph124 boundary124.reverse et := by
  rw [cfring, List.reverse_reverse, realization124.forwardRingTrace,
    cpring124, faces124.ringTrace_iff]
  rfl
def darts124 : List (Fin 80) := [42, 35, 79]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration124 : (ctrenum selected124.prog).map realization124.numbering =
    numberedKernelEdges program124 :=
  Realization.map_numbering_of_heq (n := 80) (t := table124) (p := 0)
    {
      numbering := (index program124).symm
      map_eq := numbered124
      point_eq := by decide +kernel } reference124 (kernelEdges_heq program124)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract124 : (cfcontract selected124).map realization124.numbering =
    darts124 := by
  unfold cfcontract
  erw [← listMask_map, enumeration124]
  decide +kernel
theorem contractTrace124 (et : List Color) :
    (cfmap selected124).map.CcRingTrace (cfcontract selected124)
      (cfring selected124).reverse et ↔
      ∃ k : faces124.ContractAssignment darts124,
        et = trace (boundary124.reverse.map k.val) := by
  rw [realization124.ccRingTrace, contract124, cfring, List.reverse_reverse,
    realization124.ring, cpring124, faces124.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid124 : (cfmap selected124).map.ValidContract
    (cfring selected124) (cfcontract selected124) := by
  have hs : (contractCtree selected124).isSome = true := by decide +kernel
  cases hc : contractCtree selected124 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected138 : Config := { cf138 with contract := [18, 19, 29] }
def program138 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 10, .fork, .rotate 5, .join, .rotate 7,
  .join, .rotate 1, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 8, .fork, .rotate 2, .fork, .rotate 3,
  .fork, .rotate 1, .fork, .rotate 3, .fork, .fork,
  .fork]
theorem reference138 : evaluate program138 = cfmap selected138 := evaluate_eq _
def table138 : Data 84 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cb"
  nodes :=
    "\u0015\u001f\u0011&\u0013 \u001bM\u0017\u001c\u0019\u0010\u001ac\u001d\u0012" ++
    "%)!0#5\u0014N'\"/?+F-@$Q163;4U7<9*:Z=,EIAJC\u0016.VGBDYK\u0018(RO2P^S8H]WL>a" ++
    "[XTb_\\`\u001e"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010&\u0018E\u001aM\u0016\u001c\u001e\u0019\u0011c" ++
    "\"\u0015$) 0(\u0013!N,;.?*F2#4Q%683:U5<>9+ZB/DI@JH-AVLC\u0017YP'1RTO7^XGK]\\" ++
    "=Wa`S[b\u001d_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered138 : numbered program138 = table138.map := by
  apply table138.eq_of_tables
  decide +kernel
def vertex138 : Fin 84 → Fin 19 := lookup
  ("LALMLKBCBQBAAQAMJKJNJIKMKNFGFRFEINIOIHHOHPHGGPGRDEDSDCERESCSCQNMNOOMOPSRSQRP" ++
  "RQPMPQQM")
def representative138 : Fin 19 → Fin 84 := lookupBase 16
  ("\u0011\u0016\u0017@/*+5% \u0015\u0010\u0013#39\u0019-C")
def graph138 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table138.map vertex138
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph138.Adj := by unfold graph138; infer_instance
def faces138 : ConfigurationFaceGraph.Presentation table138.map graph138 where
  vertex := vertex138
  representative := representative138
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization138 : Realization (cfmap selected138) table138 0 :=
  reference138 ▸
    ({
      numbering := (index program138).symm
      map_eq := numbered138
      point_eq := by decide +kernel } : Realization (evaluate program138) table138 0)
def ring138 : List (Fin 84) := [5, 0, 11, 6, 53, 48, 31, 26, 43, 37, 21, 16]
def boundary138 : List (Fin 19) := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 10]
theorem cpring138 : table138.map.cpring 0 = ring138 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace138 (et : List Color) :
    (cfmap selected138).map.RingTrace (cfring selected138).reverse et ↔
      KempeBoundarySplit.GraphTrace graph138 boundary138.reverse et := by
  rw [cfring, List.reverse_reverse, realization138.forwardRingTrace,
    cpring138, faces138.ringTrace_iff]
  rfl
def darts138 : List (Fin 84) := [44, 69, 81]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration138 : (ctrenum selected138.prog).map realization138.numbering =
    numberedKernelEdges program138 :=
  Realization.map_numbering_of_heq (n := 84) (t := table138) (p := 0)
    {
      numbering := (index program138).symm
      map_eq := numbered138
      point_eq := by decide +kernel } reference138 (kernelEdges_heq program138)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract138 : (cfcontract selected138).map realization138.numbering =
    darts138 := by
  unfold cfcontract
  erw [← listMask_map, enumeration138]
  decide +kernel
theorem contractTrace138 (et : List Color) :
    (cfmap selected138).map.CcRingTrace (cfcontract selected138)
      (cfring selected138).reverse et ↔
      ∃ k : faces138.ContractAssignment darts138,
        et = trace (boundary138.reverse.map k.val) := by
  rw [realization138.ccRingTrace, contract138, cfring, List.reverse_reverse,
    realization138.ring, cpring138, faces138.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid138 : (cfmap selected138).map.ValidContract
    (cfring selected138) (cfcontract selected138) := by
  have hs : (contractCtree selected138).isSome = true := by decide +kernel
  cases hc : contractCtree selected138 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected140 : Config := { cf140 with contract := [12, 13, 29] }
def program140 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 3,
  .join, .rotate 10, .fork, .rotate 3, .join, .rotate 9,
  .fork, .rotate 3, .join, .rotate 8, .fork, .rotate 3,
  .join, .rotate 7, .fork, .rotate 4, .fork, .rotate 5,
  .join, .rotate 5, .fork, .fork, .rotate 1, .fork,
  .rotate 2, .fork]
theorem reference140 : evaluate program140 = cfmap selected140 := evaluate_eq _
def table140 : Data 84 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cb"
  nodes :=
    "\u0015Q\u0011\u001c\u0013\u0016\u001b\u001f\u0017&\u0019 \u0014H\u001d\u0018" ++
    "%)!0#*\u001aK'\"/3+:-4$a1,9=5D7>.V;6CG?LA\u00108RE@\u001e^I(BUM]O\u0012FYSN<" ++
    "ZWTXc[PJb_2`\\"
  faces :=
    "\u0012C\u0014Q\u0010\u001c\u0018\u0015\u001a\u001f\u0016&\u001e\u0013\u0017H" ++
    "\"\u001b$) 0(\u0019!K,%.3*:2#+a6/8=4D<-5V@9BG>LF7?RJ\u001d'^NAPU\u0011]TEMYX" ++
    ";SZ\\WOc`I1b[_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered140 : numbered program140 = table140.map := by
  apply table140.eq_of_tables
  decide +kernel
def vertex140 : Fin 84 → Fin 19 := lookup
  ("BABQBCDCDSDECQCSFEFRFGESERHGHPHIGRGPJIJOJKIPIOLKLNLAKOKNSQSRANAMAQNONMOPOMMP" ++
  "MQRQRPPQ")
def representative140 : Fin 19 → Fin 84 := lookupBase 16
  ("\u0011\u0010\u0015\u0016\u001b %*/49>OA7-\u0013#\u0019")
def graph140 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table140.map vertex140
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph140.Adj := by unfold graph140; infer_instance
def faces140 : ConfigurationFaceGraph.Presentation table140.map graph140 where
  vertex := vertex140
  representative := representative140
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization140 : Realization (cfmap selected140) table140 0 :=
  reference140 ▸
    ({
      numbering := (index program140).symm
      map_eq := numbered140
      point_eq := by decide +kernel } : Realization (evaluate program140) table140 0)
def ring140 : List (Fin 84) := [5, 0, 51, 46, 41, 36, 31, 26, 21, 16, 11, 6]
def boundary140 : List (Fin 19) := [3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2]
theorem cpring140 : table140.map.cpring 0 = ring140 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace140 (et : List Color) :
    (cfmap selected140).map.RingTrace (cfring selected140).reverse et ↔
      KempeBoundarySplit.GraphTrace graph140 boundary140.reverse et := by
  rw [cfring, List.reverse_reverse, realization140.forwardRingTrace,
    cpring140, faces140.ringTrace_iff]
  rfl
def darts140 : List (Fin 84) := [42, 35, 83]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration140 : (ctrenum selected140.prog).map realization140.numbering =
    numberedKernelEdges program140 :=
  Realization.map_numbering_of_heq (n := 84) (t := table140) (p := 0)
    {
      numbering := (index program140).symm
      map_eq := numbered140
      point_eq := by decide +kernel } reference140 (kernelEdges_heq program140)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract140 : (cfcontract selected140).map realization140.numbering =
    darts140 := by
  unfold cfcontract
  erw [← listMask_map, enumeration140]
  decide +kernel
theorem contractTrace140 (et : List Color) :
    (cfmap selected140).map.CcRingTrace (cfcontract selected140)
      (cfring selected140).reverse et ↔
      ∃ k : faces140.ContractAssignment darts140,
        et = trace (boundary140.reverse.map k.val) := by
  rw [realization140.ccRingTrace, contract140, cfring, List.reverse_reverse,
    realization140.ring, cpring140, faces140.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid140 : (cfmap selected140).map.ValidContract
    (cfring selected140) (cfcontract selected140) := by
  have hs : (contractCtree selected140).isSome = true := by decide +kernel
  cases hc : contractCtree selected140 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected141 : Config := { cf141 with contract := [29] }
def program141 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 10, .fork, .rotate 3, .join, .rotate 9,
  .fork, .rotate 3, .join, .rotate 2, .join, .rotate 8,
  .fork, .rotate 2, .fork, .rotate 3, .fork, .rotate 4,
  .fork, .rotate 4, .join, .rotate 4, .fork, .rotate 2,
  .fork, .fork]
theorem reference141 : evaluate program141 = cfmap selected141 := evaluate_eq _
def table141 : Data 84 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cb"
  nodes :=
    "\u0015\u001f\u0011&\u0013 \u001bG\u0017\u001c\u0019\u0010\u001ac\u001d\u0012" ++
    "%)!0#*\u0014H'\"/3+P-4$K1,9U5@7:?C;D=\u00168LA<>OE\u0018(VI2B]MF.YQZS6J^WRTa" ++
    "[NXb_\\`\u001e"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010&\u0018?\u001aG\u0016\u001c\u001e\u0019\u0011c" ++
    "\"\u0015$) 0(\u0013!H,%.3*P2#+K6/8U4@<9>C:DB7;LF=\u0017OJ'1VNAE]R-TY5ZXIQ^\\" ++
    "SMa`W[b\u001d_"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered141 : numbered program141 = table141.map := by
  apply table141.eq_of_tables
  decide +kernel
def vertex141 : Fin 84 → Fin 19 := lookup
  ("BABQBCLKLMLAAMAQDCDSDECQCSFEFRFGESERHGHOHIJIJNJKIOINKNKMSQSRNONMGRGPGORQRPOP" ++
  "OMPQPMMQ")
def representative141 : Fin 19 → Fin 84 := lookupBase 16
  ("\u0011\u0010\u0015 %*/49:\u0017\u0016\u0019=7S\u0013-#")
def graph141 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table141.map vertex141
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph141.Adj := by unfold graph141; infer_instance
def faces141 : ConfigurationFaceGraph.Presentation table141.map graph141 where
  vertex := vertex141
  representative := representative141
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization141 : Realization (cfmap selected141) table141 0 :=
  reference141 ▸
    ({
      numbering := (index program141).symm
      map_eq := numbered141
      point_eq := by decide +kernel } : Realization (evaluate program141) table141 0)
def ring141 : List (Fin 84) := [5, 0, 11, 6, 47, 42, 41, 36, 31, 26, 21, 16]
def boundary141 : List (Fin 19) := [3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2]
theorem cpring141 : table141.map.cpring 0 = ring141 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace141 (et : List Color) :
    (cfmap selected141).map.RingTrace (cfring selected141).reverse et ↔
      KempeBoundarySplit.GraphTrace graph141 boundary141.reverse et := by
  rw [cfring, List.reverse_reverse, realization141.forwardRingTrace,
    cpring141, faces141.ringTrace_iff]
  rfl
def darts141 : List (Fin 84) := [81]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration141 : (ctrenum selected141.prog).map realization141.numbering =
    numberedKernelEdges program141 :=
  Realization.map_numbering_of_heq (n := 84) (t := table141) (p := 0)
    {
      numbering := (index program141).symm
      map_eq := numbered141
      point_eq := by decide +kernel } reference141 (kernelEdges_heq program141)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract141 : (cfcontract selected141).map realization141.numbering =
    darts141 := by
  unfold cfcontract
  erw [← listMask_map, enumeration141]
  decide +kernel
theorem contractTrace141 (et : List Color) :
    (cfmap selected141).map.CcRingTrace (cfcontract selected141)
      (cfring selected141).reverse et ↔
      ∃ k : faces141.ContractAssignment darts141,
        et = trace (boundary141.reverse.map k.val) := by
  rw [realization141.ccRingTrace, contract141, cfring, List.reverse_reverse,
    realization141.ring, cpring141, faces141.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid141 : (cfmap selected141).map.ValidContract
    (cfring selected141) (cfcontract selected141) := by
  have hs : (contractCtree selected141).isSome = true := by decide +kernel
  cases hc : contractCtree selected141 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.R017DegreeInputs
