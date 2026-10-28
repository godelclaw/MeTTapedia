import MettapediaFourColor.ConfigurationContract
import MettapediaFourColor.ExecutableContract
import MettapediaFourColor.BoundaryTriangleContractRepair
import FourColor.Configurations

/-!
# Native prescribed-degree family on the R184 embedded core

The flat tables retain one ASCII byte per entry. Every complete
permutation table is checked against its native reference
construction. The selected contraction comes from the retained upper
member; it may differ from the lower member's published reducer. No new
colouring table or independent lower-member repair is supplied here.

The reference mathematics is due to Robertson, Sanders, Seymour and
Thomas, Gonthier and Werner, and Chris Emery.
-/

namespace FourColor.R184DegreeInputs

open ExecutableConfiguration ConfigurationTable

set_option maxRecDepth 32768


def selected243 : Config := { cf243 with contract := [29] }
def program243 : List Step := [
  .join, .rotate 3, .join, .rotate 11, .join, .rotate 11,
  .fork, .rotate 7, .join, .rotate 3, .join, .rotate 10,
  .join, .rotate 10, .fork, .rotate 7, .join, .rotate 2,
  .join, .rotate 9, .fork, .rotate 8, .fork, .rotate 6,
  .fork, .fork, .rotate 2, .fork, .rotate 3, .fork,
  .fork, .rotate 2, .fork]
theorem reference243 : evaluate program243 = cfmap selected243 := evaluate_eq _
def table243 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u00151\u0011\"\u0013\u001c\u001b!\u0017L\u0019<\u0016%\u001dX\u001f\u0018" ++
    "\u0014S#\u001e+G'8)2\u00107-P/\u0012,;3T5.*_94AO=H?B&KC\\E(@`ID\u001a[M>0WQ$" ++
    "6dUR gYNFc]:Jia^VheZfb"
  faces :=
    "\u0012,\u00141\u0010\"\u0018\u001c\u001a!\u0016L\u001e\u0015 %\u0017X$\u0013" ++
    "\u001dS(B*G&8.207\u0011P4+6;-T:)3_>\u001b@O<HDAFK'\\J?C`N\u0019=[R/#WV5QdZ" ++
    "\u001fMg^E9cbI]ifUYhae"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered243 : numbered program243 = table243.map := by
  apply table243.eq_of_tables
  decide +kernel
def vertex243 : Fin 90 → Fin 20 := lookup
  ("KJKNKLBABRBCALAMARLNLMGFGTGHJIJOJNIHIPIOHTHPDCDQDEFEFSFTEQESCRCQNONMOPOMRMRQ" ++
  "TSTPSQSPMPMQQP")
def representative243 : Fin 20 → Fin 90 := lookupBase 16
  ("\u0017\u0016\u001b<A'&+-\u0011\u0010\u0015\u001f\u0013/5?\u0019E)")
def graph243 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table243.map vertex243
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph243.Adj := by unfold graph243; infer_instance
def faces243 : ConfigurationFaceGraph.Presentation table243.map graph243 where
  vertex := vertex243
  representative := representative243
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization243 : Realization (cfmap selected243) table243 0 :=
  reference243 ▸
    ({
      numbering := (index program243).symm
      map_eq := numbered243
      point_eq := by decide +kernel } : Realization (evaluate program243) table243 0)
def ring243 : List (Fin 90) := [5, 0, 28, 34, 27, 22, 50, 49, 44, 11, 6, 12]
def boundary243 : List (Fin 20) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
theorem cpring243 : table243.map.cpring 0 = ring243 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace243 (et : List Color) :
    (cfmap selected243).map.RingTrace (cfring selected243).reverse et ↔
      KempeBoundarySplit.GraphTrace graph243 boundary243.reverse et := by
  rw [cfring, List.reverse_reverse, realization243.forwardRingTrace,
    cpring243, faces243.ringTrace_iff]
  rfl
def darts243 : List (Fin 90) := [84]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration243 : (ctrenum selected243.prog).map realization243.numbering =
    numberedKernelEdges program243 :=
  Realization.map_numbering_of_heq (n := 90) (t := table243) (p := 0)
    {
      numbering := (index program243).symm
      map_eq := numbered243
      point_eq := by decide +kernel } reference243 (kernelEdges_heq program243)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract243 : (cfcontract selected243).map realization243.numbering =
    darts243 := by
  unfold cfcontract
  erw [← listMask_map, enumeration243]
  decide +kernel
theorem contractTrace243 (et : List Color) :
    (cfmap selected243).map.CcRingTrace (cfcontract selected243)
      (cfring selected243).reverse et ↔
      ∃ k : faces243.ContractAssignment darts243,
        et = trace (boundary243.reverse.map k.val) := by
  rw [realization243.ccRingTrace, contract243, cfring, List.reverse_reverse,
    realization243.ring, cpring243, faces243.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid243 : (cfmap selected243).map.ValidContract
    (cfring selected243) (cfcontract selected243) := by
  have hs : (contractCtree selected243).isSome = true := by decide +kernel
  cases hc : contractCtree selected243 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected253 : Config := { cf253 with contract := [33] }
def program253 : List Step := [
  .join, .rotate 3, .join, .rotate 12, .join, .rotate 12,
  .fork, .rotate 9, .join, .rotate 2, .join, .rotate 11,
  .fork, .rotate 9, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 2, .join, .rotate 9, .fork, .rotate 8,
  .fork, .rotate 6, .fork, .fork, .rotate 5, .fork,
  .rotate 4, .fork, .fork, .fork]
theorem reference253 : evaluate program253 = cfmap selected253 := evaluate_eq _
def table253 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u00151\u0011\"\u0013\u001c\u001b!\u0017P\u0019@\u0016%\u001dd\u001f\u0018" ++
    "\u0014W#\u001e+?'2),\u00105-T/\u0012*X3.;K7<9&:_=(ESALCF6OG\\I8DcMH\u001a`QB" ++
    "0[U$4hYVJm]>RgaN kebZlifj^"
  faces :=
    "\u0012,\u00141\u0010\"\u0018\u001c\u001a!\u0016P\u001e\u0015 %\u0017d$\u0013" ++
    "\u001dW(;*?&2.+05\u0011T4)-X8F:K6<>9'_B\u001bDS@LHEJO7\\NCGcR\u0019A`V/#[Z3U" ++
    "h^I=mbQMgf\u001fakjYel]i"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered253 : numbered program253 = table253.map := by
  apply table253.eq_of_tables
  decide +kernel
def vertex253 : Fin 94 → Fin 21 := lookup
  ("GFGUGHJIJPJKIHIQIPHUHQDCDRDEFEFTFUERETBABSBCCSCRLKLOLMAMANASMOMNKPKOUTUQTRTQ" ++
  "SNSROPONPQPNQRQNNR")
def representative253 : Fin 21 → Fin 94 := lookupBase 16
  ("76'&+\u0011\u0010\u0015\u0017\u0016\u001b@EIC\u0019\u001f)9/\u0013")
def graph253 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table253.map vertex253
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph253.Adj := by unfold graph253; infer_instance
def faces253 : ConfigurationFaceGraph.Presentation table253.map graph253 where
  vertex := vertex253
  representative := representative253
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization253 : Realization (cfmap selected253) table253 0 :=
  reference253 ▸
    ({
      numbering := (index program253).symm
      map_eq := numbered253
      point_eq := by decide +kernel } : Realization (evaluate program253) table253 0)
def ring253 : List (Fin 94) := [5, 0, 28, 27, 22, 43, 38, 54, 53, 48, 11, 6, 12]
def boundary253 : List (Fin 21) := [8, 9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7]
theorem cpring253 : table253.map.cpring 0 = ring253 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace253 (et : List Color) :
    (cfmap selected253).map.RingTrace (cfring selected253).reverse et ↔
      KempeBoundarySplit.GraphTrace graph253 boundary253.reverse et := by
  rw [cfring, List.reverse_reverse, realization253.forwardRingTrace,
    cpring253, faces253.ringTrace_iff]
  rfl
def darts253 : List (Fin 94) := [91]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration253 : (ctrenum selected253.prog).map realization253.numbering =
    numberedKernelEdges program253 :=
  Realization.map_numbering_of_heq (n := 94) (t := table253) (p := 0)
    {
      numbering := (index program253).symm
      map_eq := numbered253
      point_eq := by decide +kernel } reference253 (kernelEdges_heq program253)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract253 : (cfcontract selected253).map realization253.numbering =
    darts253 := by
  unfold cfcontract
  erw [← listMask_map, enumeration253]
  decide +kernel
theorem contractTrace253 (et : List Color) :
    (cfmap selected253).map.CcRingTrace (cfcontract selected253)
      (cfring selected253).reverse et ↔
      ∃ k : faces253.ContractAssignment darts253,
        et = trace (boundary253.reverse.map k.val) := by
  rw [realization253.ccRingTrace, contract253, cfring, List.reverse_reverse,
    realization253.ring, cpring253, faces253.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid253 : (cfmap selected253).map.ValidContract
    (cfring selected253) (cfcontract selected253) := by
  have hs : (contractCtree selected253).isSome = true := by decide +kernel
  cases hc : contractCtree selected253 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected422 : Config := { cf422 with contract := [31] }
def program422 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 3, .join, .rotate 10, .join, .rotate 10,
  .fork, .rotate 7, .join, .rotate 2, .join, .rotate 9,
  .fork, .rotate 7, .join, .rotate 1, .fork, .rotate 6,
  .fork, .fork, .rotate 3, .fork, .fork, .rotate 2,
  .fork, .rotate 1, .fork]
theorem reference422 : evaluate program422 = cfmap selected422 := evaluate_eq _
def table422 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015\u001f\u0011F\u0013K\u001b+\u0017\u001c\u0019\u0010\u001aS\u001d\u0012" ++
    "%A!2#,\u00161'P)\u0018&5-T/($c3.;O7B9< E=`?\":[C>\u0014\\GLI6JXM8*WQ\u001e0g" ++
    "URN_YDHi]Z@da4bheVf^"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010F\u0018&\u001a+\u0016\u001c\u001e\u0019\u0011S" ++
    "\"<$A 2(,*1\u0017P.%05'T4#-c8K:O6B>;@E!`D9=[H\u0013J\\\u0015LNI7XR)\u001dWV/" ++
    "QgZMC_^GYib?3dfaUh]e"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered422 : numbered program422 = table422.map := by
  apply table422.eq_of_tables
  decide +kernel
def vertex422 : Fin 90 → Fin 20 := lookup
  ("HGHPHIFEFTFGGTGPBABRBCEDESETDCDQDSCRCQKJKNKLALAMARLNLMIPIOIJJOJNTSTPSQSPNONM" ++
  "OPOMRMRQQMQPPM")
def representative422 : Fin 20 → Fin 90 := lookupBase 16
  ("! %'\u0017\u0016\u0011\u0010\u001576;?9I\u0013/#)\u0019")
def graph422 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table422.map vertex422
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph422.Adj := by unfold graph422; infer_instance
def faces422 : ConfigurationFaceGraph.Presentation table422.map graph422 where
  vertex := vertex422
  representative := representative422
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization422 : Realization (cfmap selected422) table422 0 :=
  reference422 ▸
    ({
      numbering := (index program422).symm
      map_eq := numbered422
      point_eq := by decide +kernel } : Realization (evaluate program422) table422 0)
def ring422 : List (Fin 90) := [5, 0, 11, 6, 22, 28, 21, 16, 44, 43, 38, 59]
def boundary422 : List (Fin 20) := [9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8]
theorem cpring422 : table422.map.cpring 0 = ring422 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace422 (et : List Color) :
    (cfmap selected422).map.RingTrace (cfring selected422).reverse et ↔
      KempeBoundarySplit.GraphTrace graph422 boundary422.reverse et := by
  rw [cfring, List.reverse_reverse, realization422.forwardRingTrace,
    cpring422, faces422.ringTrace_iff]
  rfl
def darts422 : List (Fin 90) := [89]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration422 : (ctrenum selected422.prog).map realization422.numbering =
    numberedKernelEdges program422 :=
  Realization.map_numbering_of_heq (n := 90) (t := table422) (p := 0)
    {
      numbering := (index program422).symm
      map_eq := numbered422
      point_eq := by decide +kernel } reference422 (kernelEdges_heq program422)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract422 : (cfcontract selected422).map realization422.numbering =
    darts422 := by
  unfold cfcontract
  erw [← listMask_map, enumeration422]
  decide +kernel
theorem contractTrace422 (et : List Color) :
    (cfmap selected422).map.CcRingTrace (cfcontract selected422)
      (cfring selected422).reverse et ↔
      ∃ k : faces422.ContractAssignment darts422,
        et = trace (boundary422.reverse.map k.val) := by
  rw [realization422.ccRingTrace, contract422, cfring, List.reverse_reverse,
    realization422.ring, cpring422, faces422.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid422 : (cfmap selected422).map.ValidContract
    (cfring selected422) (cfcontract selected422) := by
  have hs : (contractCtree selected422).isSome = true := by decide +kernel
  cases hc : contractCtree selected422 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected449 : Config := { cf449 with contract := [33] }
def program449 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 11, .fork, .rotate 5, .join, .rotate 8,
  .join, .rotate 1, .join, .rotate 1, .fork, .rotate 4,
  .join, .rotate 8, .join, .rotate 1, .fork, .rotate 2,
  .fork, .rotate 3, .fork, .rotate 1, .fork, .rotate 2,
  .fork, .rotate 2, .fork, .rotate 3, .fork, .rotate 2,
  .fork]
theorem reference449 : evaluate program449 = cfmap selected449 := evaluate_eq _
def table449 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u0015\u001f\u0011&\u0013 \u001bS\u0017\u001c\u0019\u0010\u001ak\u001d\u0012" ++
    "%)!0#5\u0014T'\"/?+F-K$W163;4[7<9*:\\=,EOAPC\u0016._GLI@J`MBDcQ\u0018(XU2VdY" ++
    "8>g]HNhaRZme^bli\u001ejf"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010&\u0018E\u001aS\u0016\u001c\u001e\u0019\u0011k" ++
    "\"\u0015$) 0(\u0013!T,;.?*F2#4W%683:[5<>9+\\BKDO@PH-J_/LNIA`RC\u0017cV'1XZU7" ++
    "d^=GgbMQhfY]mja\u001dlei"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered449 : numbered program449 = table449.map := by
  apply table449.eq_of_tables
  decide +kernel
def vertex449 : Fin 94 → Fin 21 := lookup
  ("HIHQHGJKJPJIIPIQFGFUFEGQGUBCBSBAEUETEDDTDRDCCRCSLMLOLKASANAMMNMOKOKPUQUTTQTR" ++
  "SRSNONOPRQRNPNPQQN")
def representative449 : Fin 21 → Fin 94 := lookupBase 16
  ("/*+5% \u0015\u0010\u0011\u0016\u0017@AIC\u0019\u00139-3#")
def graph449 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table449.map vertex449
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph449.Adj := by unfold graph449; infer_instance
def faces449 : ConfigurationFaceGraph.Presentation table449.map graph449 where
  vertex := vertex449
  representative := representative449
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization449 : Realization (cfmap selected449) table449 0 :=
  reference449 ▸
    ({
      numbering := (index program449).symm
      map_eq := numbered449
      point_eq := by decide +kernel } : Realization (evaluate program449) table449 0)
def ring449 : List (Fin 94) := [5, 0, 11, 6, 53, 48, 59, 31, 26, 43, 37, 21, 16]
def boundary449 : List (Fin 21) := [5, 4, 3, 2, 1, 0, 12, 11, 10, 9, 8, 7, 6]
theorem cpring449 : table449.map.cpring 0 = ring449 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace449 (et : List Color) :
    (cfmap selected449).map.RingTrace (cfring selected449).reverse et ↔
      KempeBoundarySplit.GraphTrace graph449 boundary449.reverse et := by
  rw [cfring, List.reverse_reverse, realization449.forwardRingTrace,
    cpring449, faces449.ringTrace_iff]
  rfl
def darts449 : List (Fin 94) := [93]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration449 : (ctrenum selected449.prog).map realization449.numbering =
    numberedKernelEdges program449 :=
  Realization.map_numbering_of_heq (n := 94) (t := table449) (p := 0)
    {
      numbering := (index program449).symm
      map_eq := numbered449
      point_eq := by decide +kernel } reference449 (kernelEdges_heq program449)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract449 : (cfcontract selected449).map realization449.numbering =
    darts449 := by
  unfold cfcontract
  erw [← listMask_map, enumeration449]
  decide +kernel
theorem contractTrace449 (et : List Color) :
    (cfmap selected449).map.CcRingTrace (cfcontract selected449)
      (cfring selected449).reverse et ↔
      ∃ k : faces449.ContractAssignment darts449,
        et = trace (boundary449.reverse.map k.val) := by
  rw [realization449.ccRingTrace, contract449, cfring, List.reverse_reverse,
    realization449.ring, cpring449, faces449.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid449 : (cfmap selected449).map.ValidContract
    (cfring selected449) (cfcontract selected449) := by
  have hs : (contractCtree selected449).isSome = true := by decide +kernel
  cases hc : contractCtree selected449 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.R184DegreeInputs
