import MettapediaFourColor.ConfigurationContract
import MettapediaFourColor.ExecutableContract
import MettapediaFourColor.BoundaryTriangleContractRepair
import FourColor.Configurations

/-!
# Native prescribed-degree family on the R209 embedded core

The flat tables retain one ASCII byte per entry. Every complete
permutation table is checked against its native reference
construction. The selected contraction comes from the retained upper
member; it may differ from the lower member's published reducer. No new
colouring table or independent lower-member repair is supplied here.

The reference mathematics is due to Robertson, Sanders, Seymour and
Thomas, Gonthier and Werner, and Chris Emery.
-/

namespace FourColor.R209DegreeInputs

open ExecutableConfiguration ConfigurationTable

set_option maxRecDepth 32768


def selected472 : Config := { cf472 with contract := [8, 32, 36] }
def program472 : List Step := [
  .join, .rotate 2, .join, .rotate 12, .fork, .rotate 5,
  .join, .rotate 9, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 3, .join, .rotate 10, .fork, .rotate 2,
  .join, .rotate 1, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 6, .fork, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 3, .fork, .fork, .rotate 1, .fork,
  .rotate 1, .fork]
theorem reference472 : evaluate program472 = cfmap selected472 := evaluate_eq _
def table472 : Data 100 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsr"
  nodes :=
    "\u0015U\u0011\u001c\u0013\u0016\u001b\u001f\u0017&\u0019+\u0014b\u001d\u0018" ++
    "%5!<#6\u001ae',)1*m-2/ 0q3\";?7@9E$V=8:YAFCKD]GLIQJaMRO\u0010PfS\u0012>ZWBX^" ++
    "[H\\s_N\u001eic(Tjgdhnk.lro4p`"
  faces :=
    "\u0012Q\u0014U\u0010\u001c\u0018\u0015\u001a\u001f\u0016&\u001e\u0013\u0017b" ++
    "\"1$5 <(\u0019*e\u001b,.)0m+24/!q8%:?6@>#7VB9DY;FHCJ]ELNIPaKRTO\u0011fX=AZ\\" ++
    "WG^`[Msd\u001d'ihScjlg-npk3r_o"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered472 : numbered program472 = table472.map := by
  apply table472.eq_of_tables
  decide +kernel
def vertex472 : Fin 100 → Fin 22 := lookup
  ("LMLOLKJKJTJIKOKTFGFRFEITIPIHHPHQHGGQGRDEDVDCEREVCVCUCBBUBSBAASANAMMNMOVRVUUR" ++
  "USSRSNTOTPONOPPNPQQNQRRN")
def representative472 : Fin 22 → Fin 100 := lookupBase 16
  ("KE;6% !+\u001b\u0016\u0015\u0010\u0011O\u0013)/#I\u0019C9")
def graph472 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table472.map vertex472
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph472.Adj := by unfold graph472; infer_instance
def faces472 : ConfigurationFaceGraph.Presentation table472.map graph472 where
  vertex := vertex472
  representative := representative472
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization472 : Realization (cfmap selected472) table472 0 :=
  reference472 ▸
    ({
      numbering := (index program472).symm
      map_eq := numbered472
      point_eq := by decide +kernel } : Realization (evaluate program472) table472 0)
def ring472 : List (Fin 100) := [5, 0, 65, 59, 53, 43, 38, 21, 16, 33, 27, 11, 6]
def boundary472 : List (Fin 22) := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 12, 11, 10]
theorem cpring472 : table472.map.cpring 0 = ring472 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace472 (et : List Color) :
    (cfmap selected472).map.RingTrace (cfring selected472).reverse et ↔
      KempeBoundarySplit.GraphTrace graph472 boundary472.reverse et := by
  rw [cfring, List.reverse_reverse, realization472.forwardRingTrace,
    cpring472, faces472.ringTrace_iff]
  rfl
def darts472 : List (Fin 100) := [44, 78, 94]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration472 : (ctrenum selected472.prog).map realization472.numbering =
    numberedKernelEdges program472 :=
  Realization.map_numbering_of_heq (n := 100) (t := table472) (p := 0)
    {
      numbering := (index program472).symm
      map_eq := numbered472
      point_eq := by decide +kernel } reference472 (kernelEdges_heq program472)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract472 : (cfcontract selected472).map realization472.numbering =
    darts472 := by
  unfold cfcontract
  erw [← listMask_map, enumeration472]
  decide +kernel
theorem contractTrace472 (et : List Color) :
    (cfmap selected472).map.CcRingTrace (cfcontract selected472)
      (cfring selected472).reverse et ↔
      ∃ k : faces472.ContractAssignment darts472,
        et = trace (boundary472.reverse.map k.val) := by
  rw [realization472.ccRingTrace, contract472, cfring, List.reverse_reverse,
    realization472.ring, cpring472, faces472.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid472 : (cfmap selected472).map.ValidContract
    (cfring selected472) (cfcontract selected472) := by
  have hs : (contractCtree selected472).isSome = true := by decide +kernel
  cases hc : contractCtree selected472 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected526 : Config := { cf526 with contract := [9, 33, 36] }
def program526 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 5, .join, .rotate 1,
  .join, .rotate 1, .join, .rotate 2, .join, .rotate 9,
  .fork, .rotate 6, .fork, .rotate 1, .fork, .fork,
  .fork, .rotate 4, .fork, .fork, .fork]
theorem reference526 : evaluate program526 = cfmap selected526 := evaluate_eq _
def table526 : Data 100 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsr"
  nodes :=
    "\u0015\u001f\u0011:\u0013?\u001b+\u0017\u001c\u0019\u0010\u001aV\u001d\u0012" ++
    "%9!,#&\u0016/'^)\u0018$b-(5Q163 4i7\"\u0014Y;@=E>]AFCKDnGRIL0UMfO2JjSN\u001e" ++
    "ZW<Xa[B*e_\\.sc`Pmg8TqkhHrolpd"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010:\u0018&\u001a+\u0016\u001c\u001e\u0019\u0011V" ++
    "\"5$9 ,(%*/\u0017^.#'b2L4Q0683!i<\u0013>Y\u0015@B=D]?FHCJnERNKPU1fTIMjX" ++
    "\u001d;Z\\WAa`)[ed-_shO7mlSgqpGkrco"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered526 : numbered program526 = table526.map := by
  apply table526.eq_of_tables
  decide +kernel
def vertex526 : Fin 100 → Fin 22 := lookup
  ("KJKTKLIHIPIJJPJTFEFRFGHGHQHPGRGQDCDVDEEVERLTLOLMMOMNMAANASABCBCUCVBSBUTPTOOP" ++
  "ONPQPNQRQNVUVRUSURSNSRRN")
def representative526 : Fin 22 → Fin 100 := lookupBase 16
  ("EK10! %\u0017\u0016\u0011\u0010\u0015?C=\u0019)#I\u0013O3")
def graph526 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table526.map vertex526
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph526.Adj := by unfold graph526; infer_instance
def faces526 : ConfigurationFaceGraph.Presentation table526.map graph526 where
  vertex := vertex526
  representative := representative526
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization526 : Realization (cfmap selected526) table526 0 :=
  reference526 ▸
    ({
      numbering := (index program526).symm
      map_eq := numbered526
      point_eq := by decide +kernel } : Realization (evaluate program526) table526 0)
def ring526 : List (Fin 100) := [5, 0, 11, 6, 22, 21, 16, 37, 32, 60, 59, 53, 47]
def boundary526 : List (Fin 22) := [12, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
theorem cpring526 : table526.map.cpring 0 = ring526 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace526 (et : List Color) :
    (cfmap selected526).map.RingTrace (cfring selected526).reverse et ↔
      KempeBoundarySplit.GraphTrace graph526 boundary526.reverse et := by
  rw [cfring, List.reverse_reverse, realization526.forwardRingTrace,
    cpring526, faces526.ringTrace_iff]
  rfl
def darts526 : List (Fin 100) := [41, 85, 97]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration526 : (ctrenum selected526.prog).map realization526.numbering =
    numberedKernelEdges program526 :=
  Realization.map_numbering_of_heq (n := 100) (t := table526) (p := 0)
    {
      numbering := (index program526).symm
      map_eq := numbered526
      point_eq := by decide +kernel } reference526 (kernelEdges_heq program526)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract526 : (cfcontract selected526).map realization526.numbering =
    darts526 := by
  unfold cfcontract
  erw [← listMask_map, enumeration526]
  decide +kernel
theorem contractTrace526 (et : List Color) :
    (cfmap selected526).map.CcRingTrace (cfcontract selected526)
      (cfring selected526).reverse et ↔
      ∃ k : faces526.ContractAssignment darts526,
        et = trace (boundary526.reverse.map k.val) := by
  rw [realization526.ccRingTrace, contract526, cfring, List.reverse_reverse,
    realization526.ring, cpring526, faces526.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid526 : (cfmap selected526).map.ValidContract
    (cfring selected526) (cfcontract selected526) := by
  have hs : (contractCtree selected526).isSome = true := by decide +kernel
  cases hc : contractCtree selected526 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected533 : Config := { cf533 with contract := [12, 33, 37] }
def program533 : List Step := [
  .join, .rotate 2, .join, .rotate 13, .fork, .rotate 3,
  .join, .rotate 12, .fork, .rotate 4, .join, .rotate 10,
  .join, .rotate 1, .fork, .rotate 3, .join, .rotate 10,
  .fork, .rotate 2, .join, .rotate 1, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 6, .fork, .rotate 1,
  .fork, .rotate 1, .fork, .rotate 3, .fork, .fork,
  .rotate 1, .fork, .rotate 1, .fork]
theorem reference533 : evaluate program533 = cfmap selected533 := evaluate_eq _
def table533 : Data 104 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwv"
  nodes :=
    "\u0015Y\u0011\u001c\u0013\u0016\u001b\u001f\u0017&\u0019 \u0014f\u001d\u0018" ++
    "%)!0#5\u001ai'\"/9+@-:$q163*4u7,?C;D=I.ZA<>]EJGOHaKPMUNeQVS\u0010TjW\u0012B^" ++
    "[F\\b_L`wcR\u001emg(Xnkhlro2pvs8td"
  faces :=
    "\u0012U\u0014Y\u0010\u001c\u0018\u0015\u001a\u001f\u0016&\u001e\u0013\u0017f" ++
    "\"\u001b$) 0(\u0019!i,5.9*@2#4q%683+u</>C:DB-;ZF=H]?JLGNaIPRMTeOVXS\u0011j\\" ++
    "AE^`[Kbd_Qwh\u001d'mlWgnpk1rto7vcs"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered533 : numbered program533 = table533.map := by
  apply table533.eq_of_tables
  decide +kernel
def vertex533 : Fin 104 → Fin 23 := lookup
  ("MNMPMLKLKUKJLPLUIJIQIHJUJQFGFSFEHQHRHGGRGSDEDWDCESEWCWCVCBBVBTBAATAOANNONPWS" ++
  "WVVSVTTSTOUPUQPOPQQOQRRORSSO")
def representative533 : Fin 23 → Fin 104 := lookupBase 16
  ("OI?:/*+% \u001b\u0016\u0015\u0010\u0011S\u0013#3-M\u0019G=")
def graph533 : SimpleGraph (Fin 23) :=
  ConfigurationFaceGraph.graph table533.map vertex533
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph533.Adj := by unfold graph533; infer_instance
def faces533 : ConfigurationFaceGraph.Presentation table533.map graph533 where
  vertex := vertex533
  representative := representative533
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization533 : Realization (cfmap selected533) table533 0 :=
  reference533 ▸
    ({
      numbering := (index program533).symm
      map_eq := numbered533
      point_eq := by decide +kernel } : Realization (evaluate program533) table533 0)
def ring533 : List (Fin 104) := [5, 0, 69, 63, 57, 47, 42, 31, 26, 37, 21, 16, 11, 6]
def boundary533 : List (Fin 23) := [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 13, 12, 11]
theorem cpring533 : table533.map.cpring 0 = ring533 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace533 (et : List Color) :
    (cfmap selected533).map.RingTrace (cfring selected533).reverse et ↔
      KempeBoundarySplit.GraphTrace graph533 boundary533.reverse et := by
  rw [cfring, List.reverse_reverse, realization533.forwardRingTrace,
    cpring533, faces533.ringTrace_iff]
  rfl
def darts533 : List (Fin 104) := [48, 82, 98]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration533 : (ctrenum selected533.prog).map realization533.numbering =
    numberedKernelEdges program533 :=
  Realization.map_numbering_of_heq (n := 104) (t := table533) (p := 0)
    {
      numbering := (index program533).symm
      map_eq := numbered533
      point_eq := by decide +kernel } reference533 (kernelEdges_heq program533)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract533 : (cfcontract selected533).map realization533.numbering =
    darts533 := by
  unfold cfcontract
  erw [← listMask_map, enumeration533]
  decide +kernel
theorem contractTrace533 (et : List Color) :
    (cfmap selected533).map.CcRingTrace (cfcontract selected533)
      (cfring selected533).reverse et ↔
      ∃ k : faces533.ContractAssignment darts533,
        et = trace (boundary533.reverse.map k.val) := by
  rw [realization533.ccRingTrace, contract533, cfring, List.reverse_reverse,
    realization533.ring, cpring533, faces533.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid533 : (cfmap selected533).map.ValidContract
    (cfring selected533) (cfcontract selected533) := by
  have hs : (contractCtree selected533).isSome = true := by decide +kernel
  cases hc : contractCtree selected533 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.R209DegreeInputs
