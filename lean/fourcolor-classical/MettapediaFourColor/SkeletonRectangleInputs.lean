import MettapediaFourColor.ConfigurationContract
import MettapediaFourColor.ExecutableContract
import MettapediaFourColor.BoundaryTriangleContractRepair
import FourColor.Configurations

/-!
# Four native members of one prescribed-degree rectangle

The complete construction programs, cyclic permutations, face naming,
ordered rings and one common interior contract are checked against the
reference. The three smaller members use an alternative contraction,
so their original reducibility certificates are not used here.

The reference mathematics is due to Robertson, Sanders, Seymour and
Thomas, Gonthier and Werner, and Chris Emery.
-/

namespace FourColor.SkeletonRectangleInputs

open ExecutableConfiguration ConfigurationTable

set_option maxRecDepth 32768


def selected405 : Config := { cf405 with contract := [29] }
def program405 : List Step := [
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 4, .join, .rotate 8,
  .fork, .rotate 5, .join, .rotate 1, .fork, .rotate 6,
  .join, .rotate 1, .fork, .rotate 4, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 3, .fork, .rotate 1,
  .fork, .rotate 1, .fork]
theorem reference405 : evaluate program405 = cfmap selected405 := evaluate_eq _
def table405 : Data 86 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrut"
  nodes := "%9!,#&+/'@):$u-(5I163 4M7\"?C;X=]*hA<0SEJG2HWK8Dc" ++
    "OTQFRgUL>kY^[N\\o_daPbseVBliZjpm`ntqfr."
  faces := "\"5$9 ,(%*/&@.#'u2D4I0683!M<+>C:XB);hFNHS1JLG7WP]" ++
    "RcETVQKgZ=\\k?^`[boOdfaUsjAYlni_prmet-q"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered405 : numbered program405 = table405.map := by
  apply table405.eq_of_tables
  decide +kernel
def vertex405 : Fin 86 → Fin 19 := lookup ("KJKLKABABQBCALAQIHIMIJJMJLDCDSDECQCSHGHNHMMNMLGF" ++
    "GOGNNONLESEREFFRFPFOOPOLSQSRRQRPPQPLLQ")
def representative405 : Fin 19 → Fin 86 := lookupBase 32 "%&+:?OE10! #3GQa)[="
def graph405 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table405.map vertex405
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph405.Adj := by unfold graph405; infer_instance
def faces405 : ConfigurationFaceGraph.Presentation table405.map graph405 where
  vertex := vertex405
  representative := representative405
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization405 : Realization (cfmap selected405) table405 0 :=
  reference405 ▸
    ({
      numbering := (index program405).symm
      map_eq := numbered405
      point_eq := by decide +kernel } : Realization (evaluate program405) table405 0)
def ring405 : List (Fin 86) := [5, 0, 21, 16, 36, 46, 61, 31, 26, 11, 6]
def boundary405 : List (Fin 19) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]
theorem cpring405 : table405.map.cpring 0 = ring405 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace405 (et : List Color) :
    (cfmap selected405).map.RingTrace (cfring selected405).reverse et ↔
      KempeBoundarySplit.GraphTrace graph405 boundary405.reverse et := by
  rw [cfring, List.reverse_reverse, realization405.forwardRingTrace,
    cpring405, faces405.ringTrace_iff]
  rfl
def darts405 : List (Fin 86) := [83]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration405 : (ctrenum selected405.prog).map realization405.numbering =
    numberedKernelEdges program405 :=
  Realization.map_numbering_of_heq (n := 86) (t := table405) (p := 0)
    {
      numbering := (index program405).symm
      map_eq := numbered405
      point_eq := by decide +kernel } reference405 (kernelEdges_heq program405)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract405 : (cfcontract selected405).map realization405.numbering =
    darts405 := by
  unfold cfcontract
  erw [← listMask_map, enumeration405]
  decide +kernel
theorem contractTrace405 (et : List Color) :
    (cfmap selected405).map.CcRingTrace (cfcontract selected405)
      (cfring selected405).reverse et ↔
      ∃ k : faces405.ContractAssignment darts405,
        et = trace (boundary405.reverse.map k.val) := by
  rw [realization405.ccRingTrace, contract405, cfring, List.reverse_reverse,
    realization405.ring, cpring405, faces405.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid405 : (cfmap selected405).map.ValidContract
    (cfring selected405) (cfcontract selected405) := by
  have hs : (contractCtree selected405).isSome = true := by decide +kernel
  cases hc : contractCtree selected405 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected415 : Config := { cf415 with contract := [30] }
def program415 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 6, .join, .rotate 8,
  .join, .rotate 1, .fork, .rotate 8, .fork, .rotate 5,
  .join, .rotate 1, .fork, .rotate 6, .join, .rotate 1,
  .fork, .rotate 5, .join, .rotate 1, .fork, .rotate 3,
  .fork, .rotate 1, .fork, .rotate 1, .fork]
theorem reference415 : evaluate program415 = cfmap selected415 := evaluate_eq _
def table415 : Data 90 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwvyx"
  nodes := "%9!,#&+/'J)@$y-(5S163 4W7\"?I;b=XEMAFC:DoG<*lKB0]" ++
    "OTQ2RaU8NgY^[P\\k_V>scheZfwi`LpmHntqdrxujv."
  faces := "\"5$9 ,(%*/&J.#'y2N4S0683!W<E>I:bB+DM@FHC;oL)AlPX" ++
    "R]1TVQ7aZ?\\gO^`[Ukd=fsYhje_wnKGprmctvqix-u"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered415 : numbered program415 = table415.map := by
  apply table415.eq_of_tables
  decide +kernel
def vertex415 : Fin 90 → Fin 20 := lookup ("LKLMLABABRBCAMARJIJNJKKNKMFEFSFGDCDTDEETESCRCTIH" ++
    "IOINNONMHGHPHOOPOMGSGQGPPQPMTRTSSRSQQRQMMR")
def representative415 : Fin 20 → Fin 90 := lookupBase 32 "%&+@;:?O10! #3Q[e)=C"
def graph415 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table415.map vertex415
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph415.Adj := by unfold graph415; infer_instance
def faces415 : ConfigurationFaceGraph.Presentation table415.map graph415 where
  vertex := vertex415
  representative := representative415
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization415 : Realization (cfmap selected415) table415 0 :=
  reference415 ▸
    ({
      numbering := (index program415).symm
      map_eq := numbered415
      point_eq := by decide +kernel } : Realization (evaluate program415) table415 0)
def ring415 : List (Fin 90) := [5, 0, 21, 16, 46, 56, 31, 26, 37, 32, 11, 6]
def boundary415 : List (Fin 20) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]
theorem cpring415 : table415.map.cpring 0 = ring415 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace415 (et : List Color) :
    (cfmap selected415).map.RingTrace (cfring selected415).reverse et ↔
      KempeBoundarySplit.GraphTrace graph415 boundary415.reverse et := by
  rw [cfring, List.reverse_reverse, realization415.forwardRingTrace,
    cpring415, faces415.ringTrace_iff]
  rfl
def darts415 : List (Fin 90) := [87]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration415 : (ctrenum selected415.prog).map realization415.numbering =
    numberedKernelEdges program415 :=
  Realization.map_numbering_of_heq (n := 90) (t := table415) (p := 0)
    {
      numbering := (index program415).symm
      map_eq := numbered415
      point_eq := by decide +kernel } reference415 (kernelEdges_heq program415)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract415 : (cfcontract selected415).map realization415.numbering =
    darts415 := by
  unfold cfcontract
  erw [← listMask_map, enumeration415]
  decide +kernel
theorem contractTrace415 (et : List Color) :
    (cfmap selected415).map.CcRingTrace (cfcontract selected415)
      (cfring selected415).reverse et ↔
      ∃ k : faces415.ContractAssignment darts415,
        et = trace (boundary415.reverse.map k.val) := by
  rw [realization415.ccRingTrace, contract415, cfring, List.reverse_reverse,
    realization415.ring, cpring415, faces415.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid415 : (cfmap selected415).map.ValidContract
    (cfring selected415) (cfcontract selected415) := by
  have hs : (contractCtree selected415).isSome = true := by decide +kernel
  cases hc : contractCtree selected415 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected421 : Config := { cf421 with contract := [32] }
def program421 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 2,
  .join, .rotate 9, .fork, .rotate 6, .join, .rotate 8,
  .fork, .rotate 6, .fork, .fork, .rotate 4, .join,
  .rotate 5, .fork, .rotate 2, .join, .rotate 4, .fork,
  .rotate 2, .fork, .fork]
theorem reference421 : evaluate program421 = cfmap selected421 := evaluate_eq _
def table421 : Data 90 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwvyx"
  nodes := "%9!,#&+/'P)J$y-(5E163 4W7\"?k;F=@0IATC2>XGBOSK\\Ma" ++
    "*bQLD[U8HsYVNe]f_:Rlc^`ogpi<dtmhjwqZnxurv."
  faces := "\"5$9 ,(%*/&P.#'y2@4E0683!W<a>k:FB?DI1TH=AXL+NSJ\\" ++
    "R)KbVC7[ZGUs^M`eOfdQ]lh_jo;pncgtriYwvmqx-u"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered421 : numbered program421 = table421.map := by
  apply table421.eq_of_tables
  decide +kernel
def vertex421 : Fin 90 → Fin 20 := lookup ("LKLMLABABRBCAMARJIJNJKKNKMGFGPGHIHIOINHPHODCDTDE" ++
    "CRCTNONMOPOMETESEFTRTSFSFQFPSRSQPQPMQRQMMR")
def representative421 : Fin 20 → Fin 90 := lookupBase 32 "%&+JO;:?10! #3C=i)_M"
def graph421 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table421.map vertex421
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph421.Adj := by unfold graph421; infer_instance
def faces421 : ConfigurationFaceGraph.Presentation table421.map graph421 where
  vertex := vertex421
  representative := representative421
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization421 : Realization (cfmap selected421) table421 0 :=
  reference421 ▸
    ({
      numbering := (index program421).symm
      map_eq := numbered421
      point_eq := by decide +kernel } : Realization (evaluate program421) table421 0)
def ring421 : List (Fin 90) := [5, 0, 21, 16, 32, 31, 26, 65, 47, 42, 11, 6]
def boundary421 : List (Fin 20) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]
theorem cpring421 : table421.map.cpring 0 = ring421 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace421 (et : List Color) :
    (cfmap selected421).map.RingTrace (cfring selected421).reverse et ↔
      KempeBoundarySplit.GraphTrace graph421 boundary421.reverse et := by
  rw [cfring, List.reverse_reverse, realization421.forwardRingTrace,
    cpring421, faces421.ringTrace_iff]
  rfl
def darts421 : List (Fin 90) := [87]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration421 : (ctrenum selected421.prog).map realization421.numbering =
    numberedKernelEdges program421 :=
  Realization.map_numbering_of_heq (n := 90) (t := table421) (p := 0)
    {
      numbering := (index program421).symm
      map_eq := numbered421
      point_eq := by decide +kernel } reference421 (kernelEdges_heq program421)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract421 : (cfcontract selected421).map realization421.numbering =
    darts421 := by
  unfold cfcontract
  erw [← listMask_map, enumeration421]
  decide +kernel
theorem contractTrace421 (et : List Color) :
    (cfmap selected421).map.CcRingTrace (cfcontract selected421)
      (cfring selected421).reverse et ↔
      ∃ k : faces421.ContractAssignment darts421,
        et = trace (boundary421.reverse.map k.val) := by
  rw [realization421.ccRingTrace, contract421, cfring, List.reverse_reverse,
    realization421.ring, cpring421, faces421.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid421 : (cfmap selected421).map.ValidContract
    (cfring selected421) (cfcontract selected421) := by
  have hs : (contractCtree selected421).isSome = true := by decide +kernel
  cases hc : contractCtree selected421 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected448 : Config := { cf448 with contract := [32] }
def program448 : List Step := [
  .join, .rotate 2, .join, .rotate 12, .fork, .rotate 10,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 2,
  .join, .rotate 10, .fork, .rotate 8, .join, .rotate 8,
  .join, .rotate 1, .fork, .rotate 8, .fork, .rotate 6,
  .fork, .fork, .rotate 3, .fork, .rotate 2, .join,
  .rotate 1, .fork, .rotate 3, .fork, .rotate 1, .fork]
theorem reference448 : evaluate program448 = cfmap selected448 := evaluate_eq _
def table448 : Data 94 where
  base := 32
  edges := "! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLON" ++
    "QPSRUTWVYX[Z]\\_^a`cbedgfihkjmlonqpsrutwvyx{z}|"
  nodes := "%9!,#&+/'Z)P$}-(5E163 4a7\"?o;F=@0IA^C2>bGBOYKjM:" ++
    "U]QVSJTiWL*f[RDe_8Hsc`\\tgXNwkpm<n{qdhxulv|yrz."
  faces := "\"5$9 ,(%*/&Z.#'}2@4E0683!a<O>o:FB?DI1^H=AbLUNYJj" ++
    "R+T]PVXSKi\\)Qf`C7edG_sh[WtlMnw;prmc{vgkxzuq|-y"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered448 : numbered program448 = table448.map := by
  apply table448.eq_of_tables
  decide +kernel
def vertex448 : Fin 94 → Fin 21 := lookup ("MLMNMABABSBCANASKJKOKLLOLNHGHQHIJIJPJOIQIPFEFTFG" ++
    "DCDUDEEUETCSCUOPONPQPNUSUTGTGRGQQRQNTSTRRSRNNS")
def representative448 : Fin 21 → Fin 94 := lookupBase 32 "%&+PKJ;:?10! #3C=m)MS"
def graph448 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table448.map vertex448
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph448.Adj := by unfold graph448; infer_instance
def faces448 : ConfigurationFaceGraph.Presentation table448.map graph448 where
  vertex := vertex448
  representative := representative448
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization448 : Realization (cfmap selected448) table448 0 :=
  reference448 ▸
    ({
      numbering := (index program448).symm
      map_eq := numbered448
      point_eq := by decide +kernel } : Realization (evaluate program448) table448 0)
def ring448 : List (Fin 94) := [5, 0, 21, 16, 32, 31, 26, 47, 42, 53, 48, 11, 6]
def boundary448 : List (Fin 21) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0]
theorem cpring448 : table448.map.cpring 0 = ring448 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace448 (et : List Color) :
    (cfmap selected448).map.RingTrace (cfring selected448).reverse et ↔
      KempeBoundarySplit.GraphTrace graph448 boundary448.reverse et := by
  rw [cfring, List.reverse_reverse, realization448.forwardRingTrace,
    cpring448, faces448.ringTrace_iff]
  rfl
def darts448 : List (Fin 94) := [91]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration448 : (ctrenum selected448.prog).map realization448.numbering =
    numberedKernelEdges program448 :=
  Realization.map_numbering_of_heq (n := 94) (t := table448) (p := 0)
    {
      numbering := (index program448).symm
      map_eq := numbered448
      point_eq := by decide +kernel } reference448 (kernelEdges_heq program448)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract448 : (cfcontract selected448).map realization448.numbering =
    darts448 := by
  unfold cfcontract
  erw [← listMask_map, enumeration448]
  decide +kernel
theorem contractTrace448 (et : List Color) :
    (cfmap selected448).map.CcRingTrace (cfcontract selected448)
      (cfring selected448).reverse et ↔
      ∃ k : faces448.ContractAssignment darts448,
        et = trace (boundary448.reverse.map k.val) := by
  rw [realization448.ccRingTrace, contract448, cfring, List.reverse_reverse,
    realization448.ring, cpring448, faces448.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid448 : (cfmap selected448).map.ValidContract
    (cfring selected448) (cfcontract selected448) := by
  have hs : (contractCtree selected448).isSome = true := by decide +kernel
  cases hc : contractCtree selected448 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.SkeletonRectangleInputs
