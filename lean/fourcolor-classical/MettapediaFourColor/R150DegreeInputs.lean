import MettapediaFourColor.ConfigurationContract
import MettapediaFourColor.ExecutableContract
import MettapediaFourColor.BoundaryTriangleContractRepair
import FourColor.Configurations

/-!
# Native prescribed-degree family on the R150 embedded core

The flat tables retain one ASCII byte per entry. Every complete
permutation table is checked against its native reference
construction. The selected contraction comes from the retained upper
member; it may differ from the lower member's published reducer. No new
colouring table or independent lower-member repair is supplied here.

The reference mathematics is due to Robertson, Sanders, Seymour and
Thomas, Gonthier and Werner, and Chris Emery.
-/

namespace FourColor.R150DegreeInputs

open ExecutableConfiguration ConfigurationTable

set_option maxRecDepth 32768


def selected589 : Config := { cf589 with contract := [16, 17, 31] }
def program589 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 11, .fork, .rotate 3, .join, .rotate 10,
  .fork, .rotate 3, .join, .rotate 9, .fork, .rotate 3,
  .join, .rotate 1, .join, .rotate 1, .fork, .rotate 3,
  .fork, .rotate 3, .join, .rotate 1, .fork, .rotate 4,
  .fork, .rotate 1, .fork, .rotate 1, .fork, .rotate 2,
  .fork]
theorem reference589 : evaluate program589 = cfmap selected589 := evaluate_eq _
def table589 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u0015\u001f\u0011&\u0013 \u001bM\u0017\u001c\u0019\u0010\u001ak\u001d\u0012" ++
    "%)!0#*\u0014N'\"/3+:-4$Q1,9=5R7>._;6CW?DAIB[EJG\u0016HhK\u0018(\\O28cSXU@VgY" ++
    "FP`]<^daTbmeZLli\u001ejf"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010&\u0018I\u001aM\u0016\u001c\u001e\u0019\u0011k" ++
    "\"\u0015$) 0(\u0013!N,%.3*:2#+Q6/8=4R<-5_@9BW>DFAH[CJLG\u0017hP'1\\T7Vc?XZUE" ++
    "g^O;`b]SdfaYmjK\u001dlei"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered589 : numbered program589 = table589.map := by
  apply table589.eq_of_tables
  decide +kernel
def vertex589 : Fin 94 → Fin 21 := lookup
  ("MAMNMLBCBTBAATANKLKOKJLNLOIJIPIHJOJPGHGQGFHPHQEFEUEDDUDSDCCSCTONOPFQFRFUURUS" ++
  "PNPQQNQRRNRSTSTNNS")
def representative589 : Fin 21 → Fin 94 := lookupBase 16
  ("\u0011\u0016\u0017C>94/*% \u0015\u0010\u0013#-7UG\u0019A")
def graph589 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table589.map vertex589
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph589.Adj := by unfold graph589; infer_instance
def faces589 : ConfigurationFaceGraph.Presentation table589.map graph589 where
  vertex := vertex589
  representative := representative589
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 9) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization589 : Realization (cfmap selected589) table589 0 :=
  reference589 ▸
    ({
      numbering := (index program589).symm
      map_eq := numbered589
      point_eq := by decide +kernel } : Realization (evaluate program589) table589 0)
def ring589 : List (Fin 94) := [5, 0, 11, 6, 57, 51, 46, 41, 36, 31, 26, 21, 16]
def boundary589 : List (Fin 21) := [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 12, 11]
theorem cpring589 : table589.map.cpring 0 = ring589 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace589 (et : List Color) :
    (cfmap selected589).map.RingTrace (cfring selected589).reverse et ↔
      KempeBoundarySplit.GraphTrace graph589 boundary589.reverse et := by
  rw [cfring, List.reverse_reverse, realization589.forwardRingTrace,
    cpring589, faces589.ringTrace_iff]
  rfl
def darts589 : List (Fin 94) := [66, 45, 80]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration589 : (ctrenum selected589.prog).map realization589.numbering =
    numberedKernelEdges program589 :=
  Realization.map_numbering_of_heq (n := 94) (t := table589) (p := 0)
    {
      numbering := (index program589).symm
      map_eq := numbered589
      point_eq := by decide +kernel } reference589 (kernelEdges_heq program589)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract589 : (cfcontract selected589).map realization589.numbering =
    darts589 := by
  unfold cfcontract
  erw [← listMask_map, enumeration589]
  decide +kernel
theorem contractTrace589 (et : List Color) :
    (cfmap selected589).map.CcRingTrace (cfcontract selected589)
      (cfring selected589).reverse et ↔
      ∃ k : faces589.ContractAssignment darts589,
        et = trace (boundary589.reverse.map k.val) := by
  rw [realization589.ccRingTrace, contract589, cfring, List.reverse_reverse,
    realization589.ring, cpring589, faces589.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid589 : (cfmap selected589).map.ValidContract
    (cfring selected589) (cfcontract selected589) := by
  have hs : (contractCtree selected589).isSome = true := by decide +kernel
  cases hc : contractCtree selected589 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected599 : Config := { cf599 with contract := [30] }
def program599 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 10, .fork, .rotate 5, .join, .rotate 2,
  .join, .rotate 9, .fork, .rotate 2, .fork, .rotate 4,
  .join, .rotate 7, .fork, .rotate 2, .join, .rotate 6,
  .fork, .rotate 2, .join, .rotate 5, .fork, .rotate 2,
  .fork, .fork, .rotate 2, .fork]
theorem reference599 : evaluate program599 = cfmap selected599 := evaluate_eq _
def table599 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015\u001f\u0011&\u0013 \u001b=\u0017\u001c\u0019\u0010\u001ag\u001d\u0012" ++
    "%)!>#C\u0014D'\"/W+6-0591:3\u0016._724d;\u0018$G?HAM(NE@BQIRK*FXOJL[S\\U,P`Y" ++
    "TVc]8Zia^<he\u001efb"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010&\u00185\u001a=\u0016\u001c\u001e\u0019\u0011g" ++
    "\"\u0015$) >(\u0013!D,M.W*62/490:8-1_<3\u0017d@#BG%HF'?NJALQCRPEIXTKV[+\\ZOS" ++
    "`^U7cbY]if;\u001dhae"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered599 : numbered program599 = table599.map := by
  apply table599.eq_of_tables
  decide +kernel
def vertex599 : Fin 90 → Fin 20 := lookup
  ("LALMLKBCBSBAASAMJKJNJIKMKNFGFTFEDEDRDCETERCRCSINIOIHNMNOHOHPHGOMOPGPGQGTPMPQ" ++
  "TQTRQMQRSRSMMR")
def representative599 : Fin 20 → Fin 90 := lookupBase 16
  ("\u0011\u0016\u00170/*+C% \u0015\u0010\u0013#AKU3\u0019-")
def graph599 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table599.map vertex599
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph599.Adj := by unfold graph599; infer_instance
def faces599 : ConfigurationFaceGraph.Presentation table599.map graph599 where
  vertex := vertex599
  representative := representative599
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 9) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization599 : Realization (cfmap selected599) table599 0 :=
  reference599 ▸
    ({
      numbering := (index program599).symm
      map_eq := numbered599
      point_eq := by decide +kernel } : Realization (evaluate program599) table599 0)
def ring599 : List (Fin 90) := [5, 0, 11, 6, 37, 32, 31, 26, 61, 51, 21, 16]
def boundary599 : List (Fin 20) := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 10]
theorem cpring599 : table599.map.cpring 0 = ring599 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace599 (et : List Color) :
    (cfmap selected599).map.RingTrace (cfring selected599).reverse et ↔
      KempeBoundarySplit.GraphTrace graph599 boundary599.reverse et := by
  rw [cfring, List.reverse_reverse, realization599.forwardRingTrace,
    cpring599, faces599.ringTrace_iff]
  rfl
def darts599 : List (Fin 90) := [80]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration599 : (ctrenum selected599.prog).map realization599.numbering =
    numberedKernelEdges program599 :=
  Realization.map_numbering_of_heq (n := 90) (t := table599) (p := 0)
    {
      numbering := (index program599).symm
      map_eq := numbered599
      point_eq := by decide +kernel } reference599 (kernelEdges_heq program599)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract599 : (cfcontract selected599).map realization599.numbering =
    darts599 := by
  unfold cfcontract
  erw [← listMask_map, enumeration599]
  decide +kernel
theorem contractTrace599 (et : List Color) :
    (cfmap selected599).map.CcRingTrace (cfcontract selected599)
      (cfring selected599).reverse et ↔
      ∃ k : faces599.ContractAssignment darts599,
        et = trace (boundary599.reverse.map k.val) := by
  rw [realization599.ccRingTrace, contract599, cfring, List.reverse_reverse,
    realization599.ring, cpring599, faces599.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid599 : (cfmap selected599).map.ValidContract
    (cfring selected599) (cfcontract selected599) := by
  have hs : (contractCtree selected599).isSome = true := by decide +kernel
  cases hc : contractCtree selected599 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected604 : Config := { cf604 with contract := [31] }
def program604 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 11, .fork, .rotate 3, .join, .rotate 10,
  .fork, .rotate 4, .join, .rotate 2, .join, .rotate 9,
  .fork, .rotate 2, .fork, .rotate 3, .fork, .rotate 2,
  .join, .rotate 6, .fork, .rotate 2, .join, .rotate 5,
  .fork, .rotate 2, .fork, .fork, .rotate 2, .fork]
theorem reference604 : evaluate program604 = cfmap selected604 := evaluate_eq _
def table604 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u0015\u001f\u0011&\u0013 \u001bG\u0017\u001c\u0019\u0010\u001ak\u001d\u0012" ++
    "%)!0#*\u0014H'\"/3+L-Q$K1,9[5@7:?C;D=\u00168cA<>hE\u0018(RI2.UMVO4J\\SNP_W`Y" ++
    "6Td]XZgaB^mebFli\u001ejf"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010&\u0018?\u001aG\u0016\u001c\u001e\u0019\u0011k" ++
    "\"\u0015$) 0(\u0013!H,%.3*L2#+K6Q8[4@<9>C:DB7;cF=\u0017hJ'1RN-PU/VTIM\\XOZ_5" ++
    "`^SWdbYAgf]amjE\u001dlei"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered604 : numbered program604 = table604.map := by
  apply table604.eq_of_tables
  decide +kernel
def vertex604 : Fin 94 → Fin 21 := lookup
  ("MAMNMLBCBTBAATANKLKOKJLNLOIJIPIHJOJPFGFUFEDEDSDCEUESCSCTONOPHPHQHGPNPQGQGRGU" ++
  "QNQRURUSRNRSTSTNNS")
def representative604 : Fin 21 → Fin 94 := lookupBase 16
  ("\u0011\u0016\u0017:945/*% \u0015\u0010\u0013#-OY=\u00197")
def graph604 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table604.map vertex604
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph604.Adj := by unfold graph604; infer_instance
def faces604 : ConfigurationFaceGraph.Presentation table604.map graph604 where
  vertex := vertex604
  representative := representative604
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 9) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization604 : Realization (cfmap selected604) table604 0 :=
  reference604 ▸
    ({
      numbering := (index program604).symm
      map_eq := numbered604
      point_eq := by decide +kernel } : Realization (evaluate program604) table604 0)
def ring604 : List (Fin 94) := [5, 0, 11, 6, 47, 42, 41, 36, 65, 31, 26, 21, 16]
def boundary604 : List (Fin 21) := [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 12, 11]
theorem cpring604 : table604.map.cpring 0 = ring604 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace604 (et : List Color) :
    (cfmap selected604).map.RingTrace (cfring selected604).reverse et ↔
      KempeBoundarySplit.GraphTrace graph604 boundary604.reverse et := by
  rw [cfring, List.reverse_reverse, realization604.forwardRingTrace,
    cpring604, faces604.ringTrace_iff]
  rfl
def darts604 : List (Fin 94) := [84]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration604 : (ctrenum selected604.prog).map realization604.numbering =
    numberedKernelEdges program604 :=
  Realization.map_numbering_of_heq (n := 94) (t := table604) (p := 0)
    {
      numbering := (index program604).symm
      map_eq := numbered604
      point_eq := by decide +kernel } reference604 (kernelEdges_heq program604)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract604 : (cfcontract selected604).map realization604.numbering =
    darts604 := by
  unfold cfcontract
  erw [← listMask_map, enumeration604]
  decide +kernel
theorem contractTrace604 (et : List Color) :
    (cfmap selected604).map.CcRingTrace (cfcontract selected604)
      (cfring selected604).reverse et ↔
      ∃ k : faces604.ContractAssignment darts604,
        et = trace (boundary604.reverse.map k.val) := by
  rw [realization604.ccRingTrace, contract604, cfring, List.reverse_reverse,
    realization604.ring, cpring604, faces604.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid604 : (cfmap selected604).map.ValidContract
    (cfring selected604) (cfcontract selected604) := by
  have hs : (contractCtree selected604).isSome = true := by decide +kernel
  cases hc : contractCtree selected604 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected613 : Config := { cf613 with contract := [16, 17, 32] }
def program613 : List Step := [
  .join, .rotate 12, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 12, .fork, .rotate 3, .join, .rotate 11,
  .fork, .rotate 3, .join, .rotate 10, .fork, .rotate 3,
  .join, .rotate 2, .join, .rotate 9, .fork, .rotate 2,
  .fork, .rotate 3, .fork, .rotate 3, .join, .rotate 1,
  .fork, .rotate 4, .fork, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 2, .fork]
theorem reference613 : evaluate program613 = cfmap selected613 := evaluate_eq _
def table613 : Data 98 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjmlonqp"
  nodes :=
    "\u0015\u001f\u0011&\u0013 \u001bQ\u0017\u001c\u0019\u0010\u001ao\u001d\u0012" ++
    "%)!0#*\u0014R'\"/3+:-4$U1,9=5V7>.c;6C[?JADIMENG\u0016B_KFHlO\u0018(`S28gW\\Y" ++
    "@Zk]LTda<bheXfqi^Ppm\u001enj"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010&\u0018I\u001aQ\u0016\u001c\u001e\u0019\u0011o" ++
    "\"\u0015$) 0(\u0013!R,%.3*:2#+U6/8=4V<-5c@9B[>JFCHMDNLAE_PG\u0017lT'1`X7Zg?" ++
    "\\^YKkbS;dfaWhje]qnO\u001dpim"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered613 : numbered program613 = table613.map := by
  apply table613.eq_of_tables
  decide +kernel
def vertex613 : Fin 98 → Fin 22 := lookup
  ("NANONMBCBUBAAUAOLMLPLKMOMPJKJQJIKPKQHIHRHGIQIRFGFVFEDEDTDCEVETCTCUPOPQGRGSGV" ++
  "VSVTQOQRRORSSOSTUTUOOT")
def representative613 : Fin 22 → Fin 98 := lookupBase 16
  ("\u0011\u0016\u0017DC>94/*% \u0015\u0010\u0013#-7YG\u0019A")
def graph613 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table613.map vertex613
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph613.Adj := by unfold graph613; infer_instance
def faces613 : ConfigurationFaceGraph.Presentation table613.map graph613 where
  vertex := vertex613
  representative := representative613
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 9) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization613 : Realization (cfmap selected613) table613 0 :=
  reference613 ▸
    ({
      numbering := (index program613).symm
      map_eq := numbered613
      point_eq := by decide +kernel } : Realization (evaluate program613) table613 0)
def ring613 : List (Fin 98) := [5, 0, 11, 6, 57, 52, 51, 46, 41, 36, 31, 26, 21, 16]
def boundary613 : List (Fin 22) := [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 13, 12]
theorem cpring613 : table613.map.cpring 0 = ring613 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace613 (et : List Color) :
    (cfmap selected613).map.RingTrace (cfring selected613).reverse et ↔
      KempeBoundarySplit.GraphTrace graph613 boundary613.reverse et := by
  rw [cfring, List.reverse_reverse, realization613.forwardRingTrace,
    cpring613, faces613.ringTrace_iff]
  rfl
def darts613 : List (Fin 98) := [70, 45, 84]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration613 : (ctrenum selected613.prog).map realization613.numbering =
    numberedKernelEdges program613 :=
  Realization.map_numbering_of_heq (n := 98) (t := table613) (p := 0)
    {
      numbering := (index program613).symm
      map_eq := numbered613
      point_eq := by decide +kernel } reference613 (kernelEdges_heq program613)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract613 : (cfcontract selected613).map realization613.numbering =
    darts613 := by
  unfold cfcontract
  erw [← listMask_map, enumeration613]
  decide +kernel
theorem contractTrace613 (et : List Color) :
    (cfmap selected613).map.CcRingTrace (cfcontract selected613)
      (cfring selected613).reverse et ↔
      ∃ k : faces613.ContractAssignment darts613,
        et = trace (boundary613.reverse.map k.val) := by
  rw [realization613.ccRingTrace, contract613, cfring, List.reverse_reverse,
    realization613.ring, cpring613, faces613.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid613 : (cfmap selected613).map.ValidContract
    (cfring selected613) (cfcontract selected613) := by
  have hs : (contractCtree selected613).isSome = true := by decide +kernel
  cases hc : contractCtree selected613 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.R150DegreeInputs
