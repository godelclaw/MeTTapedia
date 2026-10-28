import MettapediaFourColor.ConfigurationContract
import MettapediaFourColor.ExecutableContract
import MettapediaFourColor.BoundaryTriangleContractRepair
import FourColor.Configurations

/-!
# Native degree family for the R153 interior skeleton

The flat tables retain one ASCII byte per entry. Every complete
permutation table is checked against its native reference
construction. The selected contraction comes from the retained upper
member; it may differ from the lower member's published reducer. No new
colouring table or independent lower-member repair is supplied here.

The reference mathematics is due to Robertson, Sanders, Seymour and
Thomas, Gonthier and Werner, and Chris Emery.
-/

namespace FourColor.SkeletonFourthInputs

open ExecutableConfiguration ConfigurationTable

set_option maxRecDepth 32768


def selected153 : Config := { cf153 with contract := [32] }
def program153 : List Step := [
  .join, .rotate 3, .join, .rotate 11, .join, .rotate 11,
  .fork, .rotate 9, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 6, .join, .rotate 8,
  .fork, .rotate 6, .fork, .rotate 4, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 4, .fork, .fork,
  .rotate 1, .fork, .rotate 1, .fork]
theorem reference153 : evaluate program153 = cfmap selected153 := evaluate_eq _
def table153 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015/\u0011\"\u0013\u001c\u001b!\u0017@\u0019:\u0016%\u001d\\\u001f\u0018" ++
    "\u0014G#\u001e+9',)\u0010*D-\u00125S163&4W7(?C;H=M\u001aXA<.iE$>[INK0LcOTQ2R" ++
    "gU8B_YJ `]Z^daPbheVfF"
  faces :=
    "\u0012+\u0014/\u0010\"\u0018\u001c\u001a!\u0016@\u001e\u0015 %\u0017\\$" ++
    "\u0013\u001dG(5*9&,.)\u0011D2M4S0683'W<\u001b>C:HB\u0019;XF-#iJ=L[?NPKRc1TVQ" ++
    "7gZAI_^\u001fY`b]OdfaUhEe"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered153 : numbered program153 = table153.map := by
  apply table153.eq_of_tables
  decide +kernel
def vertex153 : Fin 90 → Fin 20 := lookup
  ("KJKNKLBABRBCALAMARLNLMIHIOIJJOJNGFGSGHHSHODCDTDECRCTNONMETEQEFFQFPFSSPSOTRTQ" ++
  "RMRQQMQPPMPOOM")
def representative153 : Fin 20 → Fin 90 := lookupBase 16
  ("\u0017\u0016\u001b:?10'&\u0011\u0010\u0015\u001f\u0013)QK\u00193=")
def graph153 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table153.map vertex153
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph153.Adj := by unfold graph153; infer_instance
def faces153 : ConfigurationFaceGraph.Presentation table153.map graph153 where
  vertex := vertex153
  representative := representative153
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization153 : Realization (cfmap selected153) table153 0 :=
  reference153 ▸
    ({
      numbering := (index program153).symm
      map_eq := numbered153
      point_eq := by decide +kernel } : Realization (evaluate program153) table153 0)
def ring153 : List (Fin 90) := [5, 0, 27, 22, 37, 32, 61, 47, 42, 11, 6, 12]
def boundary153 : List (Fin 20) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
theorem cpring153 : table153.map.cpring 0 = ring153 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace153 (et : List Color) :
    (cfmap selected153).map.RingTrace (cfring selected153).reverse et ↔
      KempeBoundarySplit.GraphTrace graph153 boundary153.reverse et := by
  rw [cfring, List.reverse_reverse, realization153.forwardRingTrace,
    cpring153, faces153.ringTrace_iff]
  rfl
def darts153 : List (Fin 90) := [84]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration153 : (ctrenum selected153.prog).map realization153.numbering =
    numberedKernelEdges program153 :=
  Realization.map_numbering_of_heq (n := 90) (t := table153) (p := 0)
    {
      numbering := (index program153).symm
      map_eq := numbered153
      point_eq := by decide +kernel } reference153 (kernelEdges_heq program153)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract153 : (cfcontract selected153).map realization153.numbering =
    darts153 := by
  unfold cfcontract
  erw [← listMask_map, enumeration153]
  decide +kernel
theorem contractTrace153 (et : List Color) :
    (cfmap selected153).map.CcRingTrace (cfcontract selected153)
      (cfring selected153).reverse et ↔
      ∃ k : faces153.ContractAssignment darts153,
        et = trace (boundary153.reverse.map k.val) := by
  rw [realization153.ccRingTrace, contract153, cfring, List.reverse_reverse,
    realization153.ring, cpring153, faces153.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid153 : (cfmap selected153).map.ValidContract
    (cfring selected153) (cfcontract selected153) := by
  have hs : (contractCtree selected153).isSome = true := by decide +kernel
  cases hc : contractCtree selected153 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected178 : Config := { cf178 with contract := [26, 29, 32] }
def program178 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 10,
  .join, .rotate 1, .fork, .rotate 9, .join, .rotate 1,
  .fork, .rotate 7, .join, .rotate 2, .join, .rotate 9,
  .fork, .rotate 7, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 7, .fork, .rotate 6, .fork, .rotate 4,
  .fork, .fork, .rotate 1, .fork, .fork]
theorem reference178 : evaluate program178 = cfmap selected178 := evaluate_eq _
def table178 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u0015\u001f\u0011N\u0013D\u001b)\u0017\u001c\u0019\u0010\u001aT\u001d\u0012" ++
    "%3!&#\u0016$['\u0018/?+0- .X1\"9M5@7:*C;g=,8_A<ISEJG4H\\K6\u0014WO`QF\u001eh" ++
    "UP2mY(Lc]BRda^bke>VlifjZ"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010N\u0018%\u001a)\u0016\u001c\u001e\u0019\u0011T" ++
    "\"/$3 &(#\u0017[,:.?*02-!X6I8M4@<9>C+gB7;_F\u0015HSDJLG5\\P\u0013RWE`V\u001d" ++
    "OhZ1'm^KAcbQ]dfa=kjUelYi"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered178 : numbered program178 = table178.map := by
  apply table178.eq_of_tables
  decide +kernel
def vertex178 : Fin 94 → Fin 21 := lookup
  ("MLMOMAKJKPKLLPLOIHITIJJTJPGFGQGHHQHTDCDUDEFEFRFQEUERBABSBCCSCUAOANASOPONTQTP" ++
  "USURSNSRRNRQNPNQQP")
def representative178 : Fin 21 → Fin 94 := lookupBase 16
  ("\u0015D549+*! \u0017\u0016\u0011\u0010Q\u0013\u0019-=G#7")
def graph178 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table178.map vertex178
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph178.Adj := by unfold graph178; infer_instance
def faces178 : ConfigurationFaceGraph.Presentation table178.map graph178 where
  vertex := vertex178
  representative := representative178
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization178 : Realization (cfmap selected178) table178 0 :=
  reference178 ▸
    ({
      numbering := (index program178).symm
      map_eq := numbered178
      point_eq := by decide +kernel } : Realization (evaluate program178) table178 0)
def ring178 : List (Fin 94) := [5, 0, 11, 6, 21, 16, 31, 26, 42, 41, 36, 57, 52]
def boundary178 : List (Fin 21) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0]
theorem cpring178 : table178.map.cpring 0 = ring178 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace178 (et : List Color) :
    (cfmap selected178).map.RingTrace (cfring selected178).reverse et ↔
      KempeBoundarySplit.GraphTrace graph178 boundary178.reverse et := by
  rw [cfring, List.reverse_reverse, realization178.forwardRingTrace,
    cpring178, faces178.ringTrace_iff]
  rfl
def darts178 : List (Fin 94) := [64, 88, 84]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration178 : (ctrenum selected178.prog).map realization178.numbering =
    numberedKernelEdges program178 :=
  Realization.map_numbering_of_heq (n := 94) (t := table178) (p := 0)
    {
      numbering := (index program178).symm
      map_eq := numbered178
      point_eq := by decide +kernel } reference178 (kernelEdges_heq program178)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract178 : (cfcontract selected178).map realization178.numbering =
    darts178 := by
  unfold cfcontract
  erw [← listMask_map, enumeration178]
  decide +kernel
theorem contractTrace178 (et : List Color) :
    (cfmap selected178).map.CcRingTrace (cfcontract selected178)
      (cfring selected178).reverse et ↔
      ∃ k : faces178.ContractAssignment darts178,
        et = trace (boundary178.reverse.map k.val) := by
  rw [realization178.ccRingTrace, contract178, cfring, List.reverse_reverse,
    realization178.ring, cpring178, faces178.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid178 : (cfmap selected178).map.ValidContract
    (cfring selected178) (cfcontract selected178) := by
  have hs : (contractCtree selected178).isSome = true := by decide +kernel
  cases hc : contractCtree selected178 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected245 : Config := { cf245 with contract := [30] }
def program245 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 8,
  .join, .rotate 1, .fork, .rotate 6, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 6, .fork, .rotate 5,
  .join, .rotate 1, .fork, .rotate 1, .fork, .fork,
  .rotate 3, .fork, .fork]
theorem reference245 : evaluate program245 = cfmap selected245 := evaluate_eq _
def table245 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015\u001f\u0011:\u0013?\u001b)\u0017\u001c\u0019\u0010\u001aJ\u001d\u0012" ++
    "%S!&#\u0016$W'\u0018/9+N- 5I163*4c7,\u0014M;@=E>dAFC0D`G2\u001e[K<.\\OTQ\"RX" ++
    "U(V_YLPi]ZHga8Bhebf^"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010:\u0018%\u001a)\u0016\u001c\u001e\u0019\u0011J" ++
    "\"/$S &(#\u0017W,5.9*N2E4I0683+c<\u0013>M\u0015@B=Dd?FHC1`L\u001d;[P-R\\!TVQ" ++
    "'XZUK_^OYibG7gfAah]e"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered245 : numbered program245 = table245.map := by
  apply table245.eq_of_tables
  decide +kernel
def vertex245 : Fin 90 → Fin 20 := lookup
  ("KJKNKLIHIOIJJOJNGFGSGHHSHOEDEQEFCBCTCDDTDQLNLMLAAMARABBRBTNONMFQFPFSSPSOOPOM" ++
  "PQPMTRTQRMRQQM")
def representative245 : Fin 20 → Fin 90 := lookupBase 16
  ("?10+*! \u0017\u0016\u0011\u0010\u0015=\u0013\u0019Q-C#3")
def graph245 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table245.map vertex245
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph245.Adj := by unfold graph245; infer_instance
def faces245 : ConfigurationFaceGraph.Presentation table245.map graph245 where
  vertex := vertex245
  representative := representative245
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization245 : Realization (cfmap selected245) table245 0 :=
  reference245 ▸
    ({
      numbering := (index program245).symm
      map_eq := numbered245
      point_eq := by decide +kernel } : Realization (evaluate program245) table245 0)
def ring245 : List (Fin 90) := [5, 0, 11, 6, 21, 16, 31, 26, 37, 32, 53, 47]
def boundary245 : List (Fin 20) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
theorem cpring245 : table245.map.cpring 0 = ring245 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace245 (et : List Color) :
    (cfmap selected245).map.RingTrace (cfring selected245).reverse et ↔
      KempeBoundarySplit.GraphTrace graph245 boundary245.reverse et := by
  rw [cfring, List.reverse_reverse, realization245.forwardRingTrace,
    cpring245, faces245.ringTrace_iff]
  rfl
def darts245 : List (Fin 90) := [79]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration245 : (ctrenum selected245.prog).map realization245.numbering =
    numberedKernelEdges program245 :=
  Realization.map_numbering_of_heq (n := 90) (t := table245) (p := 0)
    {
      numbering := (index program245).symm
      map_eq := numbered245
      point_eq := by decide +kernel } reference245 (kernelEdges_heq program245)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract245 : (cfcontract selected245).map realization245.numbering =
    darts245 := by
  unfold cfcontract
  erw [← listMask_map, enumeration245]
  decide +kernel
theorem contractTrace245 (et : List Color) :
    (cfmap selected245).map.CcRingTrace (cfcontract selected245)
      (cfring selected245).reverse et ↔
      ∃ k : faces245.ContractAssignment darts245,
        et = trace (boundary245.reverse.map k.val) := by
  rw [realization245.ccRingTrace, contract245, cfring, List.reverse_reverse,
    realization245.ring, cpring245, faces245.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid245 : (cfmap selected245).map.ValidContract
    (cfring selected245) (cfcontract selected245) := by
  have hs : (contractCtree selected245).isSome = true := by decide +kernel
  cases hc : contractCtree selected245 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected252 : Config := { cf252 with contract := [26, 29, 31] }
def program252 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 10,
  .join, .rotate 1, .fork, .rotate 9, .join, .rotate 1,
  .fork, .rotate 8, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 7,
  .join, .rotate 7, .fork, .rotate 3, .fork, .fork,
  .rotate 3, .fork, .rotate 1, .fork, .rotate 1, .fork]
theorem reference252 : evaluate program252 = cfmap selected252 := evaluate_eq _
def table252 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u0015\u001f\u0011N\u0013H\u001b)\u0017\u001c\u0019\u0010\u001aT\u001d\u0012" ++
    "%3!&#\u0016$c'\u0018/=+0- .`1\"9G5:7*8m;,CM?DA4B[E6>SIXK@\u0014WO\\QJ\u001eg" ++
    "UPL_YFRk]Z2da(bheVfli^j<"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010N\u0018%\u001a)\u0016\u001c\u001e\u0019\u0011T" ++
    "\"/$3 &(#\u0017c,9.=*02-!`6C8G4:<7+m@HBM>DFA5[J\u0015LS?XP\u0013RWI\\V\u001d" ++
    "OgZKE_^QYkb1'dfaUhje]l;i"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered252 : numbered program252 = table252.map := by
  apply table252.eq_of_tables
  decide +kernel
def vertex252 : Fin 94 → Fin 21 := lookup
  ("MLMOMAKJKPKLLPLOIHITIJJTJPGFGQGHHQHTEDEREFFRFQCBCUCDDUDRBABSBUAOANASOPONUSUR" ++
  "SNSRTQTPPQPNNQNRRQ")
def representative252 : Fin 21 → Fin 94 := lookupBase 16
  ("\u0015?>54+*! \u0017\u0016\u0011\u0010Q\u0013\u0019-7K#A")
def graph252 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table252.map vertex252
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph252.Adj := by unfold graph252; infer_instance
def faces252 : ConfigurationFaceGraph.Presentation table252.map graph252 where
  vertex := vertex252
  representative := representative252
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization252 : Realization (cfmap selected252) table252 0 :=
  reference252 ▸
    ({
      numbering := (index program252).symm
      map_eq := numbered252
      point_eq := by decide +kernel } : Realization (evaluate program252) table252 0)
def ring252 : List (Fin 94) := [5, 0, 11, 6, 21, 16, 31, 26, 41, 36, 51, 46, 56]
def boundary252 : List (Fin 21) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0]
theorem cpring252 : table252.map.cpring 0 = ring252 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace252 (et : List Color) :
    (cfmap selected252).map.RingTrace (cfring selected252).reverse et ↔
      KempeBoundarySplit.GraphTrace graph252 boundary252.reverse et := by
  rw [cfring, List.reverse_reverse, realization252.forwardRingTrace,
    cpring252, faces252.ringTrace_iff]
  rfl
def darts252 : List (Fin 94) := [64, 87, 91]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration252 : (ctrenum selected252.prog).map realization252.numbering =
    numberedKernelEdges program252 :=
  Realization.map_numbering_of_heq (n := 94) (t := table252) (p := 0)
    {
      numbering := (index program252).symm
      map_eq := numbered252
      point_eq := by decide +kernel } reference252 (kernelEdges_heq program252)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract252 : (cfcontract selected252).map realization252.numbering =
    darts252 := by
  unfold cfcontract
  erw [← listMask_map, enumeration252]
  decide +kernel
theorem contractTrace252 (et : List Color) :
    (cfmap selected252).map.CcRingTrace (cfcontract selected252)
      (cfring selected252).reverse et ↔
      ∃ k : faces252.ContractAssignment darts252,
        et = trace (boundary252.reverse.map k.val) := by
  rw [realization252.ccRingTrace, contract252, cfring, List.reverse_reverse,
    realization252.ring, cpring252, faces252.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid252 : (cfmap selected252).map.ValidContract
    (cfring selected252) (cfcontract selected252) := by
  have hs : (contractCtree selected252).isSome = true := by decide +kernel
  cases hc : contractCtree selected252 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected260 : Config := { cf260 with contract := [31] }
def program260 : List Step := [
  .join, .rotate 3, .join, .rotate 12, .join, .rotate 12,
  .fork, .rotate 10, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 8,
  .join, .rotate 1, .fork, .rotate 8, .fork, .rotate 6,
  .fork, .rotate 5, .join, .rotate 1, .fork, .rotate 1,
  .fork, .fork, .rotate 3, .fork, .fork]
theorem reference260 : evaluate program260 = cfmap selected260 := evaluate_eq _
def table260 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u0015/\u0011\"\u0013\u001c\u001b!\u0017J\u0019@\u0016%\u001dh\u001f\u0018" ++
    "\u0014Q#\u001e+9',)\u0010*N-\u00125W163&4[7(?I;R=0EMAFC:DgG<\u001adKB._O$>`S" ++
    "XU2V\\Y8Zc]PTma^LkeH lifjb"
  faces :=
    "\u0012+\u0014/\u0010\"\u0018\u001c\u001a!\u0016J\u001e\u0015 %\u0017h$\u0013" ++
    "\u001dQ(5*9&,.)\u0011N2?4W0683'[<E>I:RB\u001bDM@FHC;gL\u0019AdP-#_T=V`1XZU7" ++
    "\\^YOcbS]mfKGkj\u001felai"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered260 : numbered program260 = table260.map := by
  apply table260.eq_of_tables
  decide +kernel
def vertex260 : Fin 94 → Fin 21 := lookup
  ("LKLOLMBABSBCAMANASMOMNJIJPJKKPKOHGHTHIITIPFEFRFGDCDUDEEUERCSCUOPONGRGQGTTQTP" ++
  "PQPNQRQNUSURSNSRRN")
def representative260 : Fin 21 → Fin 94 := lookupBase 16
  ("\u0017\u0016\u001b@;:10'&\u0011\u0010\u0015\u001f\u0013)U=\u00193C")
def graph260 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table260.map vertex260
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph260.Adj := by unfold graph260; infer_instance
def faces260 : ConfigurationFaceGraph.Presentation table260.map graph260 where
  vertex := vertex260
  representative := representative260
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization260 : Realization (cfmap selected260) table260 0 :=
  reference260 ▸
    ({
      numbering := (index program260).symm
      map_eq := numbered260
      point_eq := by decide +kernel } : Realization (evaluate program260) table260 0)
def ring260 : List (Fin 94) := [5, 0, 27, 22, 37, 32, 47, 42, 53, 48, 11, 6, 12]
def boundary260 : List (Fin 21) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
theorem cpring260 : table260.map.cpring 0 = ring260 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace260 (et : List Color) :
    (cfmap selected260).map.RingTrace (cfring selected260).reverse et ↔
      KempeBoundarySplit.GraphTrace graph260 boundary260.reverse et := by
  rw [cfring, List.reverse_reverse, realization260.forwardRingTrace,
    cpring260, faces260.ringTrace_iff]
  rfl
def darts260 : List (Fin 94) := [83]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration260 : (ctrenum selected260.prog).map realization260.numbering =
    numberedKernelEdges program260 :=
  Realization.map_numbering_of_heq (n := 94) (t := table260) (p := 0)
    {
      numbering := (index program260).symm
      map_eq := numbered260
      point_eq := by decide +kernel } reference260 (kernelEdges_heq program260)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract260 : (cfcontract selected260).map realization260.numbering =
    darts260 := by
  unfold cfcontract
  erw [← listMask_map, enumeration260]
  decide +kernel
theorem contractTrace260 (et : List Color) :
    (cfmap selected260).map.CcRingTrace (cfcontract selected260)
      (cfring selected260).reverse et ↔
      ∃ k : faces260.ContractAssignment darts260,
        et = trace (boundary260.reverse.map k.val) := by
  rw [realization260.ccRingTrace, contract260, cfring, List.reverse_reverse,
    realization260.ring, cpring260, faces260.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid260 : (cfmap selected260).map.ValidContract
    (cfring selected260) (cfcontract selected260) := by
  have hs : (contractCtree selected260).isSome = true := by decide +kernel
  cases hc : contractCtree selected260 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected281 : Config := { cf281 with contract := [27, 30, 33] }
def program281 : List Step := [
  .join, .rotate 12, .join, .rotate 1, .fork, .rotate 11,
  .join, .rotate 1, .fork, .rotate 10, .join, .rotate 1,
  .fork, .rotate 9, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 1,
  .fork, .rotate 7, .join, .rotate 7, .fork, .rotate 6,
  .fork, .rotate 4, .fork, .fork, .rotate 3, .fork,
  .rotate 1, .fork]
theorem reference281 : evaluate program281 = cfmap selected281 := evaluate_eq _
def table281 : Data 98 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjmlonqp"
  nodes :=
    "\u0015\u001f\u0011R\u0013H\u001b)\u0017\u001c\u0019\u0010\u001aX\u001d\u0012" ++
    "%3!&#\u0016$_'\u0018/=+0- .\\1\"9G5:7*8q;,CQ?DA4BcE6MWINK>L`O@\u0014[SdUJ" ++
    "\u001ekYT2h](PgaFVoeb^liZjpmfn<"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010R\u0018%\u001a)\u0016\u001c\u001e\u0019\u0011X" ++
    "\"/$3 &(#\u0017_,9.=*02-!\\6C8G4:<7+q@MBQ>DFA5cJ\u0015LWHNPK?`T\u0013V[IdZ" ++
    "\u001dSk^1'hbOEgfUaoj]Ylniep;m"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered281 : numbered program281 = table281.map := by
  apply table281.eq_of_tables
  decide +kernel
def vertex281 : Fin 98 → Fin 22 := lookup
  ("NMNPNALKLQLMMQMPJIJUJKKUKQHGHRHIIRIUFEFSFGGSGRDCDVDEEVESBABTBCCTCVAPAOATPQPO" ++
  "URUQVTVSTOTSQRQOOROSSR")
def representative281 : Fin 22 → Fin 98 := lookupBase 16
  ("\u0015H?>54+*! \u0017\u0016\u0011\u0010U\u0013\u0019-7K#A")
def graph281 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table281.map vertex281
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph281.Adj := by unfold graph281; infer_instance
def faces281 : ConfigurationFaceGraph.Presentation table281.map graph281 where
  vertex := vertex281
  representative := representative281
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization281 : Realization (cfmap selected281) table281 0 :=
  reference281 ▸
    ({
      numbering := (index program281).symm
      map_eq := numbered281
      point_eq := by decide +kernel } : Realization (evaluate program281) table281 0)
def ring281 : List (Fin 98) := [5, 0, 11, 6, 21, 16, 31, 26, 41, 36, 51, 46, 61, 56]
def boundary281 : List (Fin 22) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0]
theorem cpring281 : table281.map.cpring 0 = ring281 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace281 (et : List Color) :
    (cfmap selected281).map.RingTrace (cfring selected281).reverse et ↔
      KempeBoundarySplit.GraphTrace graph281 boundary281.reverse et := by
  rw [cfring, List.reverse_reverse, realization281.forwardRingTrace,
    cpring281, faces281.ringTrace_iff]
  rfl
def darts281 : List (Fin 98) := [68, 91, 95]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration281 : (ctrenum selected281.prog).map realization281.numbering =
    numberedKernelEdges program281 :=
  Realization.map_numbering_of_heq (n := 98) (t := table281) (p := 0)
    {
      numbering := (index program281).symm
      map_eq := numbered281
      point_eq := by decide +kernel } reference281 (kernelEdges_heq program281)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract281 : (cfcontract selected281).map realization281.numbering =
    darts281 := by
  unfold cfcontract
  erw [← listMask_map, enumeration281]
  decide +kernel
theorem contractTrace281 (et : List Color) :
    (cfmap selected281).map.CcRingTrace (cfcontract selected281)
      (cfring selected281).reverse et ↔
      ∃ k : faces281.ContractAssignment darts281,
        et = trace (boundary281.reverse.map k.val) := by
  rw [realization281.ccRingTrace, contract281, cfring, List.reverse_reverse,
    realization281.ring, cpring281, faces281.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid281 : (cfmap selected281).map.ValidContract
    (cfring selected281) (cfcontract selected281) := by
  have hs : (contractCtree selected281).isSome = true := by decide +kernel
  cases hc : contractCtree selected281 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected432 : Config := { cf432 with contract := [31] }
def program432 : List Step := [
  .join, .rotate 10, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 7,
  .join, .rotate 1, .fork, .rotate 6, .fork, .rotate 4,
  .join, .rotate 6, .fork, .fork, .rotate 1, .fork,
  .rotate 2, .fork, .rotate 1, .fork]
theorem reference432 : evaluate program432 = cfmap selected432 := evaluate_eq _
def table432 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015\u001f\u0011@\u0013E\u001b+\u0017\u001c\u0019\u0010\u001aM\u001d\u0012" ++
    "%9!,#&\u0016/'J)\u0018$c-(5S163 4`7\"?I;N=0\u0014XAFC:DTG<*gK\u001e>WO_Q2H[U" ++
    "PB\\YVZi]R8da.bheLf^"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010@\u0018&\u001a+\u0016\u001c\u001e\u0019\u0011M" ++
    "\"5$9 ,(%*/\u0017J.#'c2?4S0683!`<E>I:NB\u0013DX\u0015FHC;TL)\u001dgP=RW1_VGO" ++
    "[ZAU\\^YQib7-dfaKh]e"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered432 : numbered program432 = table432.map := by
  apply table432.eq_of_tables
  decide +kernel
def vertex432 : Fin 90 → Fin 20 := lookup
  ("LKLMLAJIJNJKKNKMGFGSGHIHIOINHSHOEDEPEFFPFSCBCTCDAMARABBRBTNONMDTDQDPTRTQRMRQ" ++
  "QMQPSPSOOPOMMP")
def representative432 : Fin 20 → Fin 90 := lookupBase 16
  ("\u0015;:10! %\u0017\u0016\u0011\u0010\u0013\u0019)3QC#=")
def graph432 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table432.map vertex432
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph432.Adj := by unfold graph432; infer_instance
def faces432 : ConfigurationFaceGraph.Presentation table432.map graph432 where
  vertex := vertex432
  representative := representative432
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization432 : Realization (cfmap selected432) table432 0 :=
  reference432 ▸
    ({
      numbering := (index program432).symm
      map_eq := numbered432
      point_eq := by decide +kernel } : Realization (evaluate program432) table432 0)
def ring432 : List (Fin 90) := [5, 0, 11, 6, 22, 21, 16, 37, 32, 47, 42, 53]
def boundary432 : List (Fin 20) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]
theorem cpring432 : table432.map.cpring 0 = ring432 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace432 (et : List Color) :
    (cfmap selected432).map.RingTrace (cfring selected432).reverse et ↔
      KempeBoundarySplit.GraphTrace graph432 boundary432.reverse et := by
  rw [cfring, List.reverse_reverse, realization432.forwardRingTrace,
    cpring432, faces432.ringTrace_iff]
  rfl
def darts432 : List (Fin 90) := [89]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration432 : (ctrenum selected432.prog).map realization432.numbering =
    numberedKernelEdges program432 :=
  Realization.map_numbering_of_heq (n := 90) (t := table432) (p := 0)
    {
      numbering := (index program432).symm
      map_eq := numbered432
      point_eq := by decide +kernel } reference432 (kernelEdges_heq program432)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract432 : (cfcontract selected432).map realization432.numbering =
    darts432 := by
  unfold cfcontract
  erw [← listMask_map, enumeration432]
  decide +kernel
theorem contractTrace432 (et : List Color) :
    (cfmap selected432).map.CcRingTrace (cfcontract selected432)
      (cfring selected432).reverse et ↔
      ∃ k : faces432.ContractAssignment darts432,
        et = trace (boundary432.reverse.map k.val) := by
  rw [realization432.ccRingTrace, contract432, cfring, List.reverse_reverse,
    realization432.ring, cpring432, faces432.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid432 : (cfmap selected432).map.ValidContract
    (cfring selected432) (cfcontract selected432) := by
  have hs : (contractCtree selected432).isSome = true := by decide +kernel
  cases hc : contractCtree selected432 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected434 : Config := { cf434 with contract := [1, 2, 9, 22] }
def program434 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 3,
  .join, .rotate 10, .fork, .rotate 3, .join, .rotate 9,
  .fork, .rotate 4, .join, .rotate 2, .join, .rotate 8,
  .fork, .rotate 3, .fork, .rotate 3, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 1, .fork, .fork,
  .rotate 3, .fork, .rotate 1, .fork]
theorem reference434 : evaluate program434 = cfmap selected434 := evaluate_eq _
def table434 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015?\u0011\u001c\u0013\u0016\u001b\u001f\u0017&\u0019 \u0014D\u001d\u0018" ++
    "%)!0#*\u001aG'\"/3+H-M$`1,9S5@7:\u0010C;[=\u00128WA<\u001eiE(.cINK4L\\OTQ6RX" ++
    "UBV_Y>Pg]Z2daJbhe^fF"
  faces :=
    "\u0012:\u0014?\u0010\u001c\u0018\u0015\u001a\u001f\u0016&\u001e\u0013\u0017D" ++
    "\"\u001b$) 0(\u0019!G,%.3*H2#+`6M8S4@<9>C\u0011[B7;WF\u001d'iJ-Lc/NPKR\\5TVQ" ++
    "AXZU=_^OYgb1Idfa]hEe"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered434 : numbered program434 = table434.map := by
  apply table434.eq_of_tables
  decide +kernel
def vertex434 : Fin 90 → Fin 20 := lookup
  ("LALMLKJKJNJIKMKNHIHOHGINIOFGFSFEGOGSCDCTCBABARAMBTBRNMNOESEPEDDPDQDTTQTRRQRM" ++
  "QPQMSOSPPOPMMO")
def representative434 : Fin 20 → Fin 90 := lookupBase 16
  ("\u0011945/*% \u001b\u0016\u0015\u0010\u0013\u0019#KQ=-7")
def graph434 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table434.map vertex434
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph434.Adj := by unfold graph434; infer_instance
def faces434 : ConfigurationFaceGraph.Presentation table434.map graph434 where
  vertex := vertex434
  representative := representative434
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization434 : Realization (cfmap selected434) table434 0 :=
  reference434 ▸
    ({
      numbering := (index program434).symm
      map_eq := numbered434
      point_eq := by decide +kernel } : Realization (evaluate program434) table434 0)
def ring434 : List (Fin 90) := [5, 0, 42, 41, 36, 61, 31, 26, 21, 16, 11, 6]
def boundary434 : List (Fin 20) := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 10]
theorem cpring434 : table434.map.cpring 0 = ring434 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace434 (et : List Color) :
    (cfmap selected434).map.RingTrace (cfring selected434).reverse et ↔
      KempeBoundarySplit.GraphTrace graph434 boundary434.reverse et := by
  rw [cfring, List.reverse_reverse, realization434.forwardRingTrace,
    cpring434, faces434.ringTrace_iff]
  rfl
def darts434 : List (Fin 90) := [12, 47, 25, 89]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration434 : (ctrenum selected434.prog).map realization434.numbering =
    numberedKernelEdges program434 :=
  Realization.map_numbering_of_heq (n := 90) (t := table434) (p := 0)
    {
      numbering := (index program434).symm
      map_eq := numbered434
      point_eq := by decide +kernel } reference434 (kernelEdges_heq program434)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract434 : (cfcontract selected434).map realization434.numbering =
    darts434 := by
  unfold cfcontract
  erw [← listMask_map, enumeration434]
  decide +kernel
theorem contractTrace434 (et : List Color) :
    (cfmap selected434).map.CcRingTrace (cfcontract selected434)
      (cfring selected434).reverse et ↔
      ∃ k : faces434.ContractAssignment darts434,
        et = trace (boundary434.reverse.map k.val) := by
  rw [realization434.ccRingTrace, contract434, cfring, List.reverse_reverse,
    realization434.ring, cpring434, faces434.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid434 : (cfmap selected434).map.ValidContract
    (cfring selected434) (cfcontract selected434) := by
  have hs : (contractCtree selected434).isSome = true := by decide +kernel
  cases hc : contractCtree selected434 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected467 : Config := { cf467 with contract := [32] }
def program467 : List Step := [
  .join, .rotate 2, .join, .rotate 12, .fork, .rotate 10,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 2,
  .join, .rotate 10, .fork, .rotate 8, .join, .rotate 1,
  .fork, .rotate 7, .join, .rotate 8, .fork, .rotate 6,
  .fork, .rotate 4, .join, .rotate 6, .fork, .fork,
  .rotate 1, .fork, .rotate 2, .fork, .rotate 1, .fork]
theorem reference467 : evaluate program467 = cfmap selected467 := evaluate_eq _
def table467 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u0015)\u0011\u001c\u0013\u0016\u001b\u001f\u0017J\u0019D\u0014\\\u001d" ++
    "\u0018%5!&#\u0010$Q'\u0012/C+6-0 91N3\".g72?W;@=*>dA,IMERG:\u001aXKF4kO(H[Sc" ++
    "U<L_YT\u001e`]Z^maVBhe8fliPjb"
  faces :=
    "\u0012%\u0014)\u0010\u001c\u0018\u0015\u001a\u001f\u0016J\u001e\u0013\u0017" ++
    "\\\"0$5 &(#\u0011Q,?.C*62/49!N8-1g<I>W:@B=+dF\u001bHMDRL\u0019EXP3'kTGV[;cZK" ++
    "S_^\u001dY`b]UmfA7hjeOlai"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered467 : numbered program467 = table467.map := by
  apply table467.eq_of_tables
  decide +kernel
def vertex467 : Fin 94 → Fin 21 := lookup
  ("MLMNMABABSBCANASKJKOKLLOLNHGHTHIJIJPJOITIPFEFQFGGQGTDCDUDECSCUOPONEUEREQUSUR" ++
  "SNSRRNRQTQTPPQPNNQ")
def representative467 : Fin 21 → Fin 94 := lookupBase 16
  ("\u0015\u0016\u001bD;:+*/! \u0011\u0010\u0013#3=U\u0019-G")
def graph467 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table467.map vertex467
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph467.Adj := by unfold graph467; infer_instance
def faces467 : ConfigurationFaceGraph.Presentation table467.map graph467 where
  vertex := vertex467
  representative := representative467
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization467 : Realization (cfmap selected467) table467 0 :=
  reference467 ▸
    ({
      numbering := (index program467).symm
      map_eq := numbered467
      point_eq := by decide +kernel } : Realization (evaluate program467) table467 0)
def ring467 : List (Fin 94) := [5, 0, 21, 16, 32, 31, 26, 47, 42, 57, 52, 11, 6]
def boundary467 : List (Fin 21) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0]
theorem cpring467 : table467.map.cpring 0 = ring467 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace467 (et : List Color) :
    (cfmap selected467).map.RingTrace (cfring selected467).reverse et ↔
      KempeBoundarySplit.GraphTrace graph467 boundary467.reverse et := by
  rw [cfring, List.reverse_reverse, realization467.forwardRingTrace,
    cpring467, faces467.ringTrace_iff]
  rfl
def darts467 : List (Fin 94) := [93]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration467 : (ctrenum selected467.prog).map realization467.numbering =
    numberedKernelEdges program467 :=
  Realization.map_numbering_of_heq (n := 94) (t := table467) (p := 0)
    {
      numbering := (index program467).symm
      map_eq := numbered467
      point_eq := by decide +kernel } reference467 (kernelEdges_heq program467)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract467 : (cfcontract selected467).map realization467.numbering =
    darts467 := by
  unfold cfcontract
  erw [← listMask_map, enumeration467]
  decide +kernel
theorem contractTrace467 (et : List Color) :
    (cfmap selected467).map.CcRingTrace (cfcontract selected467)
      (cfring selected467).reverse et ↔
      ∃ k : faces467.ContractAssignment darts467,
        et = trace (boundary467.reverse.map k.val) := by
  rw [realization467.ccRingTrace, contract467, cfring, List.reverse_reverse,
    realization467.ring, cpring467, faces467.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid467 : (cfmap selected467).map.ValidContract
    (cfring selected467) (cfcontract selected467) := by
  have hs : (contractCtree selected467).isSome = true := by decide +kernel
  cases hc : contractCtree selected467 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected469 : Config := { cf469 with contract := [1, 2, 13, 23] }
def program469 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 11, .fork, .rotate 3, .join, .rotate 10,
  .fork, .rotate 3, .join, .rotate 9, .fork, .rotate 4,
  .join, .rotate 1, .fork, .rotate 3, .fork, .rotate 3,
  .join, .rotate 1, .join, .rotate 1, .fork, .rotate 1,
  .fork, .fork, .rotate 3, .fork, .rotate 1, .fork]
theorem reference469 : evaluate program469 = cfmap selected469 := evaluate_eq _
def table469 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u0015\u001f\u0011&\u0013 \u001bG\u0017\u001c\u0019\u0010\u001a_\u001d\u0012" ++
    "%)!0#*\u0014H'\"/3+:-4$K1,9=5L7Q.d;6CW?DA\u0016B[E\u0018(mI28gMRO>P`SXU@V\\Y" ++
    "FZc]\u001eTka^<heNflibjJ"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010&\u0018C\u001aG\u0016\u001c\u001e\u0019\u0011_" ++
    "\"\u0015$) 0(\u0013!H,%.3*:2#+K6/8=4L<-5d@QBW>DFA\u0017[J'1mN7Pg9RTOV`?XZUE" ++
    "\\^Y\u001dcbS]kf;MhjealIi"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered469 : numbered program469 = table469.map := by
  apply table469.eq_of_tables
  decide +kernel
def vertex469 : Fin 94 → Fin 21 := lookup
  ("MAMNMLBCBSBAASANKLKOKJLNLOIJIPIHJOJPGHGTGFHPHTDEDUDCCUCSONOPFTFQFEEQEREUURUS" ++
  "SRSNRQRNTPTQQPQNNP")
def representative469 : Fin 21 → Fin 94 := lookupBase 16
  ("\u0011\u0016\u0017>?94/*% \u0015\u0010\u0013#-OU\u00197A")
def graph469 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table469.map vertex469
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph469.Adj := by unfold graph469; infer_instance
def faces469 : ConfigurationFaceGraph.Presentation table469.map graph469 where
  vertex := vertex469
  representative := representative469
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization469 : Realization (cfmap selected469) table469 0 :=
  reference469 ▸
    ({
      numbering := (index program469).symm
      map_eq := numbered469
      point_eq := by decide +kernel } : Realization (evaluate program469) table469 0)
def ring469 : List (Fin 94) := [5, 0, 11, 6, 51, 46, 65, 41, 36, 31, 26, 21, 16]
def boundary469 : List (Fin 21) := [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 12, 11]
theorem cpring469 : table469.map.cpring 0 = ring469 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace469 (et : List Color) :
    (cfmap selected469).map.RingTrace (cfring selected469).reverse et ↔
      KempeBoundarySplit.GraphTrace graph469 boundary469.reverse et := by
  rw [cfring, List.reverse_reverse, realization469.forwardRingTrace,
    cpring469, faces469.ringTrace_iff]
  rfl
def darts469 : List (Fin 94) := [22, 15, 35, 93]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration469 : (ctrenum selected469.prog).map realization469.numbering =
    numberedKernelEdges program469 :=
  Realization.map_numbering_of_heq (n := 94) (t := table469) (p := 0)
    {
      numbering := (index program469).symm
      map_eq := numbered469
      point_eq := by decide +kernel } reference469 (kernelEdges_heq program469)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract469 : (cfcontract selected469).map realization469.numbering =
    darts469 := by
  unfold cfcontract
  erw [← listMask_map, enumeration469]
  decide +kernel
theorem contractTrace469 (et : List Color) :
    (cfmap selected469).map.CcRingTrace (cfcontract selected469)
      (cfring selected469).reverse et ↔
      ∃ k : faces469.ContractAssignment darts469,
        et = trace (boundary469.reverse.map k.val) := by
  rw [realization469.ccRingTrace, contract469, cfring, List.reverse_reverse,
    realization469.ring, cpring469, faces469.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid469 : (cfmap selected469).map.ValidContract
    (cfring selected469) (cfcontract selected469) := by
  have hs : (contractCtree selected469).isSome = true := by decide +kernel
  cases hc : contractCtree selected469 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.SkeletonFourthInputs
