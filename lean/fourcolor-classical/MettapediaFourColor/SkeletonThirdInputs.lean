import MettapediaFourColor.ConfigurationContract
import MettapediaFourColor.ExecutableContract
import MettapediaFourColor.BoundaryTriangleContractRepair
import FourColor.Configurations

/-!
# Native degree family for the R103 interior skeleton

The flat tables retain one ASCII byte per entry. Every complete
permutation table is checked against its native reference
construction. The selected contraction comes from the retained upper
member; it may differ from the lower member's published reducer. No new
colouring table or independent lower-member repair is supplied here.

The reference mathematics is due to Robertson, Sanders, Seymour and
Thomas, Gonthier and Werner, and Chris Emery.
-/

namespace FourColor.SkeletonThirdInputs

open ExecutableConfiguration ConfigurationTable

set_option maxRecDepth 32768


def selected103 : Config := { cf103 with contract := [27] }
def program103 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 10,
  .join, .rotate 1, .fork, .rotate 9, .join, .rotate 1,
  .fork, .rotate 7, .join, .rotate 2, .join, .rotate 9,
  .fork, .rotate 7, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 7, .fork, .rotate 3, .fork, .rotate 4,
  .fork, .fork, .fork, .fork]
theorem reference103 : evaluate program103 = cfmap selected103 := evaluate_eq _
def table103 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u0015\u001f\u0011N\u0013D\u001b)\u0017\u001c\u0019\u0010\u001aT\u001d\u0012" ++
    "%3!&#\u0016$\\'\u0018/?+0- .`1\"9M5@7:*C;d=,8[A<ISEJG4HXK6\u0014WOmQF\u001e_" ++
    "UPLhYB(c]V2ga^>kebZlifjR"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010N\u0018%\u001a)\u0016\u001c\u001e\u0019\u0011T" ++
    "\"/$3 &(#\u0017\\,:.?*02-!`6I8M4@<9>C+dB7;[F\u0015HSDJLG5XP\u0013RWEmV\u001d" ++
    "O_ZKAh^'Ucb1]gf=akjYelQi"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered103 : numbered program103 = table103.map := by
  apply table103.eq_of_tables
  decide +kernel
def vertex103 : Fin 94 → Fin 21 := lookup
  ("MLMOMAKJKPKLLPLOIHIQIJJQJPGFGRGHHRHQDCDUDEFEFSFREUESBABTBCCTCUAOANATOPONUTUS" ++
  "PQPNQRQNRSRNSTSNNT")
def representative103 : Fin 21 → Fin 94 := lookupBase 16
  ("\u0015D549+*! \u0017\u0016\u0011\u0010Q\u0013\u0019#-=G7")
def graph103 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table103.map vertex103
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph103.Adj := by unfold graph103; infer_instance
def faces103 : ConfigurationFaceGraph.Presentation table103.map graph103 where
  vertex := vertex103
  representative := representative103
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization103 : Realization (cfmap selected103) table103 0 :=
  reference103 ▸
    ({
      numbering := (index program103).symm
      map_eq := numbered103
      point_eq := by decide +kernel } : Realization (evaluate program103) table103 0)
def ring103 : List (Fin 94) := [5, 0, 11, 6, 21, 16, 31, 26, 42, 41, 36, 57, 52]
def boundary103 : List (Fin 21) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0]
theorem cpring103 : table103.map.cpring 0 = ring103 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace103 (et : List Color) :
    (cfmap selected103).map.RingTrace (cfring selected103).reverse et ↔
      KempeBoundarySplit.GraphTrace graph103 boundary103.reverse et := by
  rw [cfring, List.reverse_reverse, realization103.forwardRingTrace,
    cpring103, faces103.ringTrace_iff]
  rfl
def darts103 : List (Fin 94) := [93]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration103 : (ctrenum selected103.prog).map realization103.numbering =
    numberedKernelEdges program103 :=
  Realization.map_numbering_of_heq (n := 94) (t := table103) (p := 0)
    {
      numbering := (index program103).symm
      map_eq := numbered103
      point_eq := by decide +kernel } reference103 (kernelEdges_heq program103)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract103 : (cfcontract selected103).map realization103.numbering =
    darts103 := by
  unfold cfcontract
  erw [← listMask_map, enumeration103]
  decide +kernel
theorem contractTrace103 (et : List Color) :
    (cfmap selected103).map.CcRingTrace (cfcontract selected103)
      (cfring selected103).reverse et ↔
      ∃ k : faces103.ContractAssignment darts103,
        et = trace (boundary103.reverse.map k.val) := by
  rw [realization103.ccRingTrace, contract103, cfring, List.reverse_reverse,
    realization103.ring, cpring103, faces103.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid103 : (cfmap selected103).map.ValidContract
    (cfring selected103) (cfcontract selected103) := by
  have hs : (contractCtree selected103).isSome = true := by decide +kernel
  cases hc : contractCtree selected103 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected182 : Config := { cf182 with contract := [27] }
def program182 : List Step := [
  .join, .rotate 10, .join, .rotate 2, .join, .rotate 12,
  .fork, .rotate 10, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 1,
  .fork, .rotate 7, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 7, .fork, .fork, .rotate 3, .fork,
  .rotate 3, .fork, .fork, .rotate 2, .fork]
theorem reference182 : evaluate program182 = cfmap selected182 := evaluate_eq _
def table182 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u0015!\u0011N\u0013D\u001b/\u0017\"\u0019\u001c\u0010%\u001dT\u001f\u0012" ++
    "\u001aX#\u001e+9',)\u0016*`-\u00185C163&4d7(?M;@=0>_A2ISEJG:H\\K<\u0014WOhQF" ++
    " [UP$cYVLk]B.gaZ8mebRli^jf"
  faces :=
    "\u0012\u001c\u0014!\u0010N\u0018+\u001a/\u0016\"\u001e\u001b %\u0011T$\u0019" ++
    "\u001dX(5*9&,.)\u0017`2?4C0683'd<I>M:@B=1_F\u0015HSDJLG;\\P\u0013RWEhV\u001f" ++
    "O[Z#Uc^KAkb-Ygf7amjQ]lei"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered182 : numbered program182 = table182.map := by
  apply table182.eq_of_tables
  decide +kernel
def vertex182 : Fin 94 → Fin 21 := lookup
  ("MLMOMAJIJQJKLKLPLOKQKPHGHRHIIRIQFEFSFGGSGRDCDUDEEUESBABTBCCTCUAOANATOPONPQPN" ++
  "UTUSQRQNRSRNTNTSSN")
def representative182 : Fin 21 → Fin 94 := lookupBase 16
  ("\u0015D;:10'&\u0017\u0016\u001b\u0011\u0010Q\u0013\u001f\u0019)3G=")
def graph182 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table182.map vertex182
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph182.Adj := by unfold graph182; infer_instance
def faces182 : ConfigurationFaceGraph.Presentation table182.map graph182 where
  vertex := vertex182
  representative := representative182
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization182 : Realization (cfmap selected182) table182 0 :=
  reference182 ▸
    ({
      numbering := (index program182).symm
      map_eq := numbered182
      point_eq := by decide +kernel } : Realization (evaluate program182) table182 0)
def ring182 : List (Fin 94) := [5, 0, 12, 11, 6, 27, 22, 37, 32, 47, 42, 57, 52]
def boundary182 : List (Fin 21) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0]
theorem cpring182 : table182.map.cpring 0 = ring182 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace182 (et : List Color) :
    (cfmap selected182).map.RingTrace (cfring selected182).reverse et ↔
      KempeBoundarySplit.GraphTrace graph182 boundary182.reverse et := by
  rw [cfring, List.reverse_reverse, realization182.forwardRingTrace,
    cpring182, faces182.ringTrace_iff]
  rfl
def darts182 : List (Fin 94) := [88]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration182 : (ctrenum selected182.prog).map realization182.numbering =
    numberedKernelEdges program182 :=
  Realization.map_numbering_of_heq (n := 94) (t := table182) (p := 0)
    {
      numbering := (index program182).symm
      map_eq := numbered182
      point_eq := by decide +kernel } reference182 (kernelEdges_heq program182)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract182 : (cfcontract selected182).map realization182.numbering =
    darts182 := by
  unfold cfcontract
  erw [← listMask_map, enumeration182]
  decide +kernel
theorem contractTrace182 (et : List Color) :
    (cfmap selected182).map.CcRingTrace (cfcontract selected182)
      (cfring selected182).reverse et ↔
      ∃ k : faces182.ContractAssignment darts182,
        et = trace (boundary182.reverse.map k.val) := by
  rw [realization182.ccRingTrace, contract182, cfring, List.reverse_reverse,
    realization182.ring, cpring182, faces182.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid182 : (cfmap selected182).map.ValidContract
    (cfring selected182) (cfcontract selected182) := by
  have hs : (contractCtree selected182).isSome = true := by decide +kernel
  cases hc : contractCtree selected182 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected192 : Config := { cf192 with contract := [27] }
def program192 : List Step := [
  .join, .rotate 11, .join, .rotate 1, .fork, .rotate 9,
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 1,
  .fork, .rotate 7, .join, .rotate 1, .fork, .rotate 7,
  .join, .rotate 7, .fork, .fork, .fork, .rotate 3,
  .fork, .rotate 2, .fork, .rotate 2, .fork]
theorem reference192 : evaluate program192 = cfmap selected192 := evaluate_eq _
def table192 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u0015\u001f\u0011N\u0013D\u001b+\u0017\u001c\u0019\u0010\u001aT\u001d\u0012" ++
    "%9!,#&\u0016/'X)\u0018$\\-(5C163 4d7\"?M;@=0>cA2ISEJG:H`K<\u0014WOhQF\u001e[" ++
    "UP*_YV.g]ZLkaB8me^Rlibjf"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010N\u0018&\u001a+\u0016\u001c\u001e\u0019\u0011T" ++
    "\"5$9 ,(%*/\u0017X.#'\\2?4C0683!d<I>M:@B=1cF\u0015HSDJLG;`P\u0013RWEhV\u001d" ++
    "O[Z)U_^-YgbKAkf7]mjQalei"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered192 : numbered program192 = table192.map := by
  apply table192.eq_of_tables
  decide +kernel
def vertex192 : Fin 94 → Fin 21 := lookup
  ("MLMOMAKJKPKLLPLOHGHRHIJIJQJPIRIQFEFSFGGSGRDCDUDEEUESBABTBCCTCUAOANATOPONPQPN" ++
  "QRQNUTUSRSRNTNTSSN")
def representative192 : Fin 21 → Fin 94 := lookupBase 16
  ("\u0015D;:10! %\u0017\u0016\u0011\u0010Q\u0013\u0019)#3G=")
def graph192 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table192.map vertex192
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph192.Adj := by unfold graph192; infer_instance
def faces192 : ConfigurationFaceGraph.Presentation table192.map graph192 where
  vertex := vertex192
  representative := representative192
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization192 : Realization (cfmap selected192) table192 0 :=
  reference192 ▸
    ({
      numbering := (index program192).symm
      map_eq := numbered192
      point_eq := by decide +kernel } : Realization (evaluate program192) table192 0)
def ring192 : List (Fin 94) := [5, 0, 11, 6, 22, 21, 16, 37, 32, 47, 42, 57, 52]
def boundary192 : List (Fin 21) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0]
theorem cpring192 : table192.map.cpring 0 = ring192 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace192 (et : List Color) :
    (cfmap selected192).map.RingTrace (cfring selected192).reverse et ↔
      KempeBoundarySplit.GraphTrace graph192 boundary192.reverse et := by
  rw [cfring, List.reverse_reverse, realization192.forwardRingTrace,
    cpring192, faces192.ringTrace_iff]
  rfl
def darts192 : List (Fin 94) := [88]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration192 : (ctrenum selected192.prog).map realization192.numbering =
    numberedKernelEdges program192 :=
  Realization.map_numbering_of_heq (n := 94) (t := table192) (p := 0)
    {
      numbering := (index program192).symm
      map_eq := numbered192
      point_eq := by decide +kernel } reference192 (kernelEdges_heq program192)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract192 : (cfcontract selected192).map realization192.numbering =
    darts192 := by
  unfold cfcontract
  erw [← listMask_map, enumeration192]
  decide +kernel
theorem contractTrace192 (et : List Color) :
    (cfmap selected192).map.CcRingTrace (cfcontract selected192)
      (cfring selected192).reverse et ↔
      ∃ k : faces192.ContractAssignment darts192,
        et = trace (boundary192.reverse.map k.val) := by
  rw [realization192.ccRingTrace, contract192, cfring, List.reverse_reverse,
    realization192.ring, cpring192, faces192.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid192 : (cfmap selected192).map.ValidContract
    (cfring selected192) (cfcontract selected192) := by
  have hs : (contractCtree selected192).isSome = true := by decide +kernel
  cases hc : contractCtree selected192 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected219 : Config := { cf219 with contract := [28] }
def program219 : List Step := [
  .join, .rotate 12, .join, .rotate 1, .fork, .rotate 11,
  .join, .rotate 1, .fork, .rotate 10, .join, .rotate 1,
  .fork, .rotate 9, .join, .rotate 1, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 1,
  .fork, .rotate 7, .join, .rotate 7, .fork, .rotate 3,
  .fork, .rotate 4, .fork, .fork, .fork, .rotate 2,
  .fork]
theorem reference219 : evaluate program219 = cfmap selected219 := evaluate_eq _
def table219 : Data 98 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjmlonqp"
  nodes :=
    "\u0015\u001f\u0011R\u0013H\u001b)\u0017\u001c\u0019\u0010\u001aX\u001d\u0012" ++
    "%3!&#\u0016$`'\u0018/=+0- .d1\"9G5:7*8h;,CQ?DA4B_E6MWINK>L\\O@\u0014[SlUJ" ++
    "\u001ecYTPo]F(gaZ2keb<qifVpm^nj"
  faces :=
    "\u0012\u001b\u0014\u001f\u0010R\u0018%\u001a)\u0016\u001c\u001e\u0019\u0011X" ++
    "\"/$3 &(#\u0017`,9.=*02-!d6C8G4:<7+h@MBQ>DFA5_J\u0015LWHNPK?\\T\u0013V[IlZ" ++
    "\u001dSc^OEob'Ygf1akj;eqnU]pim"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered219 : numbered program219 = table219.map := by
  apply table219.eq_of_tables
  decide +kernel
def vertex219 : Fin 98 → Fin 22 := lookup
  ("NMNPNALKLQLMMQMPJIJRJKKRKQHGHSHIISIRFEFTFGGTGSDCDVDEEVETBABUBCCUCVAPAOAUPQPO" ++
  "VUVTQRQORSROSTSOUOUTTO")
def representative219 : Fin 22 → Fin 98 := lookupBase 16
  ("\u0015H?>54+*! \u0017\u0016\u0011\u0010U\u0013\u0019#-7KA")
def graph219 : SimpleGraph (Fin 22) :=
  ConfigurationFaceGraph.graph table219.map vertex219
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph219.Adj := by unfold graph219; infer_instance
def faces219 : ConfigurationFaceGraph.Presentation table219.map graph219 where
  vertex := vertex219
  representative := representative219
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 7) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization219 : Realization (cfmap selected219) table219 0 :=
  reference219 ▸
    ({
      numbering := (index program219).symm
      map_eq := numbered219
      point_eq := by decide +kernel } : Realization (evaluate program219) table219 0)
def ring219 : List (Fin 98) := [5, 0, 11, 6, 21, 16, 31, 26, 41, 36, 51, 46, 61, 56]
def boundary219 : List (Fin 22) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0]
theorem cpring219 : table219.map.cpring 0 = ring219 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace219 (et : List Color) :
    (cfmap selected219).map.RingTrace (cfring selected219).reverse et ↔
      KempeBoundarySplit.GraphTrace graph219 boundary219.reverse et := by
  rw [cfring, List.reverse_reverse, realization219.forwardRingTrace,
    cpring219, faces219.ringTrace_iff]
  rfl
def darts219 : List (Fin 98) := [92]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration219 : (ctrenum selected219.prog).map realization219.numbering =
    numberedKernelEdges program219 :=
  Realization.map_numbering_of_heq (n := 98) (t := table219) (p := 0)
    {
      numbering := (index program219).symm
      map_eq := numbered219
      point_eq := by decide +kernel } reference219 (kernelEdges_heq program219)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract219 : (cfcontract selected219).map realization219.numbering =
    darts219 := by
  unfold cfcontract
  erw [← listMask_map, enumeration219]
  decide +kernel
theorem contractTrace219 (et : List Color) :
    (cfmap selected219).map.CcRingTrace (cfcontract selected219)
      (cfring selected219).reverse et ↔
      ∃ k : faces219.ContractAssignment darts219,
        et = trace (boundary219.reverse.map k.val) := by
  rw [realization219.ccRingTrace, contract219, cfring, List.reverse_reverse,
    realization219.ring, cpring219, faces219.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid219 : (cfmap selected219).map.ValidContract
    (cfring selected219) (cfcontract selected219) := by
  have hs : (contractCtree selected219).isSome = true := by decide +kernel
  cases hc : contractCtree selected219 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected366 : Config := { cf366 with contract := [29] }
def program366 : List Step := [
  .join, .rotate 3, .join, .rotate 11, .join, .rotate 11,
  .fork, .rotate 9, .join, .rotate 1, .fork, .rotate 5,
  .join, .rotate 4, .join, .rotate 9, .join, .rotate 9,
  .join, .rotate 9, .fork, .rotate 8, .fork, .rotate 6,
  .fork, .fork, .fork, .fork, .rotate 3, .fork,
  .rotate 1, .fork]
theorem reference366 : evaluate program366 = cfmap selected366 := evaluate_eq _
def table366 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015/\u0011\"\u0013\u001c\u001b!\u0017L\u00190\u0016%\u001di\u001f\u0018" ++
    "\u0014S#\u001e+;',)\u0010*P-\u00125O1H3B&A7T9(6G=X?8<KC\\E>4cID\u001a`M2.WQ$" ++
    ":[UR@_YVFg]ZNdaJbhe^f "
  faces :=
    "\u0012+\u0014/\u0010\"\u0018\u001c\u001a!\u0016L\u001e\u0015 %\u0017i$\u0013" ++
    "\u001dS(6*;&,.)\u0011P2\u001b4O0H8<:A'T>B@G7XD5FK=\\J3CcN\u00191`R-#WV9Q[Z?U" ++
    "_^EYgbMIdfa]h\u001fe"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered366 : numbered program366 = table366.map := by
  apply table366.eq_of_tables
  decide +kernel
def vertex366 : Fin 90 → Fin 20 := lookup
  ("KJKNKLBABSBCALAMASLNLMIHIOIJJOJNDCDTDEHGHPHOGFGQGPFEFRFQETERCSCTNONMOPOMPQPM" ++
  "QRQMTSTRRSRMMS")
def representative366 : Fin 20 → Fin 90 := lookupBase 16
  ("\u0017\u0016\u001b05=7'&\u0011\u0010\u0015\u001f\u0013)9?E\u00193")
def graph366 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table366.map vertex366
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph366.Adj := by unfold graph366; infer_instance
def faces366 : ConfigurationFaceGraph.Presentation table366.map graph366 where
  vertex := vertex366
  representative := representative366
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization366 : Realization (cfmap selected366) table366 0 :=
  reference366 ▸
    ({
      numbering := (index program366).symm
      map_eq := numbered366
      point_eq := by decide +kernel } : Realization (evaluate program366) table366 0)
def ring366 : List (Fin 90) := [5, 0, 27, 22, 38, 44, 50, 37, 32, 11, 6, 12]
def boundary366 : List (Fin 20) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
theorem cpring366 : table366.map.cpring 0 = ring366 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace366 (et : List Color) :
    (cfmap selected366).map.RingTrace (cfring selected366).reverse et ↔
      KempeBoundarySplit.GraphTrace graph366 boundary366.reverse et := by
  rw [cfring, List.reverse_reverse, realization366.forwardRingTrace,
    cpring366, faces366.ringTrace_iff]
  rfl
def darts366 : List (Fin 90) := [75]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration366 : (ctrenum selected366.prog).map realization366.numbering =
    numberedKernelEdges program366 :=
  Realization.map_numbering_of_heq (n := 90) (t := table366) (p := 0)
    {
      numbering := (index program366).symm
      map_eq := numbered366
      point_eq := by decide +kernel } reference366 (kernelEdges_heq program366)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract366 : (cfcontract selected366).map realization366.numbering =
    darts366 := by
  unfold cfcontract
  erw [← listMask_map, enumeration366]
  decide +kernel
theorem contractTrace366 (et : List Color) :
    (cfmap selected366).map.CcRingTrace (cfcontract selected366)
      (cfring selected366).reverse et ↔
      ∃ k : faces366.ContractAssignment darts366,
        et = trace (boundary366.reverse.map k.val) := by
  rw [realization366.ccRingTrace, contract366, cfring, List.reverse_reverse,
    realization366.ring, cpring366, faces366.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid366 : (cfmap selected366).map.ValidContract
    (cfring selected366) (cfcontract selected366) := by
  have hs : (contractCtree selected366).isSome = true := by decide +kernel
  cases hc : contractCtree selected366 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected431 : Config := { cf431 with contract := [30] }
def program431 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 5,
  .join, .rotate 8, .join, .rotate 1, .join, .rotate 1,
  .fork, .rotate 3, .join, .rotate 9, .fork, .rotate 4,
  .join, .rotate 8, .join, .rotate 8, .fork, .rotate 3,
  .fork, .rotate 1, .fork, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 2, .fork, .rotate 1, .fork]
theorem reference431 : evaluate program431 = cfmap selected431 := evaluate_eq _
def table431 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015E\u0011\u001c\u0013\u0016\u001b\u001f\u0017&\u0019+\u0014S\u001d\u0018" ++
    "%5!<#6\u001aW',)1*[-2/ 0_3\";?7L9F$`=8\u0010KAPC\u0012@OGgIB:cMHDTQ\u001eRXU" ++
    "(V\\Y.Zi]4>daNbheJf^"
  faces :=
    "\u0012@\u0014E\u0010\u001c\u0018\u0015\u001a\u001f\u0016&\u001e\u0013\u0017S" ++
    "\"1$5 <(\u0019*W\u001b,.)0[+24/!_8%:?6L>#7`BFDK\u0011PH;JOAgN9GcRC\u001dTVQ'" ++
    "XZU-\\^Y3ib=MdfaIh]e"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered431 : numbered program431 = table431.map := by
  apply table431.eq_of_tables
  decide +kernel
def vertex431 : Fin 90 → Fin 20 := lookup
  ("KLKNKJIJIOIHJNJOEFEREDHOHPHGGPGQGFFQFRCDCTCBDRDTLALMLNABASAMBTBSNMNOOMOPPMPQ" ++
  "QMQRTRTSSRSMMR")
def representative431 : Fin 20 → Fin 90 := lookupBase 16
  ("A;6% !+\u001b\u0016\u0015\u0010\u0011C\u0013\u0019)/#I9")
def graph431 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table431.map vertex431
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph431.Adj := by unfold graph431; infer_instance
def faces431 : ConfigurationFaceGraph.Presentation table431.map graph431 where
  vertex := vertex431
  representative := representative431
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 8) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization431 : Realization (cfmap selected431) table431 0 :=
  reference431 ▸
    ({
      numbering := (index program431).symm
      map_eq := numbered431
      point_eq := by decide +kernel } : Realization (evaluate program431) table431 0)
def ring431 : List (Fin 90) := [5, 0, 48, 54, 43, 38, 21, 16, 33, 27, 11, 6]
def boundary431 : List (Fin 20) := [8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 10, 9]
theorem cpring431 : table431.map.cpring 0 = ring431 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace431 (et : List Color) :
    (cfmap selected431).map.RingTrace (cfring selected431).reverse et ↔
      KempeBoundarySplit.GraphTrace graph431 boundary431.reverse et := by
  rw [cfring, List.reverse_reverse, realization431.forwardRingTrace,
    cpring431, faces431.ringTrace_iff]
  rfl
def darts431 : List (Fin 90) := [76]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration431 : (ctrenum selected431.prog).map realization431.numbering =
    numberedKernelEdges program431 :=
  Realization.map_numbering_of_heq (n := 90) (t := table431) (p := 0)
    {
      numbering := (index program431).symm
      map_eq := numbered431
      point_eq := by decide +kernel } reference431 (kernelEdges_heq program431)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract431 : (cfcontract selected431).map realization431.numbering =
    darts431 := by
  unfold cfcontract
  erw [← listMask_map, enumeration431]
  decide +kernel
theorem contractTrace431 (et : List Color) :
    (cfmap selected431).map.CcRingTrace (cfcontract selected431)
      (cfring selected431).reverse et ↔
      ∃ k : faces431.ContractAssignment darts431,
        et = trace (boundary431.reverse.map k.val) := by
  rw [realization431.ccRingTrace, contract431, cfring, List.reverse_reverse,
    realization431.ring, cpring431, faces431.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid431 : (cfmap selected431).map.ValidContract
    (cfring selected431) (cfcontract selected431) := by
  have hs : (contractCtree selected431).isSome = true := by decide +kernel
  cases hc : contractCtree selected431 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected572 : Config := { cf572 with contract := [6] }
def program572 : List Step := [
  .join, .rotate 2, .join, .rotate 10, .fork, .rotate 8,
  .join, .rotate 1, .fork, .rotate 4, .join, .rotate 8,
  .fork, .rotate 5, .join, .rotate 1, .fork, .rotate 6,
  .join, .rotate 1, .fork, .rotate 5, .join, .rotate 1,
  .fork, .rotate 4, .join, .rotate 1, .fork, .rotate 3,
  .fork, .rotate 1, .fork]
theorem reference572 : evaluate program572 = cfmap selected572 := evaluate_eq _
def table572 : Data 86 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbed"
  nodes :=
    "\u0015)\u0011\u001c\u0013\u0016\u001b\u001f\u00170\u0019*\u0014e\u001d\u0018" ++
    "%9!&#\u0010$='\u0012/3+R-H\u001a\\1, C5:7\"8G;(4M?DA6BQE<>WINK@L[OF._SXUJVcY" ++
    "P2`]T^daZb\u001e"
  faces :=
    "\u0012%\u0014)\u0010\u001c\u0018\u0015\u001a\u001f\u00160\u001e\u0013\u0017e" ++
    "\"4$9 &(#\u0011=,\u001b.3*R2\u0019+\\6>8C!:<7'G@HBM5DFA;QJ/LW?NPKE[T-V_IXZUO" ++
    "c^1S`b]Yd\u001da"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered572 : numbered program572 = table572.map := by
  apply table572.eq_of_tables
  decide +kernel
def vertex572 : Fin 86 → Fin 19 := lookup
  ("KJKLKABABRBCALARIHIMIJJMJLDCDSDECRCSHGHNHMMNMLGFGOGNNONLFEFPFOOPOLESEQEPPQPL" ++
  "SRSQQRQLLR")
def representative572 : Fin 19 → Fin 86 := lookupBase 16
  ("\u0015\u0016\u001b*/?5! \u0011\u0010\u0013#7AKU\u0019-")
def graph572 : SimpleGraph (Fin 19) :=
  ConfigurationFaceGraph.graph table572.map vertex572
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph572.Adj := by unfold graph572; infer_instance
def faces572 : ConfigurationFaceGraph.Presentation table572.map graph572 where
  vertex := vertex572
  representative := representative572
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 9) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization572 : Realization (cfmap selected572) table572 0 :=
  reference572 ▸
    ({
      numbering := (index program572).symm
      map_eq := numbered572
      point_eq := by decide +kernel } : Realization (evaluate program572) table572 0)
def ring572 : List (Fin 86) := [5, 0, 21, 16, 36, 46, 56, 31, 26, 11, 6]
def boundary572 : List (Fin 19) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]
theorem cpring572 : table572.map.cpring 0 = ring572 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace572 (et : List Color) :
    (cfmap selected572).map.RingTrace (cfring selected572).reverse et ↔
      KempeBoundarySplit.GraphTrace graph572 boundary572.reverse et := by
  rw [cfring, List.reverse_reverse, realization572.forwardRingTrace,
    cpring572, faces572.ringTrace_iff]
  rfl
def darts572 : List (Fin 86) := [85]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration572 : (ctrenum selected572.prog).map realization572.numbering =
    numberedKernelEdges program572 :=
  Realization.map_numbering_of_heq (n := 86) (t := table572) (p := 0)
    {
      numbering := (index program572).symm
      map_eq := numbered572
      point_eq := by decide +kernel } reference572 (kernelEdges_heq program572)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract572 : (cfcontract selected572).map realization572.numbering =
    darts572 := by
  unfold cfcontract
  erw [← listMask_map, enumeration572]
  decide +kernel
theorem contractTrace572 (et : List Color) :
    (cfmap selected572).map.CcRingTrace (cfcontract selected572)
      (cfring selected572).reverse et ↔
      ∃ k : faces572.ContractAssignment darts572,
        et = trace (boundary572.reverse.map k.val) := by
  rw [realization572.ccRingTrace, contract572, cfring, List.reverse_reverse,
    realization572.ring, cpring572, faces572.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid572 : (cfmap selected572).map.ValidContract
    (cfring selected572) (cfcontract selected572) := by
  have hs : (contractCtree selected572).isSome = true := by decide +kernel
  cases hc : contractCtree selected572 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected577 : Config := { cf577 with contract := [29] }
def program577 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 4, .join, .rotate 5,
  .join, .rotate 9, .join, .rotate 9, .join, .rotate 9,
  .join, .rotate 9, .fork, .rotate 8, .fork, .rotate 6,
  .fork, .fork, .fork, .fork, .rotate 3, .fork,
  .rotate 1, .fork]
theorem reference577 : evaluate program577 = cfmap selected577 := evaluate_eq _
def table577 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015)\u0011\u001c\u0013\u0016\u001b\u001f\u0017L\u0019*\u0014i\u001d\u0018" ++
    "%5!&#\u0010$S'\u0012/O+H-B ;1P3\"0A7T926G=X?8<KC\\E>.cID\u001a`M,4WQ(:[UR@_Y" ++
    "VFg]ZNdaJbhe^f\u001e"
  faces :=
    "\u0012%\u0014)\u0010\u001c\u0018\u0015\u001a\u001f\u0016L\u001e\u0013\u0017i" ++
    "\"0$5 &(#\u0011S,\u001b.O*H264;!P8<:A1T>B@G7XD/FK=\\J-CcN\u0019+`R3'WV9Q[Z?U" ++
    "_^EYgbMIdfa]h\u001de"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered577 : numbered program577 = table577.map := by
  apply table577.eq_of_tables
  decide +kernel
def vertex577 : Fin 90 → Fin 20 := lookup
  ("LKLMLABABSBCAMASJIJNJKKNKMDCDTDEIHIOINHGHPHOGFGQGPFEFRFQETERCSCTNONMOPOMPQPM" ++
  "QRQMTSTRRSRMMS")
def representative577 : Fin 20 → Fin 90 := lookupBase 16
  ("\u0015\u0016\u001b*/=71! \u0011\u0010\u0013#39?E\u0019-")
def graph577 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table577.map vertex577
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph577.Adj := by unfold graph577; infer_instance
def faces577 : ConfigurationFaceGraph.Presentation table577.map graph577 where
  vertex := vertex577
  representative := representative577
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 9) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization577 : Realization (cfmap selected577) table577 0 :=
  reference577 ▸
    ({
      numbering := (index program577).symm
      map_eq := numbered577
      point_eq := by decide +kernel } : Realization (evaluate program577) table577 0)
def ring577 : List (Fin 90) := [5, 0, 21, 16, 32, 38, 44, 50, 31, 26, 11, 6]
def boundary577 : List (Fin 20) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]
theorem cpring577 : table577.map.cpring 0 = ring577 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace577 (et : List Color) :
    (cfmap selected577).map.RingTrace (cfring selected577).reverse et ↔
      KempeBoundarySplit.GraphTrace graph577 boundary577.reverse et := by
  rw [cfring, List.reverse_reverse, realization577.forwardRingTrace,
    cpring577, faces577.ringTrace_iff]
  rfl
def darts577 : List (Fin 90) := [75]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration577 : (ctrenum selected577.prog).map realization577.numbering =
    numberedKernelEdges program577 :=
  Realization.map_numbering_of_heq (n := 90) (t := table577) (p := 0)
    {
      numbering := (index program577).symm
      map_eq := numbered577
      point_eq := by decide +kernel } reference577 (kernelEdges_heq program577)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract577 : (cfcontract selected577).map realization577.numbering =
    darts577 := by
  unfold cfcontract
  erw [← listMask_map, enumeration577]
  decide +kernel
theorem contractTrace577 (et : List Color) :
    (cfmap selected577).map.CcRingTrace (cfcontract selected577)
      (cfring selected577).reverse et ↔
      ∃ k : faces577.ContractAssignment darts577,
        et = trace (boundary577.reverse.map k.val) := by
  rw [realization577.ccRingTrace, contract577, cfring, List.reverse_reverse,
    realization577.ring, cpring577, faces577.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid577 : (cfmap selected577).map.ValidContract
    (cfring selected577) (cfcontract selected577) := by
  have hs : (contractCtree selected577).isSome = true := by decide +kernel
  cases hc : contractCtree selected577 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected578 : Config := { cf578 with contract := [26] }
def program578 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 6, .join, .rotate 3,
  .join, .rotate 9, .join, .rotate 9, .fork, .rotate 7,
  .join, .rotate 8, .fork, .rotate 6, .fork, .fork,
  .fork, .rotate 4, .join, .rotate 4, .fork, .rotate 2,
  .fork, .fork]
theorem reference578 : evaluate program578 = cfmap selected578 := evaluate_eq _
def table578 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015)\u0011\u001c\u0013\u0016\u001b\u001f\u0017F\u0019@\u0014i\u001d\u0018" ++
    "%5!&#\u0010$M'\u0012/[+<-6 ;1J3\"0?7N92.R=8EIAVC*\u001a\\GB4QK(:UOL>cSPD_W`Y" ++
    ",Hd]XZgaT^hebf\u001e"
  faces :=
    "\u0012%\u0014)\u0010\u001c\u0018\u0015\u001a\u001f\u0016F\u001e\u0013\u0017i" ++
    "\"0$5 &(#\u0011M,E.[*<264;!J8/:?1N>-7RB\u001bDI@VH\u0019A\\L3'QP9KUT=OcXCZ_+" ++
    "`^GWdbYSgf]ah\u001de"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered578 : numbered program578 = table578.map := by
  apply table578.eq_of_tables
  decide +kernel
def vertex578 : Fin 90 → Fin 20 := lookup
  ("LKLMLABABSBCAMASJIJNJKKNKMFEFQFGIHIOINHGHPHOGQGPDCDTDECSCTNONMOPOMPQPMETEREQ" ++
  "TSTRQRQMRSRMMS")
def representative578 : Fin 20 → Fin 90 := lookupBase 16
  ("\u0015\u0016\u001b@+*/1! \u0011\u0010\u0013#39-Y\u0019C")
def graph578 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table578.map vertex578
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph578.Adj := by unfold graph578; infer_instance
def faces578 : ConfigurationFaceGraph.Presentation table578.map graph578 where
  vertex := vertex578
  representative := representative578
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 9) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization578 : Realization (cfmap selected578) table578 0 :=
  reference578 ▸
    ({
      numbering := (index program578).symm
      map_eq := numbered578
      point_eq := by decide +kernel } : Realization (evaluate program578) table578 0)
def ring578 : List (Fin 90) := [5, 0, 21, 16, 32, 38, 31, 26, 53, 48, 11, 6]
def boundary578 : List (Fin 20) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]
theorem cpring578 : table578.map.cpring 0 = ring578 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace578 (et : List Color) :
    (cfmap selected578).map.RingTrace (cfring selected578).reverse et ↔
      KempeBoundarySplit.GraphTrace graph578 boundary578.reverse et := by
  rw [cfring, List.reverse_reverse, realization578.forwardRingTrace,
    cpring578, faces578.ringTrace_iff]
  rfl
def darts578 : List (Fin 90) := [69]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration578 : (ctrenum selected578.prog).map realization578.numbering =
    numberedKernelEdges program578 :=
  Realization.map_numbering_of_heq (n := 90) (t := table578) (p := 0)
    {
      numbering := (index program578).symm
      map_eq := numbered578
      point_eq := by decide +kernel } reference578 (kernelEdges_heq program578)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract578 : (cfcontract selected578).map realization578.numbering =
    darts578 := by
  unfold cfcontract
  erw [← listMask_map, enumeration578]
  decide +kernel
theorem contractTrace578 (et : List Color) :
    (cfmap selected578).map.CcRingTrace (cfcontract selected578)
      (cfring selected578).reverse et ↔
      ∃ k : faces578.ContractAssignment darts578,
        et = trace (boundary578.reverse.map k.val) := by
  rw [realization578.ccRingTrace, contract578, cfring, List.reverse_reverse,
    realization578.ring, cpring578, faces578.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid578 : (cfmap selected578).map.ValidContract
    (cfring selected578) (cfcontract selected578) := by
  have hs : (contractCtree selected578).isSome = true := by decide +kernel
  cases hc : contractCtree selected578 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected580 : Config := { cf580 with contract := [6] }
def program580 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 7, .join, .rotate 2,
  .join, .rotate 9, .fork, .rotate 6, .join, .rotate 8,
  .fork, .rotate 6, .fork, .fork, .rotate 5, .join,
  .rotate 1, .fork, .rotate 4, .join, .rotate 1, .fork,
  .rotate 3, .fork, .rotate 1, .fork]
theorem reference580 : evaluate program580 = cfmap selected580 := evaluate_eq _
def table580 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015)\u0011\u001c\u0013\u0016\u001b\u001f\u0017@\u0019:\u0014i\u001d\u0018" ++
    "%5!&#\u0010$G'\u0012/Q+6-0 91D3\".H72?C;V=L\u001a`A<4KE(8UIF*[MRO,P_SJ>cW\\Y" ++
    "NZg]TBdaXbhe^f\u001e"
  faces :=
    "\u0012%\u0014)\u0010\u001c\u0018\u0015\u001a\u001f\u0016@\u001e\u0013\u0017i" ++
    "\"0$5 &(#\u0011G,L.Q*62/49!D8-1H<\u001b>C:VB\u0019;`F3'KJ7EUN?P[+RTOI_X=ZcM" ++
    "\\^YSgbAWdfa]h\u001de"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered580 : numbered program580 = table580.map := by
  apply table580.eq_of_tables
  decide +kernel
def vertex580 : Fin 90 → Fin 20 := lookup
  ("LKLMLABABSBCAMASJIJNJKKNKMGFGPGHIHIOINHPHODCDTDECSCTNONMOPOMFEFQFPPQPMETEREQ" ++
  "QRQMTSTRRSRMMS")
def representative580 : Fin 20 → Fin 90 := lookupBase 16
  ("\u0015\u0016\u001b:?+*/! \u0011\u0010\u0013#3-OY\u0019=")
def graph580 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table580.map vertex580
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph580.Adj := by unfold graph580; infer_instance
def faces580 : ConfigurationFaceGraph.Presentation table580.map graph580 where
  vertex := vertex580
  representative := representative580
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 9) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization580 : Realization (cfmap selected580) table580 0 :=
  reference580 ▸
    ({
      numbering := (index program580).symm
      map_eq := numbered580
      point_eq := by decide +kernel } : Realization (evaluate program580) table580 0)
def ring580 : List (Fin 90) := [5, 0, 21, 16, 32, 31, 26, 60, 47, 42, 11, 6]
def boundary580 : List (Fin 20) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]
theorem cpring580 : table580.map.cpring 0 = ring580 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace580 (et : List Color) :
    (cfmap selected580).map.RingTrace (cfring selected580).reverse et ↔
      KempeBoundarySplit.GraphTrace graph580 boundary580.reverse et := by
  rw [cfring, List.reverse_reverse, realization580.forwardRingTrace,
    cpring580, faces580.ringTrace_iff]
  rfl
def darts580 : List (Fin 90) := [89]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration580 : (ctrenum selected580.prog).map realization580.numbering =
    numberedKernelEdges program580 :=
  Realization.map_numbering_of_heq (n := 90) (t := table580) (p := 0)
    {
      numbering := (index program580).symm
      map_eq := numbered580
      point_eq := by decide +kernel } reference580 (kernelEdges_heq program580)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract580 : (cfcontract selected580).map realization580.numbering =
    darts580 := by
  unfold cfcontract
  erw [← listMask_map, enumeration580]
  decide +kernel
theorem contractTrace580 (et : List Color) :
    (cfmap selected580).map.CcRingTrace (cfcontract selected580)
      (cfring selected580).reverse et ↔
      ∃ k : faces580.ContractAssignment darts580,
        et = trace (boundary580.reverse.map k.val) := by
  rw [realization580.ccRingTrace, contract580, cfring, List.reverse_reverse,
    realization580.ring, cpring580, faces580.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid580 : (cfmap selected580).map.ValidContract
    (cfring selected580) (cfcontract selected580) := by
  have hs : (contractCtree selected580).isSome = true := by decide +kernel
  cases hc : contractCtree selected580 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected582 : Config := { cf582 with contract := [23] }
def program582 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 9,
  .join, .rotate 1, .fork, .rotate 8, .join, .rotate 1,
  .fork, .rotate 5, .join, .rotate 8, .fork, .rotate 6,
  .fork, .rotate 6, .join, .rotate 1, .fork, .rotate 5,
  .join, .rotate 1, .fork, .rotate 4, .join, .rotate 1,
  .fork, .rotate 3, .fork, .rotate 1, .fork]
theorem reference582 : evaluate program582 = cfmap selected582 := evaluate_eq _
def table582 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015)\u0011\u001c\u0013\u0016\u001b\u001f\u0017:\u00194\u0014i\u001d\u0018" ++
    "%3!&#\u0010$A'\u0012/G+0- .>1\"9=5V7L\u001a`;62K?(*QCHE,FUI@B[MRODP_SJ8cW\\Y" ++
    "NZg]T<daXbhe^f\u001e"
  faces :=
    "\u0012%\u0014)\u0010\u001c\u0018\u0015\u001a\u001f\u0016:\u001e\u0013\u0017i" ++
    "\"/$3 &(#\u0011A,B.G*02-!>6\u001b8=4V<\u00195`@1'KDLFQ+HJE?UN9P[CRTOI_X7ZcM" ++
    "\\^YSgb;Wdfa]h\u001de"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered582 : numbered program582 = table582.map := by
  apply table582.eq_of_tables
  decide +kernel
def vertex582 : Fin 90 → Fin 20 := lookup
  ("LKLMLABABSBCAMASJIJNJKKNKMHGHOHIIOINDCDTDECSCTNONMGFGPGOOPOMFEFQFPPQPMETEREQ" ++
  "QRQMTSTRRSRMMS")
def representative582 : Fin 20 → Fin 90 := lookupBase 16
  ("\u0015\u0016\u001b49C+*! \u0011\u0010\u0013#-EOY\u00197")
def graph582 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table582.map vertex582
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph582.Adj := by unfold graph582; infer_instance
def faces582 : ConfigurationFaceGraph.Presentation table582.map graph582 where
  vertex := vertex582
  representative := representative582
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 9) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization582 : Realization (cfmap selected582) table582 0 :=
  reference582 ▸
    ({
      numbering := (index program582).symm
      map_eq := numbered582
      point_eq := by decide +kernel } : Realization (evaluate program582) table582 0)
def ring582 : List (Fin 90) := [5, 0, 21, 16, 31, 26, 50, 60, 41, 36, 11, 6]
def boundary582 : List (Fin 20) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]
theorem cpring582 : table582.map.cpring 0 = ring582 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace582 (et : List Color) :
    (cfmap selected582).map.RingTrace (cfring selected582).reverse et ↔
      KempeBoundarySplit.GraphTrace graph582 boundary582.reverse et := by
  rw [cfring, List.reverse_reverse, realization582.forwardRingTrace,
    cpring582, faces582.ringTrace_iff]
  rfl
def darts582 : List (Fin 90) := [69]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration582 : (ctrenum selected582.prog).map realization582.numbering =
    numberedKernelEdges program582 :=
  Realization.map_numbering_of_heq (n := 90) (t := table582) (p := 0)
    {
      numbering := (index program582).symm
      map_eq := numbered582
      point_eq := by decide +kernel } reference582 (kernelEdges_heq program582)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract582 : (cfcontract selected582).map realization582.numbering =
    darts582 := by
  unfold cfcontract
  erw [← listMask_map, enumeration582]
  decide +kernel
theorem contractTrace582 (et : List Color) :
    (cfmap selected582).map.CcRingTrace (cfcontract selected582)
      (cfring selected582).reverse et ↔
      ∃ k : faces582.ContractAssignment darts582,
        et = trace (boundary582.reverse.map k.val) := by
  rw [realization582.ccRingTrace, contract582, cfring, List.reverse_reverse,
    realization582.ring, cpring582, faces582.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid582 : (cfmap selected582).map.ValidContract
    (cfring selected582) (cfcontract selected582) := by
  have hs : (contractCtree selected582).isSome = true := by decide +kernel
  cases hc : contractCtree selected582 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected585 : Config := { cf585 with contract := [30] }
def program585 : List Step := [
  .join, .rotate 2, .join, .rotate 12, .fork, .rotate 10,
  .join, .rotate 1, .fork, .rotate 9, .join, .rotate 1,
  .fork, .rotate 5, .join, .rotate 4, .join, .rotate 9,
  .join, .rotate 9, .join, .rotate 9, .fork, .rotate 8,
  .fork, .rotate 6, .fork, .fork, .fork, .fork,
  .rotate 3, .fork, .rotate 1, .fork]
theorem reference585 : evaluate program585 = cfmap selected585 := evaluate_eq _
def table585 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u0015)\u0011\u001c\u0013\u0016\u001b\u001f\u0017P\u00194\u0014m\u001d\u0018" ++
    "%3!&#\u0010$W'\u0012/?+0- .T1\"9S5L7F*E;X=,:KA\\C<@OG`IB8gMH\u001adQ62[U(>_Y" ++
    "VDc]ZJka^RheNflibj\u001e"
  faces :=
    "\u0012%\u0014)\u0010\u001c\u0018\u0015\u001a\u001f\u0016P\u001e\u0013\u0017m" ++
    "\"/$3 &(#\u0011W,:.?*02-!T6\u001b8S4L<@>E+XBFDK;\\H9JOA`N7GgR\u00195dV1'[Z=U" ++
    "_^CYcbI]kfQMhjeal\u001di"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered585 : numbered program585 = table585.map := by
  apply table585.eq_of_tables
  decide +kernel
def vertex585 : Fin 94 → Fin 21 := lookup
  ("MLMNMABABTBCANATKJKOKLLOLNIHIPIJJPJODCDUDEHGHQHPGFGRGQFEFSFREUESCTCUOPONPQPN" ++
  "QRQNRSRNUTUSSTSNNT")
def representative585 : Fin 21 → Fin 94 := lookupBase 16
  ("\u0015\u0016\u001b49A;+*! \u0011\u0010\u0013#-=CI\u00197")
def graph585 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table585.map vertex585
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph585.Adj := by unfold graph585; infer_instance
def faces585 : ConfigurationFaceGraph.Presentation table585.map graph585 where
  vertex := vertex585
  representative := representative585
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 9) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization585 : Realization (cfmap selected585) table585 0 :=
  reference585 ▸
    ({
      numbering := (index program585).symm
      map_eq := numbered585
      point_eq := by decide +kernel } : Realization (evaluate program585) table585 0)
def ring585 : List (Fin 94) := [5, 0, 21, 16, 31, 26, 42, 48, 54, 41, 36, 11, 6]
def boundary585 : List (Fin 21) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0]
theorem cpring585 : table585.map.cpring 0 = ring585 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace585 (et : List Color) :
    (cfmap selected585).map.RingTrace (cfring selected585).reverse et ↔
      KempeBoundarySplit.GraphTrace graph585 boundary585.reverse et := by
  rw [cfring, List.reverse_reverse, realization585.forwardRingTrace,
    cpring585, faces585.ringTrace_iff]
  rfl
def darts585 : List (Fin 94) := [79]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration585 : (ctrenum selected585.prog).map realization585.numbering =
    numberedKernelEdges program585 :=
  Realization.map_numbering_of_heq (n := 94) (t := table585) (p := 0)
    {
      numbering := (index program585).symm
      map_eq := numbered585
      point_eq := by decide +kernel } reference585 (kernelEdges_heq program585)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract585 : (cfcontract selected585).map realization585.numbering =
    darts585 := by
  unfold cfcontract
  erw [← listMask_map, enumeration585]
  decide +kernel
theorem contractTrace585 (et : List Color) :
    (cfmap selected585).map.CcRingTrace (cfcontract selected585)
      (cfring selected585).reverse et ↔
      ∃ k : faces585.ContractAssignment darts585,
        et = trace (boundary585.reverse.map k.val) := by
  rw [realization585.ccRingTrace, contract585, cfring, List.reverse_reverse,
    realization585.ring, cpring585, faces585.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid585 : (cfmap selected585).map.ValidContract
    (cfring selected585) (cfcontract selected585) := by
  have hs : (contractCtree selected585).isSome = true := by decide +kernel
  cases hc : contractCtree selected585 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected587 : Config := { cf587 with contract := [27] }
def program587 : List Step := [
  .join, .rotate 2, .join, .rotate 12, .fork, .rotate 10,
  .join, .rotate 1, .fork, .rotate 9, .join, .rotate 1,
  .fork, .rotate 7, .join, .rotate 2, .join, .rotate 9,
  .fork, .rotate 7, .join, .rotate 8, .fork, .rotate 6,
  .fork, .fork, .fork, .rotate 4, .join, .rotate 4,
  .fork, .rotate 2, .fork, .fork]
theorem reference587 : evaluate program587 = cfmap selected587 := evaluate_eq _
def table587 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u0015)\u0011\u001c\u0013\u0016\u001b\u001f\u0017J\u0019D\u0014m\u001d\u0018" ++
    "%3!&#\u0010$Q'\u0012/?+0- .N1\"9_5@7:*C;R=,8VA<IMEZG4\u001a`KF2UO(>YSPBgWTHc" ++
    "[d]6Lha\\^keXblifj\u001e"
  faces :=
    "\u0012%\u0014)\u0010\u001c\u0018\u0015\u001a\u001f\u0016J\u001e\u0013\u0017m" ++
    "\"/$3 &(#\u0011Q,:.?*02-!N6I8_4@<9>C+RB7;VF\u001bHMDZL\u0019E`P1'UT=OYXASg\\" ++
    "G^c5dbK[hf]Wkjael\u001di"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered587 : numbered program587 = table587.map := by
  apply table587.eq_of_tables
  decide +kernel
def vertex587 : Fin 94 → Fin 21 := lookup
  ("MLMNMABABTBCANATKJKOKLLOLNIHIPIJJPJOFEFRFGHGHQHPGRGQDCDUDECTCUOPONPQPNQRQNEU" ++
  "ESERUTUSRSRNSTSNNT")
def representative587 : Fin 21 → Fin 94 := lookupBase 16
  ("\u0015\u0016\u001bD549+*! \u0011\u0010\u0013#-=7]\u0019G")
def graph587 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table587.map vertex587
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph587.Adj := by unfold graph587; infer_instance
def faces587 : ConfigurationFaceGraph.Presentation table587.map graph587 where
  vertex := vertex587
  representative := representative587
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 9) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization587 : Realization (cfmap selected587) table587 0 :=
  reference587 ▸
    ({
      numbering := (index program587).symm
      map_eq := numbered587
      point_eq := by decide +kernel } : Realization (evaluate program587) table587 0)
def ring587 : List (Fin 94) := [5, 0, 21, 16, 31, 26, 42, 41, 36, 57, 52, 11, 6]
def boundary587 : List (Fin 21) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0]
theorem cpring587 : table587.map.cpring 0 = ring587 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace587 (et : List Color) :
    (cfmap selected587).map.RingTrace (cfring selected587).reverse et ↔
      KempeBoundarySplit.GraphTrace graph587 boundary587.reverse et := by
  rw [cfring, List.reverse_reverse, realization587.forwardRingTrace,
    cpring587, faces587.ringTrace_iff]
  rfl
def darts587 : List (Fin 94) := [73]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration587 : (ctrenum selected587.prog).map realization587.numbering =
    numberedKernelEdges program587 :=
  Realization.map_numbering_of_heq (n := 94) (t := table587) (p := 0)
    {
      numbering := (index program587).symm
      map_eq := numbered587
      point_eq := by decide +kernel } reference587 (kernelEdges_heq program587)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract587 : (cfcontract selected587).map realization587.numbering =
    darts587 := by
  unfold cfcontract
  erw [← listMask_map, enumeration587]
  decide +kernel
theorem contractTrace587 (et : List Color) :
    (cfmap selected587).map.CcRingTrace (cfcontract selected587)
      (cfring selected587).reverse et ↔
      ∃ k : faces587.ContractAssignment darts587,
        et = trace (boundary587.reverse.map k.val) := by
  rw [realization587.ccRingTrace, contract587, cfring, List.reverse_reverse,
    realization587.ring, cpring587, faces587.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid587 : (cfmap selected587).map.ValidContract
    (cfring selected587) (cfcontract selected587) := by
  have hs : (contractCtree selected587).isSome = true := by decide +kernel
  cases hc : contractCtree selected587 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected598 : Config := { cf598 with contract := [30] }
def program598 : List Step := [
  .join, .rotate 2, .join, .rotate 11, .fork, .rotate 6,
  .join, .rotate 7, .join, .rotate 1, .join, .rotate 1,
  .join, .rotate 1, .fork, .rotate 3, .join, .rotate 9,
  .fork, .rotate 3, .join, .rotate 8, .fork, .rotate 3,
  .fork, .rotate 1, .fork, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 2, .fork, .rotate 1, .fork]
theorem reference598 : evaluate program598 = cfmap selected598 := evaluate_eq _
def table598 : Data 90 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfih"
  nodes :=
    "\u0015K\u0011\u001c\u0013\u0016\u001b\u001f\u0017&\u0019+\u0014P\u001d\u0018" ++
    "%;!B#<\u001aS',)1*W-2/70[385 6_9\"AE=L?F$`C>\u0010OGgI\u0012@cMH\u001eTQ(RXU" ++
    ".V\\Y4Zi]:DdaNbheJf^"
  faces :=
    "\u0012F\u0014K\u0010\u001c\u0018\u0015\u001a\u001f\u0016&\u001e\u0013\u0017P" ++
    "\"7$; B(\u0019*S\u001b,.)0W+24/6[18:5!_>%@E<LD#=`HAJO\u0011gN?GcR\u001d'TVQ-" ++
    "XZU3\\^Y9ibCMdfaIh]e"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered598 : numbered program598 = table598.map := by
  apply table598.eq_of_tables
  decide +kernel
def vertex598 : Fin 90 → Fin 20 := lookup
  ("LALMLKJKJNJIKMKNEFEREDINIOIHHOHPHGGPGQGFFQFRCDCTCBDRDTABASAMBTBSNMNOOMOPPMPQ" ++
  "QMQRTRTSSRSMMR")
def representative598 : Fin 20 → Fin 90 := lookupBase 16
  ("\u0011A<% !1+\u001b\u0016\u0015\u0010\u0013\u0019)/5#I?")
def graph598 : SimpleGraph (Fin 20) :=
  ConfigurationFaceGraph.graph table598.map vertex598
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph598.Adj := by unfold graph598; infer_instance
def faces598 : ConfigurationFaceGraph.Presentation table598.map graph598 where
  vertex := vertex598
  representative := representative598
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 9) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization598 : Realization (cfmap selected598) table598 0 :=
  reference598 ▸
    ({
      numbering := (index program598).symm
      map_eq := numbered598
      point_eq := by decide +kernel } : Realization (evaluate program598) table598 0)
def ring598 : List (Fin 90) := [5, 0, 54, 49, 44, 21, 16, 39, 33, 27, 11, 6]
def boundary598 : List (Fin 20) := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 10]
theorem cpring598 : table598.map.cpring 0 = ring598 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace598 (et : List Color) :
    (cfmap selected598).map.RingTrace (cfring selected598).reverse et ↔
      KempeBoundarySplit.GraphTrace graph598 boundary598.reverse et := by
  rw [cfring, List.reverse_reverse, realization598.forwardRingTrace,
    cpring598, faces598.ringTrace_iff]
  rfl
def darts598 : List (Fin 90) := [76]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration598 : (ctrenum selected598.prog).map realization598.numbering =
    numberedKernelEdges program598 :=
  Realization.map_numbering_of_heq (n := 90) (t := table598) (p := 0)
    {
      numbering := (index program598).symm
      map_eq := numbered598
      point_eq := by decide +kernel } reference598 (kernelEdges_heq program598)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract598 : (cfcontract selected598).map realization598.numbering =
    darts598 := by
  unfold cfcontract
  erw [← listMask_map, enumeration598]
  decide +kernel
theorem contractTrace598 (et : List Color) :
    (cfmap selected598).map.CcRingTrace (cfcontract selected598)
      (cfring selected598).reverse et ↔
      ∃ k : faces598.ContractAssignment darts598,
        et = trace (boundary598.reverse.map k.val) := by
  rw [realization598.ccRingTrace, contract598, cfring, List.reverse_reverse,
    realization598.ring, cpring598, faces598.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid598 : (cfmap selected598).map.ValidContract
    (cfring selected598) (cfcontract selected598) := by
  have hs : (contractCtree selected598).isSome = true := by decide +kernel
  cases hc : contractCtree selected598 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


def selected603 : Config := { cf603 with contract := [31] }
def program603 : List Step := [
  .join, .rotate 2, .join, .rotate 12, .fork, .rotate 3,
  .join, .rotate 11, .fork, .rotate 5, .join, .rotate 8,
  .join, .rotate 1, .join, .rotate 1, .fork, .rotate 3,
  .join, .rotate 9, .fork, .rotate 3, .join, .rotate 8,
  .fork, .rotate 3, .fork, .rotate 1, .fork, .rotate 1,
  .fork, .rotate 1, .fork, .rotate 2, .fork, .rotate 1,
  .fork]
theorem reference603 : evaluate program603 = cfmap selected603 := evaluate_eq _
def table603 : Data 94 where
  base := 16
  edges :=
    "\u0011\u0010\u0013\u0012\u0015\u0014\u0017\u0016\u0019\u0018\u001b\u001a" ++
    "\u001d\u001c\u001f\u001e! #\"%$'&)(+*-,/.1032547698;:=<?>A@CBEDGFIHKJMLONQPS" ++
    "RUTWVYX[Z]\\_^a`cbedgfihkjml"
  nodes :=
    "\u0015O\u0011\u001c\u0013\u0016\u001b\u001f\u0017&\u0019 \u0014T\u001d\u0018" ++
    "%)!0#5\u001aW'\"/?+F-@$[163;4_7<9*:c=,EIAPCJ.dGB\u0010SKkM\u0012DgQL\u001eXU" ++
    "(V\\Y2Z`]8^ma>HheRfliNjb"
  faces :=
    "\u0012J\u0014O\u0010\u001c\u0018\u0015\u001a\u001f\u0016&\u001e\u0013\u0017T" ++
    "\"\u001b$) 0(\u0019!W,;.?*F2#4[%683:_5<>9+cB/DI@PH-AdLENS\u0011kRCKgV\u001d'" ++
    "XZU1\\^Y7`b]=mfGQhjeMlai"
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered603 : numbered program603 = table603.map := by
  apply table603.eq_of_tables
  decide +kernel
def vertex603 : Fin 94 → Fin 21 := lookup
  ("MAMNMLKLKOKJLNLOIJIPIHJOJPEFESEDHPHQHGGQGRGFFRFSCDCUCBDSDUABATANBUBTONOPPNPQ" ++
  "QNQRRNRSUSUTTSTNNS")
def representative603 : Fin 21 → Fin 94 := lookupBase 16
  ("\u0011E@/*+5% \u001b\u0016\u0015\u0010\u0013\u0019#39-MC")
def graph603 : SimpleGraph (Fin 21) :=
  ConfigurationFaceGraph.graph table603.map vertex603
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph603.Adj := by unfold graph603; infer_instance
def faces603 : ConfigurationFaceGraph.Presentation table603.map graph603 where
  vertex := vertex603
  representative := representative603
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := 9) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization603 : Realization (cfmap selected603) table603 0 :=
  reference603 ▸
    ({
      numbering := (index program603).symm
      map_eq := numbered603
      point_eq := by decide +kernel } : Realization (evaluate program603) table603 0)
def ring603 : List (Fin 94) := [5, 0, 58, 53, 48, 31, 26, 43, 37, 21, 16, 11, 6]
def boundary603 : List (Fin 21) := [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 12, 11]
theorem cpring603 : table603.map.cpring 0 = ring603 := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace603 (et : List Color) :
    (cfmap selected603).map.RingTrace (cfring selected603).reverse et ↔
      KempeBoundarySplit.GraphTrace graph603 boundary603.reverse et := by
  rw [cfring, List.reverse_reverse, realization603.forwardRingTrace,
    cpring603, faces603.ringTrace_iff]
  rfl
def darts603 : List (Fin 94) := [80]
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration603 : (ctrenum selected603.prog).map realization603.numbering =
    numberedKernelEdges program603 :=
  Realization.map_numbering_of_heq (n := 94) (t := table603) (p := 0)
    {
      numbering := (index program603).symm
      map_eq := numbered603
      point_eq := by decide +kernel } reference603 (kernelEdges_heq program603)
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract603 : (cfcontract selected603).map realization603.numbering =
    darts603 := by
  unfold cfcontract
  erw [← listMask_map, enumeration603]
  decide +kernel
theorem contractTrace603 (et : List Color) :
    (cfmap selected603).map.CcRingTrace (cfcontract selected603)
      (cfring selected603).reverse et ↔
      ∃ k : faces603.ContractAssignment darts603,
        et = trace (boundary603.reverse.map k.val) := by
  rw [realization603.ccRingTrace, contract603, cfring, List.reverse_reverse,
    realization603.ring, cpring603, faces603.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid603 : (cfmap selected603).map.ValidContract
    (cfring selected603) (cfcontract selected603) := by
  have hs : (contractCtree selected603).isSome = true := by decide +kernel
  cases hc : contractCtree selected603 with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1


end FourColor.SkeletonThirdInputs
