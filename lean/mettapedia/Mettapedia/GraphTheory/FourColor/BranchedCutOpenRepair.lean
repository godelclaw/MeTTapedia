import Mettapedia.GraphTheory.FourColor.FullereneB00ColourContract
import Mettapedia.GraphTheory.FourColor.KempePaletteRigidity
import Mettapedia.GraphTheory.FourColor.GoertzelV24PortTangleCommonKempeWeb
import Mettapedia.GraphTheory.FourColor.CubicRotationByteCertificate
import Mettapedia.GraphTheory.FourColor.DualTruncateMapGeometry
import Mettapedia.GraphTheory.FourColor.RotationPatchCommands
import Mettapedia.GraphTheory.OrbitCountSplitting

/-! # An actual branched reconstruction needs cut-open repair

A literal twenty-eight-vertex smaller map has a proper colouring in which
each pair of colours forms one spanning cycle. Every finite whole-map Kempe
history therefore only permutes its colours, and its eight observed ports
never admit the B₀,₀ patch. This is a failure of whole-map Kempe-only repair
for this specified replacement, not noncolourability or a general obstruction
to compositional proofs.

Removing the two replacement stars and exposing the joined edge gives the
same twenty-six-vertex exterior with eight ports. Two actual exterior
component switches share their intermediate field. The resulting joint word
extends through the twelve-vertex patch to the literal thirty-eight-vertex
target. All original exterior edges, stars and cyclic orders are retained.
-/

namespace Mettapedia.GraphTheory.FourColor.BranchedCutOpenRepair

open scoped Matrix
open CubicRotationByteCertificate
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb
open GoertzelV24HexagonPairingTargetAwareBoundary
open FullereneB00ColourContract
open KempeChainCertificate KempePaletteRigidity

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

noncomputable section

def sourceCode : Code 28 42 where
  neighbours := { size := 84, pages := fun page => if page = 0 then ByteArray.mk #[26,0,7,0,18,0,22,0,2,0,16,0,1,0,6,0,3,0,2,0,4,0,17,0,3,0,5,0,10,0,4,0,6,0,8,0,5,0,2,0,14,0,13,0,0,0,8,0,7,0,9,0,5,0,8,0,26,0,10,0,9,0,11,0,4,0,10,0,25,0,12,0,17,0,11,0,27,0,19,0,7,0,14,0,13,0,6,0,21,0,23,0,16,0,27,0,15,0,1,0,17,0,16,0,3,0,12,0,24,0,0,0,19,0,18,0,13,0,20,0,19,0,21,0,24,0,20,0] else if page = 1 then ByteArray.mk #[14,0,22,0,21,0,1,0,23,0,22,0,15,0,24,0,23,0,18,0,20,0,27,0,11,0,26,0,0,0,25,0,9,0,15,0,12,0,25,0] else ByteArray.empty }
  edges := { size := 84, pages := fun page => if page = 0 then ByteArray.mk #[2,0,0,0,1,0,5,0,3,0,4,0,3,0,7,0,6,0,6,0,8,0,9,0,8,0,10,0,11,0,10,0,12,0,13,0,12,0,7,0,14,0,16,0,0,0,15,0,15,0,17,0,13,0,17,0,19,0,18,0,18,0,20,0,11,0,20,0,22,0,21,0,23,0,21,0,24,0,26,0,16,0,25,0,25,0,14,0,27,0,29,0,28,0,30,0,28,0,4,0,31,0,31,0,9,0,23,0,33,0,1,0,32,0,32,0,26,0,34,0,34,0,35,0,36,0,35,0] else if page = 1 then ByteArray.mk #[27,0,37,0,37,0,5,0,38,0,38,0,29,0,39,0,39,0,33,0,36,0,41,0,22,0,40,0,2,0,40,0,19,0,30,0,24,0,41,0] else ByteArray.empty }
  mates := { size := 84, pages := fun page => if page = 0 then ByteArray.mk #[78,0,22,0,55,0,67,0,6,0,49,0,4,0,19,0,9,0,8,0,12,0,52,0,10,0,15,0,32,0,13,0,18,0,26,0,16,0,7,0,43,0,40,0,1,0,24,0,23,0,27,0,17,0,25,0,80,0,30,0,29,0,33,0,14,0,31,0,76,0,37,0,53,0,35,0,82,0,58,0,21,0,42,0,41,0,20,0,64,0,70,0,48,0,81,0,46,0,5,0,51,0,50,0,11,0,36,0,73,0,2,0,57,0,56,0,39,0,60,0,59,0,63,0,74,0,61,0] else if page = 1 then ByteArray.mk #[44,0,66,0,65,0,3,0,69,0,68,0,45,0,72,0,71,0,54,0,62,0,83,0,34,0,79,0,0,0,77,0,28,0,47,0,38,0,75,0] else ByteArray.empty }
  representatives := { size := 42, pages := fun page => if page = 0 then ByteArray.mk #[1,0,2,0,0,0,4,0,5,0,3,0,8,0,7,0,10,0,11,0,13,0,14,0,16,0,17,0,20,0,23,0,21,0,25,0,29,0,28,0,31,0,35,0,34,0,36,0,38,0,41,0,39,0,44,0,46,0,45,0,47,0,50,0,56,0,54,0,59,0,61,0,62,0,65,0,68,0,71,0,77,0,75,0] else ByteArray.empty }

theorem sourceCode_valid : sourceCode.Valid := by decide +kernel
abbrev source := sourceCode.rotation sourceCode_valid

def targetCode : Code 38 57 where
  neighbours := { size := 114, pages := fun page => if page = 0 then ByteArray.mk #[26,0,7,0,18,0,22,0,2,0,16,0,1,0,6,0,3,0,2,0,4,0,17,0,3,0,5,0,10,0,4,0,6,0,8,0,5,0,2,0,14,0,13,0,0,0,8,0,7,0,9,0,5,0,8,0,37,0,10,0,9,0,11,0,4,0,10,0,25,0,12,0,17,0,11,0,32,0,19,0,7,0,14,0,13,0,6,0,21,0,23,0,16,0,31,0,15,0,1,0,17,0,16,0,3,0,12,0,28,0,0,0,19,0,18,0,13,0,20,0,19,0,21,0,24,0,20,0] else if page = 1 then ByteArray.mk #[14,0,22,0,21,0,1,0,23,0,22,0,15,0,24,0,23,0,29,0,20,0,33,0,11,0,36,0,37,0,0,0,27,0,26,0,28,0,35,0,27,0,18,0,29,0,28,0,24,0,30,0,29,0,31,0,34,0,30,0,15,0,32,0,31,0,12,0,33,0,32,0,25,0,34,0,33,0,35,0,30,0,34,0,36,0,27,0,35,0,25,0,37,0,36,0,9,0,26,0] else ByteArray.empty }
  edges := { size := 114, pages := fun page => if page = 0 then ByteArray.mk #[2,0,0,0,1,0,5,0,3,0,4,0,3,0,7,0,6,0,6,0,8,0,9,0,8,0,10,0,11,0,10,0,12,0,13,0,12,0,7,0,14,0,16,0,0,0,15,0,15,0,17,0,13,0,17,0,19,0,18,0,18,0,20,0,11,0,20,0,22,0,21,0,23,0,21,0,24,0,26,0,16,0,25,0,25,0,14,0,27,0,29,0,28,0,30,0,28,0,4,0,31,0,31,0,9,0,23,0,33,0,1,0,32,0,32,0,26,0,34,0,34,0,35,0,36,0,35,0] else if page = 1 then ByteArray.mk #[27,0,37,0,37,0,5,0,38,0,38,0,29,0,39,0,39,0,40,0,36,0,41,0,22,0,42,0,44,0,2,0,43,0,43,0,45,0,46,0,45,0,33,0,47,0,47,0,40,0,48,0,48,0,49,0,50,0,49,0,30,0,51,0,51,0,24,0,52,0,52,0,41,0,53,0,53,0,54,0,50,0,54,0,55,0,46,0,55,0,42,0,56,0,56,0,19,0,44,0] else ByteArray.empty }
  mates := { size := 114, pages := fun page => if page = 0 then ByteArray.mk #[79,0,22,0,55,0,67,0,6,0,49,0,4,0,19,0,9,0,8,0,12,0,52,0,10,0,15,0,32,0,13,0,18,0,26,0,16,0,7,0,43,0,40,0,1,0,24,0,23,0,27,0,17,0,25,0,112,0,30,0,29,0,33,0,14,0,31,0,76,0,37,0,53,0,35,0,97,0,58,0,21,0,42,0,41,0,20,0,64,0,70,0,48,0,94,0,46,0,5,0,51,0,50,0,11,0,36,0,85,0,2,0,57,0,56,0,39,0,60,0,59,0,63,0,74,0,61,0] else if page = 1 then ByteArray.mk #[44,0,66,0,65,0,3,0,69,0,68,0,45,0,72,0,71,0,88,0,62,0,100,0,34,0,109,0,113,0,0,0,81,0,80,0,84,0,107,0,82,0,54,0,87,0,86,0,73,0,90,0,89,0,93,0,104,0,91,0,47,0,96,0,95,0,38,0,99,0,98,0,75,0,102,0,101,0,105,0,92,0,103,0,108,0,83,0,106,0,77,0,111,0,110,0,28,0,78,0] else ByteArray.empty }
  representatives := { size := 57, pages := fun page => if page = 0 then ByteArray.mk #[1,0,2,0,0,0,4,0,5,0,3,0,8,0,7,0,10,0,11,0,13,0,14,0,16,0,17,0,20,0,23,0,21,0,25,0,29,0,28,0,31,0,35,0,34,0,36,0,38,0,41,0,39,0,44,0,46,0,45,0,47,0,50,0,56,0,54,0,59,0,61,0,62,0,65,0,68,0,71,0,73,0,75,0,77,0,80,0,78,0,82,0,83,0,86,0,89,0,91,0,92,0,95,0,98,0,101,0,103,0,106,0,110,0] else ByteArray.empty }

theorem targetCode_valid : targetCode.Valid := by decide +kernel
abbrev target := targetCode.rotation targetCode_valid

def sourceStart : Fin 42 → Fin 28 := ![0,0,0,1,1,1,2,2,3,3,4,4,5,5,6,7,7,8,9,9,10,11,11,12,12,13,13,14,15,15,15,16,18,18,19,20,20,21,22,23,25,25]
def sourceEnd : Fin 42 → Fin 28 := ![7,18,26,2,16,22,3,6,4,17,5,10,6,8,14,8,13,9,10,26,11,12,25,17,27,14,19,21,16,23,27,17,19,24,20,21,24,22,23,24,26,27]

theorem source_endpoints : ∀ e, source.endpoints e = {sourceStart e,sourceEnd e} := by
  decide +kernel

/-- The actual edge-adjacency graph, presented by its retained endpoint pairs. -/
def line : SimpleGraph (Fin 42) where
  Adj e f := e ≠ f ∧ (sourceStart e = sourceStart f ∨ sourceStart e = sourceEnd f ∨
    sourceEnd e = sourceStart f ∨ sourceEnd e = sourceEnd f)
  symm := ⟨by intro e f; simp only [ne_comm]; tauto⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel line.Adj := by unfold line; infer_instance

theorem line_fidelity : line = source.edgeAdjacencyGraph := by
  ext e f
  simp only [RotationSystem.edgeAdjacencyGraph_adj_iff,source_endpoints,
    Finset.mem_insert,Finset.mem_singleton]
  change (e ≠ f ∧ _) ↔ (e ≠ f ∧ _)
  constructor
  · rintro ⟨hne,h | h | h | h⟩
    · exact ⟨hne,sourceStart e,Or.inl rfl,Or.inl h⟩
    · exact ⟨hne,sourceStart e,Or.inl rfl,Or.inr h⟩
    · exact ⟨hne,sourceEnd e,Or.inr rfl,Or.inl h⟩
    · exact ⟨hne,sourceEnd e,Or.inr rfl,Or.inr h⟩
  · rintro ⟨hne,v,hve,hvf⟩
    rcases hve with hve | hve <;> rcases hvf with hvf | hvf
    · exact ⟨hne,Or.inl (hve.symm.trans hvf)⟩
    · exact ⟨hne,Or.inr (Or.inl (hve.symm.trans hvf))⟩
    · exact ⟨hne,Or.inr (Or.inr (Or.inl (hve.symm.trans hvf)))⟩
    · exact ⟨hne,Or.inr (Or.inr (Or.inr (hve.symm.trans hvf)))⟩

def sourceColours : Fin 42 → Fin 3 := ![1,2,0,0,2,1,2,1,0,1,1,2,2,0,0,2,0,1,0,2,1,0,2,2,1,1,2,2,1,0,2,0,1,0,0,1,2,0,2,1,1,0]

def sourceColouring : line.Coloring (Fin 3) := .mk sourceColours (by
  have finite : ∀ e f, line.Adj e f → sourceColours e ≠ sourceColours f := by
    decide +kernel
  exact fun e f h => finite e f h)

def chain (a b : Fin 3) : List (Fin 42) :=
  if a = b then [] else
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then [0,16,25,14,7,3,5,37,35,34,32,33,39,29,28,31,9,8,10,13,17,18,20,21,24,41,40,2] else
  if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then [1,33,36,34,26,16,15,13,12,14,27,37,38,29,30,41,22,21,23,31,4,3,6,8,11,18,19,2] else
  [0,15,17,19,40,22,20,11,10,12,7,6,9,23,24,30,28,4,5,38,39,36,35,27,25,26,32,1]

theorem chain_connected : ∀ a b, a ≠ b → (chain a b).IsChain line.Adj := by
  decide +kernel

theorem chain_support : ∀ a b, a ≠ b → ∀ e,
    e ∈ chain a b ↔ sourceColours e = a ∨ sourceColours e = b := by
  decide +kernel

def colour : Fin 3 → Color := ![red,blue,purple]
theorem colour_injective : Function.Injective colour := by decide +kernel
theorem colour_nonzero : ∀ i, colour i ≠ 0 := by decide +kernel
def observedEdges : Fin 8 → Fin 42 := ![19,40,41,24,30,33,33,2]
def observed (C : line.Coloring (Fin 3)) : Word := fun p => colour (C (observedEdges p))

theorem history_palette {C : line.Coloring (Fin 3)} (h : History sourceColouring C) :
    PaletteOrbit sourceColours C :=
  history_paletteOrbit sourceColours chain chain_connected chain_support h
    ⟨Equiv.refl _,fun _ => rfl⟩

/-- Every finite adaptive whole-map Kempe history fails this patch contract. -/
theorem whole_history_no_extension {C : line.Coloring (Fin 3)}
    (history : History sourceColouring C) : IsEmpty (Col patch (observed C)) := by
  obtain ⟨π,hπ⟩ := history_palette history
  have hword : observed C = failedWord (colour (π 0)) (colour (π 1)) (colour (π 2)) := by
    funext p
    change colour (C (observedEdges p)) = _
    rw [hπ]
    fin_cases p <;> rfl
  rw [hword]
  apply failed_no_extension
  refine ⟨colour_nonzero _,colour_nonzero _,colour_nonzero _,?_,?_,?_⟩
  all_goals
    apply colour_injective.ne
    apply π.injective.ne
    decide

abbrev OutsideI := Fin 35 × Bool
abbrev OutsideD := OutsideI ⊕ Fin 8
def outsideStart : Fin 35 → Fin 26 := ![0,0,1,1,1,2,2,3,3,4,4,5,5,6,7,7,8,9,10,11,11,12,13,13,14,15,15,16,18,19,20,20,21,22,23]
def outsideEnd : Fin 35 → Fin 26 := ![7,18,2,16,22,3,6,4,17,5,10,6,8,14,8,13,9,10,11,12,25,17,14,19,21,16,23,17,19,20,21,24,22,23,24]
def outsidePort : Fin 8 → Fin 26 := ![9,25,25,12,15,24,18,0]
def outsideVertex : OutsideD → Fin 26
  | .inl (e,b) => if b then outsideEnd e else outsideStart e
  | .inr p => outsidePort p
def outside : PortTangle (Fin 26) OutsideI (Fin 8) where
  vert := outsideVertex
  alpha := FullereneL0ColourContract.flip
  alpha_involutive := by rintro ⟨e,b⟩; cases b <;> rfl
  alpha_fixfree := by rintro ⟨e,b⟩; cases b <;> simp [FullereneL0ColourContract.flip]
  no_self_loops := by decide +kernel

def outsideStar (s : Fin 26 × Fin 3) : OutsideD :=
  ![![.inr 7,.inl (0,false),.inl (1,false)],![.inl (4,false),.inl (2,false),.inl (3,false)],![.inl (2,true),.inl (6,false),.inl (5,false)],![.inl (5,true),.inl (7,false),.inl (8,false)],![.inl (7,true),.inl (9,false),.inl (10,false)],![.inl (9,true),.inl (11,false),.inl (12,false)],![.inl (11,true),.inl (6,true),.inl (13,false)],![.inl (15,false),.inl (0,true),.inl (14,false)],![.inl (14,true),.inl (16,false),.inl (12,true)],![.inl (16,true),.inr 0,.inl (17,false)],![.inl (17,true),.inl (18,false),.inl (10,true)],![.inl (18,true),.inl (20,false),.inl (19,false)],![.inl (21,false),.inl (19,true),.inr 3],![.inl (23,false),.inl (15,true),.inl (22,false)],![.inl (22,true),.inl (13,true),.inl (24,false)],![.inl (26,false),.inl (25,false),.inr 4],![.inl (25,true),.inl (3,true),.inl (27,false)],![.inl (27,true),.inl (8,true),.inl (21,true)],![.inr 6,.inl (1,true),.inl (28,false)],![.inl (28,true),.inl (23,true),.inl (29,false)],![.inl (29,true),.inl (30,false),.inl (31,false)],![.inl (30,true),.inl (24,true),.inl (32,false)],![.inl (32,true),.inl (4,true),.inl (33,false)],![.inl (33,true),.inl (26,true),.inl (34,false)],![.inl (34,true),.inr 5,.inl (31,true)],![.inr 2,.inl (20,true),.inr 1]] s.1 s.2
def outsideSlot : OutsideD → Fin 26 × Fin 3
  | .inl (e,false) => ![(0,1),(0,2),(1,1),(1,2),(1,0),(2,2),(2,1),(3,1),(3,2),(4,1),(4,2),(5,1),(5,2),(6,2),(7,2),(7,0),(8,1),(9,2),(10,1),(11,2),(11,1),(12,0),(13,2),(13,0),(14,2),(15,1),(15,0),(16,2),(18,2),(19,2),(20,1),(20,2),(21,2),(22,2),(23,2)] e
  | .inl (e,true) => ![(7,1),(18,1),(2,0),(16,1),(22,1),(3,0),(6,1),(4,0),(17,1),(5,0),(10,2),(6,0),(8,2),(14,1),(8,0),(13,1),(9,0),(10,0),(11,0),(12,1),(25,1),(17,2),(14,0),(19,1),(21,1),(16,0),(23,1),(17,0),(19,0),(20,0),(21,0),(24,2),(22,0),(23,0),(24,0)] e
  | .inr p => ![(9,1),(25,2),(25,0),(12,2),(15,2),(24,1),(18,0),(0,0)] p
def outsideCoords : OutsideD ≃ Fin 26 × Fin 3 where
  toFun := outsideSlot
  invFun := outsideStar
  left_inv := by decide +kernel
  right_inv := by decide +kernel
theorem outside_coords_vertex : ∀ d, outside.vert d = (outsideCoords d).1 := by
  decide +kernel

def outsideEdges (i : Fin 3) : Fin 35 → Color :=
  ![![blue,purple,red,purple,blue,purple,blue,red,blue,blue,purple,purple,red,red,purple,red,blue,red,blue,red,purple,purple,blue,purple,purple,blue,red,red,blue,red,blue,purple,red,purple,blue],![purple,blue,red,blue,purple,purple,blue,red,blue,blue,purple,purple,red,red,blue,red,purple,red,blue,red,purple,purple,purple,blue,blue,purple,red,red,purple,red,purple,blue,red,blue,purple],![purple,red,red,blue,purple,purple,blue,red,blue,blue,purple,purple,red,red,blue,red,purple,red,blue,red,purple,purple,purple,blue,blue,purple,red,red,purple,red,purple,blue,red,blue,purple]] i
def outsideWords (i : Fin 3) : Word :=
  ![![purple,blue,red,blue,purple,red,red,red],![blue,blue,red,blue,blue,red,red,red],![blue,blue,red,blue,blue,red,blue,blue]] i
def outsideColouring (i : Fin 3) : Coloring outside where
  color := Sum.elim (fun d => outsideEdges i d.1) (outsideWords i)
  invariant := fun _ => rfl

theorem outside_proper : ∀ i, IsProper (outsideColouring i) := by
  intro i
  rw [FullereneL0ColourContract.proper_iff_vertex_triples outside outsideCoords outside_coords_vertex]
  revert i
  decide +kernel

def pairs : Fin 2 → TaitColorPair := ![.bluePurple,.redBlue]
def chosen (i : Fin 2) : Fin 26 → Bool :=
  ![(fun v => [0,1,7,8,9,13,14,15,16,18,19,20,21,22,23,24].contains v.val),(fun v => [0,18].contains v.val)] i
def selected (i : Fin 2) (d : OutsideD) : Prop :=
  chosen i (outside.vert d) = true ∧ pairActiveDart (outsideColouring i.castSucc) (pairs i) d
instance selectedDecidable (i : Fin 2) : DecidablePred (selected i) := fun _ => by
  unfold selected pairActiveDart pairActiveColor Color.twoColor
  infer_instance

theorem selected_region : ∀ i,
    KempeRegion outside (outsideColouring i.castSucc) (pairs i) (selected i) := by
  intro i
  constructor
  · exact fun _ h => h.2
  · revert i
    unfold selected pairActiveDart pairActiveColor Color.twoColor
    decide +kernel
  · revert i
    unfold selected pairActiveDart pairActiveColor Color.twoColor
    decide +kernel

theorem actual_switch : ∀ i,
    outsideColouring i.succ = switchRegion outside (outsideColouring i.castSucc)
      (pairs i) (selected i) (selected_region i) := by
  intro i
  apply Coloring.ext'
  funext d
  change (outsideColouring i.succ).color d =
    if selected i d then Color.swap (pairs i).colors.1 (pairs i).colors.2
      ((outsideColouring i.castSucc).color d) else (outsideColouring i.castSucc).color d
  revert i d
  unfold selected pairActiveDart pairActiveColor Color.twoColor
  decide +kernel

def componentWalk (i : Fin 2) : Fin 32 → OutsideD :=
  ![![.inr 4,.inl (25,false),.inl (25,true),.inl (3,true),.inl (3,false),.inl (4,false),.inl (4,true),.inl (33,false),.inl (33,true),.inl (34,false),.inl (34,true),.inl (31,true),.inl (31,false),.inl (30,false),.inl (30,true),.inl (24,true),.inl (24,false),.inl (22,true),.inl (22,false),.inl (23,false),.inl (23,true),.inl (28,true),.inl (28,false),.inl (1,true),.inl (1,false),.inl (0,false),.inl (0,true),.inl (14,false),.inl (14,true),.inl (16,false),.inl (16,true),.inr 0],![.inr 7,.inl (1,false),.inl (1,true),.inr 6,.inr 6,.inr 6,.inr 6,.inr 6,.inr 6,.inr 6,.inr 6,.inr 6,.inr 6,.inr 6,.inr 6,.inr 6,.inr 6,.inr 6,.inr 6,.inr 6,.inr 6,.inr 6,.inr 6,.inr 6,.inr 6,.inr 6,.inr 6,.inr 6,.inr 6,.inr 6,.inr 6,.inr 6]] i

theorem component_steps : ∀ i, ∀ j : Fin 31,
    KempeStep outside (outsideColouring i.castSucc) (pairs i)
      (componentWalk i j.castSucc) (componentWalk i j.succ) := by
  unfold KempeStep pairActiveDart pairActiveColor Color.twoColor
  decide +kernel

private theorem walk_connected (i : Fin 2) (j : Fin 32) :
    KempeConnected outside (outsideColouring i.castSucc) (pairs i)
      (componentWalk i 0) (componentWalk i j) := by
  induction j using Fin.induction with
  | zero => exact .refl _
  | succ j ih => exact .trans _ _ _ ih (.rel _ _ (component_steps i j))

/-- Each stage selects one actual component of the same evolving exterior. -/
theorem selected_component (i : Fin 2) (d : OutsideD) : selected i d ↔
    KempeConnected outside (outsideColouring i.castSucc) (pairs i) (componentWalk i 0) d := by
  constructor
  · intro h
    have cover : ∀ i d, selected i d → ∃ j : Fin 32, componentWalk i j = d := by
      unfold selected pairActiveDart pairActiveColor Color.twoColor
      decide +kernel
    obtain ⟨j,rfl⟩ := cover i d h
    exact walk_connected i j
  · intro h
    have root : selected i (componentWalk i 0) := by
      have finite : ∀ i, selected i (componentWalk i 0) := by
        unfold selected pairActiveDart pairActiveColor Color.twoColor
        decide +kernel
      exact finite i
    have stable {a b : OutsideD} (h : KempeConnected outside
        (outsideColouring i.castSucc) (pairs i) a b) : selected i a ↔ selected i b := by
      induction h with
      | rel a b hs =>
          rcases hs with ⟨ha,hb,hab | ⟨x,rfl,rfl⟩⟩
          · exact (selected_region i).vertex_closed a b ha hb hab
          · exact ((selected_region i).alpha_closed x).symm
      | refl => exact Iff.rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact (stable h).mp root

def reconstructedEdges : Fin 14 → Color :=
  ![purple,red,purple,blue,purple,red,purple,blue,purple,red,purple,red,blue,red]

theorem reconstructed_patch_proper :
    IsProper (field (outsideWords 2) reconstructedEdges) := by
  rw [proper_iff]
  decide +kernel

theorem reconstructed_joint_word :
    word (field (outsideWords 2) reconstructedEdges) = word (outsideColouring 2) := rfl

open GoertzelV24FaceOrbitIncidence GoertzelV24FaceOrbitPartitionBridge
open GoertzelV24OrbitFaceTwoSided GoertzelV24OrbitFaceCurvatureBulk
open GoertzelV24FaceDualConnectedness GoertzelV24CurvatureScope
open GoertzelV24TwoEdgeCutMinimality

def sourceOutside : OutsideD → source.D
  | .inl (e,false) => ![(0,1),(0,2),(1,1),(1,2),(1,0),(2,2),(2,1),(3,1),(3,2),(4,1),(4,2),(5,1),(5,2),(6,2),(7,2),(7,0),(8,1),(9,2),(10,1),(11,2),(11,1),(12,0),(13,2),(13,0),(14,2),(15,1),(15,0),(16,2),(18,2),(19,2),(20,1),(20,2),(21,2),(22,2),(23,2)] e
  | .inl (e,true) => ![(7,1),(18,1),(2,0),(16,1),(22,1),(3,0),(6,1),(4,0),(17,1),(5,0),(10,2),(6,0),(8,2),(14,1),(8,0),(13,1),(9,0),(10,0),(11,0),(12,1),(25,1),(17,2),(14,0),(19,1),(21,1),(16,0),(23,1),(17,0),(19,0),(20,0),(21,0),(24,2),(22,0),(23,0),(24,0)] e
  | .inr p => ![(9,1),(25,2),(25,0),(12,2),(15,2),(24,1),(18,0),(0,0)] p

def targetOutside : OutsideD → target.D
  | .inl (e,false) => ![(0,1),(0,2),(1,1),(1,2),(1,0),(2,2),(2,1),(3,1),(3,2),(4,1),(4,2),(5,1),(5,2),(6,2),(7,2),(7,0),(8,1),(9,2),(10,1),(11,2),(11,1),(12,0),(13,2),(13,0),(14,2),(15,1),(15,0),(16,2),(18,2),(19,2),(20,1),(20,2),(21,2),(22,2),(23,2)] e
  | .inl (e,true) => ![(7,1),(18,1),(2,0),(16,1),(22,1),(3,0),(6,1),(4,0),(17,1),(5,0),(10,2),(6,0),(8,2),(14,1),(8,0),(13,1),(9,0),(10,0),(11,0),(12,1),(25,1),(17,2),(14,0),(19,1),(21,1),(16,0),(23,1),(17,0),(19,0),(20,0),(21,0),(24,2),(22,0),(23,0),(24,0)] e
  | .inr p => ![(9,1),(25,2),(25,0),(12,2),(15,2),(24,1),(18,0),(0,0)] p

def targetPatch : FullereneB00ColourContract.Dart → target.D
  | .inl (e,false) => ![(37,0),(36,0),(35,0),(34,0),(33,0),(32,0),(31,0),(30,0),(29,0),(28,0),(27,0),(26,0),(35,2),(34,2)] e
  | .inl (e,true) => ![(36,2),(35,1),(34,1),(33,2),(32,2),(31,2),(30,1),(29,2),(28,2),(27,1),(26,2),(37,2),(27,2),(30,2)] e
  | .inr p => ![(37,1),(36,1),(33,1),(32,1),(31,1),(29,1),(28,1),(26,1)] p

theorem original_exterior_reading : ∀ d,
    source.vertOf (sourceOutside d) = (outside.vert d).castLE (by decide) := by
  decide +kernel
theorem original_exterior_mates : ∀ d : OutsideI,
    sourceOutside (.inl (outside.alpha d)) = source.alpha (sourceOutside (.inl d)) := by
  decide +kernel
theorem original_exterior_stars : ∀ v s,
    sourceOutside (outsideStar (v,s)) = (v.castLE (by decide),s) := by
  decide +kernel
theorem original_exterior_colours : ∀ d,
    (outsideColouring 0).color d = colour (sourceColours (source.edgeOf (sourceOutside d))) := by
  decide +kernel

theorem original_port_observation : ∀ p,
    source.edgeOf (sourceOutside (.inr p)) = observedEdges p := by decide +kernel

/-- The smaller body consists of exactly two stars and one joined port pair. -/
theorem replacement_stars :
    (∀ i : Fin 3, source.alpha (sourceOutside (.inr (![7,1,0] i))) = (26,i)) ∧
    (∀ i : Fin 3, source.alpha (sourceOutside (.inr (![4,3,2] i))) = (27,i)) := by
  decide +kernel

theorem joined_ports :
    source.alpha (sourceOutside (.inr 5)) = sourceOutside (.inr 6) := by
  decide +kernel

theorem complete_source_reading : ∀ d : source.D,
    (∃ e : OutsideD, sourceOutside e = d) ∨ d.1 = 26 ∨ d.1 = 27 := by
  decide +kernel

theorem retained_exterior_stars : ∀ v s,
    targetOutside (outsideStar (v,s)) = (v.castLE (by decide),s) := by
  decide +kernel
theorem retained_exterior_mates : ∀ d : OutsideI,
    targetOutside (.inl (outside.alpha d)) = target.alpha (targetOutside (.inl d)) := by
  decide +kernel
theorem retained_exterior_edges : ∀ d : OutsideI,
    sourceStart (source.edgeOf (sourceOutside (.inl d))) =
        (outsideStart d.1).castLE (by decide) ∧
      sourceEnd (source.edgeOf (sourceOutside (.inl d))) =
        (outsideEnd d.1).castLE (by decide) := by
  decide +kernel
theorem patch_mates : ∀ d : FullereneB00ColourContract.Interior,
    targetPatch (.inl (patch.alpha d)) = target.alpha (targetPatch (.inl d)) := by
  decide +kernel
theorem patch_vertices : ∀ d,
    target.vertOf (targetPatch d) =
      (⟨26+11-(patch.vert d).val,by have h := (patch.vert d).isLt; omega⟩ : Fin 38) := by
  decide +kernel
theorem patch_rotation : ∀ d,
    target.rho (targetPatch d) = targetPatch
      (star ((coords d).1,(coords d).2+1)) := by
  decide +kernel
theorem seam_mates : ∀ p,
    target.alpha (targetOutside (.inr p)) = targetPatch (.inr p) := by
  decide +kernel
theorem complete_target_reading : ∀ d : target.D,
    (∃ e : OutsideD, targetOutside e = d) ∨
      ∃ e : FullereneB00ColourContract.Dart, targetPatch e = d := by
  decide +kernel

def targetColours : Fin 57 → Color := ![purple,red,blue,red,blue,purple,purple,blue,red,blue,blue,purple,purple,red,red,blue,red,purple,red,blue,blue,red,purple,purple,blue,purple,blue,blue,purple,red,blue,red,purple,blue,red,purple,blue,red,blue,purple,red,red,blue,purple,red,red,blue,purple,blue,purple,red,red,purple,blue,purple,red,purple]

theorem target_local_proper :
    RotationPatchKempe.LocalProper target (fun _ => True) targetColours := by
  unfold RotationPatchKempe.LocalProper
  decide +kernel

def reconstructed : target.EdgeColoring Color :=
  RotationPatchCommands.colouringOfLocal target targetColours target_local_proper

theorem reconstructed_tait : target.IsTaitEdgeColoring reconstructed :=
  RotationPatchCommands.colouringOfLocal_tait target targetColours target_local_proper

theorem reconstructed_exterior : ∀ d,
    reconstructed (target.edgeOf (targetOutside d)) = (outsideColouring 2).color d := by
  decide +kernel
theorem reconstructed_patch : ∀ d,
    reconstructed (target.edgeOf (targetPatch d)) =
      (field (outsideWords 2) reconstructedEdges).color d := by
  decide +kernel

theorem ten_fewer_vertices : Fintype.card (Fin 28)+10 = Fintype.card (Fin 38) := by decide

def sourceVertexWalk : Fin 55 → Fin 28 := ![0,7,8,5,4,3,2,1,16,15,23,22,21,14,6,14,13,19,18,24,20,24,18,19,13,14,21,22,23,15,27,12,11,10,9,26,25,26,9,10,11,12,17,12,27,15,16,1,2,3,4,5,8,7,0]
theorem source_walk_steps : ∀ j : Fin 54,
    (rotationPrimalGraph source).Adj
      (sourceVertexWalk j.castSucc) (sourceVertexWalk j.succ) := by
  unfold rotationPrimalGraph
  decide +kernel
theorem source_connected : (rotationPrimalGraph source).Connected := by
  have along (j : Fin 55) : (rotationPrimalGraph source).Reachable
      (sourceVertexWalk 0) (sourceVertexWalk j) := by
    induction j using Fin.induction with
    | zero => exact .refl _
    | succ j ih => exact ih.trans (source_walk_steps j).reachable
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨sourceVertexWalk 0,?_⟩
  intro v
  have cover : ∀ v, ∃ j : Fin 55, sourceVertexWalk j = v := by decide +kernel
  obtain ⟨j,rfl⟩ := cover v
  exact along j
theorem source_rotation_cyclic : VertexRotationCyclic source := by
  intro a b hab
  have finite : ∀ a b : source.D, source.vertOf a = source.vertOf b →
      ∃ n : Fin 3, (source.rho ^ n.val) a = b := by decide +kernel
  obtain ⟨n,hn⟩ := finite a b hab
  exact ⟨(n.val : Int),by rw [zpow_natCast]; exact hn⟩
/-- Face labels are checked by short orbit walks, without enumerating quotients. -/
def sourceFaceLabel (d : source.D) : Fin 16 :=
  ![![0,1,2],![3,4,5],![5,4,6],![5,6,7],![7,6,8],![8,6,9],![9,6,4],![9,2,1],![9,1,8],![8,1,10],![8,10,7],![7,10,11],![12,7,11],![13,2,9],![13,9,4],![0,3,12],![12,3,5],![12,5,7],![14,0,2],![14,2,13],![14,13,15],![15,13,4],![15,4,3],![15,3,0],![15,0,14],![0,11,10],![1,0,10],![0,12,11]] d.1 d.2

def sourceFaceRoot : Fin 16 → source.D :=
  ![(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,2),(3,2),(4,2),(5,2),(9,2),(11,2),(12,0),(13,0),(18,0),(20,2)]

def sourceFaceStep (d : source.D) : Fin 8 :=
  ![![0,0,0],![0,0,0],![4,1,0],![3,1,0],![5,2,0],![4,3,0],![5,4,2],![2,4,1],![1,2,3],![2,3,0],![1,1,4],![3,2,0],![0,2,1],![0,3,3],![4,4,3],![4,3,3],![2,4,1],![1,2,1],![0,7,1],![3,2,1],![2,2,0],![4,3,4],![3,5,1],![2,2,5],![1,6,1],![2,3,3],![4,1,4],![3,4,2]] d.1 d.2

theorem source_face_label_phi : ∀ d,
    sourceFaceLabel (source.phi d) = sourceFaceLabel d := by decide +kernel

theorem source_face_root_label : ∀ f,
    sourceFaceLabel (sourceFaceRoot f) = f := by decide +kernel

theorem source_face_root_walk : ∀ d,
    (source.phi ^ (sourceFaceStep d).val) (sourceFaceRoot (sourceFaceLabel d)) = d := by
  decide +kernel

theorem source_face_root_sameCycle (d : source.D) :
    source.phi.SameCycle (sourceFaceRoot (sourceFaceLabel d)) d := by
  exact ⟨((sourceFaceStep d).val : Int),by
    rw [zpow_natCast]; exact source_face_root_walk d⟩

theorem source_face_sameCycle_iff (d e : source.D) :
    source.phi.SameCycle d e ↔ sourceFaceLabel d = sourceFaceLabel e := by
  constructor
  · intro h
    obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,source_face_label_phi]; exact ih
  · intro h
    have hd := source_face_root_sameCycle d
    rw [h] at hd
    exact hd.symm.trans (source_face_root_sameCycle e)

theorem source_two_sided : OrbitFacesTwoSided source := by
  have finite : ∀ d, sourceFaceLabel d ≠ sourceFaceLabel (source.alpha d) := by
    decide +kernel
  intro d h
  exact finite d ((source_face_sameCycle_iff _ _).mp (Quotient.exact h))

theorem source_face_count : Fintype.card (OrbitFace source) = 16 := by
  have h := OrbitCountSplitting.orbitCount_eq_card_of_completeInvariant
    sourceFaceLabel source_face_sameCycle_iff
    (fun f => ⟨sourceFaceRoot f,source_face_root_label f⟩)
  simpa [GoertzelV24PermutationOrbitSurgery.orbitCount,OrbitFace,
    Nat.card_eq_fintype_card] using h
theorem source_class : BridgelessSphericalCubicMapData source := by
  refine {
    spherical := { cubic := Code.cubic sourceCode sourceCode_valid, euler := ?_ }
    primalConnected := source_connected
    vertexRotationCyclic := source_rotation_cyclic
    edgeBridgeFree := DualTruncateMapGeometry.edgeBridgeFree_of_facesTwoSided source source_two_sided }
  rw [source_face_count]
  norm_num

def targetVertexWalk : Fin 75 → Fin 38 := ![0,7,8,5,4,3,2,1,16,15,23,22,21,14,6,14,13,19,18,28,27,26,37,9,10,11,12,17,12,32,31,30,29,24,20,24,29,30,34,33,25,36,35,36,25,33,34,30,31,32,12,11,10,9,37,26,27,28,18,19,13,14,21,22,23,15,16,1,2,3,4,5,8,7,0]
theorem target_walk_steps : ∀ j : Fin 74,
    (rotationPrimalGraph target).Adj
      (targetVertexWalk j.castSucc) (targetVertexWalk j.succ) := by
  unfold rotationPrimalGraph
  decide +kernel
theorem target_connected : (rotationPrimalGraph target).Connected := by
  have along (j : Fin 75) : (rotationPrimalGraph target).Reachable
      (targetVertexWalk 0) (targetVertexWalk j) := by
    induction j using Fin.induction with
    | zero => exact .refl _
    | succ j ih => exact ih.trans (target_walk_steps j).reachable
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨targetVertexWalk 0,?_⟩
  intro v
  have cover : ∀ v, ∃ j : Fin 75, targetVertexWalk j = v := by decide +kernel
  obtain ⟨j,rfl⟩ := cover v
  exact along j
theorem target_rotation_cyclic : VertexRotationCyclic target := by
  intro a b hab
  have finite : ∀ a b : target.D, target.vertOf a = target.vertOf b →
      ∃ n : Fin 3, (target.rho ^ n.val) a = b := by decide +kernel
  obtain ⟨n,hn⟩ := finite a b hab
  exact ⟨(n.val : Int),by rw [zpow_natCast]; exact hn⟩
/-- Face labels are checked by short orbit walks, without enumerating quotients. -/
def targetFaceLabel (d : target.D) : Fin 21 :=
  ![![0,1,2],![3,4,5],![5,4,6],![5,6,7],![7,6,8],![8,6,9],![9,6,4],![9,2,1],![9,1,8],![8,1,10],![8,10,7],![7,10,11],![12,7,11],![13,2,9],![13,9,4],![14,3,12],![12,3,5],![12,5,7],![15,0,2],![15,2,13],![15,13,16],![16,13,4],![16,4,3],![16,3,14],![16,14,15],![17,11,10],![18,1,0],![18,0,19],![19,0,15],![19,15,14],![19,14,20],![20,14,12],![20,12,11],![20,11,17],![20,17,19],![19,17,18],![18,17,10],![18,10,1]] d.1 d.2

def targetFaceRoot : Fin 21 → target.D :=
  ![(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,2),(3,2),(4,2),(5,2),(9,2),(11,2),(12,0),(13,0),(15,0),(18,0),(20,2),(25,0),(26,0),(27,2),(30,2)]

def targetFaceStep (d : target.D) : Fin 6 :=
  ![![0,0,0],![0,0,0],![4,1,0],![3,1,0],![5,2,0],![4,3,0],![5,4,2],![2,4,1],![1,2,3],![2,3,0],![1,1,4],![3,2,0],![0,2,1],![0,3,3],![4,4,3],![0,3,3],![2,4,1],![1,2,1],![0,4,1],![5,2,1],![4,2,0],![4,3,4],![3,5,1],![2,2,1],![1,2,3],![0,4,3],![0,5,1],![4,2,0],![5,3,1],![4,2,3],![3,4,0],![4,5,4],![3,5,2],![2,3,1],![1,2,2],![1,3,3],![2,4,4],![1,5,4]] d.1 d.2

theorem target_face_label_phi : ∀ d,
    targetFaceLabel (target.phi d) = targetFaceLabel d := by decide +kernel

theorem target_face_root_label : ∀ f,
    targetFaceLabel (targetFaceRoot f) = f := by decide +kernel

theorem target_face_root_walk : ∀ d,
    (target.phi ^ (targetFaceStep d).val) (targetFaceRoot (targetFaceLabel d)) = d := by
  decide +kernel

theorem target_face_root_sameCycle (d : target.D) :
    target.phi.SameCycle (targetFaceRoot (targetFaceLabel d)) d := by
  exact ⟨((targetFaceStep d).val : Int),by
    rw [zpow_natCast]; exact target_face_root_walk d⟩

theorem target_face_sameCycle_iff (d e : target.D) :
    target.phi.SameCycle d e ↔ targetFaceLabel d = targetFaceLabel e := by
  constructor
  · intro h
    obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,target_face_label_phi]; exact ih
  · intro h
    have hd := target_face_root_sameCycle d
    rw [h] at hd
    exact hd.symm.trans (target_face_root_sameCycle e)

theorem target_two_sided : OrbitFacesTwoSided target := by
  have finite : ∀ d, targetFaceLabel d ≠ targetFaceLabel (target.alpha d) := by
    decide +kernel
  intro d h
  exact finite d ((target_face_sameCycle_iff _ _).mp (Quotient.exact h))

theorem target_face_count : Fintype.card (OrbitFace target) = 21 := by
  have h := OrbitCountSplitting.orbitCount_eq_card_of_completeInvariant
    targetFaceLabel target_face_sameCycle_iff
    (fun f => ⟨targetFaceRoot f,target_face_root_label f⟩)
  simpa [GoertzelV24PermutationOrbitSurgery.orbitCount,OrbitFace,
    Nat.card_eq_fintype_card] using h
theorem target_class : BridgelessSphericalCubicMapData target := by
  refine {
    spherical := { cubic := Code.cubic targetCode targetCode_valid, euler := ?_ }
    primalConnected := target_connected
    vertexRotationCyclic := target_rotation_cyclic
    edgeBridgeFree := DualTruncateMapGeometry.edgeBridgeFree_of_facesTwoSided target target_two_sided }
  rw [target_face_count]
  norm_num

end
end Mettapedia.GraphTheory.FourColor.BranchedCutOpenRepair
