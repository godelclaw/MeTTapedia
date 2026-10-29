import MettapediaFourColor.GraphRotationRows
import MettapediaFourColor.GraphTriangulationEuler
import Mettapedia.GraphTheory.FourColor.KempeChainCertificate
import FourColor.CertBase

/-!
# A physical obstruction to the prescribed two-choice fan fold

One smaller spherical map has a proper whole colouring. Its shared exterior
has a singleton zero/one Kempe component at the inserted ear. Neither choice
of that component extends to the larger fan. A different actual two/three
component does extend, so this is not a trapped Kempe class.

Both maps have minimum degree three. No minimal-counterexample hypothesis
or universal fan-repair conclusion is asserted.
-/

namespace FourColor.FanPairedFoldObstruction

open Color SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open KempeChainCertificate

set_option maxRecDepth 16384
noncomputable section

private theorem connected_of_tour {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (tour : List (Fin n)) (ne : tour ≠ []) (chain : tour.IsChain G.Adj)
    (covers : ∀ v, v ∈ tour) : G.Connected := by
  let p := Walk.ofSupport tour ne chain
  have reach (v : Fin n) : G.Reachable (tour.head ne) v := by
    refine ⟨p.takeUntil v ?_⟩
    simpa only [p,Walk.support_ofSupport] using covers v
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

namespace Smaller

def stars : Fin 14 → List (Fin 14) :=
  ![[1,9,13,8,7,6,5,4,3,2],
    [0,2,9],
    [0,3,10,9,1],
    [0,4,10,2],
    [0,5,11,10,3],
    [0,6,12,11,4],
    [0,7,12,5],
    [0,8,13,12,6],
    [0,13,7],
    [0,1,2,10,11,12,13],
    [2,3,4,11,9],
    [4,5,12,9,10],
    [5,6,7,13,9,11],
    [0,9,12,7,8]]

def graph : SimpleGraph (Fin 14) where
  Adj u v := v ∈ stars u
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel graph.Adj := by unfold graph; infer_instance

def rows : GraphRotationRows.Rows graph :=
  ⟨stars,by decide +kernel,fun _ _ => Iff.rfl⟩
def rotation := rows.rotation (⟨(0,1),by decide +kernel⟩ : graph.Dart)
theorem cyclic : rotation.IsVertexwiseCyclic := rows.cyclic _
def faceStep (p : Fin 14 × Fin 14) := (p.2,rows.next p.2 p.1)
theorem triangular : ExceptionalOverlap.Triangular rotation := by
  have checked : ∀ u, (stars u).all (fun v => decide
      (faceStep (faceStep (faceStep (u,v))) = (u,v))) = true := by decide +kernel
  intro d
  apply Dart.ext
  change faceStep (faceStep (faceStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)
def tour : List (Fin 14) := [0,1,2,3,4,5,6,7,8,13,9,10,11,12,11,10,9,13,8,7,6,5,4,3,2,1,0]
theorem connected : graph.Connected :=
  connected_of_tour graph tour (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem darts : Nat.card graph.Dart = 72 := by
  rw [rows.dart_count]
  decide +kernel
theorem planar : (SimpleGraphBridge.rotationHypermap rotation).Planar :=
  (GraphTriangulationEuler.planar_iff_balance rotation cyclic connected
    (GraphTriangulationEuler.covered connected) triangular).mpr
      (by rw [Nat.card_fin,darts])
private theorem degree_row (v : Fin 14) : graph.degree v = (stars v).length := by
  rw [← graph.card_neighborSet_eq_degree]
  have h := rows.degree v
  rw [← graph.card_neighborSet_eq_degree] at h
  simpa only [← Nat.card_eq_fintype_card,rows] using h

theorem minimum_degree : ∀ v, 3 ≤ graph.degree v := by
  intro v
  rw [degree_row]
  exact (of_decide_eq_true (show decide (∀ v, 3 ≤ (stars v).length) = true by decide +kernel)) v

end Smaller

namespace Target

def stars : Fin 16 → List (Fin 16) :=
  ![[1,10,15,9,8,7,6,5,4,2],
    [0,2,10],
    [0,4,3,11,10,1],
    [2,4,11],
    [0,5,12,11,3,2],
    [0,6,13,12,4],
    [0,7,14,13,5],
    [0,8,14,6],
    [0,9,15,14,7],
    [0,15,8],
    [0,1,2,11,12,13,14,15],
    [2,3,4,12,10],
    [4,5,13,10,11],
    [5,6,14,10,12],
    [6,7,8,15,10,13],
    [0,10,14,8,9]]

def graph : SimpleGraph (Fin 16) where
  Adj u v := v ∈ stars u
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel graph.Adj := by unfold graph; infer_instance

def rows : GraphRotationRows.Rows graph :=
  ⟨stars,by decide +kernel,fun _ _ => Iff.rfl⟩
def rotation := rows.rotation (⟨(0,1),by decide +kernel⟩ : graph.Dart)
theorem cyclic : rotation.IsVertexwiseCyclic := rows.cyclic _
def faceStep (p : Fin 16 × Fin 16) := (p.2,rows.next p.2 p.1)
theorem triangular : ExceptionalOverlap.Triangular rotation := by
  have checked : ∀ u, (stars u).all (fun v => decide
      (faceStep (faceStep (faceStep (u,v))) = (u,v))) = true := by decide +kernel
  intro d
  apply Dart.ext
  change faceStep (faceStep (faceStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)
def tour : List (Fin 16) :=
  [0,1,2,4,5,6,7,8,9,15,10,11,3,11,12,
   13,14,13,12,11,10,15,9,8,7,6,5,4,2,1,0]
theorem connected : graph.Connected :=
  connected_of_tour graph tour (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem darts : Nat.card graph.Dart = 84 := by
  rw [rows.dart_count]
  decide +kernel
theorem planar : (SimpleGraphBridge.rotationHypermap rotation).Planar :=
  (GraphTriangulationEuler.planar_iff_balance rotation cyclic connected
    (GraphTriangulationEuler.covered connected) triangular).mpr
      (by rw [Nat.card_fin,darts])
private theorem degree_row (v : Fin 16) : graph.degree v = (stars v).length := by
  rw [← graph.card_neighborSet_eq_degree]
  have h := rows.degree v
  rw [← graph.card_neighborSet_eq_degree] at h
  simpa only [← Nat.card_eq_fintype_card,rows] using h

theorem minimum_degree : ∀ v, 3 ≤ graph.degree v := by
  intro v
  rw [degree_row]
  exact (of_decide_eq_true (show decide (∀ v, 3 ≤ (stars v).length) = true by decide +kernel)) v

end Target

def embed : Fin 14 → Fin 16 := ![0,1,2,4,5,6,7,8,9,10,12,13,14,15]
def boundaryEmbed : Fin 9 → Fin 10 := ![0,1,2,4,5,6,7,8,9]
def up (v : Fin 10) : Fin 16 := ⟨v.val,by have := v.isLt; omega⟩

theorem embed_injective : Function.Injective embed := by decide +kernel
theorem retained_vertices (v : Fin 16) : (∃ u, embed u = v) ↔ v ≠ 3 ∧ v ≠ 11 := by
  revert v
  decide +kernel

/-- Only the displayed source edge is added after the two vertices are removed. -/
theorem smaller_edges (u v : Fin 14) :
    Smaller.graph.Adj u v ↔ Target.graph.Adj (embed u) (embed v) ∨
      (u = 2 ∧ v = 10) ∨ (u = 10 ∧ v = 2) := by
  revert u v
  decide +kernel

theorem strict_darts : Nat.card Smaller.graph.Dart < Nat.card Target.graph.Dart := by
  rw [Smaller.darts,Target.darts]
  decide

theorem target_fan_degrees :
    ([10,11,12,13,14,15] : List (Fin 16)).map (fun v => Target.graph.degree v) =
      [8,5,5,5,6,5] := by
  simp only [List.map_cons,List.map_nil,Target.degree_row]
  decide +kernel

def smallerValues : Fin 14 → Color :=
  ![c0,c2,c3,c2,c1,c2,c1,c2,c1,c1,c0,c3,c0,c3]
def smallerColouring : Smaller.graph.Coloring Color :=
  ⟨smallerValues,by decide +kernel⟩

def outside : SimpleGraph (Fin 10) where
  Adj u v := Target.graph.Adj (up u) (up v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => Target.graph.loopless.irrefl _ h⟩
instance : DecidableRel outside.Adj := by unfold outside; infer_instance

def firstValues : Fin 10 → Color := ![c0,c2,c3,c1,c2,c1,c2,c1,c2,c1]
def secondValues (v : Fin 10) : Color :=
  if v = 3 then Equiv.swap c0 c1 (firstValues v) else firstValues v

def first : outside.Coloring Color := ⟨firstValues,by decide +kernel⟩
def second : outside.Coloring Color := ⟨secondValues,by decide +kernel⟩

theorem same_exterior_edges (u v : Fin 9) :
    Smaller.graph.Adj (Fin.castLE (by decide) u) (Fin.castLE (by decide) v) ↔
      outside.Adj (boundaryEmbed u) (boundaryEmbed v) := by
  revert u v
  decide +kernel

theorem inserted_ear (v : Fin 10) : outside.Adj 3 v ↔ v = 2 ∨ v = 4 := by
  revert v
  decide +kernel

theorem same_exterior (v : Fin 9) :
    smallerColouring ⟨v.val,by have := v.isLt; omega⟩ = first (boundaryEmbed v) := by
  revert v
  decide +kernel

theorem first_word : trace (List.ofFn first) =
    [c2,c1,c2,c3,c3,c3,c3,c3,c3,c1] := by decide +kernel
theorem second_word : trace (List.ofFn second) =
    [c2,c1,c3,c2,c3,c3,c3,c3,c3,c1] := by decide +kernel
theorem smaller_word : trace (List.ofFn (fun i : Fin 9 =>
    smallerColouring (Fin.castLE (by decide) i))) =
      [c2,c1,c1,c3,c3,c3,c3,c3,c1] := by decide +kernel

def pairedComponent : (first.bicoloredSubgraph c0 c1).ConnectedComponent :=
  (first.bicoloredSubgraph c0 c1).connectedComponentMk ⟨3,Or.inr rfl⟩

theorem paired_component_exact (v : Fin 10) :
    v ∈ first.kempeComponentSet c0 c1 pairedComponent ↔ v = 3 := by
  have h := first.kempe_component_iff_mem_chain c0 c1 pairedComponent [3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (x := 3) (by decide +kernel) (first.mem_kempeComponentSet_self (Or.inr rfl)) v
  simpa using h

theorem second_is_actual_switch : second = first.swapOnKempeComponent c0 c1 pairedComponent := by
  ext v
  symm
  have h := first.swap_apply_of_chain c0 c1 pairedComponent [3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (x := 3) (by decide +kernel) (first.mem_kempeComponentSet_self (Or.inr rfl)) v
  change first.swapOnKempeComponent c0 c1 pairedComponent v =
    if v = 3 then Equiv.swap c0 c1 (first v) else first v
  simpa only [List.mem_singleton] using h

private theorem only_one (x : Color) : x ≠ c0 → x ≠ c2 → x ≠ c3 → x = c1 := by
  cases x <;> decide
private theorem only_three (x : Color) : x ≠ c0 → x ≠ c1 → x ≠ c2 → x = c3 := by
  cases x <;> decide
private theorem only_zero (x : Color) : x ≠ c1 → x ≠ c2 → x ≠ c3 → x = c0 := by
  cases x <;> decide
private theorem no_colour (x : Color) : x ≠ c0 → x ≠ c1 → x ≠ c2 → x ≠ c3 → False := by
  cases x <;> decide

/-- A short forced-colour chain proves the obstruction for both ear choices. -/
theorem frame_obstructs (D : Target.graph.Coloring Color)
    (zero : D 0 = c0) (one : D 1 = c2) (two : D 2 = c3)
    (four : D 4 = c2) (six : D 6 = c2) (eight : D 8 = c2) : False := by
  have edge (i j : Fin 16) (h : j ∈ Target.stars i) : D i ≠ D j := D.valid h
  have hub : D 10 = c1 := only_one _
    (by simpa only [zero] using edge 10 0 (by decide +kernel))
    (by simpa only [one] using edge 10 1 (by decide +kernel))
    (by simpa only [two] using edge 10 2 (by decide +kernel))
  have last : D 15 = c3 := only_three _
    (by simpa only [zero] using edge 15 0 (by decide +kernel))
    (by simpa only [hub] using edge 15 10 (by decide +kernel))
    (by simpa only [eight] using edge 15 8 (by decide +kernel))
  have penultimate : D 14 = c0 := only_zero _
    (by simpa only [hub] using edge 14 10 (by decide +kernel))
    (by simpa only [six] using edge 14 6 (by decide +kernel))
    (by simpa only [last] using edge 14 15 (by decide +kernel))
  have third : D 13 = c3 := only_three _
    (by simpa only [penultimate] using edge 13 14 (by decide +kernel))
    (by simpa only [hub] using edge 13 10 (by decide +kernel))
    (by simpa only [six] using edge 13 6 (by decide +kernel))
  have secondPetal : D 12 = c0 := only_zero _
    (by simpa only [hub] using edge 12 10 (by decide +kernel))
    (by simpa only [four] using edge 12 4 (by decide +kernel))
    (by simpa only [third] using edge 12 13 (by decide +kernel))
  exact no_colour (D 11)
    (by simpa only [secondPetal] using edge 11 12 (by decide +kernel))
    (by simpa only [hub] using edge 11 10 (by decide +kernel))
    (by simpa only [four] using edge 11 4 (by decide +kernel))
    (by simpa only [two] using edge 11 2 (by decide +kernel))

theorem first_no_extension : ¬ ∃ D : Target.graph.Coloring Color, ∀ v, D (up v) = first v := by
  rintro ⟨D,same⟩
  exact frame_obstructs D (same 0) (same 1) (same 2) (same 4) (same 6) (same 8)

theorem second_no_extension : ¬ ∃ D : Target.graph.Coloring Color, ∀ v, D (up v) = second v := by
  rintro ⟨D,same⟩
  exact frame_obstructs D (same 0) (same 1) (same 2) (same 4) (same 6) (same 8)

def repairValues : Fin 16 → Color :=
  ![c0,c3,c2,c1,c3,c1,c2,c1,c2,c1,c1,c0,c2,c3,c0,c3]
def repair : Target.graph.Coloring Color := ⟨repairValues,by decide +kernel⟩
def repairedOutside : outside.Coloring Color :=
  ⟨fun v => repair (up v),by intro _ _ edge; exact repair.valid edge⟩
def repairComponent : (first.bicoloredSubgraph c2 c3).ConnectedComponent :=
  (first.bicoloredSubgraph c2 c3).connectedComponentMk ⟨1,Or.inl rfl⟩

theorem repair_component_exact (v : Fin 10) :
    v ∈ first.kempeComponentSet c2 c3 repairComponent ↔
      v ∈ ([1,2,4] : List (Fin 10)) := by
  exact first.kempe_component_iff_mem_chain c2 c3 repairComponent [1,2,4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (x := 1) (by decide +kernel) (first.mem_kempeComponentSet_self (Or.inl rfl)) v

theorem repair_is_actual_switch :
    repairedOutside = first.swapOnKempeComponent c2 c3 repairComponent := by
  ext v
  have h := first.swap_apply_of_chain c2 c3 repairComponent [1,2,4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (x := 1) (by decide +kernel) (first.mem_kempeComponentSet_self (Or.inl rfl)) v
  have checked : ∀ v : Fin 10, repairedOutside v =
      if v ∈ ([1,2,4] : List (Fin 10)) then Equiv.swap c2 c3 (first v) else first v := by
    decide +kernel
  exact (checked v).trans h.symm

/-- The alternative repair uses one ordinary whole-component switch. -/
theorem repair_history : Nonempty (History first repairedOutside) := by
  rw [repair_is_actual_switch]
  exact ⟨.cons (.switch first c2 c3 repairComponent) (.refl _)⟩

theorem repaired_extension : ∃ D : Target.graph.Coloring Color,
    ∀ v, D (up v) = repairedOutside v := ⟨repair,fun _ => rfl⟩

/-- The repairing component also closes the proposed middle gap. -/
theorem gap_before_after : first 2 ≠ first 6 ∧ repairedOutside 2 = repairedOutside 6 := by
  decide +kernel

end

end FourColor.FanPairedFoldObstruction
