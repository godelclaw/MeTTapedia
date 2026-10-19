import MettapediaFourColor.TriangleStripTransportObstruction
import MettapediaFourColor.GraphTriangulationEuler
import Mettapedia.GraphTheory.FourColor.KempePaletteRigidity
import Mettapedia.GraphTheory.Kempe.SeparatedChains

/-!
# Whole-colouring transport fails at a genuine strip end, but partial repair works

Grow the five-vertex capped path-square strip at its pentagonal end. Before
flipping the old boundary edge, attach the same ear and three-neighbour fan,
and glue a fan-triangulated exterior to the ten distinct output ports.
The resulting spherical triangulation has a proper colouring for which all
six bichromatic supports are connected. Every whole-source Kempe history
only renames colours and keeps the prospective diagonal monochromatic.

Deleting the old cap releases three actual component switches. Restoring
that cap then gives a complete colouring after the diagonal flip. Both
graphs retain the prescribed strip core and the same embedded exterior.
This refutes the specified whole-source-history simulation of end growth;
it does not refute strip reducibility, exterior-class repair, or transport
that is allowed to eliminate and reconstruct interior witnesses.

The configurations are due to Robertson, Sanders, Seymour and Thomas;
Gonthier and Werner; and Chris Emery's Lean port. No configuration repair
certificate or Four Colour existence theorem is used here.
-/

namespace FourColor.TriangleStripPartialRepair

open Color SimpleGraph
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate
open Mettapedia.GraphTheory.FourColor.KempePaletteRigidity
open Mettapedia.GraphTheory.FourColor.SimpleGraphDartRotation

set_option maxRecDepth 10000

def sourceStars : Fin 16 → List (Fin 16) :=
  ![[1,9,11,8,15,14],
   [0,14,15,8,7,6,5,4,3,2,9],
   [1,3,10,9],
   [1,4,13,10,2],
   [1,5,13,3],
   [1,6,12,13,4],
   [1,7,12,5],
   [1,8,11,12,6],
   [0,11,7,1,15],
   [0,1,2,10,11],
   [2,3,13,12,11,9],
   [0,9,10,12,7,8],
   [5,6,7,11,10,13],
   [3,4,5,12,10],
   [0,15,1],
   [0,8,1,14]]

private theorem source_symmetric : ∀ u v, v ∈ sourceStars u → u ∈ sourceStars v := by
  decide +kernel
private theorem source_loopless : ∀ v, v ∉ sourceStars v := by decide +kernel

def source : SimpleGraph (Fin 16) where
  Adj u v := v ∈ sourceStars u
  symm := ⟨source_symmetric⟩
  loopless := ⟨source_loopless⟩
instance : DecidableRel source.Adj := by unfold source; infer_instance

def sourceRows : GraphRotationRows.Rows source :=
  ⟨sourceStars,by decide +kernel,fun _ _ => Iff.rfl⟩
def sourceRotation := sourceRows.rotation
  (⟨(0,1),by decide +kernel⟩ : source.Dart)
theorem source_cyclic : sourceRotation.IsVertexwiseCyclic := sourceRows.cyclic _
def sourceFaceStep (p : Fin 16 × Fin 16) := (p.2,sourceRows.next p.2 p.1)

theorem source_triangular : ExceptionalOverlap.Triangular sourceRotation := by
  have checked : ∀ u, (sourceStars u).all (fun v => decide
      (sourceFaceStep (sourceFaceStep (sourceFaceStep (u,v))) = (u,v))) = true := by
    decide +kernel
  intro d
  apply Dart.ext
  change sourceFaceStep (sourceFaceStep (sourceFaceStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)

def targetStars : Fin 16 → List (Fin 16) :=
  ![[8,15,14,9,11],
   [2,9,14,15,8,7,6,5,4,3],
   [1,3,10,9],
   [1,4,13,10,2],
   [1,5,13,3],
   [1,6,12,13,4],
   [1,7,12,5],
   [1,8,11,12,6],
   [0,11,7,1,15],
   [0,14,1,2,10,11],
   [2,3,13,12,11,9],
   [0,9,10,12,7,8],
   [5,6,7,11,10,13],
   [3,4,5,12,10],
   [0,15,1,9],
   [0,8,1,14]]

private theorem target_symmetric : ∀ u v, v ∈ targetStars u → u ∈ targetStars v := by
  decide +kernel
private theorem target_loopless : ∀ v, v ∉ targetStars v := by decide +kernel

def target : SimpleGraph (Fin 16) where
  Adj u v := v ∈ targetStars u
  symm := ⟨target_symmetric⟩
  loopless := ⟨target_loopless⟩
instance : DecidableRel target.Adj := by unfold target; infer_instance

def targetRows : GraphRotationRows.Rows target :=
  ⟨targetStars,by decide +kernel,fun _ _ => Iff.rfl⟩
def targetRotation := targetRows.rotation
  (⟨(0,8),by decide +kernel⟩ : target.Dart)
theorem target_cyclic : targetRotation.IsVertexwiseCyclic := targetRows.cyclic _
def targetFaceStep (p : Fin 16 × Fin 16) := (p.2,targetRows.next p.2 p.1)

theorem target_triangular : ExceptionalOverlap.Triangular targetRotation := by
  have checked : ∀ u, (targetStars u).all (fun v => decide
      (targetFaceStep (targetFaceStep (targetFaceStep (u,v))) = (u,v))) = true := by
    decide +kernel
  intro d
  apply Dart.ext
  change targetFaceStep (targetFaceStep (targetFaceStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)

def tour : List (Fin 16) := [0,9,10,12,13,3,4,5,6,7,8,11,0,14,1,2,1,15]
private theorem tour_covers : ∀ v : Fin 16, v ∈ tour := by decide +kernel

private theorem connected_of_tour (G : SimpleGraph (Fin 16))
    (chain : tour.IsChain G.Adj) : G.Connected := by
  let p := Walk.ofSupport tour (by decide +kernel) chain
  have reach (v : Fin 16) : G.Reachable (tour.head (by decide +kernel)) v := by
    refine ⟨p.takeUntil v ?_⟩
    simpa only [p,Walk.support_ofSupport] using tour_covers v
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

theorem source_connected : source.Connected :=
  connected_of_tour source (by decide +kernel)

theorem source_planar : (SimpleGraphBridge.rotationHypermap sourceRotation).Planar := by
  apply (GraphTriangulationEuler.planar_iff_balance sourceRotation source_cyclic
    source_connected (GraphTriangulationEuler.covered source_connected) source_triangular).mpr
  rw [sourceRows.dart_count,Nat.card_fin]
  decide +kernel

theorem target_connected : target.Connected :=
  connected_of_tour target (by decide +kernel)

theorem target_planar : (SimpleGraphBridge.rotationHypermap targetRotation).Planar := by
  apply (GraphTriangulationEuler.planar_iff_balance targetRotation target_cyclic
    target_connected (GraphTriangulationEuler.covered target_connected) target_triangular).mpr
  rw [targetRows.dart_count,Nat.card_fin]
  decide +kernel

/-- The only adjacency change is the actual end-triangle diagonal flip. -/
theorem flip_exact : ∀ u v,
    target.Adj u v ↔
      (source.Adj u v ∧ ¬ ((u=0 ∧ v=1) ∨ (u=1 ∧ v=0))) ∨
      ((u=9 ∧ v=14) ∨ (u=14 ∧ v=9)) := by decide +kernel

def includeParent (v : Fin 14) : Fin 16 := v.castAdd 2

theorem parent_edges : ∀ u v, TriangleStripTransportObstruction.parent.Adj u v →
    source.Adj (includeParent u) (includeParent v) := by decide +kernel

theorem parent_core_complete : ∀ i : Fin 14, 9 ≤ i.val → ∀ v : Fin 16,
    source.Adj (includeParent i) v ↔
      ∃ j, TriangleStripTransportObstruction.parent.Adj i j ∧ includeParent j = v := by
  decide +kernel

def includeTarget : Fin 16 → Fin 16 := ![14,15,8,7,6,5,4,3,2,1,0,11,9,10,12,13]

/-- Complete target stars, including the prescribed degrees, are retained. -/
theorem target_occurs : Function.Bijective includeTarget ∧
    (∀ u v, TriangleStripTransportObstruction.target.Adj u v →
      target.Adj (includeTarget u) (includeTarget v)) ∧
    (∀ i : Fin 16, 10 ≤ i.val → ∀ v : Fin 16,
      target.Adj (includeTarget i) v ↔
        ∃ j, TriangleStripTransportObstruction.target.Adj i j ∧ includeTarget j = v) := by
  decide +kernel

def corePath : Fin 6 → Fin 16 := ![0,9,11,10,12,13]

theorem core_shape : ∀ i j : Fin 6,
    target.Adj (corePath i) (corePath j) ↔
      i ≠ j ∧ i.val ≤ j.val + 2 ∧ j.val ≤ i.val + 2 := by decide +kernel

theorem core_degrees : ∀ i : Fin 6,
    target.degree (corePath i) = (![5,6,6,6,6,5] : Fin 6 → ℕ) i := by
  intro i
  have same : target.degree (corePath i) =
      @SimpleGraph.degree (Fin 16) target (corePath i) (Subtype.fintype _) :=
    congrArg (@SimpleGraph.degree (Fin 16) target (corePath i)) (Subsingleton.elim _ _)
  rw [same,targetRows.degree]
  exact (by decide +kernel : ∀ i : Fin 6,
    (targetStars (corePath i)).length = (![5,6,6,6,6,5] : Fin 6 → ℕ) i) i

def assignment : Fin 16 → Color :=
  ![c0,c1,c2,c0,c3,c0,c2,c0,c3,c3,c1,c2,c3,c2,c3,c2]
def base : source.Coloring Color := .mk assignment (by decide +kernel)

def chains : Fin 6 → List (Fin 16) :=
  ![[0,1,3,10,3,1,5,1,7,1,0],
   [0,11,7,6,5,13,3,2,3,13,5,6,7,11,0,15,0],
   [0,8,7,12,5,4,3,4,5,12,7,8,0,9,0,14,0],
   [1,2,10,11,10,13,10,2,1,6,1,15,1],
   [1,4,1,8,1,9,10,12,10,9,1,14,1],
   [2,9,11,8,15,14,15,8,11,12,6,12,13,4,13,12,11,9,2]]

def chain (a b : Color) : List (Fin 16) :=
  if (a = c0 ∧ b = c1) ∨ (a = c1 ∧ b = c0) then chains 0
  else if (a = c0 ∧ b = c2) ∨ (a = c2 ∧ b = c0) then chains 1
  else if (a = c0 ∧ b = c3) ∨ (a = c3 ∧ b = c0) then chains 2
  else if (a = c1 ∧ b = c2) ∨ (a = c2 ∧ b = c1) then chains 3
  else if (a = c1 ∧ b = c3) ∨ (a = c3 ∧ b = c1) then chains 4
  else chains 5

theorem chains_connected : ∀ a b, a ≠ b → (chain a b).IsChain source.Adj := by
  decide +kernel
theorem chains_exact : ∀ a b, a ≠ b → ∀ v,
    v ∈ chain a b ↔ assignment v = a ∨ assignment v = b := by decide +kernel

/-- One compact invariant covers every finite, adaptive physical history. -/
theorem history_only_renames {C : source.Coloring Color} (p : History base C) :
    PaletteOrbit assignment C :=
  history_paletteOrbit assignment chain chains_connected chains_exact p
    ⟨Equiv.refl _,fun _ => rfl⟩

/-- Keeping the whole source witness proper throughout cannot prepare the
new diagonal, although target colourings exist in this same exterior. -/
theorem no_whole_history_finishes {C : source.Coloring Color} (p : History base C) :
    ¬ ∃ D : target.Coloring Color, ∀ v, D v = C v := by
  obtain ⟨π,hC⟩ := history_only_renames p
  rintro ⟨D,agree⟩
  have same : D 9 = D 14 := by rw [agree,agree,hC,hC]; rfl
  exact D.valid (by decide +kernel : target.Adj 9 14) same

/-- Delete precisely the old cap, with no retained edge changed. -/
def keep (i : Fin 15) : Fin 16 :=
  if h : i.val < 9 then ⟨i.val,by omega⟩ else ⟨i.val+1,by omega⟩

def hole : SimpleGraph (Fin 15) where
  Adj u v := source.Adj (keep u) (keep v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => source.loopless.irrefl _ h⟩
instance : DecidableRel hole.Adj := by unfold hole; infer_instance

theorem deletion_exact : Function.Injective keep ∧
    (∀ v : Fin 16, (∃ i,keep i=v) ↔ v≠9) := by decide +kernel

def values : Fin 4 → Fin 15 → Color
  | 0 => ![c0,c1,c2,c0,c3,c0,c2,c0,c3,c1,c2,c3,c2,c3,c2]
  | 1 => ![c0,c1,c3,c0,c3,c0,c2,c0,c3,c1,c2,c3,c2,c3,c2]
  | 2 => ![c0,c2,c3,c0,c3,c0,c1,c0,c3,c1,c2,c3,c2,c3,c1]
  | 3 => ![c1,c2,c3,c0,c3,c0,c1,c0,c3,c1,c2,c3,c2,c3,c0]
theorem partial_proper : ∀ s u v, hole.Adj u v → values s u ≠ values s v := by
  decide +kernel

def state (s : Fin 4) : hole.Coloring Color :=
  .mk (values s) (fun h => partial_proper s _ _ h)

theorem initially_restricts : ∀ v, state 0 v = base (keep v) := by decide +kernel

def switchChain : Fin 3 → List (Fin 15) := ![[2],[6,1,14],[0,14]]
def switchRoot : Fin 3 → Fin 15 := ![2,1,0]
def firstColour : Fin 3 → Color := ![c2,c1,c0]
def secondColour : Fin 3 → Color := ![c3,c2,c1]

theorem switch_checked : ∀ i : Fin 3,
    switchRoot i ∈ switchChain i ∧ (switchChain i).IsChain hole.Adj ∧
    (∀ x ∈ switchChain i, state i.castSucc x = firstColour i ∨
      state i.castSucc x = secondColour i) ∧
    (∀ x ∈ switchChain i, ∀ y, hole.Adj x y →
      (state i.castSucc y = firstColour i ∨ state i.castSucc y = secondColour i) →
        y ∈ switchChain i) := by decide +kernel

def certificate (i : Fin 3) :
    KempeSeparatedChains.Certificate (state i.castSucc) (firstColour i) (secondColour i) where
  vertices := switchChain i
  root := switchRoot i
  root_mem := (switch_checked i).1
  connected := (switch_checked i).2.1
  active := (switch_checked i).2.2.1
  closed := (switch_checked i).2.2.2

theorem switch_eq (i : Fin 3) : (certificate i).swap = state i.succ := by
  ext x
  rw [KempeSeparatedChains.Certificate.swap_apply]
  exact (by decide +kernel : ∀ i : Fin 3, ∀ x : Fin 15,
    (if x ∈ switchChain i then
      Equiv.swap (firstColour i) (secondColour i) (state i.castSucc x)
      else state i.castSucc x) = state i.succ x) i x

noncomputable def partialHistory : History (state 0) (state 3) := by
  have indices : (0 : Fin 3).castSucc = (0 : Fin 4) ∧
      (0 : Fin 3).succ = (1 : Fin 4) ∧ (1 : Fin 3).castSucc = (1 : Fin 4) ∧
      (1 : Fin 3).succ = (2 : Fin 4) ∧ (2 : Fin 3).castSucc = (2 : Fin 4) ∧
      (2 : Fin 3).succ = (3 : Fin 4) := by decide +kernel
  have first := (certificate 0).step
  have second := (certificate 1).step
  have third := (certificate 2).step
  rw [switch_eq,indices.1,indices.2.1] at first
  rw [switch_eq,indices.2.2.1,indices.2.2.2.1] at second
  rw [switch_eq,indices.2.2.2.2.1,indices.2.2.2.2.2] at third
  exact .cons first (.cons second (.cons third (.refl _)))

def restoredValues : Fin 16 → Color :=
  ![c1,c2,c3,c0,c3,c0,c1,c0,c3,c0,c1,c2,c3,c2,c3,c0]
def restored : target.Coloring Color := .mk restoredValues (by decide +kernel)

def restoredSource : source.Coloring Color := .mk restoredValues (by decide +kernel)

/-- Deletion and reconstruction genuinely cross a whole-source Kempe class;
the successful endpoint was not reachable by a longer whole-source history. -/
theorem reconstruction_changes_class : ¬ Nonempty (History base restoredSource) := by
  rintro ⟨p⟩
  exact no_whole_history_finishes p ⟨restored,fun _ => rfl⟩

theorem reconstructs : ∀ v, restored (keep v) = state 3 v := by decide +kernel

/-- The partial route and the complete reconstructed witness are retained
jointly. Applications replay three switches, without repeating any search. -/
theorem partial_repair_exists : ∃ D : target.Coloring Color,
    Nonempty (History (state 0) (state 3)) ∧ ∀ v, D (keep v) = state 3 v :=
  ⟨restored,⟨partialHistory⟩,reconstructs⟩

theorem partial_history_length : partialHistory.length = 3 := rfl

end FourColor.TriangleStripPartialRepair
