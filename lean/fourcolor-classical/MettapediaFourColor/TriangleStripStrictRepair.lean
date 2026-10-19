import MettapediaFourColor.GraphTriangulationEuler
import Mettapedia.GraphTheory.FourColor.KempePaletteRigidity
import Mettapedia.GraphTheory.Kempe.SeparatedChains

/-!
# A strict strip reduction requires partial colouring repair

A spherical triangulation on 34 vertices contains the capped path-square
strip with core degrees 5,6,6,6,5. Every ambient degree is five or six.
Deleting its new pentagonal end and triangulating the five-sided hole
gives a planar source on 33 vertices, containing the shorter 5,6,6,5 strip.

An explicit source colouring has six connected bichromatic supports.
Consequently every finite whole-source Kempe history only permutes its
palette. All four colours remain around the deleted vertex, so no such
history can be reconstructed while retaining the whole source witness.

The target is colourable: delete the neighbouring cap as well, discard the
two auxiliary triangulation diagonals, switch one actual component, and
restore both caps. This is a counterexample to whole-source history
transport for this strict reduction. It does not refute strip reducibility
or repair that eliminates and reconstructs interior witnesses.

The strip configurations are from Robertson, Sanders, Seymour and Thomas;
Gonthier and Werner; and Chris Emery's Lean port. No configuration repair
certificate or Four Colour existence theorem is used here.
-/

namespace FourColor.TriangleStripStrictRepair

open Color SimpleGraph
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate
open Mettapedia.GraphTheory.FourColor.KempePaletteRigidity
open Mettapedia.GraphTheory.FourColor.SimpleGraphDartRotation

set_option maxRecDepth 10000

private theorem connected_of_tour {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (tour : List (Fin n)) (ne : tour ≠ []) (chain : tour.IsChain G.Adj)
    (covers : ∀ v, v ∈ tour) : G.Connected := by
  let p := Walk.ofSupport tour ne chain
  have reach (v : Fin n) : G.Reachable (tour.head ne) v := by
    refine ⟨p.takeUntil v ?_⟩
    simpa only [p,Walk.support_ofSupport] using covers v
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

def sourceStars : Fin 33 → List (Fin 33) :=
  ![[1,19,31,21,18,20],[0,20,2,22,8,19],[1,20,3,23,6,22],[2,20,18,24,4,23],[3,24,16,25,5,23],[4,
    25,14,26,6,23],[2,23,5,26,7,22],[6,26,13,27,8,22],[1,22,7,27,9,19],[8,27,12,28,31,19],[11,29,
    17,21,32,28],[10,28,12,30,15,29],[9,27,13,30,11,28],[7,26,14,30,12,27],[5,25,15,30,13,26],[11,
    30,14,25,16,29],[4,24,17,29,15,25],[10,29,16,24,18,21],[0,21,17,24,3,20],[0,1,8,9,31],[0,18,3,
    2,1],[0,31,32,10,17,18],[1,2,6,7,8],[2,3,4,5,6],[3,18,17,16,4],[4,16,15,14,5],[5,14,13,7,6],
    [7,13,12,9,8],[9,12,11,10,32,31],[10,11,15,16,17],[11,12,13,14,15],[0,19,9,28,32,21],[10,21,
    31,28]]
private theorem source_symmetric : ∀ u v, v ∈ sourceStars u → u ∈ sourceStars v := by
  decide +kernel
private theorem source_loopless : ∀ v, v ∉ sourceStars v := by decide +kernel
def source : SimpleGraph (Fin 33) where
  Adj u v := v ∈ sourceStars u
  symm := ⟨source_symmetric⟩
  loopless := ⟨source_loopless⟩
instance : DecidableRel source.Adj := by unfold source; infer_instance
def sourceRows : GraphRotationRows.Rows source :=
  ⟨sourceStars,by decide +kernel,fun _ _ => Iff.rfl⟩
def sourceRotation := sourceRows.rotation
  (⟨(0,1),by decide +kernel⟩ : source.Dart)
theorem source_cyclic : sourceRotation.IsVertexwiseCyclic := sourceRows.cyclic _
def sourceFaceStep (p : Fin 33 × Fin 33) := (p.2,sourceRows.next p.2 p.1)
theorem source_triangular : ExceptionalOverlap.Triangular sourceRotation := by
  have checked : ∀ u, (sourceStars u).all (fun v => decide
      (sourceFaceStep (sourceFaceStep (sourceFaceStep (u,v))) = (u,v))) = true := by
    decide +kernel
  intro d
  apply Dart.ext
  change sourceFaceStep (sourceFaceStep (sourceFaceStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)
def sourceTour : List (Fin 33) := [0,1,2,3,4,5,6,7,8,9,12,11,10,17,16,15,14,13,26,13,27,13,30,13,
    14,25,14,15,29,15,16,24,18,20,18,21,31,19,31,28,32,28,31,21,18,24,16,17,10,11,12,9,8,22,8,7,6,
    23,6,5,4,3,2,1,0]
theorem source_connected : source.Connected :=
  connected_of_tour source sourceTour (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem source_planar : (SimpleGraphBridge.rotationHypermap sourceRotation).Planar := by
  apply (GraphTriangulationEuler.planar_iff_balance sourceRotation source_cyclic
    source_connected (GraphTriangulationEuler.covered source_connected) source_triangular).mpr
  rw [sourceRows.dart_count,Nat.card_fin]
  decide +kernel

def targetStars : Fin 34 → List (Fin 34) :=
  ![[1,20,10,22,19,21],[0,21,2,23,8,20],[1,21,3,24,6,23],[2,21,19,25,4,24],[3,25,17,26,5,24],[4,
    26,15,27,6,24],[2,24,5,27,7,23],[6,27,14,28,8,23],[1,23,7,28,9,20],[8,28,13,29,32,20],[0,20,
    32,33,22],[12,30,18,22,33,29],[11,29,13,31,16,30],[9,28,14,31,12,29],[7,27,15,31,13,28],[5,26,
    16,31,14,27],[12,31,15,26,17,30],[4,25,18,30,16,26],[11,30,17,25,19,22],[0,22,18,25,3,21],[0,
    1,8,9,32,10],[0,19,3,2,1],[0,10,33,11,18,19],[1,2,6,7,8],[2,3,4,5,6],[3,19,18,17,4],[4,17,16,
    15,5],[5,15,14,7,6],[7,14,13,9,8],[9,13,12,11,33,32],[11,12,16,17,18],[12,13,14,15,16],[9,29,
    33,10,20],[10,32,29,11,22]]
private theorem target_symmetric : ∀ u v, v ∈ targetStars u → u ∈ targetStars v := by
  decide +kernel
private theorem target_loopless : ∀ v, v ∉ targetStars v := by decide +kernel
def target : SimpleGraph (Fin 34) where
  Adj u v := v ∈ targetStars u
  symm := ⟨target_symmetric⟩
  loopless := ⟨target_loopless⟩
instance : DecidableRel target.Adj := by unfold target; infer_instance
def targetRows : GraphRotationRows.Rows target :=
  ⟨targetStars,by decide +kernel,fun _ _ => Iff.rfl⟩
def targetRotation := targetRows.rotation
  (⟨(0,1),by decide +kernel⟩ : target.Dart)
theorem target_cyclic : targetRotation.IsVertexwiseCyclic := targetRows.cyclic _
def targetFaceStep (p : Fin 34 × Fin 34) := (p.2,targetRows.next p.2 p.1)
theorem target_triangular : ExceptionalOverlap.Triangular targetRotation := by
  have checked : ∀ u, (targetStars u).all (fun v => decide
      (targetFaceStep (targetFaceStep (targetFaceStep (u,v))) = (u,v))) = true := by
    decide +kernel
  intro d
  apply Dart.ext
  change targetFaceStep (targetFaceStep (targetFaceStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)
def targetTour : List (Fin 34) := [0,1,2,3,4,5,6,7,8,9,13,12,11,18,17,16,15,14,27,14,28,14,31,14,
    15,26,15,16,30,16,17,25,19,21,19,22,10,20,32,29,33,29,32,20,10,22,19,25,17,18,11,12,13,9,8,23,
    8,7,6,24,6,5,4,3,2,1,0]
theorem target_connected : target.Connected :=
  connected_of_tour target targetTour (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem target_planar : (SimpleGraphBridge.rotationHypermap targetRotation).Planar := by
  apply (GraphTriangulationEuler.planar_iff_balance targetRotation target_cyclic
    target_connected (GraphTriangulationEuler.covered target_connected) target_triangular).mpr
  rw [targetRows.dart_count,Nat.card_fin]
  decide +kernel

def embed : Fin 33 → Fin 34 := ![0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,
    26,27,28,29,30,31,32,33]
theorem deletion_exact : Function.Injective embed ∧
    (∀ v : Fin 34, (∃ i,embed i=v) ↔ v≠10) := by decide +kernel
theorem strict_descent : Fintype.card (Fin 33) < Fintype.card (Fin 34) := by decide +kernel

/-- Exactly the deleted cap and the two auxiliary diagonals distinguish the graphs. -/
theorem retained_adjacency : ∀ u v,
    source.Adj u v ↔ target.Adj (embed u) (embed v) ∨
      ((embed u=32 ∧ embed v=22) ∨ (embed u=22 ∧ embed v=32)) ∨
      ((embed u=32 ∧ embed v=0) ∨ (embed u=0 ∧ embed v=32)) := by
  decide +kernel
theorem hole_exact : ∀ v : Fin 34,
    target.Adj 10 v ↔ v ∈ ([22,0,20,32,33] : List (Fin 34)) := by decide +kernel

theorem target_degrees : ∀ v : Fin 34, target.degree v = 5 ∨ target.degree v = 6 := by
  intro v
  have same : target.degree v =
      @SimpleGraph.degree (Fin 34) target v (Subtype.fintype _) :=
    congrArg (@SimpleGraph.degree (Fin 34) target v) (Subsingleton.elim _ _)
  rw [same,targetRows.degree]
  exact (by decide +kernel : ∀ v : Fin 34,
    (targetStars v).length=5 ∨ (targetStars v).length=6) v

def sourceCore : Fin 4 → Fin 33 := ![19,0,1,20]
def targetCore : Fin 5 → Fin 34 := ![10,20,0,1,21]
theorem source_core : (∀ i j : Fin 4, source.Adj (sourceCore i) (sourceCore j) ↔
    i≠j ∧ i.val ≤ j.val+2 ∧ j.val ≤ i.val+2) ∧
    (∀ i, (sourceStars (sourceCore i)).length = (![5,6,6,5] : Fin 4 → ℕ) i) := by
  decide +kernel
theorem target_core : (∀ i j : Fin 5, target.Adj (targetCore i) (targetCore j) ↔
    i≠j ∧ i.val ≤ j.val+2 ∧ j.val ≤ i.val+2) ∧
    (∀ i, (targetStars (targetCore i)).length = (![5,6,6,6,5] : Fin 5 → ℕ) i) := by
  decide +kernel

def assignment : Fin 33 → Color := ![c2,c0,c2,c1,c0,c1,c0,c1,c2,c3,c2,c3,c2,c3,c0,c2,c1,c3,c0,c1,
    c3,c1,c3,c3,c2,c3,c2,c0,c1,c0,c1,c0,c3]
def base : source.Coloring Color := .mk assignment (by decide +kernel)
def chains : Fin 6 → List (Fin 33) := ![[1,19,31,21,18,3,4,5,6,7,27,7,6,5,14,30,14,5,4,16,29,16,4,
    3,18,21,31,28,31,19,1],[0,1,2,6,26,14,15,29,10,29,15,14,26,6,2,1,8,27,12,27,8,1,0,18,24,4,24,
    18,0,31,0],[1,20,18,17,29,11,29,17,18,20,1,22,6,23,4,25,14,13,27,9,31,32,31,9,27,13,14,25,4,
    23,6,22,1],[0,19,8,7,26,5,26,7,8,19,0,21,10,28,12,30,15,16,24,3,2,3,24,16,15,30,12,28,10,21,
    0],[3,20,3,23,5,25,16,17,21,32,28,9,19,9,28,11,30,13,7,22,7,13,30,11,28,32,21,17,16,25,5,23,
    3],[0,20,2,22,8,9,12,11,10,17,24,17,10,32,10,11,15,25,15,11,12,13,26,13,12,9,8,22,2,23,2,20,0]]
def chain (a b : Color) : List (Fin 33) :=
  if (a=c0 ∧ b=c1) ∨ (a=c1 ∧ b=c0) then chains 0
  else if (a=c0 ∧ b=c2) ∨ (a=c2 ∧ b=c0) then chains 1
  else if (a=c0 ∧ b=c3) ∨ (a=c3 ∧ b=c0) then chains 2
  else if (a=c1 ∧ b=c2) ∨ (a=c2 ∧ b=c1) then chains 3
  else if (a=c1 ∧ b=c3) ∨ (a=c3 ∧ b=c1) then chains 4
  else chains 5
theorem chains_connected : ∀ a b, a≠b → (chain a b).IsChain source.Adj := by
  decide +kernel
theorem chains_exact : ∀ a b, a≠b → ∀ v,
    v ∈ chain a b ↔ assignment v=a ∨ assignment v=b := by decide +kernel
theorem history_only_renames {C : source.Coloring Color} (p : History base C) :
    PaletteOrbit assignment C :=
  history_paletteOrbit assignment chain chains_connected chains_exact p
    ⟨Equiv.refl _,fun _ => rfl⟩
theorem hole_sees_every_colour : ∀ a : Color, ∃ v : Fin 33,
    target.Adj 10 (embed v) ∧ assignment v=a := by decide +kernel

/-- This rules out every finite adaptive whole-source history, not merely a schedule. -/
theorem no_whole_history_finishes {C : source.Coloring Color} (p : History base C) :
    ¬ ∃ D : target.Coloring Color, ∀ v, D (embed v)=C v := by
  obtain ⟨π,hC⟩ := history_only_renames p
  rintro ⟨D,agree⟩
  obtain ⟨v,adj,hit⟩ := hole_sees_every_colour (π.symm (D 10))
  have same : D 10 = D (embed v) := by
    rw [agree,hC,hit,Equiv.apply_symm_apply]
  exact D.valid adj same

/-- Delete both caps and discard the auxiliary triangulation diagonals. -/
def keep : Fin 32 → Fin 34 := ![0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,21,22,23,24,25,26,
    27,28,29,30,31,32,33]
def hole : SimpleGraph (Fin 32) where
  Adj u v := target.Adj (keep u) (keep v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => target.loopless.irrefl _ h⟩
instance : DecidableRel hole.Adj := by unfold hole; infer_instance
theorem partial_deletion_exact : Function.Injective keep ∧
    (∀ v : Fin 34, (∃ i,keep i=v) ↔ v≠10 ∧ v≠20) := by decide +kernel
def initialValues : Fin 32 → Color := ![c2,c0,c2,c1,c0,c1,c0,c1,c2,c3,c2,c3,c2,c3,c0,c2,c1,c3,c0,
    c3,c1,c3,c3,c2,c3,c2,c0,c1,c0,c1,c0,c3]
def finalValues : Fin 32 → Color := ![c0,c2,c0,c1,c2,c1,c2,c1,c0,c3,c0,c3,c0,c3,c2,c0,c1,c3,c2,c3,
    c1,c3,c3,c0,c3,c0,c2,c1,c2,c1,c0,c3]
def initial : hole.Coloring Color := .mk initialValues (by decide +kernel)
def final : hole.Coloring Color := .mk finalValues (by decide +kernel)
theorem initially_restricts : ∀ i j, embed i=keep j → base i=initial j := by
  decide +kernel
def switchWalk : List (Fin 32) := [0,1,2,6,25,14,15,28,10,28,15,14,25,6,2,1,8,26,12,26,8,1,0,18,
    23,4,23,18,0]
theorem switch_checked : 0 ∈ switchWalk ∧ switchWalk.IsChain hole.Adj ∧
    (∀ x ∈ switchWalk, initial x=c2 ∨ initial x=c0) ∧
    (∀ x ∈ switchWalk, ∀ y, hole.Adj x y →
      (initial y=c2 ∨ initial y=c0) → y ∈ switchWalk) := by decide +kernel
def certificate : KempeSeparatedChains.Certificate initial c2 c0 where
  vertices := switchWalk
  root := 0
  root_mem := switch_checked.1
  connected := switch_checked.2.1
  active := switch_checked.2.2.1
  closed := switch_checked.2.2.2
theorem switch_eq : certificate.swap = final := by
  ext x
  rw [KempeSeparatedChains.Certificate.swap_apply]
  exact (by decide +kernel : ∀ x : Fin 32,
    (if x ∈ switchWalk then Equiv.swap c2 c0 (initial x) else initial x)=final x) x
noncomputable def partialHistory : History initial final := by
  have step := certificate.step
  rw [switch_eq] at step
  exact .cons step (.refl _)
def restoredValues : Fin 34 → Color := ![c0,c2,c0,c1,c2,c1,c2,c1,c0,c3,c2,c0,c3,c0,c3,c2,c0,c1,c3,
    c2,c1,c3,c1,c3,c3,c0,c3,c0,c2,c1,c2,c1,c0,c3]
def restored : target.Coloring Color := .mk restoredValues (by decide +kernel)
theorem reconstructs : ∀ v, restored (keep v)=final v := by decide +kernel
theorem partial_repair_exists : ∃ D : target.Coloring Color,
    Nonempty (History initial final) ∧ ∀ v, D (keep v)=final v :=
  ⟨restored,⟨partialHistory⟩,reconstructs⟩
theorem partial_history_length : partialHistory.length=1 := rfl

end FourColor.TriangleStripStrictRepair
