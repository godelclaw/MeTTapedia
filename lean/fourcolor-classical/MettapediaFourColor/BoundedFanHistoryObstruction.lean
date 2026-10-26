import MettapediaFourColor.GraphTriangulationEuler
import Mettapedia.GraphTheory.FourColor.KempePaletteRigidity
import Mettapedia.GraphTheory.Kempe.SeparatedChains

/-!
# Whole-parent fan transport requires interior elimination

Both graphs are simple spherical triangulations of minimum degree five.
The source contains the degree-seven four-five fan, and the target contains
its degree-eight five-five extension. The same annular exterior is retained.
Their only difference is the end-triangle diagonal flip.

An explicit source colouring has six connected bichromatic supports.
Every adaptive finite whole-source Kempe history therefore only renames
colours and leaves the target diagonal monochromatic. Removing the new
interior petal releases two physical component switches; restoring it gives
a complete target colouring.

This refutes whole-source history transport for the stated fan extension.
It does not refute fan reducibility, exterior-class repair, or transport
that eliminates and reconstructs interior witnesses. No Four Colour
existence theorem or configuration repair certificate is used.
-/

namespace FourColor.BoundedFanHistoryObstruction

open Color SimpleGraph
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate
open Mettapedia.GraphTheory.FourColor.KempePaletteRigidity
open Mettapedia.GraphTheory.FourColor.SimpleGraphDartRotation

set_option maxRecDepth 10000

private theorem connected_of_tour {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (walk : List (Fin n)) (ne : walk ≠ []) (chain : walk.IsChain G.Adj)
    (covers : ∀ v, v ∈ walk) : G.Connected := by
  let p := Walk.ofSupport walk ne chain
  have reach (v : Fin n) : G.Reachable (walk.head ne) v := by
    refine ⟨p.takeUntil v ?_⟩
    simpa only [p,Walk.support_ofSupport] using covers v
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

def sourceStars : Fin 25 → List (Fin 25) :=
  ![[1,8,12,7,23,15],[0,15,16,13,2,8],[1,13,14,3,9,8],[2,14,18,19,4,9],[3,19,20,5,10,9],[4,20,21,6,11,10],[5,21,22,7,12,11],[0,12,6,22,23],[0,1,2,9,10,11,12],[2,3,4,10,8],[4,5,11,8,9],[5,6,12,8,10],[0,8,11,6,7],[1,16,17,14,2],[2,13,17,18,3],[0,23,24,16,1],[1,15,24,17,13],[13,16,24,18,14],[3,14,17,24,19],[3,18,24,20,4],[4,19,24,21,5],[5,20,24,22,6],[6,21,24,23,7],[0,7,22,24,15],[15,23,22,21,20,19,18,17,16]]

private theorem source_symmetric : ∀ u v, v ∈ sourceStars u → u ∈ sourceStars v := by
  decide +kernel
private theorem source_loopless : ∀ v, v ∉ sourceStars v := by decide +kernel

def source : SimpleGraph (Fin 25) where
  Adj u v := v ∈ sourceStars u
  symm := ⟨source_symmetric⟩
  loopless := ⟨source_loopless⟩
instance : DecidableRel source.Adj := by unfold source; infer_instance

def sourceRows : GraphRotationRows.Rows source :=
  ⟨sourceStars,by decide +kernel,fun _ _ => Iff.rfl⟩
def sourceRotation := sourceRows.rotation
  (⟨(0,1),by decide +kernel⟩ : source.Dart)
theorem source_cyclic : sourceRotation.IsVertexwiseCyclic := sourceRows.cyclic _
def sourceFaceStep (p : Fin 25 × Fin 25) := (p.2,sourceRows.next p.2 p.1)
theorem source_triangular : ExceptionalOverlap.Triangular sourceRotation := by
  have checked : ∀ u, (sourceStars u).all (fun v => decide
      (sourceFaceStep (sourceFaceStep (sourceFaceStep (u,v))) = (u,v))) = true := by
    decide +kernel
  intro d
  apply Dart.ext
  change sourceFaceStep (sourceFaceStep (sourceFaceStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)

def sourceTour : List (Fin 25) := [0,1,2,3,4,5,6,7,12,8,9,10,11,10,9,8,12,7,22,21,20,19,18,14,13,16,15,23,24,17,24,23,15,16,13,14,18,19,20,21,22,7,6,5,4,3,2,1,0]
theorem source_connected : source.Connected :=
  connected_of_tour source sourceTour (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem source_planar : (SimpleGraphBridge.rotationHypermap sourceRotation).Planar := by
  apply (GraphTriangulationEuler.planar_iff_balance sourceRotation source_cyclic
    source_connected (GraphTriangulationEuler.covered source_connected) source_triangular).mpr
  rw [sourceRows.dart_count,Nat.card_fin]
  decide +kernel

theorem source_minimum_five : ∀ v : Fin 25, 5 ≤ source.degree v := by
  intro v
  have same : source.degree v =
      @SimpleGraph.degree (Fin 25) source v (Subtype.fintype _) :=
    congrArg (@SimpleGraph.degree (Fin 25) source v) (Subsingleton.elim _ _)
  rw [same,sourceRows.degree]
  exact (by decide +kernel : ∀ v : Fin 25, 5 ≤ (sourceStars v).length) v

def targetStars : Fin 25 → List (Fin 25) :=
  ![[1,8,12,7,23,15],[0,15,16,13,8],[3,9,8,13,14],[2,14,18,19,4,9],[3,19,20,5,10,9],[4,20,21,6,11,10],[5,21,22,7,12,11],[0,12,6,22,23],[0,1,13,2,9,10,11,12],[2,3,4,10,8],[4,5,11,8,9],[5,6,12,8,10],[0,8,11,6,7],[1,16,17,14,2,8],[2,13,17,18,3],[0,23,24,16,1],[1,15,24,17,13],[13,16,24,18,14],[3,14,17,24,19],[3,18,24,20,4],[4,19,24,21,5],[5,20,24,22,6],[6,21,24,23,7],[0,7,22,24,15],[15,23,22,21,20,19,18,17,16]]

private theorem target_symmetric : ∀ u v, v ∈ targetStars u → u ∈ targetStars v := by
  decide +kernel
private theorem target_loopless : ∀ v, v ∉ targetStars v := by decide +kernel

def target : SimpleGraph (Fin 25) where
  Adj u v := v ∈ targetStars u
  symm := ⟨target_symmetric⟩
  loopless := ⟨target_loopless⟩
instance : DecidableRel target.Adj := by unfold target; infer_instance

def targetRows : GraphRotationRows.Rows target :=
  ⟨targetStars,by decide +kernel,fun _ _ => Iff.rfl⟩
def targetRotation := targetRows.rotation
  (⟨(0,1),by decide +kernel⟩ : target.Dart)
theorem target_cyclic : targetRotation.IsVertexwiseCyclic := targetRows.cyclic _
def targetFaceStep (p : Fin 25 × Fin 25) := (p.2,targetRows.next p.2 p.1)
theorem target_triangular : ExceptionalOverlap.Triangular targetRotation := by
  have checked : ∀ u, (targetStars u).all (fun v => decide
      (targetFaceStep (targetFaceStep (targetFaceStep (u,v))) = (u,v))) = true := by
    decide +kernel
  intro d
  apply Dart.ext
  change targetFaceStep (targetFaceStep (targetFaceStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)

def targetTour : List (Fin 25) := [0,1,8,2,3,4,5,6,7,12,11,10,9,10,11,12,7,22,21,20,19,18,14,13,16,15,23,24,17,24,23,15,16,13,14,18,19,20,21,22,7,6,5,4,3,2,8,1,0]
theorem target_connected : target.Connected :=
  connected_of_tour target targetTour (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem target_planar : (SimpleGraphBridge.rotationHypermap targetRotation).Planar := by
  apply (GraphTriangulationEuler.planar_iff_balance targetRotation target_cyclic
    target_connected (GraphTriangulationEuler.covered target_connected) target_triangular).mpr
  rw [targetRows.dart_count,Nat.card_fin]
  decide +kernel

theorem target_minimum_five : ∀ v : Fin 25, 5 ≤ target.degree v := by
  intro v
  have same : target.degree v =
      @SimpleGraph.degree (Fin 25) target v (Subtype.fintype _) :=
    congrArg (@SimpleGraph.degree (Fin 25) target v) (Subsingleton.elim _ _)
  rw [same,targetRows.degree]
  exact (by decide +kernel : ∀ v : Fin 25, 5 ≤ (targetStars v).length) v

/-- The end triangle changes one diagonal and keeps every other edge. -/
theorem flip_exact : ∀ u v,
    target.Adj u v ↔
      (source.Adj u v ∧ ¬ ((u=1 ∧ v=2) ∨ (u=2 ∧ v=1))) ∨
      ((u=8 ∧ v=13) ∨ (u=13 ∧ v=8)) := by decide +kernel

def oldPetals : Fin 4 → Fin 25 := ![9,10,11,12]
def newPetals : Fin 5 → Fin 25 := ![2,9,10,11,12]

/-- Exact complete stars specify both family members, rather than a shape
with unverified prescribed degrees. -/
theorem family_stars :
    sourceStars 8 = [0,1,2,9,10,11,12] ∧
    targetStars 8 = [0,1,13,2,9,10,11,12] ∧
    (∀ i : Fin 4, (sourceStars (oldPetals i)).length = 5) ∧
    (∀ i : Fin 5, (targetStars (newPetals i)).length = 5) ∧
    (∀ i j : Fin 4, source.Adj (oldPetals i) (oldPetals j) ↔
      i.val+1=j.val ∨ j.val+1=i.val) ∧
    (∀ i j : Fin 5, target.Adj (newPetals i) (newPetals j) ↔
      i.val+1=j.val ∨ j.val+1=i.val) := by decide +kernel

def assignment : Fin 25 → Color := ![c0,c1,c2,c3,c1,c3,c1,c3,c3,c0,c2,c0,c2,c3,c1,c3,c0,c2,c0,c2,c0,c2,c0,c2,c1]
def base : source.Coloring Color := .mk assignment (by decide +kernel)
def chains : Fin 6 → List (Fin 25) := ![[0,1,16,24,18,14,18,24,20,4,9,4,20,24,22,6,11,6,22,24,16,1,0],[0,12,11,10,9,2,9,10,11,12,0,23,22,21,20,19,18,17,16,17,18,19,20,21,22,23,0],[0,7,22,7,0,8,9,3,18,3,9,8,11,5,20,5,11,8,0,15,16,13,16,15,0],[1,2,14,17,24,19,4,10,4,19,24,21,6,12,6,21,24,23,24,17,14,2,1],[1,8,1,13,14,3,4,5,6,7,6,5,4,3,14,13,1,15,24,15,1],[2,3,19,3,2,8,10,5,21,5,10,8,12,7,23,15,23,7,12,8,2,13,17,13,2]]
def chain (a b : Color) : List (Fin 25) :=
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

/-- No longer or adaptive whole-source history can supply the new diagonal. -/
theorem no_whole_history_finishes {C : source.Coloring Color} (p : History base C) :
    ¬ ∃ D : target.Coloring Color, ∀ v, D v=C v := by
  obtain ⟨π,hC⟩ := history_only_renames p
  rintro ⟨D,agree⟩
  have same : D 8 = D 13 := by rw [agree,agree,hC,hC]; rfl
  exact D.valid (by decide +kernel : target.Adj 8 13) same

/-- Release precisely the petal moved from the old boundary into the core. -/
def keep (i : Fin 24) : Fin 25 :=
  if h : i.val < 2 then ⟨i.val,by omega⟩ else ⟨i.val+1,by omega⟩
def hole : SimpleGraph (Fin 24) where
  Adj u v := source.Adj (keep u) (keep v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => source.loopless.irrefl _ h⟩
instance : DecidableRel hole.Adj := by unfold hole; infer_instance

theorem deletion_exact : Function.Injective keep ∧
    (∀ v : Fin 25, (∃ i,keep i=v) ↔ v≠2) := by decide +kernel

def values : Fin 3 → Fin 24 → Color
  | 0 => ![c0,c1,c3,c1,c3,c1,c3,c3,c0,c2,c0,c2,c3,c1,c3,c0,c2,c0,c2,c0,c2,c0,c2,c1]
  | 1 => ![c0,c2,c3,c1,c3,c1,c3,c3,c0,c2,c0,c2,c3,c1,c3,c0,c2,c0,c2,c0,c2,c0,c2,c1]
  | 2 => ![c0,c2,c1,c3,c1,c3,c1,c3,c0,c2,c0,c2,c1,c3,c3,c0,c2,c0,c2,c0,c2,c0,c2,c1]
theorem partial_proper : ∀ s u v, hole.Adj u v → values s u ≠ values s v := by
  decide +kernel
def state (s : Fin 3) : hole.Coloring Color :=
  .mk (values s) (fun h => partial_proper s _ _ h)
theorem initially_restricts : ∀ v, state 0 v = base (keep v) := by decide +kernel

def switchChain : Fin 2 → List (Fin 24) := ![[1],[2,3,4,5,6,5,4,3,2,13,12,13,2]]
def switchRoot : Fin 2 → Fin 24 := ![1,2]
def firstColour : Fin 2 → Color := ![c1,c1]
def secondColour : Fin 2 → Color := ![c2,c3]

theorem switch_checked : ∀ i : Fin 2,
    switchRoot i ∈ switchChain i ∧ (switchChain i).IsChain hole.Adj ∧
    (∀ x ∈ switchChain i, state i.castSucc x = firstColour i ∨
      state i.castSucc x = secondColour i) ∧
    (∀ x ∈ switchChain i, ∀ y, hole.Adj x y →
      (state i.castSucc y = firstColour i ∨ state i.castSucc y = secondColour i) →
        y ∈ switchChain i) := by decide +kernel

def certificate (i : Fin 2) :
    KempeSeparatedChains.Certificate (state i.castSucc) (firstColour i) (secondColour i) where
  vertices := switchChain i
  root := switchRoot i
  root_mem := (switch_checked i).1
  connected := (switch_checked i).2.1
  active := (switch_checked i).2.2.1
  closed := (switch_checked i).2.2.2

theorem switch_eq (i : Fin 2) : (certificate i).swap = state i.succ := by
  ext x
  rw [KempeSeparatedChains.Certificate.swap_apply]
  exact (by decide +kernel : ∀ i : Fin 2, ∀ x : Fin 24,
    (if x ∈ switchChain i then
      Equiv.swap (firstColour i) (secondColour i) (state i.castSucc x)
      else state i.castSucc x) = state i.succ x) i x

noncomputable def partialHistory : History (state 0) (state 2) := by
  have indices : (0 : Fin 2).castSucc = (0 : Fin 3) ∧
      (0 : Fin 2).succ = (1 : Fin 3) ∧ (1 : Fin 2).castSucc = (1 : Fin 3) ∧
      (1 : Fin 2).succ = (2 : Fin 3) := by decide +kernel
  have first := (certificate 0).step
  have second := (certificate 1).step
  rw [switch_eq,indices.1,indices.2.1] at first
  rw [switch_eq,indices.2.2.1,indices.2.2.2] at second
  exact .cons first (.cons second (.refl _))

def restoredValues : Fin 25 → Color := ![c0,c2,c2,c1,c3,c1,c3,c1,c3,c0,c2,c0,c2,c1,c3,c3,c0,c2,c0,c2,c0,c2,c0,c2,c1]
def restored : target.Coloring Color := .mk restoredValues (by decide +kernel)
theorem reconstructs : ∀ v, restored (keep v) = state 2 v := by decide +kernel

/-- Two actual switches after elimination suffice for this same exterior.
This fixture is not a universally supplied fan repair theorem. -/
theorem partial_repair_exists : ∃ D : target.Coloring Color,
    Nonempty (History (state 0) (state 2)) ∧ ∀ v, D (keep v) = state 2 v :=
  ⟨restored,⟨partialHistory⟩,reconstructs⟩

theorem partial_history_length : partialHistory.length = 2 := rfl

end FourColor.BoundedFanHistoryObstruction
