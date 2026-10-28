import MettapediaFourColor.FacialHoleExchange
import MettapediaFourColor.GraphRotationRows

/-!
# Hole movement in two embedded capped strips

Both spherical graphs retain the full prescribed strip stars and use an
apex only in the exterior. Every colouring of each deleted-vertex graph
is admitted. One physical switch either finishes or moves the hole to
the stated core neighbour or adjacent pair, keeping all other values.
No universal strip strategy or new reducibility certificate is asserted.
-/

namespace FourColor.FacialHoleExamples

open Color SimpleGraph FacialHoleExchange
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

set_option maxRecDepth 16384

private theorem connected_of_tour {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (walk : List (Fin n)) (ne : walk ≠ []) (chain : walk.IsChain G.Adj)
    (covers : ∀ v, v ∈ walk) : G.Connected := by
  let p := Walk.ofSupport walk ne chain
  have reach (v : Fin n) : G.Reachable (walk.head ne) v := by
    refine ⟨p.takeUntil v ?_⟩
    simpa only [p,Walk.support_ofSupport] using covers v
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

def straightStars : Fin 15 → List (Fin 15) :=
  ![
  [1,9,11,8,14],
  [0,14,2,9],
  [1,14,3,10,9],
  [2,14,4,13,10],
  [3,14,5,13],
  [4,14,6,12,13],
  [5,14,7,12],
  [6,14,8,11,12],
  [0,11,7,14],
  [0,1,2,10,11],
  [2,3,13,12,11,9],
  [0,9,10,12,7,8],
  [5,6,7,11,10,13],
  [3,4,5,12,10],
  [0,8,7,6,5,4,3,2,1]]
private theorem straight_symmetric : ∀ u v, v ∈ straightStars u → u ∈ straightStars v := by
  decide +kernel
private theorem straight_loopless : ∀ v, v ∉ straightStars v := by decide +kernel
def straight : SimpleGraph (Fin 15) where
  Adj u v := v ∈ straightStars u
  symm := ⟨straight_symmetric⟩
  loopless := ⟨straight_loopless⟩
instance : DecidableRel straight.Adj := by unfold straight; infer_instance
def straightRows : GraphRotationRows.Rows straight :=
  ⟨straightStars,by decide +kernel,fun _ _ => Iff.rfl⟩
def straightRotation := straightRows.rotation (⟨(0,1),by decide +kernel⟩ : straight.Dart)
theorem straight_cyclic : straightRotation.IsVertexwiseCyclic := straightRows.cyclic _
def straightFaceStep (p : Fin 15 × Fin 15) := (p.2,straightRows.next p.2 p.1)
theorem straight_triangular : ExceptionalOverlap.Triangular straightRotation := by
  have checked : ∀ u, (straightStars u).all (fun v => decide
      (straightFaceStep (straightFaceStep (straightFaceStep (u,v))) = (u,v))) = true := by
    decide +kernel
  intro d
  apply Dart.ext
  change straightFaceStep (straightFaceStep (straightFaceStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)
def straightTour : List (Fin 15) :=
  [0,1,2,3,4,5,6,7,8,11,9,10,12,13,12,10,9,11,8,14,8,7,6,5,4,3,2,1,0]
theorem straight_connected : straight.Connected :=
  connected_of_tour straight straightTour (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem straight_darts : Nat.card straight.Dart = 78 := by
  rw [straightRows.dart_count]
  decide +kernel
theorem straight_planar : (SimpleGraphBridge.rotationHypermap straightRotation).Planar :=
  (GraphTriangulationEuler.planar_iff_balance straightRotation straight_cyclic
    straight_connected (GraphTriangulationEuler.covered straight_connected)
    straight_triangular).mpr (by rw [Nat.card_fin,straight_darts])
def straightCore : List (Fin 15) := [9,10,11,12,13]
theorem straight_profile : ∀ v ∈ straightCore,
    (straightStars v).length = if v=9 ∨ v=13 then 5 else 6 := by
  decide +kernel

def straight5Port (i : Fin 5) : {v : Fin 15 // v ≠ 9} :=
  ⟨(![10,11,0,1,2] : Fin 5 → Fin 15) i,by fin_cases i <;> decide +kernel⟩
def straight5 : Star straightRotation 5 where
  centre := 9
  port := straight5Port
  injective := by decide +kernel
  edge := by decide +kernel
  cover := by decide +kernel
  turn := by intro i; apply Dart.ext; fin_cases i <;> decide +kernel

theorem straight5_targets : (straight5.port 0).val ∈ straightCore := by decide +kernel

/-- Every induction colouring enters; there is no favourable boundary premise. -/
theorem straight5_moves (C : straight5.Graph.Coloring Color) :
    ∃ D : straight5.Graph.Coloring Color, ∃ h : History C D,
      h.length ≤ 1 ∧ straight5.Reaches {0} D :=
  FacialHoleExchange.five straight5 straight_triangular
    straight_cyclic straight_connected straight_planar C

def straight6Port (i : Fin 6) : {v : Fin 15 // v ≠ 10} :=
  ⟨(![13,12,11,9,2,3] : Fin 6 → Fin 15) i,by fin_cases i <;> decide +kernel⟩
def straight6 : Star straightRotation 6 where
  centre := 10
  port := straight6Port
  injective := by decide +kernel
  edge := by decide +kernel
  cover := by decide +kernel
  turn := by intro i; apply Dart.ext; fin_cases i <;> decide +kernel

theorem straight6_targets :
    (straight6.port 0).val ∈ straightCore ∧ (straight6.port 1).val ∈ straightCore := by
  decide +kernel

/-- Every induction colouring enters; there is no favourable boundary premise. -/
theorem straight6_moves (C : straight6.Graph.Coloring Color) :
    ∃ D : straight6.Graph.Coloring Color, ∃ h : History C D,
      h.length ≤ 1 ∧ straight6.Reaches {0,1} D :=
  FacialHoleExchange.six straight6 straight_triangular
    straight_cyclic straight_connected straight_planar C

def bentStars : Fin 17 → List (Fin 17) :=
  ![
  [1,10,12,9,16],
  [0,16,2,10],
  [1,16,3,15,11,10],
  [2,16,4,15],
  [3,16,5,14,15],
  [4,16,6,14],
  [5,16,7,13,14],
  [6,16,8,13],
  [7,16,9,12,13],
  [0,12,8,16],
  [0,1,2,11,12],
  [2,15,14,13,12,10],
  [0,10,11,13,8,9],
  [6,7,8,12,11,14],
  [4,5,6,13,11,15],
  [2,3,4,14,11],
  [0,9,8,7,6,5,4,3,2,1]]
private theorem bent_symmetric : ∀ u v, v ∈ bentStars u → u ∈ bentStars v := by
  decide +kernel
private theorem bent_loopless : ∀ v, v ∉ bentStars v := by decide +kernel
def bent : SimpleGraph (Fin 17) where
  Adj u v := v ∈ bentStars u
  symm := ⟨bent_symmetric⟩
  loopless := ⟨bent_loopless⟩
instance : DecidableRel bent.Adj := by unfold bent; infer_instance
def bentRows : GraphRotationRows.Rows bent :=
  ⟨bentStars,by decide +kernel,fun _ _ => Iff.rfl⟩
def bentRotation := bentRows.rotation (⟨(0,1),by decide +kernel⟩ : bent.Dart)
theorem bent_cyclic : bentRotation.IsVertexwiseCyclic := bentRows.cyclic _
def bentFaceStep (p : Fin 17 × Fin 17) := (p.2,bentRows.next p.2 p.1)
theorem bent_triangular : ExceptionalOverlap.Triangular bentRotation := by
  have checked : ∀ u, (bentStars u).all (fun v => decide
      (bentFaceStep (bentFaceStep (bentFaceStep (u,v))) = (u,v))) = true := by
    decide +kernel
  intro d
  apply Dart.ext
  change bentFaceStep (bentFaceStep (bentFaceStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)
def bentTour : List (Fin 17) :=
  [0,1,2,3,4,5,6,7,8,9,12,10,11,13,14,15,14,13,11,10,12,9,16,9,8,7,6,5,4,3,2,1,0]
theorem bent_connected : bent.Connected :=
  connected_of_tour bent bentTour (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem bent_darts : Nat.card bent.Dart = 90 := by
  rw [bentRows.dart_count]
  decide +kernel
theorem bent_planar : (SimpleGraphBridge.rotationHypermap bentRotation).Planar :=
  (GraphTriangulationEuler.planar_iff_balance bentRotation bent_cyclic
    bent_connected (GraphTriangulationEuler.covered bent_connected)
    bent_triangular).mpr (by rw [Nat.card_fin,bent_darts])
def bentCore : List (Fin 17) := [10,11,12,13,14,15]
theorem bent_profile : ∀ v ∈ bentCore,
    (bentStars v).length = if v=10 ∨ v=15 then 5 else 6 := by
  decide +kernel

def bent5Port (i : Fin 5) : {v : Fin 17 // v ≠ 10} :=
  ⟨(![11,12,0,1,2] : Fin 5 → Fin 17) i,by fin_cases i <;> decide +kernel⟩
def bent5 : Star bentRotation 5 where
  centre := 10
  port := bent5Port
  injective := by decide +kernel
  edge := by decide +kernel
  cover := by decide +kernel
  turn := by intro i; apply Dart.ext; fin_cases i <;> decide +kernel

theorem bent5_targets : (bent5.port 0).val ∈ bentCore := by decide +kernel

/-- Every induction colouring enters; there is no favourable boundary premise. -/
theorem bent5_moves (C : bent5.Graph.Coloring Color) :
    ∃ D : bent5.Graph.Coloring Color, ∃ h : History C D,
      h.length ≤ 1 ∧ bent5.Reaches {0} D :=
  FacialHoleExchange.five bent5 bent_triangular
    bent_cyclic bent_connected bent_planar C

def bent6Port (i : Fin 6) : {v : Fin 17 // v ≠ 11} :=
  ⟨(![15,14,13,12,10,2] : Fin 6 → Fin 17) i,by fin_cases i <;> decide +kernel⟩
def bent6 : Star bentRotation 6 where
  centre := 11
  port := bent6Port
  injective := by decide +kernel
  edge := by decide +kernel
  cover := by decide +kernel
  turn := by intro i; apply Dart.ext; fin_cases i <;> decide +kernel

theorem bent6_targets :
    (bent6.port 0).val ∈ bentCore ∧ (bent6.port 1).val ∈ bentCore := by
  decide +kernel

/-- Every induction colouring enters; there is no favourable boundary premise. -/
theorem bent6_moves (C : bent6.Graph.Coloring Color) :
    ∃ D : bent6.Graph.Coloring Color, ∃ h : History C D,
      h.length ≤ 1 ∧ bent6.Reaches {0,1} D :=
  FacialHoleExchange.six bent6 bent_triangular
    bent_cyclic bent_connected bent_planar C

end FourColor.FacialHoleExamples
