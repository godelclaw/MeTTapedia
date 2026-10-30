import MettapediaFourColor.GraphRotationRows
import MettapediaFourColor.GraphTriangulationEuler
import MettapediaFourColor.KempeBoundarySplit

/-!
# An existing cap vertex cannot be exposed without boundary geometry

On one tetrahedral graph, the observation at a triangular face is
Kempe-closed. The observation at a four-vertex cycle is not. The complete
colouring witnesses and the graph are unchanged; the added vertex makes
the cycle nonfacial. Thus closure of the shorter observation does not
justify exposing an already-existing cap vertex in a longer observation.

This rejects that inference, not fan reducibility. It does not apply to a
proved cofacial refinement with its required reconstruction laws.
-/

namespace FourColor.ExistingCapObserverObstruction

open Color SimpleGraph KempeBoundarySplit
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

def graph : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩
instance : DecidableRel graph.Adj := by unfold graph; infer_instance

def stars : Fin 4 → List (Fin 4) := ![[1,2,3],[0,3,2],[0,1,3],[0,2,1]]
def rows : GraphRotationRows.Rows graph :=
  ⟨stars,by decide +kernel,by decide +kernel⟩
def rotation := rows.rotation (⟨(0,1),by decide +kernel⟩ : graph.Dart)
def faceStep (p : Fin 4 × Fin 4) := (p.2,rows.next p.2 p.1)

theorem cyclic : rotation.IsVertexwiseCyclic := rows.cyclic _
theorem triangular : ExceptionalOverlap.Triangular rotation := by
  have checked : ∀ u, (stars u).all (fun v => decide
      (faceStep (faceStep (faceStep (u,v))) = (u,v))) = true := by decide +kernel
  intro d
  apply Dart.ext
  change faceStep (faceStep (faceStep d.toProd)) = d.toProd
  exact of_decide_eq_true
    (List.all_eq_true.mp (checked d.fst) d.snd ((rows.adjacent _ _).mpr d.adj))

theorem connected : graph.Connected := by
  refine ⟨fun u v => ?_⟩
  by_cases equal : u = v
  · subst v
    exact Reachable.refl u
  · exact (show graph.Adj u v from equal).reachable

theorem darts : Nat.card graph.Dart = 12 := by
  rw [rows.dart_count]
  decide +kernel

theorem planar : (SimpleGraphBridge.rotationHypermap rotation).Planar :=
  (GraphTriangulationEuler.planar_iff_balance rotation cyclic connected
    (GraphTriangulationEuler.covered connected) triangular).mpr
      (by rw [Nat.card_fin,darts])

def triangle : List (Fin 4) := [0,1,3]
def quadrilateral : List (Fin 4) := [0,1,2,3]

theorem triangle_face : faceStep (0,1) = (1,3) ∧ faceStep (1,3) = (3,0) ∧
    faceStep (3,0) = (0,1) := by decide +kernel

theorem quadrilateral_not_face : faceStep (0,1) ≠ (1,2) ∧
    faceStep (3,2) ≠ (2,1) := by decide +kernel

private def Triangle (et : List Color) : Prop :=
  et.length = 3 ∧ (0 : Color) ∉ et ∧ et.sum = 0
private instance (et) : Decidable (Triangle et) := by unfold Triangle; infer_instance

private def triangleGram (a b : Color) : Chromogram :=
  if a = c1 then [.skip,.push,.pop1]
  else if b = c1 then [.push,.skip,.pop1] else [.push,.pop1,.skip]

private theorem triangle_match : ∀ a b c : Color, Triangle [a,b,c] →
    matchg [] [a,b,c] (triangleGram a b) := by decide +kernel
private theorem triangle_permutations : ∀ a b c : Color, Triangle [a,b,c] →
    ∀ g : EdgePerm, Triangle ([a,b,c].map g) := by decide +kernel
private theorem triangle_answers : ∀ a b c x y z : Color, Triangle [a,b,c] →
    matchg [] [x,y,z] (triangleGram a b) → Triangle [x,y,z] := by decide +kernel
private theorem triangle_length (a b : Color) : (triangleGram a b).length = 3 := by
  unfold triangleGram
  split_ifs <;> rfl

private theorem triangle_closed : KempeClosed Triangle := by
  intro et hp
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp hp.1
  refine ⟨triangle_permutations a b c hp,triangleGram a b,triangle_match a b c hp,?_⟩
  intro answer hm
  have len : answer.length = 3 :=
    (matchg_length _ _ _ hm).symm.trans (triangle_length a b)
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp len
  exact triangle_answers a b c x y z hp hm

private theorem triangle_from_field : ∀ a b c : Color,
    a ≠ b → b ≠ c → c ≠ a → Triangle (trace [a,b,c]) := by decide +kernel

private theorem fill_triangle : ∀ a b c : Color, Triangle [a,b,c] → ∃ d : Color,
    (∀ i j : Fin 4, i ≠ j → (![c0,a,d,a+b] i ≠ ![c0,a,d,a+b] j)) ∧
      trace [c0,a,a+b] = [a,b,c] := by decide +kernel

theorem triangle_observation : GraphTrace graph triangle = Triangle := by
  funext et
  apply propext
  constructor
  · rintro ⟨C,rfl⟩
    exact triangle_from_field (C 0) (C 1) (C 3)
      (C.valid (by decide +kernel)) (C.valid (by decide +kernel))
      (C.valid (by decide +kernel))
  · intro hp
    obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp hp.1
    obtain ⟨d,proper,word⟩ := fill_triangle a b c hp
    exact ⟨SimpleGraph.Coloring.mk (![c0,a,d,a+b]) (fun h => proper _ _ h),word.symm⟩

theorem face_observation_closed : KempeClosed (GraphTrace graph triangle) := by
  rw [triangle_observation]
  exact triangle_closed

private theorem answer_cases : ∀ a b c d : GramSymbol,
    matchg [] [c2,c3,c2,c3] [a,b,c,d] →
      matchg [] [c2,c2,c3,c3] [a,b,c,d] ∨
      matchg [] [c2,c3,c3,c2] [a,b,c,d] := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

private theorem first_equal : ∀ a b c d : Color,
    trace [a,b,c,d] = [c2,c2,c3,c3] → a = c := by decide +kernel
private theorem second_equal : ∀ a b c d : Color,
    trace [a,b,c,d] = [c2,c3,c3,c2] → b = d := by decide +kernel

theorem first_not_observed : ¬ GraphTrace graph quadrilateral [c2,c2,c3,c3] := by
  rintro ⟨C,hC⟩
  exact C.valid (show graph.Adj 0 2 from by decide +kernel)
    (first_equal _ _ _ _ hC.symm)

theorem second_not_observed : ¬ GraphTrace graph quadrilateral [c2,c3,c3,c2] := by
  rintro ⟨C,hC⟩
  exact C.valid (show graph.Adj 1 3 from by decide +kernel)
    (second_equal _ _ _ _ hC.symm)

def whole : graph.Coloring Color :=
  SimpleGraph.Coloring.mk (![c0,c2,c1,c3]) (by decide +kernel)

theorem initial : GraphTrace graph quadrilateral [c2,c3,c2,c3] := ⟨whole,rfl⟩

theorem refined_observation_not_closed : ¬ KempeClosed (GraphTrace graph quadrilateral) := by
  intro closed
  obtain ⟨_,w,matched,answers⟩ := closed _ initial
  have len : w.length = 4 := matchg_length _ _ _ matched
  obtain ⟨a,b,c,d,rfl⟩ := List.length_eq_four.mp len
  rcases answer_cases a b c d matched with first | second
  · exact first_not_observed (answers _ first)
  · exact second_not_observed (answers _ second)

/-- Even on one actual planar graph, the closure inference needs new geometry. -/
theorem counterexample :
    KempeClosed (GraphTrace graph triangle) ∧
      ¬ KempeClosed (GraphTrace graph quadrilateral) :=
  ⟨face_observation_closed,refined_observation_not_closed⟩

/-- Geometry and both observations concern the same complete tetrahedral graph. -/
theorem native_counterexample : graph.Connected ∧
    (SimpleGraphBridge.rotationHypermap rotation).Planar ∧
    KempeClosed (GraphTrace graph triangle) ∧
      ¬ KempeClosed (GraphTrace graph quadrilateral) :=
  ⟨connected,planar,counterexample⟩

end FourColor.ExistingCapObserverObstruction
