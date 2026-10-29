import MettapediaFourColor.FanSevenNativePorts
import MettapediaFourColor.FanSevenQuotient

/-!
# The entire actual graph as the paired-fan reconstruction model

Delete only the hub and its four specified degree-five neighbours. Every
other actual vertex and all edges between them remain in the exterior.
The complete hub and petal stars prove both directions of adjacency for
the model evaluation, not merely an embedding of the displayed patch.
-/

namespace FourColor.FanSevenAmbientModel

open SimpleGraph PairedFanReconstruction
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation
open FanSevenNativePorts (petal inner Exterior exterior)

noncomputable section

def slot : Petal 2 ≃ Fin 4 where
  toFun p := ⟨2*p.1.val + if p.2 then 1 else 0,by
    have bound := p.1.isLt
    cases p.2 <;> simp <;> omega⟩
  invFun := ![(0,false),(0,true),(1,false),(1,true)]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

variable {V : Type} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
  (data : Data G) (d : G.Dart)

def nativePetal (p : Petal 2) := petal data d (inner (slot p))

def evaluate : Vertex (Exterior data d) 2 → V
  | .inl v => v.val
  | .inr none => d.fst
  | .inr (some p) => nativePetal data d p

variable (cyclic : data.IsVertexwiseCyclic) (degree : G.degree d.fst = 7)

include cyclic degree in
theorem evaluate_injective : Function.Injective (evaluate data d) := by
  rintro (u | (_ | p)) (v | (_ | q)) eq
  · exact congrArg Sum.inl (Subtype.ext eq)
  · exact (u.property.1 eq).elim
  · exact (u.property.2 (slot q) eq).elim
  · exact (v.property.1 eq.symm).elim
  · rfl
  · exact ((EvenWheelBoundaryReading.petal_adjacent data d _).ne eq).elim
  · exact (v.property.2 (slot p) eq.symm).elim
  · exact ((EvenWheelBoundaryReading.petal_adjacent data d _).ne eq.symm).elim
  · have indices := EvenWheelBoundaryReading.petal_injective data d cyclic degree eq
    have same : slot p = slot q := by
      apply Fin.ext
      have value := congrArg Fin.val indices
      change 3+(slot p).val = 3+(slot q).val at value
      omega
    exact congrArg (fun p => Sum.inr (some p)) (slot.injective same)

omit [Finite V] [G.LocallyFinite] in
theorem evaluate_surjective : Function.Surjective (evaluate data d) := by
  classical
  intro v
  by_cases hub : v = d.fst
  · exact ⟨.inr none,hub.symm⟩
  by_cases rim : ∃ i : Fin 4, v = petal data d (inner i)
  · obtain ⟨i,hi⟩ := rim
    refine ⟨.inr (some (slot.symm i)),?_⟩
    change petal data d (inner (slot (slot.symm i))) = v
    rw [slot.apply_symm_apply]
    exact hi.symm
  · exact ⟨.inl ⟨v,hub,by simpa only [not_exists] using rim⟩,rfl⟩

def equiv : Vertex (Exterior data d) 2 ≃ V :=
  Equiv.ofBijective (evaluate data d)
    ⟨evaluate_injective data d cyclic degree,evaluate_surjective data d⟩

include cyclic degree in
theorem hub_exterior (v : Exterior data d) :
    G.Adj d.fst v.val ↔ v.val = petal data d 0 ∨ v.val = petal data d 1 ∨
      v.val = petal data d 2 := by
  constructor
  · intro edge
    obtain ⟨i,hi⟩ := WheelNeighborhood.covers data d cyclic degree edge
    fin_cases i
    · exact Or.inl hi.symm
    · exact Or.inr (Or.inl hi.symm)
    · exact Or.inr (Or.inr hi.symm)
    · exact (v.property.2 0 hi.symm).elim
    · exact (v.property.2 1 hi.symm).elim
    · exact (v.property.2 2 hi.symm).elim
    · exact (v.property.2 3 hi.symm).elim
  · rintro (h | h | h) <;> rw [h]
    all_goals exact EvenWheelBoundaryReading.petal_adjacent data d _

variable (tri : Triangular data)
  (room : ∀ i : EvenWheelBoundaryReading.Index 2, 5 ≤ G.degree (petal data d i))
  (facial : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
    Corner data a b c ∨ Corner data a c b)
  (five : ∀ i : Fin 4, G.degree (petal data d (inner i)) = 5)

abbrev ports := FanSevenNativePorts.port data d cyclic degree tri room facial

section
include five
set_option maxHeartbeats 1600000 in
-- Read the same five symbolic star positions at the four core neighbours.
theorem petal_exterior (p : Petal 2) (v : Exterior data d) :
    G.Adj (nativePetal data d p) v.val ↔
      v ∈ attachments (ports data d cyclic degree tri room facial 0)
        (ports data d cyclic degree tri room facial 2)
        (fun i => ports data d cyclic degree tri room facial (FanMixedPairRepair.hats i))
        (fun i => ports data d cyclic degree tri room facial (FanMixedPairRepair.frees i)) p := by
  dsimp only [nativePetal]
  rw [FanSevenNativePorts.five_neighbors data d cyclic degree tri room
    (inner (slot p)) (five (slot p))]
  constructor
  · rintro ⟨j,eq⟩
    rcases p with ⟨i,b⟩
    fin_cases i <;> cases b <;> fin_cases j
    all_goals first
      | exact (v.property.1 eq.symm).elim
      | exact (v.property.2 0 eq.symm).elim
      | exact (v.property.2 1 eq.symm).elim
      | exact (v.property.2 2 eq.symm).elim
      | exact (v.property.2 3 eq.symm).elim
      | exact Or.inl (Subtype.ext eq.symm)
      | exact Or.inr (Or.inl (Subtype.ext eq.symm))
      | exact Or.inr (Or.inr ⟨rfl,Subtype.ext eq.symm⟩)
  · intro edge
    rcases p with ⟨i,b⟩
    fin_cases i <;> cases b <;>
      rcases edge with rfl | rfl | ⟨bad,rfl⟩
    all_goals try norm_num at bad
    all_goals first
      | omega
      | exact ⟨0,rfl⟩
      | exact ⟨1,rfl⟩
      | exact ⟨2,rfl⟩
      | exact ⟨3,rfl⟩
      | exact ⟨4,rfl⟩

end

/-- Evaluation is an isomorphism to the complete ambient graph. -/
def iso : FanSevenNativeSeparation.Full
    (H := exterior data d) (ports data d cyclic degree tri room facial) ≃g G where
  toEquiv := equiv data d cyclic degree
  map_rel_iff' := by
    rintro (u | (_ | p)) (v | (_ | q))
    · rfl
    · change G.Adj u.val d.fst ↔ u = ports data d cyclic degree tri room facial 0 ∨
        u = ports data d cyclic degree tri room facial 1 ∨
        u = ports data d cyclic degree tri room facial 2
      simp only [Subtype.ext_iff]
      exact (G.adj_comm u.val d.fst).trans (hub_exterior data d cyclic degree u)
    · exact (G.adj_comm u.val (nativePetal data d q)).trans
        (petal_exterior data d cyclic degree tri room facial five q u)
    · change G.Adj d.fst v.val ↔ v = ports data d cyclic degree tri room facial 0 ∨
        v = ports data d cyclic degree tri room facial 1 ∨
        v = ports data d cyclic degree tri room facial 2
      simp only [Subtype.ext_iff]
      exact hub_exterior data d cyclic degree v
    · exact iff_false_intro (G.loopless.irrefl _)
    · exact iff_true_intro (EvenWheelBoundaryReading.petal_adjacent data d _)
    · exact petal_exterior data d cyclic degree tri room facial five p v
    · exact iff_true_intro (EvenWheelBoundaryReading.petal_adjacent data d _).symm
    · change G.Adj (petal data d (inner (slot p))) (petal data d (inner (slot q))) ↔ row p q
      rw [EvenWheelBoundaryReading.petal_edge_iff data d cyclic degree tri facial]
      rcases p with ⟨i,b⟩
      rcases q with ⟨j,c⟩
      fin_cases i <;> cases b <;> fin_cases j <;> cases c <;>
        decide +kernel

end
end FourColor.FanSevenAmbientModel
