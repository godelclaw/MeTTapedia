import MettapediaFourColor.ClosedElevenFanRecognition
import MettapediaFourColor.GraphRotationTransport

/-!
# The whole spherical eleven-rim graph is the closed-fan model

Only the hub and ten specified rim vertices are removed from the complete
exterior. The actual five-valent rim stars identify all attachments. The
chordless rim supplies both directions of every inner adjacency. Evaluation
is consequently an isomorphism of whole graphs, and the original rotation
transports without replacing any exterior vertex or edge.
-/
namespace FourColor.ClosedElevenFanModel

open SimpleGraph PairedFanReconstruction ClosedPairedFanConstant
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation
open ClosedElevenFanRecognition (Exterior keep)

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

def slot : Petal 5 ≃ Fin 10 where
  toFun p := ⟨2 * p.1.val + if p.2 then 1 else 0,by
    have bound := p.1.isLt
    cases p.2 <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega⟩
  invFun := ![(0,false),(0,true),(1,false),(1,true),(2,false),(2,true),
    (3,false),(3,true),(4,false),(4,true)]
  left_inv := by rintro ⟨i,b⟩; fin_cases i <;> cases b <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private theorem slot_row : ∀ p q : Petal 5, (cycleGraph 11).Adj
    ⟨(slot p).val + 1,by omega⟩ ⟨(slot q).val + 1,by omega⟩ ↔ row p q := by
  decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart)

local notation "A" => PuncturedStarReturns.rim rotation d (n := 6)

def nativePetal (p : Petal 5) : V := A ⟨(slot p).val + 1,by omega⟩

def evaluate : Vertex (Exterior rotation d) 5 → V
  | .inl v => v.val
  | .inr none => d.fst
  | .inr (some p) => nativePetal rotation d p

variable (cyclic : rotation.IsVertexwiseCyclic) (arity : G.degree d.fst = 11)

omit [DecidableEq V] in
include cyclic arity in
theorem evaluate_injective : Function.Injective (evaluate rotation d) := by
  rintro (u | (_ | p)) (v | (_ | q)) same
  · exact congrArg Sum.inl (Subtype.ext same)
  · exact (u.property.1 same).elim
  · exact (u.property.2 (slot q) same).elim
  · exact (v.property.1 same.symm).elim
  · rfl
  · exact ((EvenWheelBoundaryReading.petal_adjacent rotation d _).ne same).elim
  · exact (v.property.2 (slot p) same.symm).elim
  · exact ((EvenWheelBoundaryReading.petal_adjacent rotation d _).ne same.symm).elim
  · have indices := EvenWheelBoundaryReading.petal_injective rotation d cyclic arity same
    have equal : slot p = slot q := by
      apply Fin.ext
      have value := congrArg Fin.val indices
      change (slot p).val + 1 = (slot q).val + 1 at value
      omega
    exact congrArg (fun p => Sum.inr (some p)) (slot.injective equal)

omit [DecidableEq V] in
theorem evaluate_surjective : Function.Surjective (evaluate rotation d) := by
  classical
  intro v
  by_cases hub : v = d.fst
  · exact ⟨.inr none,hub.symm⟩
  by_cases rim : ∃ i : Fin 10, v = A ⟨i.val + 1,by omega⟩
  · obtain ⟨i,hi⟩ := rim
    refine ⟨.inr (some (slot.symm i)),?_⟩
    change A ⟨(slot (slot.symm i)).val + 1,by omega⟩ = v
    simpa only [slot.apply_symm_apply] using hi.symm
  · exact ⟨.inl ⟨v,hub,by simpa only [not_exists] using rim⟩,rfl⟩

def equiv : Vertex (Exterior rotation d) 5 ≃ V :=
  Equiv.ofBijective (evaluate rotation d)
    ⟨evaluate_injective rotation d cyclic arity,evaluate_surjective rotation d⟩

omit [DecidableEq V] in
include cyclic arity in
theorem hub_exterior (v : Exterior rotation d) : G.Adj d.fst v.val ↔ v.val = A 0 := by
  constructor
  · intro edge
    obtain ⟨i,same⟩ := WheelNeighborhood.covers rotation d cyclic arity edge
    by_cases zero : i = 0
    · exact same.symm.trans (congrArg A zero)
    · let j : Fin 10 := ⟨i.val - 1,by have := i.isLt; omega⟩
      have index : (⟨j.val + 1,by omega⟩ : Fin 11) = i := Fin.ext (by
        dsimp only [j]
        have positive : 0 < i.val := by
          by_contra small
          exact zero (Fin.ext (by omega))
        omega)
      exact (v.property.2 j (same.symm.trans (congrArg A index.symm))).elim
  · intro same
    rw [same]
    exact EvenWheelBoundaryReading.petal_adjacent rotation d 0

variable (tri : Triangular rotation)
  (five : ∀ i : Fin 11, G.degree (PuncturedStarReturns.rim rotation d (n := 6) i) = 5)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 5 ≤ G.degree v)

abbrev ports : Fin 12 → Exterior rotation d :=
  ClosedElevenFanRecognition.port rotation d cyclic arity tri five sphere low

set_option maxHeartbeats 1600000 in
-- Read the ten complete petal stars and retain the same exterior labels.
include five in
theorem petal_exterior (p : Petal 5) (v : Exterior rotation d) :
    G.Adj (nativePetal rotation d p) v.val ↔
      v ∈ attachments (ports rotation d cyclic arity tri five sphere low (tip (m := 5)))
        (ports rotation d cyclic arity tri five sphere low (tip (m := 5)))
        (ports rotation d cyclic arity tri five sphere low ∘ hat (m := 5))
        (ports rotation d cyclic arity tri five sphere low ∘ free (m := 5)) p := by
  constructor
  · intro edge
    rcases FiveRimAnnulus.neighbours rotation d cyclic arity tri five
      ⟨(slot p).val + 1,by omega⟩ v.val edge with next | hub | previous | left | right
    all_goals rcases p with ⟨i,b⟩; fin_cases i <;> cases b
    all_goals first
      | exact (v.property.1 hub).elim
      | exact (v.property.2 0 next).elim
      | exact (v.property.2 1 next).elim
      | exact (v.property.2 2 next).elim
      | exact (v.property.2 3 next).elim
      | exact (v.property.2 4 next).elim
      | exact (v.property.2 5 next).elim
      | exact (v.property.2 6 next).elim
      | exact (v.property.2 7 next).elim
      | exact (v.property.2 8 next).elim
      | exact (v.property.2 9 next).elim
      | exact (v.property.2 0 previous).elim
      | exact (v.property.2 1 previous).elim
      | exact (v.property.2 2 previous).elim
      | exact (v.property.2 3 previous).elim
      | exact (v.property.2 4 previous).elim
      | exact (v.property.2 5 previous).elim
      | exact (v.property.2 6 previous).elim
      | exact (v.property.2 7 previous).elim
      | exact (v.property.2 8 previous).elim
      | exact (v.property.2 9 previous).elim
      | exact Or.inl (Subtype.ext left)
      | exact Or.inl (Subtype.ext right)
      | exact Or.inr (Or.inl (Subtype.ext left))
      | exact Or.inr (Or.inl (Subtype.ext right))
      | exact Or.inr (Or.inr ⟨rfl,Subtype.ext previous⟩)
      | exact Or.inr (Or.inr ⟨rfl,Subtype.ext next⟩)
  · rcases p with ⟨i,b⟩
    fin_cases i <;> cases b <;> rcases v with ⟨v,hv⟩
    all_goals rintro (same | same | ⟨last,same⟩)
    all_goals try norm_num at last
    all_goals first
      | exact (same ▸ (FiveRimAnnulus.inner_corner rotation d cyclic arity tri five _).1)
      | exact (same ▸ (FiveRimAnnulus.last_corner rotation d cyclic arity tri five _).1)
      | exact (same ▸ (PuncturedStarGeometry.supplied rotation d sphere arity low five _ _).mpr
          (by decide +kernel))

abbrev Model := ClosedPairedFanConstant.graph (m := 5)
  (H := ClosedElevenFanRecognition.graph (G := G) rotation d)
  (ports rotation d cyclic arity tri five sphere low)

def iso : Model rotation d cyclic arity tri five sphere low ≃g G where
  toEquiv := equiv rotation d cyclic arity
  map_rel_iff' := by
    rintro (u | (_ | p)) (v | (_ | q))
    · rfl
    · change G.Adj u.val d.fst ↔
        u = ports rotation d cyclic arity tri five sphere low (tip (m := 5)) ∨
        u = ports rotation d cyclic arity tri five sphere low (tip (m := 5)) ∨
        u = ports rotation d cyclic arity tri five sphere low (tip (m := 5))
      simp only [or_self,Subtype.ext_iff]
      exact (G.adj_comm u.val d.fst).trans (hub_exterior rotation d cyclic arity u)
    · exact (G.adj_comm u.val (nativePetal rotation d q)).trans
        (petal_exterior rotation d cyclic arity tri five sphere low q u)
    · change G.Adj d.fst v.val ↔
        v = ports rotation d cyclic arity tri five sphere low (tip (m := 5)) ∨
        v = ports rotation d cyclic arity tri five sphere low (tip (m := 5)) ∨
        v = ports rotation d cyclic arity tri five sphere low (tip (m := 5))
      simp only [or_self,Subtype.ext_iff]
      exact hub_exterior rotation d cyclic arity v
    · exact iff_false_intro (G.loopless.irrefl _)
    · exact iff_true_intro (EvenWheelBoundaryReading.petal_adjacent rotation d _)
    · exact petal_exterior rotation d cyclic arity tri five sphere low p v
    · exact iff_true_intro (EvenWheelBoundaryReading.petal_adjacent rotation d _).symm
    · change G.Adj (nativePetal rotation d p) (nativePetal rotation d q) ↔ row p q
      dsimp only [nativePetal]
      rw [PuncturedStarGeometry.supplied rotation d sphere arity low five]
      exact slot_row p q

end
end FourColor.ClosedElevenFanModel
