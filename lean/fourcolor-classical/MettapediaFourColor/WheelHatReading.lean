import MettapediaFourColor.EvenWheelBoundaryReading

/-!
# Actual hats of an arbitrary wheel

The hat between petals i and i+1 is position three at petal i+1, also the
final position at petal i by the shared seam. The complete native boundary
proof makes these hats distinct. Triangle and four-cycle laws show that
each has exactly its two prescribed neighbours in the petal cycle.
-/

namespace FourColor.WheelHatReading

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap
open EvenWheelBoundaryReading (Index Port)

noncomputable section

variable {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
  (rotation : Data G) (d : G.Dart) {n : ℕ}
  (cyclic : rotation.IsVertexwiseCyclic) (degree : G.degree d.fst = n + 5)
  (tri : Triangular rotation)

abbrev petal := EvenWheelBoundaryReading.petal rotation d (n := n)

variable (room : ∀ i : Index n, 5 ≤ G.degree (petal rotation d i))

def port (i : Index n) : Port rotation d (n := n) :=
  ⟨i + 1, ⟨⟨3, by
      change 3 < G.degree (petal rotation d (i + 1))
      have := room (i + 1); omega⟩,
    (show 3 ≤ 3 by omega), (show 3 + 1 < G.degree (petal rotation d (i + 1)) by
      have := room (i + 1); omega)⟩⟩

def hat (i : Index n) : V :=
  EvenWheelBoundaryReading.boundary rotation d cyclic degree tri (port rotation d room i)

theorem right_adj (i : Index n) : G.Adj (petal rotation d (i + 1))
    (hat rotation d cyclic degree tri room i) :=
  EvenWheelBoundaryReading.boundary_adjacent rotation d cyclic degree tri (port rotation d room i)

theorem left_adj (i : Index n) : G.Adj (petal rotation d i)
    (hat rotation d cyclic degree tri room i) := by
  have edge := (WheelNeighborhood.around rotation
    (EvenWheelBoundaryReading.base rotation d cyclic degree tri i)
    (G.degree (petal rotation d i) - 1)).adj
  rw [WheelNeighborhood.around_fst,
    EvenWheelBoundaryReading.last_seam rotation d cyclic degree tri i] at edge
  exact edge

theorem hat_ne_hub (i : Index n) : hat rotation d cyclic degree tri room i ≠ d.fst :=
  EvenWheelBoundaryReading.boundary_ne_hub rotation d cyclic degree tri (port rotation d room i)

variable (facial : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
  Corner rotation a b c ∨ Corner rotation a c b)
  (chord : ∀ a b c e, G.Adj a b → G.Adj b c → G.Adj c e → G.Adj e a →
    a ≠ c → b ≠ e → G.Adj a c ∨ G.Adj b e)

include facial in
theorem hat_ne_petal (i k : Index n) :
    hat rotation d cyclic degree tri room i ≠ petal rotation d k :=
  EvenWheelBoundaryReading.boundary_ne_petal rotation d cyclic degree tri facial
    (port rotation d room i) k

include facial in
theorem hub_not_adj_hat (i : Index n) :
    ¬ G.Adj d.fst (hat rotation d cyclic degree tri room i) :=
  EvenWheelBoundaryReading.hub_not_adj_boundary rotation d cyclic degree tri facial
    (port rotation d room i)

include facial chord in
theorem hat_injective : Function.Injective (hat rotation d cyclic degree tri room) := by
  intro i j eq
  have ports := EvenWheelBoundaryReading.boundary_injective rotation d cyclic degree tri
    facial chord eq
  have owners := congrArg Sigma.fst ports
  exact add_right_cancel owners

include facial chord in
/-- Every additional petal incidence would create a four-cycle. Its forced
rim chord then makes a nonfacial triangle at the same actual petal star. -/
theorem petal_hat_iff (k i : Index n) :
    G.Adj (petal rotation d k) (hat rotation d cyclic degree tri room i) ↔
      k = i ∨ k = i + 1 := by
  constructor
  · intro edge
    by_cases same : k = i + 1
    · exact Or.inr same
    have cp := EvenWheelBoundaryReading.petal_adjacent rotation d (i + 1)
    have cq := EvenWheelBoundaryReading.petal_adjacent rotation d k
    rcases chord _ _ _ _ cp (right_adj rotation d cyclic degree tri room i) edge.symm cq.symm
        (hat_ne_hub rotation d cyclic degree tri room i).symm
        ((EvenWheelBoundaryReading.petal_injective rotation d cyclic degree).ne (Ne.symm same)) with
      extra | rim
    · exact (hub_not_adj_hat rotation d cyclic degree tri room facial i extra).elim
    · rcases (EvenWheelBoundaryReading.petal_edge_iff rotation d cyclic degree tri
        facial (i + 1) k).mp rim with next | previous
      · have bad := EvenWheelBoundaryReading.next_not_adj_boundary rotation d cyclic degree tri
          facial (port rotation d room i)
        rw [next] at edge
        exact (bad edge).elim
      · exact Or.inl (add_right_cancel previous).symm
  · rintro (h | h)
    · rw [h]
      exact left_adj rotation d cyclic degree tri room i
    · rw [h]
      exact right_adj rotation d cyclic degree tri room i

end
end FourColor.WheelHatReading
