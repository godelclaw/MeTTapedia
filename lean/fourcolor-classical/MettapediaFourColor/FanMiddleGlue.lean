import MettapediaFourColor.FanMiddleRepair
import MettapediaFourColor.FanCapProjection

/-!
# Gluing the repaired middle to its retained cap

Every edge of the actual target is supplied by either the nine-vertex cap
or the constructed middle. Their overlap is exactly the same proper
triangle. A single affine alignment therefore reconstructs a complete
target colouring, retaining both the cap and the joint middle predicate.

The two ends of the middle path may denote distinct target vertices:
both receive the same colour of the shared root. No edge is contracted
without an explicit edge interpretation.
-/

namespace FourColor.FanMiddleGlue

open Color SimpleGraph

variable {V : Type*} {r : ℕ} {G : SimpleGraph V}

/-- Complete vertex and edge interpretations of the two overlapping pieces. -/
structure Cover (G : SimpleGraph V) (r : ℕ) where
  capIndex : V → Option (Fin 9)
  middleIndex : V → Option (Option (FanMiddleRepair.built r).V)
  covered : ∀ v, capIndex v ≠ none ∨ middleIndex v ≠ none
  overlap : ∀ v i j, capIndex v = some i → middleIndex v = some j →
    (i = 2 ∧ j = FanMiddleRepair.origin r 0) ∨
    (i = 6 ∧ j = FanMiddleRepair.hub r) ∨
    (i = 7 ∧ j = FanMiddleRepair.six r)
  edges : ∀ v w, G.Adj v w →
    (∃ i j, capIndex v = some i ∧ capIndex w = some j ∧ FanCapProjection.graph.Adj i j) ∨
    (∃ i j, middleIndex v = some i ∧ middleIndex w = some j ∧
      (FanMiddleRepair.graph r).Adj i j)

namespace Cover

/-- Transport the complete edge cover through a checked graph map. -/
def comap {W : Type*} (cover : Cover G r) (H : SimpleGraph W) (f : W → V)
    (edges : ∀ v w, H.Adj v w → G.Adj (f v) (f w)) : Cover H r where
  capIndex := cover.capIndex ∘ f
  middleIndex := cover.middleIndex ∘ f
  covered := fun v => cover.covered (f v)
  overlap := fun v i j hi hj => cover.overlap (f v) i j hi hj
  edges := fun v w edge => cover.edges (f v) (f w) (edges v w edge)

def values (cover : Cover G r) (cap : FanCapProjection.graph.Coloring Color)
    (middle : (FanMiddleRepair.graph r).Coloring Color) (v : V) : Color :=
  match cover.capIndex v with
  | some i => cap i
  | none => middle ((cover.middleIndex v).getD (FanMiddleRepair.origin r 0))

theorem cap_value (cover : Cover G r) (cap : FanCapProjection.graph.Coloring Color)
    (middle : (FanMiddleRepair.graph r).Coloring Color) (v : V) (i : Fin 9)
    (located : cover.capIndex v = some i) : cover.values cap middle v = cap i := by
  simp only [values,located]

theorem middle_value (cover : Cover G r) (cap : FanCapProjection.graph.Coloring Color)
    (middle : (FanMiddleRepair.graph r).Coloring Color)
    (same : middle (FanMiddleRepair.origin r 0) = cap 2 ∧
      middle (FanMiddleRepair.hub r) = cap 6 ∧ middle (FanMiddleRepair.six r) = cap 7)
    (v : V) (j : Option (FanMiddleRepair.built r).V)
    (located : cover.middleIndex v = some j) : cover.values cap middle v = middle j := by
  cases hc : cover.capIndex v with
  | none => simp only [values,hc,located,Option.getD_some]
  | some i =>
    rw [cover.cap_value cap middle v i hc]
    rcases cover.overlap v i j hc located with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact same.1.symm
    · exact same.2.1.symm
    · exact same.2.2.symm

/-- Every target edge is checked against one of the same two full fields. -/
def coloring (cover : Cover G r) (cap : FanCapProjection.graph.Coloring Color)
    (middle : (FanMiddleRepair.graph r).Coloring Color)
    (same : middle (FanMiddleRepair.origin r 0) = cap 2 ∧
      middle (FanMiddleRepair.hub r) = cap 6 ∧ middle (FanMiddleRepair.six r) = cap 7) :
    G.Coloring Color := .mk (cover.values cap middle) (by
  intro v w edge
  rcases cover.edges v w edge with ⟨i,j,hi,hj,adj⟩ | ⟨i,j,hi,hj,adj⟩
  · rw [cover.cap_value cap middle v i hi,cover.cap_value cap middle w j hj]
    exact cap.valid adj
  · rw [cover.middle_value cap middle same v i hi,cover.middle_value cap middle same w j hj]
    exact middle.valid adj)

theorem reconstruct (cover : Cover G r) (cap : FanCapProjection.graph.Coloring Color)
    {P : List Color → Prop}
    (domain : ∀ et, P et → et.length = r + 3 ∧ (0 : Color) ∉ et ∧ et.sum = 0)
    (closed : KempeClosed P) (live : ∃ et, P et) :
    ∃ C : G.Coloring Color, ∃ middle : (FanMiddleRepair.graph r).Coloring Color,
      P (trace (List.ofFn fun i => middle (FanMiddleRepair.origin r i))) ∧
      (∀ v i, cover.capIndex v = some i → C v = cap i) ∧
      (∀ v j, cover.middleIndex v = some j → C v = middle j) := by
  obtain ⟨middle,property,same⟩ := FanMiddleRepair.aligned r domain closed live
    (cap 2) (cap 6) (cap 7)
    (cap.valid (by decide +kernel)) (cap.valid (by decide +kernel))
    (cap.valid (by decide +kernel))
  exact ⟨cover.coloring cap middle same,middle,property,
    fun v i located => cover.cap_value cap middle v i located,
    fun v j located => cover.middle_value cap middle same v j located⟩

end Cover
end FourColor.FanMiddleGlue
