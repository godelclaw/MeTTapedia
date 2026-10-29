import MettapediaFourColor.EvenWheelIndependentHats

/-!
# Native independent hats for the partial degree-seven fan

The three retained hats lie at wheel edges two, four and six. Their pairs
of rim endpoints are disjoint. An alleged edge between two hats gives an
induced five-cycle through the hub. Birkhoff's native filling theorem
supplies a common rim neighbour, contradicting the disjoint endpoints.

No degree-six condition is imposed on the other three rim vertices.
Every rim degree is at least five, as in the intended fan domain.
-/

namespace FourColor.FanSevenHatIndependence

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open MinimalExceptionalEmbedding (graph rotation)
open EvenWheelBoundaryReading (Index)

noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {U : Type*} [Finite U] (J : SimpleGraph U) (v : U) :
    Fintype (J.neighborSet v) := Fintype.ofFinite _

private def five_cycle {U : Type*} (J : SimpleGraph U) (h a x y b : U)
    (different : h ≠ a ∧ h ≠ x ∧ h ≠ y ∧ h ≠ b ∧ a ≠ x ∧ a ≠ y ∧
      a ≠ b ∧ x ≠ y ∧ x ≠ b ∧ y ≠ b)
    (edges : J.Adj h a ∧ J.Adj a x ∧ J.Adj x y ∧ J.Adj y b ∧ J.Adj b h)
    (nonedges : ¬ J.Adj h x ∧ ¬ J.Adj h y ∧ ¬ J.Adj a y ∧
      ¬ J.Adj a b ∧ ¬ J.Adj x b) : cycleGraph 5 ↪g J := by
  classical
  rcases different with ⟨ha,hx,hy,hb,ax,ay,ab,xy,xb,yb⟩
  rcases edges with ⟨eha,eax,exy,eyb,ebh⟩
  rcases nonedges with ⟨nhx,nhy,nay,nab,nxb⟩
  let vertex : Fin 5 → U := ![h,a,x,y,b]
  exact {
    toFun := vertex
    inj' := by
      intro u v eq
      fin_cases u <;> fin_cases v
      all_goals first
      | rfl
      | exact False.elim (ha eq)
      | exact False.elim (ha eq.symm)
      | exact False.elim (hx eq)
      | exact False.elim (hx eq.symm)
      | exact False.elim (hy eq)
      | exact False.elim (hy eq.symm)
      | exact False.elim (hb eq)
      | exact False.elim (hb eq.symm)
      | exact False.elim (ax eq)
      | exact False.elim (ax eq.symm)
      | exact False.elim (ay eq)
      | exact False.elim (ay eq.symm)
      | exact False.elim (ab eq)
      | exact False.elim (ab eq.symm)
      | exact False.elim (xy eq)
      | exact False.elim (xy eq.symm)
      | exact False.elim (xb eq)
      | exact False.elim (xb eq.symm)
      | exact False.elim (yb eq)
      | exact False.elim (yb eq.symm)
    map_rel_iff' := by
      intro u v
      fin_cases u <;> fin_cases v
      all_goals first
      | exact iff_of_false ((J.loopless.irrefl) _) (by decide +kernel)
      | exact iff_of_true (eha) (by decide +kernel)
      | exact iff_of_true (eha.symm) (by decide +kernel)
      | exact iff_of_true (eax) (by decide +kernel)
      | exact iff_of_true (eax.symm) (by decide +kernel)
      | exact iff_of_true (exy) (by decide +kernel)
      | exact iff_of_true (exy.symm) (by decide +kernel)
      | exact iff_of_true (eyb) (by decide +kernel)
      | exact iff_of_true (eyb.symm) (by decide +kernel)
      | exact iff_of_true (ebh) (by decide +kernel)
      | exact iff_of_true (ebh.symm) (by decide +kernel)
      | exact iff_of_false nhx (by decide +kernel)
      | exact iff_of_false (fun h => nhx h.symm) (by decide +kernel)
      | exact iff_of_false nhy (by decide +kernel)
      | exact iff_of_false (fun h => nhy h.symm) (by decide +kernel)
      | exact iff_of_false nay (by decide +kernel)
      | exact iff_of_false (fun h => nay h.symm) (by decide +kernel)
      | exact iff_of_false nab (by decide +kernel)
      | exact iff_of_false (fun h => nab h.symm) (by decide +kernel)
      | exact iff_of_false nxb (by decide +kernel)
      | exact iff_of_false (fun h => nxb h.symm) (by decide +kernel) }

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] (original : Data G)
  (minimal : GraphBackedVertexMinimalTaitCounterexample original)
  {n : ℕ} (d : (graph original minimal).Dart)
  (degree : (graph original minimal).degree d.fst = n + 5)
  (room : ∀ i : Index n, 5 ≤ (graph original minimal).degree
    (EvenWheelBoundaryReading.petal (rotation original minimal) d i))

abbrev petal := EvenWheelBoundaryReading.petal (rotation original minimal) d (n := n)
abbrev hat := WheelHatReading.hat (rotation original minimal) d
  (MinimalExceptionalEmbedding.cyclic original minimal) degree
  (MinimalExceptionalEmbedding.triangular original minimal) room

/-- Disjoint rim endpoint pairs suffice; no global five/six degree word. -/
theorem independent_of_disjoint_ends (i j : Index n)
    (apart : ∀ k : Index n, (k = i ∨ k = i+1) → (k = j ∨ k = j+1) → False) :
    ¬ (graph original minimal).Adj (hat original minimal d degree room i)
      (hat original minimal d degree room j) := by
  intro edge
  let R := rotation original minimal
  let cyc := MinimalExceptionalEmbedding.cyclic original minimal
  let tri := MinimalExceptionalEmbedding.triangular original minimal
  have facial := fun a b c => MinimalExceptionalEmbedding.triangle_facial original minimal
    (a := a) (b := b) (c := c)
  have chord := fun a b c e => ExceptionalCoreInduced.four_cycle_chord original minimal
    (a := a) (b := b) (c := c) (d := e)
  have read := WheelHatReading.petal_hat_iff R d cyc degree tri room facial chord
  have different : i ≠ j := fun eq => apart i (Or.inl rfl) (Or.inl eq)
  have nonadjacent : ¬ (j = i+1 ∨ i = j+1) := by
    rintro (eq | eq)
    · exact apart j (Or.inr eq) (Or.inl rfl)
    · exact apart i (Or.inl rfl) (Or.inr eq)
  let a := petal original minimal d i
  let b := petal original minimal d j
  let x := hat original minimal d degree room i
  let y := hat original minimal d degree room j
  have hpa : (graph original minimal).Adj d.fst a := EvenWheelBoundaryReading.petal_adjacent R d i
  have hpb : (graph original minimal).Adj d.fst b := EvenWheelBoundaryReading.petal_adjacent R d j
  have pax : (graph original minimal).Adj a x := (read i i).mpr (Or.inl rfl)
  have pby : (graph original minimal).Adj b y := (read j j).mpr (Or.inl rfl)
  have nhx : ¬ (graph original minimal).Adj d.fst x :=
    WheelHatReading.hub_not_adj_hat R d cyc degree tri room facial i
  have nhy : ¬ (graph original minimal).Adj d.fst y :=
    WheelHatReading.hub_not_adj_hat R d cyc degree tri room facial j
  have nay : ¬ (graph original minimal).Adj a y :=
    fun h => apart i (Or.inl rfl) ((read i j).mp h)
  have nbx : ¬ (graph original minimal).Adj b x :=
    fun h => apart j ((read j i).mp h) (Or.inl rfl)
  have nab : ¬ (graph original minimal).Adj a b := fun h => nonadjacent
    ((EvenWheelBoundaryReading.petal_edge_iff R d cyc degree tri facial i j).mp h)
  have nxh : x ≠ d.fst := WheelHatReading.hat_ne_hub R d cyc degree tri room i
  have nyh : y ≠ d.fst := WheelHatReading.hat_ne_hub R d cyc degree tri room j
  have nxa : x ≠ a := WheelHatReading.hat_ne_petal R d cyc degree tri room facial i i
  have nxb : x ≠ b := WheelHatReading.hat_ne_petal R d cyc degree tri room facial i j
  have nya : y ≠ a := WheelHatReading.hat_ne_petal R d cyc degree tri room facial j i
  have nyb : y ≠ b := WheelHatReading.hat_ne_petal R d cyc degree tri room facial j j
  have nxy : x ≠ y := (WheelHatReading.hat_injective R d cyc degree tri room
    facial chord).ne different
  have nab' : a ≠ b := (EvenWheelBoundaryReading.petal_injective R d cyc degree).ne different
  let cycle := five_cycle (graph original minimal) d.fst a x y b
    ⟨hpa.ne,nxh.symm,nyh.symm,hpb.ne,nxa.symm,nya.symm,nab',nxy,nxb,nyb⟩
    ⟨hpa,pax,edge,pby.symm,hpb.symm⟩ ⟨nhx,nhy,nay,nab,fun h => nbx h.symm⟩
  obtain ⟨f,_,all⟩ := InducedFiveCycleFilling.common_neighbor original minimal cycle
  have to_hub : (graph original minimal).Adj d.fst f := (all 0).symm
  obtain ⟨k,hk⟩ := WheelNeighborhood.covers R d cyc degree to_hub
  have left : (graph original minimal).Adj (petal original minimal d k) x := by
    have e := all 2
    change (graph original minimal).Adj f x at e
    change (graph original minimal).Adj (WheelNeighborhood.neighbor R d k) x
    rw [hk]
    exact e
  have right : (graph original minimal).Adj (petal original minimal d k) y := by
    have e := all 3
    change (graph original minimal).Adj f y at e
    change (graph original minimal).Adj (WheelNeighborhood.neighbor R d k) y
    rw [hk]
    exact e
  exact apart k ((read k i).mp left) ((read k j).mp right)

def selected : Fin 3 → Index 2 := ![2,4,6]

/-- The exact three hats of the degree-seven fan satisfy the guard. -/
theorem selected_independent (d : (graph original minimal).Dart)
    (degree : (graph original minimal).degree d.fst = 7)
    (room : ∀ i : Index 2, 5 ≤ (graph original minimal).degree
      (EvenWheelBoundaryReading.petal (rotation original minimal) d i)) (i j : Fin 3) :
    ¬ (graph original minimal).Adj (hat original minimal d degree room (selected i))
      (hat original minimal d degree room (selected j)) := by
  by_cases equal : i = j
  · subst j
    exact (graph original minimal).irrefl
  · apply independent_of_disjoint_ends original minimal d degree room (selected i) (selected j)
    exact (by decide +kernel : ∀ i j : Fin 3, i ≠ j → ∀ k : Index 2,
      (k = selected i ∨ k = selected i+1) →
      (k = selected j ∨ k = selected j+1) → False) i j equal

end
end FourColor.FanSevenHatIndependence
