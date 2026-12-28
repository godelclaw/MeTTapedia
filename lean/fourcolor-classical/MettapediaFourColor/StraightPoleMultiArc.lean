import MettapediaFourColor.LocalPortMultiArcRestore
import MettapediaFourColor.StraightEraseFill
import MettapediaFourColor.LocalPortFloodLowOutside

/-!
# Reconstruct through one exterior with any set of retained petals
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port Port.Wheel Port.Dual Height.Flood RimWord Fin.NatCast

def MultiDisks (geo : WheelGeometricDomain.Data R) :=
  ∀ {n s k : ℕ} [NeZero s] [NeZero k] {keep : Index n → Bool}
    {O : Layout n s} {L : Layout n k} (a : MultiArc.Align keep O L)
    (d : G.Dart) (degree : G.degree d.fst = n + 5)
    (prof : ∀ i : Index n, G.degree (petal R d (-i)) = L.width i + 4),
    Divides (MultiArc.graph keep R d) (MultiArc.boundary a geo d degree prof)

/-- An edge incident with a low vertex can be left uncoloured at both ends. -/
def LowOpen (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ ⦃v x⦄, G.Adj v x → G.degree x ≤ 6 →
    ∃ p : W → Ink, ∀ ⦃i j⦄, G.Adj i j → i ≠ v → j ≠ v → i ≠ x → j ≠ x → p i ≠ p j

omit [Finite W] in
theorem low_open_of_erase [Fintype W] (surf : Surface G) (erase : EraseLow G) :
    LowOpen G := by
  classical
  intro v x vx dx
  let Y := Finset.univ.filter fun i => i ≠ v ∧ i ≠ x
  obtain ⟨p,h⟩ := erase.outside (Y := Y) surf dx vx.symm (by simp [Y]) (by simp [Y])
  refine ⟨p,fun i j e iv jv ix jx => h e ?_ ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,iv,ix⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,jv,jx⟩

variable {n s : ℕ} [NeZero s] {keep : Index n → Bool} {O : Layout n s}
  (d : G.Dart) (degree : G.degree d.fst = n + 5)

include degree in
theorem multi_from (disk : MultiDisks geo)
    (plan : MultiArc.Plan keep O) (win : MultiArc.Solves keep O)
    (run : ∀ i : Index n, keep i = false → G.degree (petal R d (-i)) = O.width i + 4)
    {p : W → Ink} (ok : Vertex.Proper (MultiArc.graph keep R d) p) :
    ∃ q, Vertex.Route (MultiArc.graph keep R d) p q ∧ Vertex.Proper G q := by
  let u := fun j : Index n => G.degree (petal R d (-j)) - 4
  have low (j : Index n) : 5 ≤ G.degree (petal R d (-j)) := geo.minimum_degree _
  have pos (j) : 0 < u j := Nat.sub_pos_of_lt (low j)
  have same (j) (hj : keep j = false) : u j = O.width j := by
    unfold u
    rw [run j hj,Nat.add_sub_cancel]
  obtain ⟨k,nz,L,eq,a⟩ := plan.fit u pos same
  have prof (j : Index n) : G.degree (petal R d (-j)) = L.width j + 4 := by
    rw [eq]
    exact (Nat.sub_add_cancel (le_trans (by decide : 4 ≤ 5) (low j))).symm
  obtain ⟨q,r,field,fixed⟩ := MultiArc.run a geo d degree prof win (disk a d degree prof) ok
  let f := fun v => PhysicalKempeBoundary.palette (field v)
  have last : Vertex.Route (MultiArc.graph keep R d) q f :=
    fill_erased (G := G) (I := MultiArc.hidden keep R d) fixed
  exact ⟨f,r.trans last,
    fun _ _ e eq => field.valid e (PhysicalKempeBoundary.palette.injective eq)⟩

include degree in
theorem multi_route (disk : MultiDisks geo) (start : LowOpen G)
    (plan : MultiArc.Plan keep O) (win : MultiArc.Solves keep O)
    (run : ∀ i : Index n, keep i = false → G.degree (petal R d (-i)) = O.width i + 4)
    (seed : ∃ i, keep i = false ∧ O.width i ≤ 2) :
    ∃ p q, Vertex.Proper (MultiArc.graph keep R d) p ∧
      Vertex.Route (MultiArc.graph keep R d) p q ∧ Vertex.Proper G q := by
  obtain ⟨i,hi,small⟩ := seed
  obtain ⟨p,h⟩ := start (petal_adjacent R d (-i)) (by rw [run i hi]; omega)
  have ok : Vertex.Proper (MultiArc.graph keep R d) p := fun {v w} e =>
    h e.2.2 (fun t => e.1 (.inl t)) (fun t => e.2.1 (.inl t))
      (fun t => e.1 (.inr ⟨_,hi,t⟩)) (fun t => e.2.1 (.inr ⟨_,hi,t⟩))
  obtain ⟨f,route,field⟩ := multi_from geo d degree disk plan win run ok
  exact ⟨p,f,ok,route,field⟩

end
end FourColor.Augment.Local.Straight.Surround
