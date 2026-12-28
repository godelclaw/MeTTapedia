import MettapediaFourColor.StraightPoleTriangleRim

/-!
# One exterior for reconstruction and the obstruction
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

open Port.Height.Flood

attribute [local instance] Classical.propDecidable


open Port.Wheel Parallel Ternary

open Port Port.Dual Fin.NatCast
open Port.Wheel.Parallel.Ternary.ThreeFives

variable {m : ℕ} [NeZero m] {L : Layout 0 m}
  (a : MultiArc.Align keep ThreeFives.shell L)
  (d : G.Dart) (num : G.degree d.fst = 0 + 5)
  (prof : ∀ i : Index 0, G.degree (petal R d (-i)) = L.width i + 4)

local notation "z" => MultiArc.boundary a geo d num prof
local notation "H" => MultiArc.graph keep R d

theorem triangle_class (disk : MultiDisks geo) {f : W → Ink} (ok : Vertex.Proper H f)
    (miss : ¬∃ g, Vertex.Route H f g ∧ Vertex.Proper G g) :
    FullClass H z f := by
  refine complete_class (disk a d num prof) ok (triangle_rim geo a d num prof).ring ?_
  intro g path cap
  obtain ⟨field,same⟩ := MultiArc.restore a geo d num prof (Vertex.route_proper ok path) cap
  let t := fun v => PhysicalKempeBoundary.palette (field v)
  have last : Vertex.Route H g t :=
    fill_erased (G := G) (I := MultiArc.hidden keep R d) same
  exact miss ⟨t,path.trans last,fun _ _ e eq =>
    field.valid e (PhysicalKempeBoundary.palette.injective eq)⟩

theorem triangle_disk_alternative (disk : MultiDisks geo) (h : TriangleAt R d) :
    ∃ b, TriangleRim R d b ∧ Divides H b ∧
      (∀ q, Vertex.Proper H q → Fills (q ∘ b) → ∃ t, Vertex.Proper G t ∧
        ∀ x, ¬MultiArc.hidden keep R d x → t x = q x) ∧
      ∀ f, Vertex.Proper H f →
      (∃ g, Vertex.Route H f g ∧ Vertex.Proper G g) ∨ FullClass H b f := by
  let u := fun j : Index 0 => G.degree (petal R d (-j)) - 4
  have low (j : Index 0) : 5 ≤ G.degree (petal R d (-j)) := geo.minimum_degree _
  have pos (j) : 0 < u j := Nat.sub_pos_of_lt (low j)
  have same (j) (hj : keep j = false) : u j = ThreeFives.shell.width j := by
    unfold u
    rw [hidden_degrees h j hj,Nat.add_sub_cancel]
  obtain ⟨k,nz,T,eq,align⟩ := plan.fit u pos same
  have full (j) : G.degree (petal R d (-j)) = T.width j + 4 := by
    rw [eq]
    exact (Nat.sub_add_cancel (le_trans (by decide : 4 ≤ 5) (low j))).symm
  refine ⟨_,triangle_rim geo align d h.1 full,disk align d h.1 full,?_,?_⟩
  · intro q good win
    obtain ⟨field,agree⟩ := MultiArc.restore align geo d h.1 full good win
    exact ⟨fun x => PhysicalKempeBoundary.palette (field x),
      fun _ _ adj bad => field.valid adj (PhysicalKempeBoundary.palette.injective bad),agree⟩
  intro f ok
  exact or_iff_not_imp_left.mpr (triangle_class geo align d h.1 full disk ok)

theorem triangle_alternative (disk : MultiDisks geo) (h : TriangleAt R d) :
    ∃ b, TriangleRim R d b ∧ ∀ f, Vertex.Proper H f →
      (∃ g, Vertex.Route H f g ∧ Vertex.Proper G g) ∨ FullClass H b f := by
  obtain ⟨b,t,_,_,f⟩ := triangle_disk_alternative geo d disk h
  exact ⟨b,t,f⟩

omit [Finite W] in
theorem triangle_opening (start : LowOpen G) (h : TriangleAt R d) :
    ∃ f, Vertex.Proper H f := by
  obtain ⟨f,ok⟩ := start (petal_adjacent R d (-(1 : Index 0))) (h.2.1.le.trans (by decide))
  exact ⟨f,fun {_ _} e => ok e.2.2 (fun t => e.1 (.inl t)) (fun t => e.2.1 (.inl t))
    (fun t => e.1 (.inr ⟨1,rfl,t⟩)) (fun t => e.2.1 (.inr ⟨1,rfl,t⟩))⟩

end
end FourColor.Augment.Local.Straight.Surround
