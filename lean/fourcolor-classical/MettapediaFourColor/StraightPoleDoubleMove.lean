import MettapediaFourColor.LocalPortTernaryRunShort
import MettapediaFourColor.StraightPoleOpenField

/-!
# Double exchange with a common exterior
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c d u : W}

open Port Port.Wheel Parallel.Ternary Dual

open GeometricWheelIndependentHats (seam)

def DoubleFrom (geo : WheelGeometricDomain.Data R) (accept : ℕ → Prop) :=
  ∃ (n : ℕ) (e : G.Dart) (deg : G.degree e.fst = n + 5), accept (G.degree e.snd) ∧
  ∃ (s : ℕ) (O : Layout n (s + 2)) (i l : Index n) (j m : ℕ), Arc.Span O ∧
    (∀ m : Index n, m ≠ Arc.last n → G.degree (petal R e (-m)) = O.width m + 4) ∧
    Row.count O.width i.val = j ∧ 0 < j ∧ j < s ∧
    Row.count O.width l.val = m ∧ 0 < m ∧ m < s ∧
    RimStep.Apart (Arc.atSlot (s := s) j) (Arc.atSlot m) ∧
    G.degree (seam R geo e deg (-i)) = 5 ∧
    G.degree (seam R geo e deg (-l)) = 5 ∧ Arc.DoubleVia O j m

def DoubleMove (geo : WheelGeometricDomain.Data R) := DoubleFrom geo (· ≤ 6)

theorem DoubleFrom.low (win : DoubleFrom geo (· = 5)) : DoubleMove geo := by
  obtain ⟨n,d,deg,e,u⟩ := win
  exact ⟨n,d,deg,e.le.trans (by decide),u⟩

theorem DoubleFrom.field {accept : ℕ → Prop}
    (arcs : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → z ≠ y → accept (G.degree z) →
      ∃ p, Vertex.Proper (Arc.graph G x y) p)
    (disks : ArcDisks geo) (test : DoubleFrom geo accept) : ∃ z, Vertex.Proper G z := by
  obtain ⟨n,e,deg,low,s,O,i,l,j,m,span,run,count,lo,hi,num,lt,gt,gap,five,last,win⟩ := test
  have ne : e.snd ≠ petal R e (-Arc.last n) := by
    intro h
    have same := petal_injective R e geo.cyclic (n := n) deg
      (show petal R e (0 : Index n) = petal R e (-Arc.last n) from h)
    rw [Arc.neg_last] at same
    have := congrArg Fin.val same
    change 0 = 1 % (n+5) at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    contradiction
  obtain ⟨p,hp⟩ := arcs (petal_adjacent R e _) e.adj ne low
  let u := fun i : Index n => G.degree (petal R e (-i)) - 4
  have low (i : Index n) : 5 ≤ G.degree (petal R e (-i)) := geo.minimum_degree _
  have pos (i) : 0 < u i := by
    have := low i
    unfold u
    omega
  have same (i) (hi : i ≠ Arc.last n) : u i = O.width i := by
    unfold u
    rw [run i hi,Nat.add_sub_cancel]
  obtain ⟨k,nz,L,eq,a⟩ := Arc.fit O span u pos same
  have prof (i : Index n) : G.degree (petal R e (-i)) = L.width i + 4 := by
    rw [eq]
    exact (Nat.sub_add_cancel (le_trans (by decide : 4 ≤ 5) (low i))).symm
  rw [← L.seam_eq geo e deg prof a.order i] at five
  rw [← L.seam_eq geo e deg prof a.order l] at last
  obtain ⟨q,hq,field,_⟩ :=
    Arc.double_colour a geo e deg prof i l count num lo hi lt gt gap five last win
      (disks e deg O (by omega) a prof) hp
  exact ⟨fun v => PhysicalKempeBoundary.palette (field v),
    fun _ _ h eq => field.valid h (PhysicalKempeBoundary.palette.injective eq)⟩

theorem double_move_field (arcs : LowArcs G) (disks : ArcDisks geo)
    (test : DoubleMove geo) : ∃ z, Vertex.Proper G z :=
  DoubleFrom.field geo (accept := (· ≤ 6)) arcs disks test

end
end FourColor.Augment.Local.Straight.Surround
