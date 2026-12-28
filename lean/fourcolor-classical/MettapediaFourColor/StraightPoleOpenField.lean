import MettapediaFourColor.StraightPoleAcrossEdge
import MettapediaFourColor.LocalPortTernaryCornerSix
import MettapediaFourColor.LocalPortTernaryCornerSeven

/-!
# A complete exchange on an arc with a low first position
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

def NoOpen (R : Data G) :=
  ∀ {n : ℕ} (e : G.Dart), G.degree e.fst = n + 5 → G.degree e.snd ≤ 6 →
    ¬OpenRow (n := n) (fun i => G.degree (petal R e (-i)))

theorem arc_field_route (arcs : LowArcs G) (disks : ArcDisks geo)
    {n : ℕ} (e : G.Dart) (deg : G.degree e.fst = n+5) (low : G.degree e.snd ≤ 6)
    (test : OpenRow (n := n) (fun i => G.degree (petal R e (-i)))) :
    ∃ z, Vertex.Proper G z := by
  obtain ⟨s,O,pos,span,run,win⟩ := test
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
  obtain ⟨q,_,proper⟩ := exposed_route geo O span e deg run (disks e deg O pos) win hp
  exact ⟨q,proper⟩

omit [Fintype W] [G.LocallyFinite] in
theorem expose {n : ℕ} (vy : G.Adj v y) :
    ∃ e : G.Dart, e.fst = y ∧ petal R e (-Arc.last n) = v := by
  let t : G.Dart := ⟨(y,v),vy.symm⟩
  let e := R.vertexRotation.symm t
  have eq : R.vertexRotation e = t := Equiv.apply_symm_apply _ _
  refine ⟨e,(R.vertexRotation_fst e).symm.trans (congrArg (·.fst) eq),?_⟩
  rw [Arc.neg_last]
  change ((R.vertexRotation ^ (1 : ℕ)) e).snd = v
  rw [pow_one,eq]

end
end FourColor.Augment.Local.Straight.Surround
