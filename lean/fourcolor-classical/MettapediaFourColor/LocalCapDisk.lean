import MettapediaFourColor.LocalCapSides

/-!
# Noncrossing from the rotation of the actual graph

Read each exterior edge away from its port. The face on the reverse
dart is the face at the next outgoing dart, in the boundary order.
These are consecutive face equalities. There is no assumption about
the pairing of the ports or the phase of any exterior component.
-/
namespace FourColor.Augment.Local.Cap
open SimpleGraph Mettapedia.GraphTheory.FourColor Belt SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G F H : SimpleGraph V}
  [DecidableRel G.Adj] {D : Data G} {x y : V} {t : Ports} {z w X Y : ℕ → V}

/-- Geometric information about the cap, independent of the partner. -/
structure Disk (D : Data G) (F : SimpleGraph V) (x y : V)
    (t : Ports) (z w : ℕ → V) : Prop extends Ends G F x y t z where
  rail : ∀ i, i < t.n → (G \ F).Reachable y (z i)
  leg : ∀ i, i < t.n → F.Adj (z i) (w i)
  order : ∀ i, i+1 < t.n → ∀ (a : G.Adj (w i) (z i)) (b : G.Adj (z (i+1)) (w (i+1))),
    dartOrbitFace D.toRotationSystem ⟨(w i,z i),a⟩ =
      dartOrbitFace D.toRotationSystem ⟨(z (i+1),w (i+1)),b⟩

namespace Disk

variable (b : Disk D F x y t z w)
  (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  (g : Geometry G) (p : Partner G F H x y) (apart : ¬(G \ F).Reachable x y)

include b in
theorem port (i : ℕ) (hi : i < t.n) : Port G F x y (z i) :=
  (b.list _).mpr ⟨i,hi,rfl⟩

include b g p apart in
theorem wire (i : ℕ) (hi : i < t.n) : (exterior G F H x y).Adj (z i) (w i) := by
  obtain ⟨v,e,_⟩ := (leaf_port g p apart (z i)).mpr (b.port i hi)
  have f := e.2.2.resolve_right (fun k => k.1 (b.port i hi).1)
  exact (p.first.unique f (b.leg i hi)) ▸ e

include b p in
private theorem walk_faces (c : OrbitFace D.toRotationSystem → Ink)
    (i j : ℕ) (ij : i ≤ j) (top : j < t.n)
    (same : ∀ k, i ≤ k → k < j → side D c (z k) (w k) = side D c (w k) (z k)) :
    side D c (z i) (w i) = side D c (z j) (w j) := by
  induction j,ij using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    have a := (p.first.sub (b.leg k (by omega))).symm
    have d := p.first.sub (b.leg (k+1) top)
    refine (ih (by omega) (fun u l r => same u l (by omega))).trans
      ((same k h (by omega)).trans ?_)
    rw [side_val D _ a,side_val D _ d,b.order k top a d]

include b sphere g p apart in
theorem noncrossing (i j k l : ℕ) (ij : i < j) (jk : j < k) (kl : k < l)
    (top : l < t.n) (a : (exterior G F H x y).Reachable (z i) (z k))
    (h : (exterior G F H x y).Reachable (z j) (z l)) : False := by
  have tj : j < t.n := by omega
  have tk : k < t.n := by omega
  have ti : i < t.n := by omega
  have ne : z j ≠ z l := fun e => (b.inj _ _ tj top e).not_lt (by omega)
  obtain ⟨f,C⟩ := circuit g p apart (b.port _ tj) (b.rail _ tj) (b.rail _ top) ne h
  obtain ⟨c,s⟩ := C.potential D sphere g
  have clear (v : ℕ) (vl : v < l) (vj : v ≠ j) :
      ¬(exterior G F H x y).Reachable (z j) (z v) := by
    intro reach
    have u := b.toEnds.pair g p apart j tj
    exact vl.ne (u.unique (y₁ := v) (y₂ := l) ⟨by omega,vj,reach⟩ ⟨top,by omega,h⟩)
  have flat (v : ℕ) (vl : v < l) (vj : v ≠ j) :
      side D c (z v) (w v) = side D c (w v) (z v) := by
    rw [← ink_zero,s.edge (p.first.sub (b.leg v (by omega)))]
    exact C.still _ _ (clear v vl vj) (b.wire g p apart v (by omega))
  have before := b.walk_faces p c i j ij.le tj (fun r _ m => flat r (by omega) m.ne)
  have after := b.walk_faces p c (j+1) k jk tk (fun r d e => flat r (by omega) (by omega))
  have eq := C.carry g (around_rho D sphere g) s (fun _ _ q => q.1.1)
    (clear i (by omega) ij.ne) (b.wire g p apart i ti) a (b.wire g p apart k tk)
  have e := (p.first.sub (b.leg j tj)).symm
  have o := p.first.sub (b.leg (j+1) (by omega))
  apply C.signal _ (b.wire g p apart j tj)
  rw [← s.edge e.symm,ink_zero]
  refine (before.symm.trans (eq.trans after.symm)).trans ?_
  rw [side_val D _ e,side_val D _ o,b.order j (by omega) e o]

include b sphere g p apart in
theorem pairing : t.Matching (exterior G F H x y) z := by
  refine ⟨fun i a => (b.toEnds.pair g p apart i a).exists,?_,b.noncrossing sphere g p apart⟩
  intro i j k hi hj hk ij ik a c
  exact (b.toEnds.pair g p apart i hi).unique ⟨hj,ij.symm,a⟩ ⟨hk,ik.symm,c⟩

end Disk

/-- All the local geometry can be checked before the exterior phases
are supplied. For each partner, geometry then forces a successful move. -/
theorem supplied (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
    (g : Geometry G) (p : Partner G F H x y) (b : Disk D F x y t z w)
    (rim : Rim G F x y t z X Y) : Success G F := by
  by_cases a : (G \ F).Reachable x y
  · exact ⟨x,y,H,p,.here a⟩
  exact rim.exchange g p (b.pairing sphere g p a)

end
end FourColor.Augment.Local.Cap
