import MettapediaFourColor.LocalPortBarrierJoined
import MettapediaFourColor.LocalPortBarrierSupply

/-!
# Three connections on either side of the change

Number the three internal connections so that like numbers have
opposite port pairs. At most the connection numbered one uses the
central edge. The two middle vertices then belong to that connection
in both fillings. All other connections consist of single rim edges.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {A B C S W : Finset V} {x y z : V} {w : Fin 6 ↪ V} (g : Geometry K)
open GoertzelV24OrbitFaceCyclicOrder
variable {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
variable {n : ℕ} {u : Fin n ↪ V} {s t : Fin n → Fin n} {M X Y : SimpleGraph V}
  {p q : Fin n → Fin 3} {r l : Fin n}

def Groups (t : Fin n → Fin n) (p q : Fin n → Fin 3) (r l : Fin n) :=
  (∀ i, p (t i) = p i) ∧
  (∀ i, p i ≠ 1 → q (t i) ≠ q i) ∧
  (∀ i j, p i = p j → j = i ∨ j = t i ∨
    (p i = 1 ∧ (i = r ∨ i = l ∨ t i = r ∨ t i = l) ∧
      (j = r ∨ j = l ∨ t j = r ∨ t j = l))) ∧
  (∀ a b, a ≠ b → ∃ i, p i = a ∧ q i = b)

abbrev left6 : Fin 6 → Fin 3 := ![0,1,1,2,2,0]
abbrev right6 : Fin 6 → Fin 3 := ![2,2,0,0,1,1]
abbrev left8 : Fin 8 → Fin 3 := ![1,0,0,1,1,2,2,1]
abbrev right8 : Fin 8 → Fin 3 := ![1,1,2,2,1,1,0,0]

theorem groups_six :
    Groups odd6 left6 right6 0 0 ∧ Groups even6 right6 left6 0 0 := by
  unfold Groups
  decide

theorem groups_eight :
    Groups odd8 left8 right8 0 4 ∧ Groups even8 right8 left8 0 4 := by
  unfold Groups
  decide

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem Groups.connected (h : Groups t p q r l)
    (edges : ∀ i, X.Adj (u i) (u (t i))) (link : X.Reachable (u r) (u l))
    (i j : Fin n) (eq : p i = p j) : X.Reachable (u i) (u j) := by
  have hub (k : Fin n) (touch : k = r ∨ k = l ∨ t k = r ∨ t k = l) :
      X.Reachable (u k) (u r) := by
    rcases touch with h|h|h|h
    · exact h.symm ▸ Reachable.refl _
    · rw [h]
      exact link.symm
    · exact (show X.Adj (u k) (u r) from h ▸ edges k).reachable
    exact (show X.Adj (u k) (u l) from h ▸ edges k).reachable.trans link.symm
  rcases h.2.2.1 i j eq with a|a|⟨_,b,c⟩
  · exact a.symm ▸ Reachable.refl _
  · rw [a]
    exact (edges i).reachable
  exact (hub i b).trans (hub j c).symm

omit [Fintype V] [DecidableRel K.Adj] in
theorem BoundaryPair.exposed (a : BoundaryPair K u s t)
    (h : OutsidePair K M (rimSet u)) (i : Fin n) :
    (K \ fill M u s).Adj (u i) (u (t i)) := by
  refine ⟨a.right.side i,?_⟩
  intro e
  rcases (a.left.read _ _).mp e with e|⟨j,b,c⟩
  · exact h.out e (on_rim _ _)
  have := u.injective b
  subst j
  exact a.distinct i (u.injective c)

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem BoundaryPair.swap (a : BoundaryPair K u s t) : BoundaryPair K u t s :=
  ⟨a.right,a.left,fun i => (a.distinct i).symm⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
