import MettapediaFourColor.LocalPortBarrierSingle

/-!
# The two isolated returns must be opposite

Suppose two odd loops, one for each choice, use just one connection
each. If their labels differ they share a port. One connection is a
single edge. Delete that edge from its loop and walk the other way
round. All the remaining edges still belong to the second loop, which
would have to use two different connections.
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
variable {a b : Fin 3}

include g in
theorem agree (pair : BoundaryPair K u s t) (m : OutsidePair K M (rimSet u))
    (h : Groups t p q r l)
    (first : Alone (K \ fill M u s) u p a)
    (second : Alone (K \ fill M u t) u q b) (short : a ≠ 1) : a = b := by
  by_contra ne
  obtain ⟨i,p₁,p₂⟩ := h.2.2.2 a b ne
  obtain ⟨x,_,one⟩ := first
  obtain ⟨y,_,two⟩ := second
  have xi := (one i).mpr p₁
  have yi := (two i).mpr p₂
  have tiny : p i ≠ 1 := p₁.trans_ne short
  apply h.2.1 i tiny
  refine ((two (t i)).mp (yi.trans ?_)).trans p₂.symm
  have twice := (m.complete pair.left).two g
  apply Cap.detour (fun v => (degree_instance_independent v _ _).trans (twice v))
    (pair.exposed m i)
  intro j k hit e different
  refine ⟨e.1,fun take => ?_⟩
  rcases (pair.right.read _ _).mp take with keep|⟨d,rfl,rfl⟩
  · exact e.2 (.inl keep)
  have pd := (one d).mp (xi.trans hit)
  rcases h.2.2.1 i d (p₁.trans pd.symm) with rfl|rfl|z
  · exact different rfl
  · rw [pair.right.back] at different
    exact different Sym2.eq_swap
  exact tiny z.1

def Opposite (X Y : SimpleGraph V) (u : Fin n ↪ V) (p q : Fin n → Fin 3) :=
  ∃ a, Alone X u p a ∧ Alone Y u q a

include g in
theorem opposed (pair : BoundaryPair K u s t) (m : OutsidePair K M (rimSet u))
    (h : Groups t p q r l) (k : Groups s q p r l)
    (link : (K \ fill M u s).Reachable (u r) (u l))
    (back : (K \ fill M u t).Reachable (u r) (u l))
    (left : ¬ Ready K (fill M u s)) (right : ¬ Ready K (fill M u t)) :
    Remote (K \ fill M u s) u ∨ Remote (K \ fill M u t) u ∨
      Opposite (K \ fill M u s) (K \ fill M u t) u p q := by
  have x := not_ready g (m.complete pair.left) left (u r)
  have y := not_ready g (m.complete pair.right) right (u r)
  rcases one_group x p (h.connected (pair.exposed m) link) with bad|⟨a,first⟩
  · exact .inl bad
  right
  rcases one_group y q (k.connected (pair.swap.exposed m) back) with bad|⟨b,second⟩
  · exact .inl bad
  have eq : a = b := by
    by_cases small : a = 1
    · by_cases other : b = 1
      · exact small.trans other.symm
      exact (agree g pair.swap m k second first other).symm
    exact agree g pair m h first second small
  exact .inr ⟨a,first,eq.symm ▸ second⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
