import MettapediaFourColor.LocalPortBarrierPorts

/-!
# An odd loop through just one of the three connections

If the filling fails there are at least two odd loops. Either one
avoids the entire rim, or both meet it. In the latter case one of
them can use just one of the three connections.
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

def Remote (X : SimpleGraph V) (u : Fin n ↪ V) :=
  ∃ x, ¬ EvenAt X x ∧ ∀ i, ¬ X.Reachable x (u i)

def Alone (X : SimpleGraph V) (u : Fin n ↪ V) (p : Fin n → Fin 3) (a : Fin 3) :=
  ∃ x, ¬ EvenAt X x ∧ ∀ i, X.Reachable x (u i) ↔ p i = a

omit [DecidableEq V] in
include g in
theorem not_ready (m : Local.Full K M) (bad : ¬ Ready K M) (x : V) :
    TwoOdd (K \ M) := by
  have sub : K \ M ≤ K := fun _ _ e => e.1
  have two (i : V) : (K \ M).degree i = 2 :=
    (degree_instance_independent i _ _).trans (m.two g i)
  have eq : K \ (K \ M) = M := by
    ext i j
    simp only [sdiff_adj]
    exact ⟨fun h => Classical.byContradiction fun n => h.2 ⟨h.1,n⟩,
      fun h => ⟨m.sub h,fun p => p.2 h⟩⟩
  have other (i : V) := mt (ready_iff g sub two i).mpr (show ¬ Ready K (K \ (K \ M)) by
    rw [eq]; exact bad)
  obtain ⟨i,a⟩ := not_forall.mp (other x)
  obtain ⟨j,b⟩ := not_forall.mp (other i)
  exact ⟨i,j,(not_imp.mp b).1,(not_imp.mp a).2,(not_imp.mp b).2⟩

omit [DecidableEq V] in
theorem one_group (bad : TwoOdd X) (p : Fin n → Fin 3)
    (reach : ∀ i j, p i = p j → X.Reachable (u i) (u j)) :
    Remote X u ∨ ∃ a, Alone X u p a := by
  by_cases done : Remote X u
  · exact .inl done
  right
  have touch (x : V) (a : ¬ EvenAt X x) : ∃ i, X.Reachable x (u i) :=
    Classical.byContradiction fun no => done ⟨x,a,not_exists.mp no⟩
  obtain ⟨x,y,sep,h,k⟩ := bad
  obtain ⟨i,r⟩ := touch x h
  obtain ⟨j,s⟩ := touch y k
  have diff (a b : Fin n) (m : X.Reachable x (u a)) (v : X.Reachable y (u b)) :
      p a ≠ p b := fun eq => sep (m.trans ((reach _ _ eq).trans v.symm))
  by_cases t : ∀ a, X.Reachable x (u a) → p a = p i
  · exact ⟨p i,x,h,fun a => ⟨t a,fun e => r.trans (reach _ _ e.symm)⟩⟩
  obtain ⟨a,na⟩ := not_forall.mp t
  obtain ⟨ra,ne⟩ := not_imp.mp na
  refine ⟨p j,y,k,fun b => ⟨fun sb => ?_,fun e => s.trans (reach _ _ e.symm)⟩⟩
  have := diff i j r s
  have := diff i b r sb
  have := diff a j ra s
  have := diff a b ra sb
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
