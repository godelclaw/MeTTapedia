import MettapediaFourColor.LocalPortBarrierOpposite

/-!
# An exact obstruction for the common exterior

A loop missing the rim is unchanged. For one given exterior matching
the two fillings both fail exactly when there is such an odd loop or
there are odd returns on opposite connections.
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

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem avoids (a : Scheme K u s) (b : Scheme K u t)
    (miss : ∀ i, ¬ (K \ fill M u s).Reachable x (u i))
    (path : (K \ fill M u t).Reachable x y) :
    (K \ fill M u s).Reachable x y := by
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl => exact .refl _
  | @tail j k _ e ih =>
    refine ih.trans (Adj.reachable ⟨e.1,fun take => ?_⟩)
    rcases (a.read _ _).mp take with common|⟨i,eq,_⟩
    · exact e.2 ((b.read _ _).mpr (.inl common))
    exact miss i (eq.symm ▸ ih)

omit [DecidableEq V] [DecidableRel K.Adj] in
theorem Remote.transfer (h : Remote (K \ fill M u s) u) (pair : BoundaryPair K u s t) :
    Remote (K \ fill M u t) u := by
  obtain ⟨i,odd,miss⟩ := h
  have off : ∀ j, ¬ (K \ fill M u t).Reachable i (u j) :=
    fun j r => miss j (avoids pair.left pair.right miss r)
  have eq : (K \ fill M u t).Reachable i = (K \ fill M u s).Reachable i :=
    funext fun _ => propext ⟨avoids pair.left pair.right miss,avoids pair.right pair.left off⟩
  refine ⟨i,?_,off⟩
  intro e
  apply odd
  unfold EvenAt at *
  convert e using 2
  ext j
  simp only [Finset.mem_filter,eq]

omit [DecidableEq V] in
include g in
theorem ready_even (m : Local.Full K M) (ok : Ready K M) (i : V) : EvenAt (K \ M) i := by
  have sub : K \ M ≤ K := fun _ _ e => e.1
  have two (j : V) : (K \ M).degree j = 2 :=
    (degree_instance_independent j _ _).trans (m.two g j)
  have eq : K \ (K \ M) = M := by
    ext x y
    simp only [sdiff_adj]
    exact ⟨fun h => Classical.byContradiction fun n => h.2 ⟨h.1,n⟩,
      fun h => ⟨m.sub h,fun p => p.2 h⟩⟩
  exact last_component m ((ready_iff g sub two i).mp (by rwa [eq])) i

def FailsBoth (K M : SimpleGraph V) (u : Fin n ↪ V) (s t : Fin n → Fin n)
    (p q : Fin n → Fin 3) :=
  Remote (K \ fill M u s) u ∨ Opposite (K \ fill M u s) (K \ fill M u t) u p q

include g in
theorem criterion (pair : BoundaryPair K u s t) (m : OutsidePair K M (rimSet u))
    (h : Groups t p q r l) (k : Groups s q p r l)
    (link : (K \ fill M u s).Reachable (u r) (u l))
    (back : (K \ fill M u t).Reachable (u r) (u l)) :
    FailsBoth K M u s t p q ↔ ¬ (Ready K (fill M u s) ∨ Ready K (fill M u t)) := by
  constructor
  · rintro (off|⟨a,⟨i,left,_⟩,⟨j,right,_⟩⟩)
    · obtain ⟨j,right,_⟩ := off.transfer pair
      obtain ⟨i,left,_⟩ := off
      exact fun yes => yes.elim (fun f => left (ready_even g (m.complete pair.left) f i))
        (fun f => right (ready_even g (m.complete pair.right) f j))
    exact fun yes => yes.elim (fun f => left (ready_even g (m.complete pair.left) f i))
      (fun f => right (ready_even g (m.complete pair.right) f j))
  intro no
  obtain ⟨a,b⟩ := not_or.mp no
  rcases opposed g pair m h k link back a b with z|z|z
  · exact .inl z
  · exact .inl (z.transfer pair.swap)
  exact .inr z

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
