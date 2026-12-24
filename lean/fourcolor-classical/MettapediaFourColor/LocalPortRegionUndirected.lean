import MettapediaFourColor.LocalPortRegionSaturation
import MettapediaFourColor.LocalMarkTravel

/-!
# Finding a directed finish by following edges either way

A complete matching is ready if its complement has a perfect matching.
A terminal move may finish without supplying a new pair of marks.
Keep that move in the test at each vertex of the directed graph.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
namespace Five
variable {w : Fin 5 → V} {a b : Fin 5} {N : SimpleGraph V}


variable {S : Set (Stage K w)} {s t u : Stage K w}

include sphere g in
theorem ready_iff (p : Partner K F H i j) :
    Ready K F ↔ (K \ F).Reachable i j := by
  rw [← test_iff sphere g p.first]
  constructor
  · intro test
    by_contra apart
    obtain ⟨q,h⟩ := loop_exists sphere g p.first i
    exact h.demand sphere g p apart (test q h.flat)
  intro h q b
  rw [at_mark sphere g p b,b.transport sphere g p.first h,ink_twice]

def Immediate (D : Data K) (s : Stage K w) :=
  Ready K s.now ∨ ∃ N, Allows D s N ∧ Ready K N

def Wins (D : Data K) (s : Stage K w) :=
  ∃ t, Relation.ReflTransGen (Follows D) s t ∧ Immediate D t

def Neighbours (D : Data K) (s t : Stage K w) := Follows D s t ∨ Follows D t s

include sphere g in
theorem losses (r : Facial D w) : Closed D {s : Stage K w | ¬Wins D s} := by
  constructor
  · intro s h j
    exact h ⟨s,.refl,.inl ((ready_iff sphere g s.pair).mpr j)⟩
  intro s h N a
  have b : ¬ Ready K N := fun d => h ⟨s,.refl,.inr ⟨N,a,d⟩⟩
  have c := step g (r.cycle sphere g) s.active a.1 (mt (ready_iff sphere g a.1.symm).mpr b)
  let t : Stage K w := ⟨s.pos+2,s.now,N,by rw [add_assoc]; exact a.1.symm,c.2⟩
  have f : Follows D s t := ⟨rfl,rfl,a.2⟩
  refine ⟨t,?_,f,rfl⟩
  rintro ⟨u,e,k⟩
  exact h ⟨u,e.head f,k⟩

include sphere g in
theorem wins_iff (r : Facial D w) (a : Follows D s t) : Wins D s ↔ Wins D t := by
  have h := losses sphere g r
  exact ⟨fun u => Classical.byContradiction fun v => (h.backward sphere g r v a) u,
    fun u => Classical.byContradiction fun v => (h.forward v a) u⟩

include sphere g in
theorem undirected (r : Facial D w) :
    Wins D s ↔ ∃ t, Relation.ReflTransGen (Neighbours D) s t ∧ Immediate D t := by
  constructor
  · rintro ⟨t,h,v⟩
    refine ⟨t,?_,v⟩
    clear v
    induction h with
    | refl => exact .refl
    | tail _ a ih => exact ih.tail (.inl a)
  rintro ⟨t,h,v⟩
  have keep : Wins D s ↔ Wins D t := by
    clear v
    induction h with
    | refl => exact Iff.rfl
    | tail _ a ih => exact ih.trans (a.elim (wins_iff sphere g r)
        (fun f => (wins_iff sphere g r f).symm))
  exact keep.mpr ⟨t,.refl,v⟩

omit [Fintype V] [DecidableEq V] in
theorem Wins.actual (h : Wins D s) : ∃ N, Travel K s.now N ∧ Ready K N := by
  obtain ⟨t,h,e⟩ := h
  have w : Travel K s.now t.now := by
    clear e
    induction h with
    | refl => exact .start
    | tail _ a ih => exact ih.step a.pair
  rcases e with u|⟨N,a,b⟩
  · exact ⟨_,w,u⟩
  exact ⟨N,w.step a.1,b⟩

end Five

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
