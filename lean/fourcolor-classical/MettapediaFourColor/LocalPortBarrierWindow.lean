import MettapediaFourColor.LocalPortBarrierPlans
import MettapediaFourColor.LocalPortBarrierContacts

/-!
# A single circuit through a supplied boundary

Every graph in the stated spherical domain has a suitable boundary
and a perfect matching with the whole boundary in one complementary
circuit. The construction uses no colouring hypotheses. Only the
remaining circuits need to be tested for even order.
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
variable {n : ℕ} {v : Fin n ↪ V} {M : SimpleGraph V} {q : V → F2}

inductive Window (D : Data K) : {n : ℕ} → (Fin n ↪ V) → Prop
  | hex {w : Fin 6 ↪ V} : Marked D w → Window D w
  | oct {w : Fin 8 ↪ V} : NoSix D → Joined K (around D) w → Window D w

include g sphere in
theorem window (internal : CubicDualInternallySixConnected K) :
    ∃ (n : ℕ) (u : Fin n ↪ V), Window D u := by
  by_cases none : NoSix D
  · have count := geometry g sphere internal
    obtain ⟨m,e⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 47) count)
    obtain ⟨_,_,a|b⟩ := Finset.mem_filter.mp e
    · obtain ⟨_,v,_,_,h,_⟩ := a
      exact ⟨8,v,.oct none h⟩
    exact (none _ b.1).elim
  unfold NoSix at none
  push Not at none
  obtain ⟨f,len⟩ := none
  obtain ⟨m,rfl⟩ := exists_dartOrbitFace_eq D.toRotationSystem f
  obtain ⟨w,_,h⟩ := frame g sphere m len
  exact ⟨6,w,.hex h⟩

include g sphere in
theorem Window.supply (internal : CubicDualInternallySixConnected K)
    (size : 20 ≤ Fintype.card V) (w : Window D v) : ∃ M, Around K M v := by
  cases w with
  | hex h => exact h.toHex.gather g sphere internal size
  | oct none h => exact h.gather g sphere internal size none

omit [DecidableEq V] in
include g in
theorem Around.clear (a : Around K M v) (i : Fin n) :
    Ready K M ↔ ¬ Remote (K \ M) v := by
  constructor
  · rintro ok ⟨j,o,_⟩
    exact o (ready_even g a.1 ok j)
  intro free
  by_contra no
  apply free
  obtain ⟨j,k,sep,odd,odd'⟩ := not_ready g a.1 no (v i)
  by_cases reach : ∃ l, (K \ M).Reachable j (v l)
  · obtain ⟨l,h⟩ := reach
    exact ⟨k,odd',fun m u => sep ((h.trans (a.2 l m)).trans u.symm)⟩
  exact ⟨j,odd,not_exists.mp reach⟩

omit [DecidableEq V] in
include g in
theorem Around.gain (a : Around K M v) (i : Fin n) (state : Narrow K q W)
    (clear : ¬Remote (K \ M) v) : ∃ q', Better K q q' := by
  obtain ⟨m,_,b,h⟩ := (a.clear g i).mpr clear
  exact gain_of_tait g state (duet_finish g m b h)

include g sphere in
theorem remote_alternative (internal : CubicDualInternallySixConnected K)
    (size : 20 ≤ Fintype.card V) (state : Narrow K q W) :
    (∃ q', Better K q q') ∨
    ((∃ (m : ℕ) (u : Fin m ↪ V), Window D u) ∧
      ∀ {m : ℕ} {u : Fin m ↪ V}, Window D u →
        (∃ M, Around K M u) ∧ ∀ M, Around K M u → Remote (K \ M) u) := by
  by_cases win : ∃ q', Better K q q'
  · exact .inl win
  refine .inr ⟨window g sphere internal,?_⟩
  intro m u h
  refine ⟨h.supply g sphere internal size,?_⟩
  have pos : 0 < m := by cases h <;> decide
  intro M a
  exact Classical.byContradiction fun c => win (a.gain g ⟨0,pos⟩ state c)

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
