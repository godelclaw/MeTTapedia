import MettapediaFourColor.LocalPortSixSwitch

/-!
# A new remote odd circuit must meet both parts of the exchange

Every old component avoiding the boundary was even. Thus any
new odd one avoiding it has to run along a discarded edge of
each input, one on the changed path and one off it.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Moment.Phase.Region.Splice Moment.Phase.Region.Splice.Barrier
variable {V : Type} [Fintype V] [DecidableEq V] {G M N Q : SimpleGraph V}
  {w : Fin 6 ↪ V} {i j k l : Fin 6} {r : V → F2} {W : Finset V}

namespace Clean

omit [Fintype V] [DecidableEq V] in
theorem component_eq {x : V} (agree : ∀ a, (G \ Q).Reachable x a →
    ∀ b, Q.Adj a b ↔ M.Adj a b) :
    (G \ M).Reachable x = (G \ Q).Reachable x := by
  funext y
  apply propext
  constructor
  · intro p
    rw [reachable_iff_reflTransGen] at p
    induction p with
    | refl => exact .refl _
    | @tail a b _ e ih =>
      exact ih.trans (Adj.reachable ⟨e.1,fun h => e.2 ((agree a ih b).mp h)⟩)
  intro p
  have t := p
  rw [reachable_iff_reflTransGen] at t
  clear p
  induction t with
  | refl => exact .refl _
  | @tail a b r e ih =>
    exact ih.trans (Adj.reachable ⟨e.1,fun h =>
      e.2 ((agree a (by rw [reachable_iff_reflTransGen]; exact r) b).mpr h)⟩)

theorem lost_edge (m : Clean G M w i j) (q : PairingChange G Q)
    {x : V} (odd : ¬ EvenAt (G \ Q) x) (away : ∀ t, ¬ (G \ Q).Reachable x (w t)) :
    ∃ a b, (G \ Q).Reachable x a ∧ (M \ Q).Adj a b := by
  by_contra fail
  have agree (a : V) (path : (G \ Q).Reachable x a) (b : V) :
      Q.Adj a b ↔ M.Adj a b := by
    have sub (y : V) (e : M.Adj a y) : Q.Adj a y :=
      Classical.byContradiction fun no => fail ⟨a,y,path,e,no⟩
    refine ⟨fun h => ?_,sub b⟩
    obtain ⟨y,e⟩ := m.meet a (by
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro (rfl|rfl)
      · exact away i path
      exact away j path)
    exact (q.unique (sub y e) h) ▸ e
  have eq := component_eq agree
  apply m.clear
  refine ⟨x,?_,fun t h => away t (eq ▸ h)⟩
  intro even
  apply odd
  unfold EvenAt at *
  convert even using 2
  ext y
  simp only [Finset.mem_filter,eq]

def Mixed (G M N : SimpleGraph V) (w : Fin 6 ↪ V) (s : V) : Prop :=
  let X := G \ togglePath M N s
  ∃ x, ¬EvenAt X x ∧ (∀ t, ¬X.Reachable x (w t)) ∧
    (∃ a b, X.Reachable x a ∧ (M \ N).Adj a b ∧ (Bridge.diff M N).Reachable s a) ∧
    (∃ a b, X.Reachable x a ∧ (N \ M).Adj a b ∧ ¬(Bridge.diff M N).Reachable s a)

theorem mixed (m : Clean G M w i j) (n : Clean G N w k l)
    {s : V} (q : PairingChange G (togglePath M N s))
    (bad : Remote (G \ togglePath M N s) w) : Mixed G M N w s := by
  obtain ⟨x,odd,avoid⟩ := bad
  obtain ⟨a,b,path,fromM,h⟩ := lost_edge m q odd avoid
  obtain ⟨c,d,path',fromN,h'⟩ := lost_edge n q odd avoid
  rw [togglePath,(Bridge.component M N s).incidence] at h h'
  split at h
  · rename_i yes
    split at h'
    · exact (h' fromN).elim
    exact ⟨x,odd,avoid,⟨a,b,path,⟨fromM,h⟩,yes⟩,⟨c,d,path',⟨fromN,h'⟩,by assumption⟩⟩
  exact (h fromM).elim

variable [DecidableRel G.Adj]

theorem fork_gain (g : Geometry G) (state : Narrow G r W)
    (side : ∀ t, G.Adj (w t) (w (t + 1)))
    (a : Clean G M w i (j + 1)) (b : Clean G N w j (j + 2))
    (off : i ≠ j ∧ i ≠ j + 1 ∧ i ≠ j + 2) :
    (∃ q', Better G r q') ∨ Mixed G M N w (w i) := by
  have h := fork a b off
  by_cases bad : Remote (G \ togglePath M N (w i)) w
  · exact .inr (mixed a b h.pairs bad)
  exact .inl (EndSet.gain g state h side (free_move a b _) bad)

end Clean

end
end FourColor.Augment.Local.Port.Dual
