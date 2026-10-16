import Mettapedia.GraphTheory.FourColor.PortTangleCircuitMultigraph
import Mettapedia.GraphTheory.FourColor.ComponentSupportTransport

/-! # Locality and boundary-free components of actual Kempe fields

An unchanged complete vertex star has the same selected primal steps
for every colour pair, and the same active boundary incidences. Closed
primal components correspond exactly to boundary-free physical components.
-/

namespace Mettapedia.GraphTheory.FourColor.PortTangleCircuitLocality

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCutParity GoertzelV24PortTangleCommonKempeWeb
open GoertzelV24PortTangleKempeEndpoints GoertzelV24PortTanglePrimalKempeGraph
open GoertzelV24HexagonPairingTargetAwareBoundary
open ComponentSupportTransport PortTangleCircuitMultigraph

noncomputable section

variable {V I P : Type} [Fintype V] [Fintype I] [Fintype P]
  [DecidableEq V] [DecidableEq I] [DecidableEq P]
  (T : PortTangle V I P)

def BoundaryAt (c : Coloring T) (pair : TaitColorPair) (v : V) : Prop :=
  ∃ p, pairActiveDart c pair (.inr p) ∧ T.vert (.inr p) = v

def closedCount (c : Coloring T) (pair : TaitColorPair) : Nat :=
  Nat.card (ClosedComponents (circuit T c pair) (BoundaryAt T c pair))

theorem active_at_vertex (cubic : IsCubic T) (c : Coloring T) (proper : IsProper c)
    (pair : TaitColorPair) (v : V) :
    ∃ d, pairActiveDart c pair d ∧ T.vert d = v := by
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0 < (activeDartsAt T c pair v).card by
    rw [card_activeDartsAt_eq_two T cubic c proper pair v]
    decide)
  obtain ⟨based,active⟩ := (mem_activeDartsAt_iff T c pair v d).mp hd
  exact ⟨d,active,based⟩

theorem closedAt_iff_no_port (c : Coloring T) (pair : TaitColorPair)
    (root : I ⊕ P) (active : pairActiveDart c pair root) :
    ClosedAt (circuit T c pair) (BoundaryAt T c pair) (T.vert root) ↔
      ∀ p, ¬ KempeConnected T c pair root (.inr p) := by
  constructor
  · intro closed p connected
    have portActive := pairActiveDart_of_kempeConnected T c pair active connected
    exact closed (T.vert (.inr p)) ((dart_reach_iff T c pair active portActive).mpr connected)
      ⟨p,portActive,rfl⟩
  · intro noPort v path
    rintro ⟨p,hp,hv⟩
    apply noPort p
    apply (dart_reach_iff T c pair active hp).mp
    rwa [hv]

omit [Fintype V] [Fintype I] [Fintype P] [DecidableEq V] [DecidableEq I] [DecidableEq P] in
theorem local_steps (c d : Coloring T) (S : V → Prop)
    (unchanged : ∀ x, ¬ S (T.vert x) → d.color x = c.color x)
    (pair : TaitColorPair) (v : V) (outside : ¬ S v) (w : V) :
    (circuit T c pair).Step v w ↔ (circuit T d pair).Step v w := by
  rw [step_iff,step_iff]
  change (∃ i, pairActiveDart c pair (.inl i) ∧ _) ↔
    (∃ i, pairActiveDart d pair (.inl i) ∧ _)
  have activity (i : I)
      (ends : (T.vert (.inl i) = v ∧ T.vert (.inl (T.alpha i)) = w) ∨
        (T.vert (.inl i) = w ∧ T.vert (.inl (T.alpha i)) = v)) :
      pairActiveDart c pair (.inl i) ↔ pairActiveDart d pair (.inl i) := by
    rcases ends with ⟨hv,_⟩ | ⟨_,hv⟩
    · change pairActiveColor pair (c.color (.inl i)) ↔ pairActiveColor pair (d.color (.inl i))
      rw [unchanged (.inl i) (hv ▸ outside)]
    · rw [← pairActiveDart_alpha_iff T c pair i,← pairActiveDart_alpha_iff T d pair i]
      change pairActiveColor pair (c.color (.inl (T.alpha i))) ↔
        pairActiveColor pair (d.color (.inl (T.alpha i)))
      rw [unchanged (.inl (T.alpha i)) (hv ▸ outside)]
  constructor
  · rintro ⟨i,active,ends⟩
    exact ⟨i,(activity i ends).mp active,ends⟩
  · rintro ⟨i,active,ends⟩
    exact ⟨i,(activity i ends).mpr active,ends⟩

omit [Fintype V] [Fintype I] [Fintype P] [DecidableEq V] [DecidableEq I] [DecidableEq P] in
theorem local_boundary (c d : Coloring T) (S : V → Prop)
    (unchanged : ∀ x, ¬ S (T.vert x) → d.color x = c.color x)
    (pair : TaitColorPair) (v : V) (outside : ¬ S v) :
    BoundaryAt T c pair v ↔ BoundaryAt T d pair v := by
  constructor
  · rintro ⟨p,active,hv⟩
    refine ⟨p,?_,hv⟩
    change pairActiveColor pair (d.color (.inr p))
    rw [unchanged (.inr p) (hv ▸ outside)]
    exact active
  · rintro ⟨p,active,hv⟩
    refine ⟨p,?_,hv⟩
    change pairActiveColor pair (d.color (.inr p)) at active
    rw [unchanged (.inr p) (hv ▸ outside)] at active
    exact active

omit [Fintype V] [Fintype I] [Fintype P] [DecidableEq V] [DecidableEq I] [DecidableEq P] in
/-- Equality of active darts preserves the complete primal relation,
including components disjoint from the ports. -/
theorem reach_iff_of_activity (c d : Coloring T) (pair : TaitColorPair)
    (activity : ∀ x, pairActiveDart c pair x ↔ pairActiveDart d pair x) (v w : V) :
    (circuit T c pair).Reach v w ↔ (circuit T d pair).Reach v w := by
  have same : (circuit T c pair).Step = (circuit T d pair).Step := by
    funext u v
    apply propext
    rw [step_iff,step_iff]
    change (∃ i, pairActiveDart c pair (.inl i) ∧ _) ↔
      (∃ i, pairActiveDart d pair (.inl i) ∧ _)
    exact exists_congr fun i => and_congr (activity (.inl i)) Iff.rfl
  change Relation.ReflTransGen (circuit T c pair).Step v w ↔
    Relation.ReflTransGen (circuit T d pair).Step v w
  rw [same]

omit [Fintype V] [Fintype I] [Fintype P] [DecidableEq V] [DecidableEq I] [DecidableEq P] in
/-- All boundary-free components avoiding the changed vertex stars
correspond exactly, including loops invisible at the six-port interface. -/
theorem closed_count_eq (c d : Coloring T) (S : V → Prop)
    (unchanged : ∀ x, ¬ S (T.vert x) → d.color x = c.color x)
    (pair : TaitColorPair)
    (avoidsC : ∀ v, ClosedAt (circuit T c pair) (BoundaryAt T c pair) v →
      ∀ w, (circuit T c pair).Reach v w → ¬ S w)
    (avoidsD : ∀ v, ClosedAt (circuit T d pair) (BoundaryAt T d pair) v →
      ∀ w, (circuit T d pair).Reach v w → ¬ S w) :
    closedCount T c pair = closedCount T d pair :=
  ComponentSupportTransport.closed_count_eq _ _ _ _ S
    (local_steps T c d S unchanged pair) (local_boundary T c d S unchanged pair) avoidsC avoidsD

/-- Two selected pairs at one proper cubic star share an actual dart.
This retains the edge identity behind an apparent meeting of curves. -/
theorem exists_shared_dart (cubic : IsCubic T) (c : Coloring T) (proper : IsProper c)
    (pair other : TaitColorPair) (v : V) :
    ∃ x, T.vert x = v ∧ pairActiveDart c pair x ∧ pairActiveDart c other x := by
  classical
  let A := activeDartsAt T c pair v
  let B := activeDartsAt T c other v
  have ha : A.card = 2 := card_activeDartsAt_eq_two T cubic c proper pair v
  have hb : B.card = 2 := card_activeDartsAt_eq_two T cubic c proper other v
  have subset : A ∪ B ⊆ dartsAt T v := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Finset.mem_filter.mp hx).1
    · exact (Finset.mem_filter.mp hx).1
  have bound : (A ∪ B).card ≤ 3 := (Finset.card_le_card subset).trans_eq (cubic v)
  have count := Finset.card_inter_add_card_union A B
  have positive : 0 < (A ∩ B).card := by omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp positive
  obtain ⟨hxa,hxb⟩ := Finset.mem_inter.mp hx
  obtain ⟨based,active⟩ := (mem_activeDartsAt_iff T c pair v x).mp hxa
  exact ⟨x,based,active,((mem_activeDartsAt_iff T c other v x).mp hxb).2⟩

end
end Mettapedia.GraphTheory.FourColor.PortTangleCircuitLocality
