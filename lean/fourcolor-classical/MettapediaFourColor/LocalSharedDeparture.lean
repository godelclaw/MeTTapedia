import MettapediaFourColor.LocalConflict

/-!
# One departure for many minimum-change switches

A sign field requires a matching of monochromatic edges. A departure
matching can realize a switch with exactly the compulsory changes if
it contains every unopposed request and its optional edges avoid the
other field's requests. The arrival is then unique.

For any collection of outgoing switches, pairwise feasibility implies
simultaneous feasibility. Take the union of the lower bounds. A clash
at a vertex would involve at most two requests. No bound on the number
of unmatched vertices is assumed.
-/

namespace FourColor.Augment.Local.Departure
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V : Type} {G M N : SimpleGraph V} {p q : V → F2}

/-- The whole edit support must equal the mandatory conflicts. -/
def Exact (G : SimpleGraph V) (p q : V → F2) (M N : SimpleGraph V) : Prop :=
  State G M p ∧ State G N q ∧ ∀ x y, Change M N x y ↔ Clash (req G p) (req G q) x y

/-- Two bounds on the departure, both independent of the arrival. -/
def Ready (G : SimpleGraph V) (p q : V → F2) (M : SimpleGraph V) : Prop :=
  pad (req G p) (req G q) ≤ M ∧
  ∀ ⦃x y⦄, M.Adj x y → Reject (req G q) x y → (req G p).Adj x y

theorem Exact.rev (h : Exact G p q M N) : Exact G q p N M :=
  ⟨h.2.1,h.1,fun i j => ⟨fun a => Or.symm ((h.2.2 i j).mp a.symm),
    necessary h.2.1 h.1 i j⟩⟩

theorem Exact.ready (h : Exact G p q M N) : Ready G p q M := by
  obtain ⟨s,t,k⟩ := h
  constructor
  · rintro i j (a|⟨b,n⟩)
    · exact forced s a
    by_contra off
    rcases (k i j).mp (.inr ⟨forced t b,off⟩) with a|a
    · exact off (forced s a.1)
    exact n a.2
  intro i j m r
  have n := exclude t r
  exact ((k i j).mp (.inl ⟨m,n⟩)).elim And.left fun b => (n (forced t b.1)).elim

theorem Exact.arrival (h : Exact G p q M N) : N = pad (req G q) M := by
  refine le_antisymm ?_ ?_
  · intro i j a
    by_cases b : (req G q).Adj i j
    · exact .inl b
    have m : M.Adj i j := by
      by_contra n
      rcases (h.2.2 i j).mp (.inr ⟨a,n⟩) with z|z
      · exact n (forced h.1 z.1)
      exact b z.1
    exact .inr ⟨m,fun r => exclude h.2.1 r a⟩
  rintro i j (a|⟨e,b⟩)
  · exact forced h.2.1 a
  by_contra off
  rcases (h.2.2 i j).mp (.inl ⟨e,off⟩) with z|z
  · exact b z.2
  exact off (forced h.2.1 z.1)

/-- The greedy update is legal even if extra changes are needed. -/
theorem update_state (s : PairingChange G M) (t : Good G q) :
    State G (pad (req G q) M) q := by
  refine ⟨?_,?_,fun _ _ g k e => k (.inl ⟨g,e⟩)⟩
  · rintro i j (a|a)
    · exact t.sub a
    exact s.sub a.1
  rintro i j k (a|a) (b|b)
  · exact t.unique a b
  · exact Classical.byContradiction fun d => b.2 (.inl ⟨j,a,d⟩)
  · exact Classical.byContradiction fun d => a.2 (.inl ⟨k,b,Ne.symm d⟩)
  exact s.unique a.1 b.1

theorem Ready.realize (h : Ready G p q M) (s : State G M p) (t : Good G q) :
    Exact G p q M (pad (req G q) M) := by
  have n := update_state (M := M) ⟨s.sub,s.unique⟩ t
  refine ⟨s,n,fun i j => ⟨?_,necessary s n i j⟩⟩
  rintro (⟨a,b⟩|⟨a|a,b⟩)
  · have r : Reject (req G q) i j :=
      Classical.byContradiction fun d => b (.inr ⟨a,d⟩)
    exact .inl ⟨h.2 a r,r⟩
  · exact .inr ⟨a,Classical.byContradiction fun d => b (h.1 (.inr ⟨a,d⟩))⟩
  exact (b a.1).elim

variable {ι : Type} {fields : ι → V → F2}

/-- The least possible common starting edge set, including for no branches. -/
def floorGraph (G : SimpleGraph V) (p : V → F2) (fields : ι → V → F2) : SimpleGraph V :=
  req G p ⊔ ⨆ i, pad (req G p) (req G (fields i))

def Joint (G : SimpleGraph V) (p : V → F2) (fields : ι → V → F2) (M : SimpleGraph V) :=
  State G M p ∧ ∀ i, ∃ N, Exact G p (fields i) M N

theorem Joint.lower (h : Joint G p fields M) : floorGraph G p fields ≤ M :=
  sup_le (forced h.1) (iSup_le fun i => (h.2 i).choose_spec.ready.1)

theorem Joint.restrict (h : Joint G p fields M) (lo : floorGraph G p fields ≤ N)
    (hi : N ≤ M) : Joint G p fields N := by
  have s : State G N p :=
    ⟨hi.trans h.1.sub,fun _ _ _ a b => h.1.unique (hi a) (hi b),
      fun _ _ g k e => k (lo (.inl ⟨g,e⟩))⟩
  refine ⟨s,fun i => ?_⟩
  obtain ⟨_,u⟩ := h.2 i
  have r : Ready G p (fields i) N :=
    ⟨fun _ _ a => lo (.inr (iSup_adj.mpr ⟨i,a⟩)),fun _ _ a => u.ready.2 (hi a)⟩
  exact ⟨_,r.realize s (good u.2.1)⟩

/-- The diagonal pairs include the single-branch requirements. -/
theorem pairwise_iff (s : Good G p) :
    (∀ i j, ∃ M N K, Exact G p (fields i) M N ∧ Exact G p (fields j) M K) ↔
      Joint G p fields (floorGraph G p fields) := by
  refine ⟨fun pairs => ?_,fun h i j => ?_⟩
  · have one (i : ι) : ∃ M N, Exact G p (fields i) M N := by
      obtain ⟨M,N,_,a,_⟩ := pairs i i
      exact ⟨M,N,a⟩
    have start : State G (floorGraph G p fields) p := by
      refine ⟨?_,?_,fun _ _ g k e => k (.inl ⟨g,e⟩)⟩
      · rintro x y (a|a)
        · exact s.sub a
        obtain ⟨i,b⟩ := iSup_adj.mp a
        obtain ⟨_,_,u⟩ := one i
        exact u.1.sub (u.ready.1 b)
      rintro x y z (a|a) (b|b)
      · exact s.unique a b
      · obtain ⟨i,c⟩ := iSup_adj.mp b
        obtain ⟨_,_,u⟩ := one i
        exact u.1.unique (forced u.1 a) (u.ready.1 c)
      · obtain ⟨i,c⟩ := iSup_adj.mp a
        obtain ⟨_,_,u⟩ := one i
        exact u.1.unique (u.ready.1 c) (forced u.1 b)
      obtain ⟨i,c⟩ := iSup_adj.mp a
      obtain ⟨j,d⟩ := iSup_adj.mp b
      obtain ⟨_,_,_,u,v⟩ := pairs i j
      exact u.1.unique (u.ready.1 c) (v.ready.1 d)
    refine ⟨start,fun i => ?_⟩
    obtain ⟨_,_,e⟩ := one i
    have r : Ready G p (fields i) (floorGraph G p fields) := by
      refine ⟨fun _ _ a => .inr (iSup_adj.mpr ⟨i,a⟩),?_⟩
      rintro x y (a|a) k
      · exact a
      obtain ⟨j,b⟩ := iSup_adj.mp a
      obtain ⟨_,_,_,u,v⟩ := pairs i j
      exact u.ready.2 (v.ready.1 b) k
    exact ⟨_,r.realize start (good e.2.1)⟩
  obtain ⟨N,u⟩ := h.2 i
  obtain ⟨K,v⟩ := h.2 j
  exact ⟨_,N,K,u,v⟩

end
end FourColor.Augment.Local.Departure
