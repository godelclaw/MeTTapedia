import MettapediaFourColor.LocalReturnTrace
import MettapediaFourColor.LocalTwinOpening

/-!
# An eight-cycle with incompatible requests on a sphere

The same graph as in LocalTwinMap has another mark, 25--27. There
are two choices at that edge. Neither permits moving the mark onto
the requesting circuit or even to an edge touching the spare cycle.

The fields, in vertex order, use two bits per mate, two per component
and four per distance. See conflict_switch.py for their reconstruction.
-/
namespace FourColor.Augment.Local.TwinCut.Switch
open SimpleGraph Slots Belt Cap Mettapedia.GraphTheory.FourColor
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

def pent : Fin 5 → V := ![27,25,26,29,28]
theorem facial : chart.Around pent := chart.follows pent 0x65 (by decide +kernel)

def loop : Fin 17 → V := ![27,10,11,30,32,46,35,34,37,47,48,50,51,45,44,31,28]
def spare : Fin 8 → V := ![9,11,30,33,35,34,14,13]
def region (i : V) := (∃ t, loop t = i) ∨ ∃ t, spare t = i

abbrev State := Fin 3
def branch (a : Side) : State := ⟨a.val + 1,by omega⟩
private def codes : State → ℕ :=
  ![0xa1955692a01268155549514425,0x1862a06509454a8a00a288a19a,0x1862a06555654a8a009604a19a]
private def classes : State → ℕ :=
  ![0x55555505a96541400129980150,0x51550004555140000015540155,0x51550004555140000015540155]
private def distances : State → ℕ :=
  ![0x5cbd9a4d36a78787433bc2210109882736665215110145442323,
    0x56778c4335648897bacd2d21010ab9cbc9a65ab9213123485467,
    0x56778543356488976a742321010ab9cbc9a65b8c2191234dbacd]

def mate (s : State) := select (codes s)
def M (s : State) := matching (mate s)
def tag (s : State) (i : V) := (classes s >>> (2*i.val)) % 4
private def depth (s : State) (i : V) := (distances s >>> (4*i.val)) % 16
private def root (s : State) (i : V) : V :=
  if tag s i = 0 then 25 else if tag s i = 1 then 27 else 9

theorem valid (s : State) : Slots.Valid graph (mate s) := by
  revert s
  unfold Slots.Valid graph
  decide +kernel

theorem paired (a : Side) : Partner graph (M 0) (M (branch a)) 25 27 := by
  apply (valid 0).pair (valid (branch a))
  · decide +kernel
  revert a
  decide +kernel

private theorem flat (s : State) :
    ∀ i j, (graph \ M s).Adj i j → tag s i = tag s j := by
  apply cover.flat (valid s)
  revert s
  decide +kernel

private theorem reach (s : State) (i : V) : (graph \ M s).Reachable (root s i) i := by
  have fall : ∀ t j, j = root t j ∨ ∃ k, slot j k ≠ mate t j ∧
      root t (slot j k) = root t j ∧ depth t (slot j k) < depth t j := by decide +kernel
  induction i using WellFounded.induction (measure (depth s)).wf with
  | _ i ih =>
    rcases fall s i with e|⟨k,off,eq,lt⟩
    · rw [← e]
    have d : (graph \ M s).Adj i (slot i k) := ⟨⟨k,rfl⟩,fun h => off h.1.symm⟩
    rw [← eq]
    exact (ih _ lt).trans d.symm.reachable

theorem component (s : State) (i j : V) :
    (graph \ M s).Reachable i j ↔ tag s i = tag s j := by
  refine ⟨agrees_off (flat s),fun eq => ?_⟩
  have e : root s i = root s j := by unfold root; rw [eq]
  exact (reach s i).symm.trans (e.symm ▸ reach s j)

theorem apart (s : State) : ¬(graph \ M s).Reachable 25 27 := by
  rw [component]
  revert s
  decide +kernel

theorem two (a : Side) : TwoCycles graph (M (branch a)) 25 27 := by
  refine ⟨apart _, fun v => ?_⟩
  rw [component,component]
  revert a v
  decide +kernel

theorem identical (i j : V) :
    (graph \ M 1).Reachable i j ↔ (graph \ M 2).Reachable i j := by
  rw [component,component]
  rfl

theorem contacts (a : Side) : Crossed graph (M 0) (M (branch a)) 25 27 := by
  refine ⟨⟨0,?_,?_⟩,⟨16,?_,?_⟩⟩ <;> rw [component] <;> revert a <;> decide +kernel

variable {K J : SimpleGraph V}

theorem only (p : Partner graph (M 0) K 25 27) : K = M 1 ∨ K = M 2 := by
  have all : ∀ u, either graph (M 0) 25 27 u ∨ (graph \ M 0).Reachable 9 u := by
    intro u
    unfold either
    simp only [component]
    revert u
    decide +kernel
  exact (paired 0).one_spare (paired 1) geometry all (by decide) (by decide)
    ((valid (branch 0)).chosen 9) ((valid (branch 1)).chosen 9) (by decide +kernel) p

/-- All 17 edges can individually be spared. The two phases differ
exactly on the eight-cycle, missing opposite requests on the circuit. -/
theorem circuits :
    Function.Injective loop ∧ Function.Injective spare ∧
    (∀ i, graph.Adj (loop i) (loop (i+1)) ∧ tag 0 (loop i) ≠ 0 ∧
      (mate 0 (loop i) = loop (i+1) ↔ i.val % 2 = 1) ∧
      (mate 1 (loop i) = loop (i+1) ↔ i = 2) ∧
      (mate 2 (loop i) = loop (i+1) ↔ i = 6)) ∧
    (∀ i, graph.Adj (spare i) (spare (i+1)) ∧ mate 0 (spare i) ≠ spare (i+1) ∧
      (mate 1 (spare i) = spare (i+1) ↔ i.val % 2 = 1) ∧
      (mate 2 (spare i) = spare (i+1) ↔ i.val % 2 = 0)) ∧
    (∀ i, (mate 1 i ≠ mate 2 i ↔ ∃ j, spare j = i)) := by
  unfold Function.Injective
  decide +kernel

theorem individual (i : Fin 17) :
    ∃ K, Partner graph (M 0) K 25 27 ∧ (graph \ K).Adj (loop i) (loop (i+1)) := by
  obtain ⟨e,_,_,l,r⟩ := circuits.2.2.1 i
  by_cases h : i = 2
  · exact ⟨_,paired 1,e,fun a => (by decide : (2 : Fin 17) ≠ 6) (h.symm.trans (r.mp a.1))⟩
  exact ⟨_,paired 0,e,fun a => h (l.mp a.1)⟩

theorem clash : PhaseClash graph (M 0) 25 27 11 30 34 35 := by
  refine ⟨by decide,by decide,by decide,by decide,individual 2,?_,?_⟩
  · obtain ⟨K,p,h⟩ := individual 6
    exact ⟨K,p,h.symm⟩
  rintro ⟨K,p,a,b⟩
  rcases only p with rfl|rfl
  · exact a.2 ((valid 1).chosen 11)
  exact b.2 ((valid 2).chosen 34)

theorem opening : Cap.Opening graph (M 0) 25 27 := by
  refine ⟨1,3,9,⟨(valid 0).chosen 1,.inl ⟨?_,?_⟩⟩,?_,?_⟩
  · rw [component]; decide +kernel
  · rw [component]; decide +kernel
  · refine ⟨⟨0,4,2,?_⟩,2,11,10,?_⟩ <;> decide +kernel
  unfold either
  rw [component,component]
  decide +kernel

theorem other_mark : Success graph (M 0) := opening.finish geometry (paired 0)

private theorem site (s : State) : Site graph (M s) 25 27 := by
  fin_cases s
  · exact ⟨_,paired 0⟩
  · exact ⟨_,(paired 0).symm⟩
  exact ⟨_,(paired 1).symm⟩

theorem incident_free (s : State) (u : Fin 8) (v : V) :
    ¬Site graph (M s) (spare u) v := by
  have w : ∀ t a, ¬(tag t 25 = tag t (spare a) ∧ tag t 27 = tag t (mate t (spare a)) ∨
      tag t 25 = tag t (mate t (spare a)) ∧ tag t 27 = tag t (spare a)) := by decide +kernel
  obtain ⟨H,p⟩ := site s
  rintro ⟨J,q⟩
  obtain ⟨e,h⟩ := p.link (apart s) q
  rw [← e.1] at h
  simp only [component] at h
  exact w s u h

def allowed (i j : V) :=
  s(i,j) = s(25,27) ∨ (region i ∧ region j) ∨ (∃ t, spare t = i) ∨ (∃ t, spare t = j)

def step (F H : SimpleGraph V) := ∃ i j, Partner graph F H i j ∧ allowed i j
def reached := Relation.ReflTransGen step (M 0)

private theorem pinned (s : State) (h : step (M s) K) : Partner graph (M s) K 25 27 := by
  obtain ⟨i,j,q,c⟩ := h
  obtain ⟨H,p⟩ := site s
  refine Confined.fixed (U := region) p (apart s) ?_ ⟨i,j,q,?_⟩
  · have all : ∀ t, (∀ a, tag t 25 ≠ tag t (loop a)) ∧
        (∀ a, tag t 25 ≠ tag t (spare a)) := by decide +kernel
    rintro v (⟨a,rfl⟩|⟨a,rfl⟩) <;> rw [component]
    · exact (all s).1 a
    exact (all s).2 a
  rcases c with eq|both|⟨t,rfl⟩|⟨t,rfl⟩
  · exact .inl eq
  · exact .inr both
  · exact (incident_free s t j ⟨_,q⟩).elim
  exact (incident_free s t i ⟨_,q.rev⟩).elim

private theorem next (s : State) (q : Partner graph (M s) K 25 27) :
    (∃ t, K = M t) ∧ Crossed graph (M s) K 25 27 := by
  have back (a : Side) (h : Partner graph (M (branch a)) K 25 27) :
      (∃ t, K = M t) ∧ Crossed graph (M (branch a)) K 25 27 := by
    rw [(two a).rigid geometry h (paired a).symm]
    exact ⟨⟨0,rfl⟩,(contacts a).symm⟩
  fin_cases s
  · rcases only q with rfl|rfl
    · exact ⟨⟨1,rfl⟩,contacts 0⟩
    exact ⟨⟨2,rfl⟩,contacts 1⟩
  · exact back 0 q
  exact back 1 q

/-- Exact closure even with arbitrary changes of direction, repetitions
and marks incident to the spare cycle. -/
theorem closure : reached K ↔ ∃ s, K = M s := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,rfl⟩
    | tail _ e ih =>
      obtain ⟨s,rfl⟩ := ih
      exact (next s (pinned s e)).1
  rintro ⟨s,rfl⟩
  have yes (a : Side) : reached (M (branch a)) :=
    .single ⟨_,_,paired a,.inl rfl⟩
  fin_cases s
  · exact Relation.ReflTransGen.refl
  · exact yes 0
  exact yes 1

theorem stuck (h : reached K) :
    ¬(graph \ K).Reachable 25 27 ∧
    ∀ J, step K J → Partner graph K J 25 27 ∧ Crossed graph K J 25 27 := by
  obtain ⟨s,rfl⟩ := closure.mp h
  exact ⟨apart s,fun _ e => ⟨pinned s e,(next s (pinned s e)).2⟩⟩

/-- No well-founded measure can guarantee a decreasing confined step
from every unfinished reachable state, even with the best choice of move. -/
theorem no_descent {α : Type*} {r : α → α → Prop} (wf : WellFounded r)
    (rank : SimpleGraph V → α) :
    ∃ K, reached K ∧ ¬(graph \ K).Reachable 25 27 ∧
      ∀ J, step K J → ¬r (rank J) (rank K) := by
  obtain ⟨a,⟨K,h,rfl⟩,minimal⟩ :=
    wf.has_min {a | ∃ K, reached K ∧ rank K = a} ⟨_,M 0,.refl,rfl⟩
  exact ⟨K,h,(stuck h).1,fun J e => minimal _ ⟨J,Relation.ReflTransGen.tail h e,rfl⟩⟩

end FourColor.Augment.Local.TwinCut.Switch
