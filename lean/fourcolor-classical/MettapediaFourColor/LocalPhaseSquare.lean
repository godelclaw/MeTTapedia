import MettapediaFourColor.LocalPhaseSquareMap
import MettapediaFourColor.LocalPhaseTransfer

/-!
# Two disjoint eight-cycles at a fixed mark

The four fields form a square. From either 0 or 3 the partners at
9--21 are exactly 1 and 2, which differ on the first spare cycle.
From 1 or 2 the choices are 0 and 3, differing on the second one.
The same thirteen requests still clash at the opposite corner.
-/
namespace FourColor.Augment.Local.PhaseSquare
open SimpleGraph Slots Belt Cap Mettapedia.GraphTheory.FourColor
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

abbrev State := Fin 4
abbrev Phase := Fin 2
def row (s : State) : Phase := if s = 0 ∨ s = 3 then 0 else 1
def dest (s : State) (a : Phase) : State :=
  if row s = 0 then (if a = 0 then 1 else 2) else (if a = 0 then 0 else 3)
def ring (r : Phase) : Fin 8 → V :=
  if r = 0 then ![25,27,33,36,48,46,32,30] else ![23,24,51,42,41,49,50,44]
def loop : Fin 13 → V := ![21,20,29,43,45,47,46,32,31,26,25,27,28]

private def codes : State → ℕ :=
  ![0x19549588456142a201942a0689,0xa4814222a28698115661885960,
    0xa6a14221a89614115661885960,0x4156a9884561416201942a0689]
private def classes : Phase → ℕ := ![0x566555565a6599555555405000,0xa9566855455556850454401044]
private def heightsAt : State → ℕ :=
  ![0x8c52450d707c10f31d8328842605c10b403110012b9a64ac83504013a04320883,
    0x108672988118c84425485092629c411106100c011156663163684013b4e4715c6,
    0x1086d2988118c84739ac2086742c411254100c0111586598a3384013a8e441526,
    0x62d4448d032250a31da328842384a10980d138017ad9083883784018c44320883]

def mate (s : State) := select (codes s)
def M (s : State) := matching (mate s)
def tag (s : State) (i : V) := (classes (row s) >>> (2*i.val)) % 4
private def depth (s : State) (i : V) := (heightsAt s >>> (5*i.val)) % 32
private def seed (s : State) := ring (row s) 0
private def root (s : State) (i : V) : V :=
  if tag s i = 0 then 9 else if tag s i = 1 then 21 else seed s

theorem valid (s : State) : Slots.Valid graph (mate s) := by
  revert s
  unfold Slots.Valid graph
  decide +kernel

theorem paired (s : State) (a : Phase) : Partner graph (M s) (M (dest s a)) 9 21 := by
  have atEdge : ∀ t, mate t 9 = 21 := by decide +kernel
  have agree : ∀ t b i, mate t i = mate (dest t b) i ↔ i = 9 ∨ i = 21 := by decide +kernel
  exact (valid s).pair (valid (dest s a)) (atEdge s) (agree s a)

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

theorem apart (s : State) : ¬(graph \ M s).Reachable 9 21 := by
  rw [component]
  revert s
  decide +kernel

theorem unmarked (s : State) (i : V) : ¬either graph (M s) 9 21 i ↔ tag s i = 2 := by
  unfold either
  rw [component,component]
  revert s i
  decide +kernel

theorem only (s : State) {K : SimpleGraph V} (p : Partner graph (M s) K 9 21) :
    ∃ a, K = M (dest s a) := by
  have all : ∀ t v, either graph (M t) 9 21 v ∨ (graph \ M t).Reachable (seed t) v := by
    intro t v
    unfold either
    simp only [component]
    revert t v
    decide +kernel
  have n : ∀ t, seed t ≠ 9 ∧ seed t ≠ 21 ∧
      mate (dest t 0) (seed t) ≠ mate (dest t 1) (seed t) := by decide +kernel
  rcases (paired s 0).one_spare (paired s 1) geometry (all s) (n s).1 (n s).2.1
      ((valid _).chosen _) ((valid _).chosen _) (n s).2.2 p with h|h
  · exact ⟨0,h⟩
  exact ⟨1,h⟩

theorem spare_cycles :
    (∀ i j, ring 0 i ≠ ring 1 j) ∧ (∀ r, Function.Injective (ring r)) ∧
    (∀ s i, graph.Adj (ring (row s) i) (ring (row s) (i+1)) ∧
      mate s (ring (row s) i) ≠ ring (row s) (i+1) ∧
      (mate (dest s 0) (ring (row s) i) = ring (row s) (i+1) ↔ i.val % 2 = 1) ∧
      (mate (dest s 1) (ring (row s) i) = ring (row s) (i+1) ↔ i.val % 2 = 0)) ∧
    ∀ s v, (tag s v = 2 ↔ ∃ i, ring (row s) i = v) ∧
      (mate (dest s 0) v ≠ mate (dest s 1) v ↔ tag s v = 2) := by
  unfold Function.Injective
  decide +kernel

theorem requests : Function.Injective loop ∧
    ∀ i, graph.Adj (loop i) (loop (i+1)) ∧ tag 0 (loop i) ≠ 0 ∧
      (mate 0 (loop i) = loop (i+1) ↔ i.val % 2 = 1) ∧
      mate 0 (loop i) = mate 3 (loop i) ∧
      (mate 1 (loop i) = loop (i+1) ↔ i = 6) ∧
      (mate 2 (loop i) = loop (i+1) ↔ i = 10) := by
  unfold Function.Injective
  decide +kernel

theorem persistent (s : State) (r : row s = 0) : PhaseClash graph (M s) 9 21 25 27 32 46 := by
  have h : dest s 0 = 1 ∧ dest s 1 = 2 := by simp [dest,r]
  have p := paired s 0
  have q := paired s 1
  rw [h.1] at p
  rw [h.2] at q
  refine ⟨by decide,by decide,by decide,by decide,⟨_,p,by decide +kernel,?_⟩,
    ⟨_,q,by decide +kernel,?_⟩,?_⟩
  · exact fun f => (by decide +kernel : mate 1 25 ≠ 27) f.1
  · exact fun f => (by decide +kernel : mate 2 32 ≠ 46) f.1
  rintro ⟨K,k,u,v⟩
  obtain ⟨a,rfl⟩ := only s k
  rcases (show ∀ z : Phase, z = 0 ∨ z = 1 by decide) a with rfl|rfl
  · rw [show dest s 0 = 1 from h.1] at v
    exact v.2 ((valid 1).chosen 32)
  rw [show dest s 1 = 2 from h.2] at u
  exact u.2 ((valid 2).chosen 25)

theorem no_pinned_finish {K : SimpleGraph V} (w : Pinned graph 9 21 (M 0) K) :
    ¬(graph \ K).Reachable 9 21 := by
  have closed : ∃ s, K = M s := by
    apply w.closed (C := fun H => ∃ s, H = M s) _ ⟨0,rfl⟩
    rintro _ _ ⟨s,rfl⟩ p
    obtain ⟨a,rfl⟩ := only s p
    exact ⟨_,rfl⟩
  obtain ⟨s,rfl⟩ := closed
  exact apart s

end FourColor.Augment.Local.PhaseSquare
