import MettapediaFourColor.LocalPhaseSquare

/-!
# A phase change without strict progress, followed by a finish

Each of the first three states has seven possible marks and two
spare phases. For each combination we give a cut, with one bit
per vertex. Every crossing edge must be taken by the new partner.
The successful fourth state needs only a path and one phase choice.
-/
namespace FourColor.Augment.Local.PhaseSquare
open SimpleGraph Slots Belt Cap Partner Mettapedia.GraphTheory.FourColor
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

abbrev Mark := Fin 7
def first (s : State) : Mark → V :=
  if row s = 0 then ![1,3,4,5,8,9,10] else ![0,3,6,9,12,17,28]
def last (s : State) : Mark → V :=
  if row s = 0 then ![6,11,12,7,19,21,34] else ![1,4,7,21,13,18,34]

private def walls : Fin 42 → ℕ :=
  ![0x1fde207e1f,0xe18207e1f,0x4000014ff,0x4000014ff,0xf89ff,
    0xf89ff,0x76000487135,0x76000487135,0x43e3007e7,0x1009e7e3007e7,
    0x104004d17b5,0x104004d17b5,0x1e8e020328647,0x1e8f1e6328647,0x410200725,
    0x410200725,0x1f98beb,0xff811e7f98beb,0xffffffe06fc5f,0x7ee1806fc5f,
    0x73f,0x73f,0x4102f9fff,0x4102f9fff,0x200002f818,
    0x200002f818,0x1009a7ff903e3,0xff89bfff903e3,0x410200725,0x410200725,
    0x1f98beb,0xeb800a5f98beb,0xffffffe06fc5f,0x147ff5a06fc5f,0x73f,
    0x73f,0x4102f9fff,0x4102f9fff,0x200002f818,0x200002f818,
    0x3ff903e3,0xff89bfff903e3]

private def position (s : Fin 3) : State := ⟨s.val,by omega⟩
private def side (s : Fin 3) (t : Mark) (a : Phase) (i : V) :=
  (walls ⟨14*s.val + 2*t.val + a.val, by omega⟩).testBit i.val

theorem marks_iff (s : State) (i j : V) :
    Site graph (M s) i j ↔ ∃ t, s(i,j) = s(first s t,last s t) := by
  rw [(paired s 0).sites geometry (apart s)]
  constructor
  · have all : ∀ b v, (tag b 9 = tag b v ∧ tag b 21 = tag b (mate b v) ∨
        tag b 9 = tag b (mate b v) ∧ tag b 21 = tag b v) →
        ∃ t, v = first b t ∧ mate b v = last b t ∨ v = last b t ∧ mate b v = first b t := by
      decide +kernel
    rintro ⟨e,h⟩
    rw [← e.1] at h ⊢
    simp only [component] at h
    obtain ⟨t,c⟩ := all s i h
    exact ⟨t,Sym2.eq_iff.mpr c⟩
  have ok : ∀ b t, Link graph (M b) 9 21 (first b t) (last b t) := by
    intro b t
    refine ⟨?_,?_⟩
    · have h : ∀ b t, mate b (first b t) = last b t := by decide +kernel
      exact h b t ▸ (valid b).chosen (first b t)
    simp only [component]
    revert b t
    decide +kernel
  rintro ⟨t,e⟩
  rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ok s t
  exact ⟨(ok s t).1.symm,(ok s t).2.symm⟩

private def takes (s : State) (t : Mark) (a : Phase) (i j : V) :=
  if tag s i = 2 then decide (mate (dest s a) i = j)
  else testBitAt slot (mate s) (first s t) (last s t) 18 i j true

private theorem forced (s : State) (t : Mark) (a : Phase) {i j : V}
    (e : graph.Adj i j) (ok : takes s t a i j) :
    ¬(recut graph (M s) (M (dest s a)) (first s t) (last s t)).Adj i j := by
  obtain ⟨K,q⟩ := (marks_iff s _ _).mpr ⟨t,rfl⟩
  obtain ⟨L,⟨r,eq⟩,_⟩ := retarget geometry (paired s a) (apart s) (show Site graph (M s)
    (first s t) (last s t) from ⟨K,q⟩)
  unfold takes at ok
  split at ok
  · rename_i free
    have away := mt (same_region (paired s a) (apart s) q i).mp ((unmarked s i).mpr free)
    have h : (M (dest s a)).Adj i j := by
      rw [← of_decide_eq_true ok]
      exact (valid _).chosen _
    rintro (d|d)
    · rcases d with ⟨u,n⟩|p
      · have mark := Sym2.eq_iff.mp (((paired s a).shared _ _).mp ⟨u,h⟩)
        exact ((unmarked s i).mpr free) (mark.elim (fun w => .inl (w.1.symm ▸ .refl _))
          (fun w => .inr (w.1.symm ▸ .refl _)))
      have ng : (graph \ M s).Adj i j := p.edge
      obtain ⟨B,b,yes⟩ := q.take_edge geometry ng (fun t => away (.inl t)) (fun t => away (.inr t))
      exact Bool.false_ne_true ((p.read geometry b).mp yes)
    exact d.1.2 h
  rw [← eq]
  exact fun d => d.2 ((testBitAt_sound (G := graph) (s := slot) (m := mate s)
    (fun _ t => ⟨t,rfl⟩) geometry r e ok).mpr rfl)

private theorem separate : ∀ s t a, side s t a (first (position s) t) ≠
    side s t a (last (position s) t) := by decide +kernel

private def GoodWall (s : Fin 3) := ∀ t a i k, side s t a i ≠ side s t a (slot i k) →
    takes (position s) t a i (slot i k) = true

private theorem walls_ok (s : Fin 3) : GoodWall s := by
  fin_cases s <;> unfold GoodWall <;> decide +kernel

private theorem rejects (s : Fin 3) (t : Mark) :
    ¬Escape graph (first (position s) t) (last (position s) t) (M (position s)) 1 := by
  let b := position s
  have site := (marks_iff b (first b t) (last b t)).mpr ⟨t,rfl⟩
  rw [retarget_iff geometry (paired b 0) (apart b) site]
  rintro ⟨J,p,h⟩
  obtain ⟨a,rfl⟩ := only b p
  apply separate s t a
  change side s t a (first b t) = side s t a (last b t)
  suffices ∀ v, (recut graph (M b) (M (dest b a)) (first b t) (last b t)).Reachable
      (first b t) v → side s t a (first b t) = side s t a v from this _ h
  intro v path
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl => rfl
  | @tail i j _ e ih =>
    have d : graph.Adj i j := by
      rcases e with (⟨f,_⟩|r)|w
      · exact (valid _).full.sub f
      · exact r.edge.1
      exact w.1.1
    obtain ⟨k,rfl⟩ := cover d
    exact ih.trans (Classical.byContradiction fun ne => forced b t a d (walls_ok s t a i k ne) e)

theorem no_direct (s : Fin 3) : ¬Success graph (M (position s)) := by
  rintro ⟨i,j,K,q,h⟩
  obtain ⟨t,e⟩ := (marks_iff (position s) i j).mp ⟨_,q⟩
  rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact rejects s t h
  exact rejects s t h.rev

private def exitGraph := recut graph (M 3) (M 1) 1 6

private def allowed (i j : V) :=
  decide (graph.Adj i j) &&
    (testBitAt slot (mate 3) 1 6 18 i j false ||
      decide (tag 3 i = 2 ∧ tag 3 j = 2 ∧ mate 1 i ≠ j))

private theorem exit_edge (i j : V) (w : allowed i j) : exitGraph.Adj i j := by
  simp only [allowed,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at w
  have site : Site graph (M 3) 1 6 := (marks_iff 3 _ _).mpr ⟨0,rfl⟩
  obtain ⟨K,q⟩ := site
  rcases w with ⟨e,h|⟨a,b,c⟩⟩
  · apply Or.inl
    rw [safe_iff geometry q]
    intro L r
    have read := testBitAt_sound (G := graph) (s := slot) (m := mate 3)
      (fun _ t => ⟨t,rfl⟩) geometry r e h
    exact ⟨e,fun f => Bool.false_ne_true (read.mp f)⟩
  have far (v : V) (f : tag 3 v = 2) : ¬either graph (M 3) 1 6 v :=
    mt (same_region (paired 3 0) (apart 3) q v).mp ((unmarked 3 v).mpr f)
  exact Or.inr ⟨⟨e,fun h => c h.1⟩,far i a,far j b⟩

private def route : V → List V → Bool
  | i,[] => i == 6
  | i,j::rest => allowed i j && route j rest

private theorem walk {i : V} (steps : List V) (w : route i steps) : exitGraph.Reachable i 6 := by
  induction steps generalizing i with
  | nil =>
    have eq : i = 6 := by simpa [route] using w
    exact eq ▸ .refl _
  | cons j rest ih =>
    simp only [route,Bool.and_eq_true] at w
    exact (exit_edge i j w.1).reachable.trans (ih w.2)

/-- The path uses the 0 phase on the original spare cycle.
It is forced elsewhere, including the stretch through 23--24. -/
theorem detour : (recut graph (M 3) (M 1) 1 6).Reachable 1 6 :=
  walk [0,2,4,12,34,10,9,21,28,27,25,26,29,20,23,24,22,40,18,16,19,8,5,7,6]
    (by decide +kernel)

theorem disjoint : DisjointEdits (M 0) (M 3) (M 2) (M 1) := by
  have check : ∀ i, mate 0 i = mate 3 i ∨ mate 2 i = mate 1 i := by decide +kernel
  intro i
  rcases check i with h|h
  · exact .inl ⟨_,(valid 0).chosen i,h.symm ▸ (valid 3).chosen i⟩
  exact .inr ⟨_,(valid 2).chosen i,h.symm ▸ (valid 1).chosen i⟩

theorem finish : Escape graph 1 6 (M 3) 1 := by
  have site : Site graph (M 3) 1 6 := (marks_iff 3 _ _).mpr ⟨0,rfl⟩
  exact (retarget_iff geometry (paired 3 0) (apart 3) site).mpr ⟨_,paired 3 0,detour⟩

theorem square : Partner graph (M 3) (M 1) 9 21 ∧ Pinned graph 9 21 (M 0) (M 3) ∧
    Success graph (M 3) :=
  Partner.square_finish geometry (paired 0 1) (paired 3 1) (paired 0 0)
    disjoint (apart 3) ((marks_iff 3 1 6).mpr ⟨0,rfl⟩) detour

theorem opposite : Success graph (M 3) := square.2.2

/-- Even the full component partition, all legal marks and the two
old requests can persist while one-exchange success changes. -/
theorem invisible :
    (∀ i j, (graph \ M 0).Reachable i j ↔ (graph \ M 3).Reachable i j) ∧
    (∀ i j, Site graph (M 0) i j ↔ Site graph (M 3) i j) ∧
    PhaseClash graph (M 0) 9 21 25 27 32 46 ∧ PhaseClash graph (M 3) 9 21 25 27 32 46 ∧
    ¬Success graph (M 0) ∧ Success graph (M 3) := by
  refine ⟨?_,?_,persistent 0 rfl,persistent 3 rfl,no_direct 0,opposite⟩
  · intro i j
    rw [component,component]
    rfl
  intro i j
  rw [marks_iff,marks_iff]
  rfl

/-- If the first change is at 9--21, exactly three exchanges suffice.
The lower bound allows any second mark. Both first choices work. -/
theorem three {K : SimpleGraph V} (p : Partner graph (M 0) K 9 21) :
    ¬Success graph K ∧ Partner graph K (M 3) 9 21 ∧ Success graph (M 3) := by
  obtain ⟨a,rfl⟩ := only 0 p
  fin_cases a
  · exact ⟨no_direct 1,paired 1 1,opposite⟩
  exact ⟨no_direct 2,paired 2 1,opposite⟩

/-- Observations at 9--21. Retain all legal sites, all partners at
the old site, the full vertex partition and the actual mates on the
requesting loop and on its conflicting cycle. -/
def SameView (F J : SimpleGraph V) :=
  (∀ i j, (graph \ F).Reachable i j ↔ (graph \ J).Reachable i j) ∧
  (∀ i j, Site graph F i j ↔ Site graph J i j) ∧
  (∀ K, Partner graph F K 9 21 ↔ Partner graph J K 9 21) ∧
  ∀ i j, ((∃ t, loop t = i) ∨ ∃ t, ring 0 t = i) → (F.Adj i j ↔ J.Adj i j)

theorem same_view : SameView (M 0) (M 3) := by
  refine ⟨invisible.1,invisible.2.1,fun K => ⟨?_,?_⟩,?_⟩
  · intro p
    obtain ⟨a,rfl⟩ := only 0 p
    exact paired 3 a
  · intro p
    obtain ⟨a,rfl⟩ := only 3 p
    exact paired 0 a
  intro i j h
  have eq : mate 0 i = mate 3 i := by
    rcases h with ⟨t,rfl⟩|⟨t,rfl⟩
    · exact (requests.2 t).2.2.2.1
    exact (show ∀ u, mate 0 (ring 0 u) = mate 3 (ring 0 u) by decide +kernel) t
  constructor
  · intro e
    rw [← e.1,eq]
    exact (valid 3).chosen _
  intro e
  rw [← e.1,← eq]
  exact (valid 0).chosen _

/-- A strategy that insists on descent at the original mark whenever
there is no direct finish cannot rank by these observations. The rank
may have any codomain and any well-founded strict decrease relation. -/
theorem no_view_descent {α : Type*} {r : α → α → Prop} (wf : WellFounded r)
    (rank : SimpleGraph V → α) (reads : ∀ F J, SameView F J → rank F = rank J) :
    ∃ F, Pinned graph 9 21 (M 0) F ∧ ¬Success graph F ∧
      ∀ K, Partner graph F K 9 21 → ¬r (rank K) (rank F) := by
  by_cases drop : ∃ K, Partner graph (M 0) K 9 21 ∧ r (rank K) (rank (M 0))
  · obtain ⟨K,p,h⟩ := drop
    refine ⟨K,.single p,(three p).1,fun J q => ?_⟩
    have eq : rank J = rank (M 0) := by
      obtain ⟨a,rfl⟩ := only 0 p
      obtain ⟨b,rfl⟩ := only (dest 0 a) q
      fin_cases a <;> fin_cases b
      · rfl
      · exact (reads _ _ same_view).symm
      · rfl
      exact (reads _ _ same_view).symm
    rw [eq]
    exact wf.asymmetric _ _ h
  exact ⟨M 0,.refl,no_direct 0,fun K q h => drop ⟨K,q,h⟩⟩

theorem colour : TaitColorable graph := opposite.colour geometry

theorem gain {q : V → F2} {U : Finset V} (h : Narrow graph q U) :
    ∃ t, Better graph q t := gain_of_tait geometry h colour

end FourColor.Augment.Local.PhaseSquare
