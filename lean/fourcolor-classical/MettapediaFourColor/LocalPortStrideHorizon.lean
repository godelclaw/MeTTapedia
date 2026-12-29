import MettapediaFourColor.LocalPortStrideTower

/-!
# Propagating the result of a fixed exchange through the collar

A channel consists of one position on every octagon of each kind.
The two positions are adjacent and have the specified difference.
Reaching one end therefore reaches every copy of both positions.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride.Tower
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

section

variable {n : ℕ}

abbrev atBack (i : Fin 8) : Mark := .inr (true,i)

def join (f : Mark → Ink) (d : Ink) (x y : Mark) :=
  inside x = false ∧ inside y = false ∧ edge x y ∧ f x + f y = d
instance (f d x y) : Decidable (join f d x y) := by unfold join; infer_instance

abbrev wire (n : ℕ) (f : Mark → Ink) (d : Ink) :=
  Vertex.chains (outside n) (f ∘ mark) d

variable {f : Mark → Ink} {d : Ink} {r : Point n}

theorem connect {x y : Point n} (e : join f d (mark x) (mark y))
    (l : level x ≤ level y + 1) (u : level y ≤ level x + 1) :
    (wire n f d).Reachable x y :=
  (show (wire n f d).Adj x y from ⟨⟨fun h => Bool.false_ne_true
    (e.1.symm.trans ((deleted x).mp h)),fun h => Bool.false_ne_true
    (e.2.1.symm.trans ((deleted y).mp h)),e.2.2.1,l,u⟩,e.2.2.2⟩).reachable

theorem channel {i j : Fin 8} (e : join f d (atRim i) (atBack j)) (k : Fin (n + 1)) :
    (wire n f d).Reachable (rim i) (row k i) ∧ (wire n f d).Reachable (rim i) (back k j) := by
  induction k using Fin.induction with
  | zero =>
    exact ⟨.refl _,connect e (by change 0 ≤ 1 + 1; decide) (by change 1 ≤ 0 + 1; decide)⟩
  | succ k ih =>
    have inner : (wire n f d).Reachable (row k.succ i) (back k.castSucc j) :=
      connect e (by simp [level]; omega) (by simp [level])
    have outer : (wire n f d).Reachable (row k.succ i) (back k.succ j) :=
      connect e (by simp [level]; omega) (by simp [level])
    have mid := ih.2.trans inner.symm
    exact ⟨mid,mid.trans outer⟩

theorem anchor {i j : Fin 8} {c : Fin 7} (e : join f d (atRim i) (atBack j))
    (a : join f d (atBack j) (.inl c)) (large : 5 ≤ c) :
    (wire n f d).Reachable (rim i) (cap c) := by
  have v : level (cap (n := n) c) = 2*n+2 := by simp [level,not_lt.mpr large]
  have u : level (back (Fin.last n) j) = 2*n+1 := rfl
  exact (channel e (Fin.last n)).2.trans (connect a (by rw [u,v]; omega) (by rw [u,v]))

theorem along {i j : Fin 8} (e : join f d (atRim i) (atRim j)) (k : Fin (n + 1)) :
    (wire n f d).Reachable (row k i) (row k j) :=
  connect e (by simp [level]) (by simp [level])

theorem control {g : Mark → Bool}
    (cut : ∀ x y, join f d x y → g x = g y)
    (marked : g (mark r) = true)
    (paths : ∀ y, g (mark y) = true → (wire n f d).Reachable r y) :
    Vertex.flip (outside n) (f ∘ mark) d r =
      (fun y => if g y then f y + d else f y) ∘ mark := by
  classical
  funext y
  have exactness : (wire n f d).Reachable r y ↔ g (mark y) = true := by
    refine ⟨fun t => ?_,paths _⟩
    rw [reachable_iff_reflTransGen] at t
    induction t with
    | refl => exact marked
    | tail _ a ih =>
      exact (cut _ _ ⟨Bool.eq_false_iff.mpr (mt (deleted _).mpr a.1.1),
        Bool.eq_false_iff.mpr (mt (deleted _).mpr a.1.2.1),a.1.2.2.1,a.2⟩).symm.trans ih
  simp only [Vertex.flip,Function.comp_apply]
  split
  · next hit => exact (ite_eq_left (exactness.mp hit)).symm
  next miss => exact (ite_eq_right (mt exactness.mpr miss)).symm

end

/-!
## An alternating track through each pair of octagons
-/
section

variable {n : ℕ}

abbrev tracks (n : ℕ) (s : Bool) := Vertex.chains (outside n) (field s) X

abbrev track (s : Bool) := join (shade s) X

theorem at_pole (s : Bool) (j : Fin 8) (c : Fin 7)
    (e : track s (atBack (j - 1)) (.inl c)) (large : 5 ≤ c) :
    (tracks n s).Reachable (rim j) (cap c) :=
  anchor (show join (shade s) X (atRim j) (atBack (j - 1)) from
    (show ∀ s j, track s (atRim j) (atBack (j - 1)) by decide +kernel) s j) e large

theorem post_arm (y : Point n) (e : Post (rim 1) [fstCol, sndCol] y) :
    (tracks n false).Reachable y (cap 5) := by
  have u : y = rim 1 ∨ y = rim 3 ∨ y = rim 5 := by
    rcases e with u|⟨i,hi,eq⟩
    · exact .inl u
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl
    · exact .inr (.inl eq)
    exact .inr (.inr eq)
  rcases u with rfl|rfl|rfl <;> exact at_pole _ _ _ (by decide +kernel) (by decide)

theorem side_arm (y : Point n) (e : Side (rim 0) (rim 6) [fstCol, sndCol] y) :
    (tracks n true).Reachable y (cap 5) := by
  have link : (tracks n true).Reachable (cap 6) (cap 5) :=
    connect (show track true (.inl 6) (.inl 5) by decide +kernel)
      (by change 2*n+2 ≤ 2*n+2+1; omega) (by change 2*n+2 ≤ 2*n+2+1; omega)
  rcases e with rfl|rfl|⟨i,hi,rfl⟩
  · exact (at_pole true 0 6 (by decide +kernel) (by decide)).trans link
  · exact (at_pole true 6 6 (by decide +kernel) (by decide)).trans link
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl
  · exact at_pole true 2 5 (by decide +kernel) (by decide)
  exact at_pole true 4 5 (by decide +kernel) (by decide)

theorem no_common (n : ℕ) (i : Point n) (d : Ink) (nz : d ≠ 0) :
    ¬ (Escapes (graph n) (cap 0) [fstCol, sndCol] (field false) d i ∧
       Escapes (graph n) (cap 0) [fstCol, sndCol] (field true) d i) := by
  refine opposed (fringe n) (stripe n false) (stripe n true) (proper n false)
    (proper n true) rfl rfl ?_ ?_ ?_ nz
  · exact fun y m => (post_arm _ (.inl rfl)).trans (post_arm y m).symm
  · exact fun y m => (side_arm _ (.inl rfl)).trans (side_arm y m).symm
  have test : ∀ x : Mark, bit X (shade false x) = bit X 0 →
      bit X (shade true x) = bit X 0 := by decide +kernel
  exact fun y => test (mark y)

end

/-!
## No fixed observation radius selects a successful single exchange

The coloured graph, including every vertex name, is the same up to
the final layer. A selector may name a root anywhere in the graph.
The theorem bounds the information used in choosing the root and
the difference, without bounding the component switched.
-/
section

variable {n : ℕ}

def wall : Bool → Mark → Bool
  | false,x => decide (x = atRim 2 ∨ x = atBack 1)
  | true,x => decide (x = atRim 1 ∨ x = atBack 0)

set_option maxHeartbeats 1300000 in
-- Check the two separators on one pair of octagons and both caps.
theorem sound : ∀ s x y, track s x y → wall s x = wall s y := by decide +kernel

theorem barrier {s} {x y : Point n} (e : (tracks n s).Reachable x y) :
    wall s (mark x) = wall s (mark y) := by
  rw [reachable_iff_reflTransGen] at e
  induction e with
  | refl => rfl
  | tail _ a ih =>
    exact ih.trans (sound _ _ _ ⟨Bool.eq_false_iff.mpr (mt (deleted _).mpr a.1.1),
      Bool.eq_false_iff.mpr (mt (deleted _).mpr a.1.2.1),a.1.2.2.1,a.2⟩)

abbrev Signal (n : ℕ) := Point n × Ink

def escapeAt (n : ℕ) (s : Bool) (x : Signal n) :=
  x.2 ≠ 0 ∧ Escapes (graph n) (cap 0) [fstCol,sndCol] (field s) x.2 x.1

def signal (n : ℕ) (s : Bool) : Signal n :=
  (if s then rim 1 else rim 0, X)

theorem succeeds (n : ℕ) (s : Bool) : escapeAt n s (signal n s) := by
  have nz : X ≠ 0 := by decide
  refine ⟨nz,(single (i := (signal n s).1) (fringe n) (stripe n s) (proper n s) nz).mpr ?_⟩
  refine ⟨rfl,?_⟩
  cases s
  · refine ⟨rim 0,rim 2,.inl rfl,.inr (.inr (.inr ⟨fstCol,.head _,.inr rfl⟩)),?_,.refl _,?_⟩
    · change bit X 0 = bit X X; decide
    intro e
    have := barrier (s := false) (x := rim (n := n) 0) e
    exact Bool.false_ne_true this
  · refine ⟨rim 1,rim 3,.inr (.inr (.inl rfl)),
      .inr (.inr (.inr ⟨fstCol,.head _,.inl rfl⟩)),rfl,.refl _,?_⟩
    intro e
    have := barrier (s := true) (x := rim (n := n) 1) e
    exact Bool.false_ne_true this.symm

theorem one_bit (n : ℕ) (s : Bool) : (tracks n s).Reachable (rim 0) (rim 2) ↔ s = true := by
  cases s
  · exact ⟨fun h => False.elim (Bool.false_ne_true (barrier h)),fun h => False.elim
      (Bool.false_ne_true h)⟩
  exact ⟨fun _ => rfl,fun _ => (side_arm _ (.inl rfl)).trans
    (side_arm _ (.inr (.inr ⟨fstCol,.head _,rfl⟩))).symm⟩

theorem height {x y : Point n} (p : (graph n).Walk x y) :
    level y ≤ level x + p.length := by
  induction p with
  | nil => simp
  | cons a t ih =>
    have := a.2.2
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- All input colours visible within the radius, starting at *any*
vertex of the rim or the hole. -/
def Visible (n radius : ℕ) (x : Point n) :=
  ∃ y, level y = 0 ∧ ∃ p : (graph n).Walk y x, p.length ≤ radius

theorem common_view {r : ℕ} (depth : r < 2 * n + 2) :
    ∀ x, Visible n r x → field false x = field true x := by
  rintro x ⟨y,e,p,lo⟩
  have := height p
  have far : level x < 2 * n + 2 := by omega
  rcases x with i|⟨j,b,t⟩
  · by_cases eq : i = 5
    · subst i
      exact False.elim (lt_irrefl _ (show 2 * n + 2 < 2 * n + 2 from far))
    simp [field,mark,shade,eq]
  cases b <;> rfl

/-- No function of the common local view can choose a successful
move in both fields. Both individually admit a successful move. -/
theorem horizon (r : ℕ) {n : ℕ} (depth : r < 2 * n + 2)
    (choose : (Point n → Ink) → Signal n)
    (locality : ∀ p q, (∀ x, Visible n r x → p x = q x) → choose p = choose q) :
    (∀ s, escapeAt n s (signal n s)) ∧ ∃ s, ¬escapeAt n s (choose (field s)) := by
  refine ⟨succeeds n,?_⟩
  by_contra! no
  obtain ⟨nz,one⟩ := no false
  have two := (no true).2
  rw [← locality _ _ (common_view depth)] at two
  exact no_common _ _ _ nz ⟨one,two⟩
end

end
end FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride.Tower
