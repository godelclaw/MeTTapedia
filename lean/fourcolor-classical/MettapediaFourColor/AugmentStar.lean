import MettapediaFourColor.AugmentMatching

/-!
# Opening a star in a subdivided cubic remainder

When the three matching edges at the neighbours of a free centre
have equal signs at their two ends, the centre and those neighbours
can change sides together. The old matching edges at its neighbours
disappear and the other halves of the strands take their place.
A single newly exposed adjacent pair then suffices for strict descent.
-/
namespace FourColor.Augment
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} {G M : SimpleGraph V} {q : V → F2}

theorem adjacent (s : State G M q) {u v : V} (u0 : Free M u) (v0 : Free M v)
    (e : G.Adj u v) : ∃ N, Move G M N ∧ State G N q := by
  let b : Batch G M Unit :=
    ⟨fun _ => u,fun _ => v,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => e.ne,fun _ => e,
      fun _ y h => (h.elim (u0 y) (v0 y)).elim,⟨(),.inl u0⟩⟩
  refine ⟨_,b.move s,?_⟩
  have act : ∀ x, b.active x → Free M x := by
    rintro x ⟨i,rfl|rfl⟩
    · exact u0
    exact v0
  simpa only [add_zero] using b.repair s (fun _ => 0)
    (fun _ _ _ _ h => (h rfl).elim) (fun x y h e' => (act x h y e').elim)

/-- The hypotheses only concern incidence. The hub is free, the mids
are its neighbours, the tips are their other free neighbours and the
mates are their old partners. A mate has an exit outside the tips. -/
structure Star (G M : SimpleGraph V) (c : V) (I : Type) where
  mid : I → V
  tip : I → V
  mate : I → V
  hub : Free M c
  mid_inj : Function.Injective mid
  tip_inj : Function.Injective tip
  atHub : ∀ x, G.Adj c x ↔ ∃ i, mid i = x
  atMid : ∀ i x, G.Adj (mid i) x ↔ x = c ∨ x = tip i ∨ x = mate i
  tip_free : ∀ i, Free M (tip i)
  outside : ∀ i, tip i ≠ c
  old : ∀ i, M.Adj (mid i) (mate i)
  disjoint : ∀ i j, mate i ≠ mid j
  exit : ∃ i z, G.Adj (mate i) z ∧ Free M z ∧ ∀ j, z ≠ tip j

namespace Star
variable {c : V} {I : Type} (b : Star G M c I)

def moveTo (x y : V) := ∃ i, b.mid i = x ∧ b.tip i = y ∨ b.tip i = x ∧ b.mid i = y

def shifted : SimpleGraph V where
  Adj x y := b.moveTo x y ∨ (M.Adj x y ∧ (∀ i, b.mid i ≠ x) ∧ (∀ i, b.mid i ≠ y))
  symm := ⟨by
    rintro x y (⟨i,h⟩|⟨m,h,k⟩)
    · exact .inl ⟨i,h.elim (fun a => .inr a.symm) (fun a => .inl a.symm)⟩
    exact .inr ⟨m.symm,k,h⟩⟩
  loopless := ⟨by
    rintro x (⟨i,⟨e,h⟩|⟨h,e⟩⟩|⟨m,_⟩)
    · exact b.tip_free i _ (e.trans h.symm ▸ b.old i)
    · exact b.tip_free i _ (e.trans h.symm ▸ b.old i)
    exact m.ne rfl⟩

theorem diff (i j : I) : b.mid i ≠ b.tip j := fun e => b.tip_free j _ (e ▸ b.old i)
theorem tip_mate (i j : I) : b.mate i ≠ b.tip j := fun e => b.tip_free j _ (e ▸ (b.old i).symm)

theorem atNew (i : I) (y : V) : b.shifted.Adj (b.mid i) y ↔ b.tip i = y := by
  constructor
  · rintro (⟨j,⟨e,rfl⟩|⟨e,rfl⟩⟩|⟨_,h,_⟩)
    · rw [b.mid_inj e]
    · exact (b.diff i j e.symm).elim
    exact (h i rfl).elim
  exact fun e => .inl ⟨i,.inl ⟨rfl,e⟩⟩

theorem atTip (i : I) (y : V) : b.shifted.Adj (b.tip i) y ↔ b.mid i = y := by
  constructor
  · rintro (⟨j,⟨e,rfl⟩|⟨e,rfl⟩⟩|⟨m,_⟩)
    · exact (b.diff j i e).elim
    · rw [b.tip_inj e]
    exact (b.tip_free i _ m).elim
  exact fun e => .inl ⟨i,.inr ⟨rfl,e⟩⟩

def paint (q : V → F2) (x : V) : F2 :=
  if x = c ∨ ∃ i, b.mid i = x then q x + 1 else q x

theorem state (s : State G M q) (blocked : ∀ i, q (b.mid i) = q (b.mate i)) :
    State G b.shifted (b.paint q) := by
  constructor
  · rintro x y (⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨h,_⟩)
    · exact (b.atMid i _).mpr (.inr (.inl rfl))
    · exact ((b.atMid i _).mpr (.inr (.inl rfl))).symm
    exact s.sub h
  · intro x y z h k
    by_cases m : ∃ i, b.mid i = x
    · obtain ⟨i,rfl⟩ := m
      exact ((b.atNew i _).mp h).symm.trans ((b.atNew i _).mp k)
    by_cases t : ∃ i, b.tip i = x
    · obtain ⟨i,rfl⟩ := t
      exact ((b.atTip i _).mp h).symm.trans ((b.atTip i _).mp k)
    have oldEdge : ∀ y, b.shifted.Adj x y → M.Adj x y := by
      rintro y (⟨i,h'|h'⟩|h')
      · exact (m ⟨i,h'.1⟩).elim
      · exact (t ⟨i,h'.1⟩).elim
      exact h'.1
    exact s.unique (oldEdge _ h) (oldEdge _ k)
  · have near (i : I) (y : V) (g : G.Adj (b.mid i) y) (n : ¬b.shifted.Adj (b.mid i) y) :
        b.paint q (b.mid i) ≠ b.paint q y := by
      rcases (b.atMid i _).mp g with rfl|rfl|rfl
      · have d := s.signs g (fun m => b.hub _ m.symm)
        simpa [paint] using d
      · exact (n ((b.atNew i _).mpr rfl)).elim
      have h : b.mate i ≠ c := fun e => b.hub _ (e ▸ (b.old i).symm)
      simp [paint,h,fun j => (b.disjoint i j).symm,blocked]
    intro x y g n
    by_cases a : ∃ i, b.mid i = x
    · obtain ⟨i,rfl⟩ := a
      exact near i y g n
    by_cases d : ∃ i, b.mid i = y
    · obtain ⟨i,rfl⟩ := d
      exact (near i x g.symm (fun e => n e.symm)).symm
    have xc : x ≠ c := fun e => d ((b.atHub _).mp (e ▸ g))
    have yc : y ≠ c := fun e => a ((b.atHub _).mp (e ▸ g.symm))
    have h := s.signs g fun e => n (.inr ⟨e,not_exists.mp a,not_exists.mp d⟩)
    simpa [paint,xc,yc,a,d] using h

theorem fresh (s : State G M q) : ∃ u v, Free b.shifted u ∧ Free b.shifted v ∧ G.Adj u v := by
  obtain ⟨i,z,e,z0,out⟩ := b.exit
  refine ⟨_,_,?_,?_,e⟩
  · rintro w (⟨j,h|h⟩|⟨m,_,n⟩)
    · exact b.disjoint i j h.1.symm
    · exact b.tip_mate i j h.1.symm
    exact n i (s.unique (b.old i).symm m)
  rintro w (⟨j,h|h⟩|⟨m,_⟩)
  · exact z0 _ (h.1 ▸ b.old j)
  · exact out j h.1.symm
  exact z0 _ m

variable [Fintype V]

/-- Every exposed old partner replaces a distinct previously free tip. -/
theorem rank_le (s : State G M q) : rank b.shifted ≤ rank M := by
  let f := fun x => if h : ∃ i, b.mate i = x then b.tip h.choose else x
  have fixed (x) (no : ¬∃ i, b.mate i = x) : f x = x := by simp [f,no]
  have moved (x) (yes : ∃ i, b.mate i = x) : f x = b.tip yes.choose := by simp [f,yes]
  have busy (i) : ¬Free b.shifted (b.tip i) := fun h => h _ ((b.atTip i _).mpr rfl)
  unfold rank
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    have h := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    by_cases a : ∃ i, b.mate i = x
    · rw [moved _ a]
      exact b.tip_free _
    rw [fixed _ a]
    intro y e
    apply h y
    refine .inr ⟨e,?_,?_⟩
    · rintro i rfl
      exact h _ ((b.atNew i _).mpr rfl)
    rintro i rfl
    exact a ⟨i,s.unique (b.old i) e.symm⟩
  intro x hx y hy eq
  have u := (Finset.mem_filter.mp hx).2
  have v := (Finset.mem_filter.mp hy).2
  by_cases a : ∃ i, b.mate i = x
  · rw [moved _ a] at eq
    by_cases d : ∃ j, b.mate j = y
    · rw [moved _ d] at eq
      exact a.choose_spec.symm.trans ((congrArg b.mate (b.tip_inj eq)).trans d.choose_spec)
    rw [fixed _ d] at eq
    exact (busy _ (eq.symm ▸ v)).elim
  rw [fixed _ a] at eq
  by_cases d : ∃ j, b.mate j = y
  · rw [moved _ d] at eq
    exact (busy _ (eq ▸ u)).elim
  exact eq.trans (fixed _ d)

include b in
theorem reduce (s : State G M q)
    (blocked : ∀ i, q (b.mid i) = q (b.mate i)) :
    ∃ N r, State G N r ∧ rank N < rank M := by
  obtain ⟨u,v,h,k,e⟩ := b.fresh s
  obtain ⟨N,m,t⟩ := adjacent (b.state s blocked) h k e
  exact ⟨N,_,t,(descent m.keep m.gain).trans_le (b.rank_le s)⟩

end Star
end
end FourColor.Augment
