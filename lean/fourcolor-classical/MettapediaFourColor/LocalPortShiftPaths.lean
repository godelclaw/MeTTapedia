import MettapediaFourColor.LocalPortShiftExact

/-!
# Why every extension must cut a conflicting path
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Shift
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} {p q : W → Ink} {x y i j : W}
  {a b c : Ink} {S T : W → Prop}

/-- Two incompatible demands on one connected track. The path can have
length zero. Its support is the list of possible changes. -/
def Jam (G : SimpleGraph W) (p : W → Ink) (S : W → Prop) (a b : Ink) (y : W)
    (L : List W) : Prop :=
  ∃ i j, Front G p S (a + b) i ∧ (Front G p S b j ∨ j = y) ∧
    ∃ walk : (Track G p S a).Walk i j, L = walk.support

theorem jam_iff : (∃ L, Jam G p S a b y L) ↔ ¬Clear G p S a b y := by
  constructor
  · rintro ⟨_,i,j,f,h,w,_⟩ done
    have r : Forced G p S a b j := ⟨i,f,⟨w⟩⟩
    rcases h with m | rfl
    · exact done.2 j r m
    exact done.1 r
  intro bad
  by_cases lock : Forced G p S a b y
  · obtain ⟨i,f,⟨w⟩⟩ := lock
    exact ⟨_,i,y,f,.inr rfl,w,rfl⟩
  by_contra ok
  apply bad
  refine ⟨lock,?_⟩
  rintro j ⟨i,f,⟨w⟩⟩ m
  exact ok ⟨_,i,j,f,.inl m,w,rfl⟩

theorem track_out (w : (Track G p S a).Walk i j) (n : ¬S i) :
    ∀ k ∈ w.support, ¬S k := by
  induction w with
  | nil => simpa
  | cons e t ih =>
    rw [Walk.support_cons]
    intro k h
    rcases List.mem_cons.mp h with rfl|u
    · exact n
    exact ih e.1.2.1 k u

variable {L : List W}

theorem Jam.out (h : Jam G p S a b y L) : ∀ k ∈ L, ¬S k := by
  obtain ⟨i,j,f,_,w,rfl⟩ := h
  exact track_out w f.1

theorem Front.keep (f : Front G p S c i) (sub : ∀ k, S k → T k)
    (out : ¬T i) : Front G p T c i := by
  obtain ⟨_,j,h,e,d⟩ := f
  exact ⟨out,j,sub j h,e,d⟩

theorem bypass (w : (Track G p S a).Walk i j) (miss : ∀ k ∈ w.support, ¬T k) :
    (Track G p T a).Reachable i j := by
  induction w with
  | nil => exact .rfl
  | @cons i k j e t ih =>
    rw [Walk.support_cons] at miss
    have m := fun v h => miss v (List.mem_cons_of_mem _ h)
    have edge : (Track G p T a).Adj i k :=
      ⟨⟨miss _ (by simp),m _ t.start_mem_support,e.1.2.2⟩,e.2⟩
    exact edge.reachable.trans (ih m)

/-- This applies simultaneously to every path, regardless of which one
is chosen for the next step. -/
theorem Jam.hit (lock : Jam G p S a b y L) (sub : ∀ k, S k → T k)
    (ok : Clear G p T a b y) : ∃ k ∈ L, T k := by
  obtain ⟨i,j,f,h,w,rfl⟩ := lock
  by_contra! miss
  have r : Forced G p T a b j :=
    ⟨i,f.keep sub (miss _ w.start_mem_support),bypass w miss⟩
  rcases h with v | rfl
  · exact ok.2 j r (v.keep sub (miss _ w.end_mem_support))
  exact ok.1 r

end
end FourColor.Augment.Local.Port.Dual.Moment.Shift
