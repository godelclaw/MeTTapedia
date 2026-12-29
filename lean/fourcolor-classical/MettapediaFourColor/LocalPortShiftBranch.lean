import MettapediaFourColor.LocalPortShiftPaths

/-!
# A complete branching law with strict growth of one region
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Shift
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} {p q : W → Ink} {x y i j : W}
  {a b c : Ink} {S T : W → Prop}

def includeAt (S : W → Prop) (i : W) (k : W) := S k ∨ k = i

def Extend (G : SimpleGraph W) (p : W → Ink) (S : W → Prop) (a b : Ink) (y : W) :=
  ∃ T : W → Prop, (∀ k, S k → T k) ∧ ¬T y ∧ Clear G p T a b y

theorem Extend.widen (e : Extend G p (includeAt S i) a b y) : Extend G p S a b y := by
  obtain ⟨U,u,r⟩ := e
  exact ⟨U,fun k h => u k (.inl h),r⟩

/-- For any conflicting path we can restrict the next move to this
path, including its endpoints. No assumptions about the path finder. -/
theorem Jam.split {L : List W} (lock : Jam G p S a b y L) :
    Extend G p S a b y ↔
      ∃ k ∈ L, k ≠ y ∧ Extend G p (includeAt S k) a b y := by
  constructor
  · rintro ⟨U,sub,ny,ok⟩
    obtain ⟨k,mem,u⟩ := lock.hit sub ok
    refine ⟨k,mem,fun h => ny (h ▸ u),U,?_,ny,ok⟩
    intro j h
    rcases h with sj|rfl
    · exact sub j sj
    exact u
  rintro ⟨_,_,_,e⟩
  exact e.widen

/-- A finite tree recording the conflicting path at each node and one
refutation per possible intervention. A one-vertex path at the second pin
has no children. -/
inductive Refute (G : SimpleGraph W) (p : W → Ink) (a b : Ink) (y : W) :
    (W → Prop) → Prop
  | path {S : W → Prop} {L : List W} (lock : Jam G p S a b y L)
      (branches : ∀ i ∈ L, i ≠ y → Refute G p a b y (includeAt S i)) :
      Refute G p a b y S

theorem Refute.sound (r : Refute G p a b y S) : ¬Extend G p S a b y := by
  induction r with
  | path lock _ ih =>
    rw [lock.split]
    rintro ⟨k,m,n,e⟩
    exact ih k m n e

section
variable [Fintype W]

def room (S : W → Prop) := (Finset.univ.filter fun k => ¬S k).card

theorem Jam.smaller {L : List W} (lock : Jam G p S a b y L) (m : i ∈ L) :
    room (includeAt S i) < room S := by
  apply Finset.card_lt_card
  constructor
  · intro j h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun s => (Finset.mem_filter.mp h).2 (.inl s)⟩
  intro h
  have v := h (Finset.mem_filter.mpr ⟨Finset.mem_univ i,lock.out _ m⟩)
  exact (Finset.mem_filter.mp v).2 (.inr rfl)

private theorem refute_bounded {S : W → Prop} (n : ℕ) (_bound : room S ≤ n)
    (out : ¬S y) (fail : ¬Extend G p S a b y) :
    Refute G p a b y S := by
  have bad : ¬Clear G p S a b y := fun c => fail ⟨S,fun _ => id,out,c⟩
  obtain ⟨L,lock⟩ := jam_iff.mpr bad
  refine .path lock ?_
  intro i m ne
  have h := lock.smaller m
  exact refute_bounded (S := includeAt S i) _ le_rfl
    (fun h => h.elim out (Ne.symm ne)) fun e => fail e.widen
termination_by n
decreasing_by exact lt_of_lt_of_le h _bound

end

variable [Finite W]

theorem refute_of_fail (out : ¬S y) (fail : ¬Extend G p S a b y) :
    Refute G p a b y S := by
  let := Fintype.ofFinite W
  exact refute_bounded _ le_rfl out fail

theorem refute_iff (out : ¬S y) :
    Refute G p a b y S ↔ ¬Extend G p S a b y :=
  ⟨Refute.sound,refute_of_fail out⟩

/-- A failed start must lose for every ordering of the three shifts. -/
theorem all_lost (d : Defect G x y p) (e : G.Adj x y) :
    (¬∃ q, Away G p q) ↔
      ∀ a b, Basis a b → Refute G p a b y (· = x) := by
  rw [away_iff d e]
  constructor
  · intro h a b ab
    apply refute_of_fail (S := (· = x)) (Ne.symm e.ne)
    rintro ⟨U,sub,off,ok⟩
    exact h ⟨a,b,U,ab,sub _ rfl,off,ok⟩
  rintro h ⟨a,b,U,ab,s,off,ok⟩
  exact (h a b ab).sound ⟨U,fun k eq => eq.symm ▸ s,off,ok⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Shift
