import MettapediaFourColor.LocalPortShiftFront

/-!
# Exact boundary information for three nonzero shifts
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Shift
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} {p q : W → Ink} {x y i j : W}
  {a b c : Ink} {S T : W → Prop}

/-- Record the whole first region. The remaining two choices may vary
from component to component. -/
structure Fits (G : SimpleGraph W) (p q : W → Ink) (S : W → Prop) (a b : Ink) (y : W)
    : Prop where
  ok : Vertex.Proper G q
  first : ∀ i, S i → q i = p i + a
  other : ∀ i, ¬S i → q i = p i + b ∨ q i = p i + (a + b)
  last : q y = p y + b

theorem Fits.cross (f : Fits G p q S a b y) (m : Front G p S c i) :
    q i ≠ p i + (a + c) := by
  obtain ⟨_,j,h,e,d⟩ := m
  intro eq
  apply f.ok e
  rw [f.first _ h,eq,collide,← add_assoc,(ink_zero _ _).mpr rfl,zero_add]
  exact d

theorem Fits.follow (f : Fits G p q S a b y) (r : Forced G p S a b i) :
    q i = p i + (a + b) := by
  obtain ⟨j,h,path⟩ := r
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl =>
    have off := f.cross h
    rw [← add_assoc a a b,(ink_zero _ _).mpr rfl,zero_add] at off
    exact (f.other _ h.1).resolve_left off
  | tail _ e ih =>
    refine (f.other _ e.1.2.1).resolve_left fun eq => f.ok e.1.2.2 ?_
    rw [ih,eq,collide,shift_twice]
    exact e.2

theorem Fits.clear (f : Fits G p q S a b y) (nz : a ≠ 0) : Clear G p S a b y := by
  refine ⟨fun h => ?_,fun i h m => f.cross m (f.follow h)⟩
  have eq := add_left_cancel ((f.follow h).symm.trans f.last)
  exact nz (add_right_cancel (eq.trans (zero_add b).symm))

theorem exact_shore (d : Defect G x y p) (h : S x) (t : ¬S y) (nz : a ≠ 0) :
    (∃ q, Fits G p q S a b y) ↔ Clear G p S a b y := by
  constructor
  · rintro ⟨_,f⟩
    exact f.clear nz
  intro clear
  refine ⟨_,restore d h t clear,fun _ => inside,?_,outside t clear.1⟩
  intro i n
  by_cases r : Forced G p S a b i
  · exact .inr r.ink
  exact .inl (outside n r)

/-- A list colouring using every list obtained by striking out the
original colour. The list restriction is stronger than colourability. -/
def Away (G : SimpleGraph W) (p q : W → Ink) :=
  Vertex.Proper G q ∧ ∀ i, q i ≠ p i

theorem Fits.away (f : Fits G p q S a b y) (basis : Basis a b) : Away G p q := by
  refine ⟨f.ok,fun i => ?_⟩
  have k {c : Ink} (n : c ≠ 0) (e : q i = p i + c) : q i ≠ p i := by
    intro eq
    exact n (add_left_cancel (e.symm.trans (eq.trans (add_zero _).symm)))
  by_cases h : S i
  · exact k basis.left (f.first _ h)
  exact (f.other _ h).elim (k basis.right) (k basis.third)

def zone (p q : W → Ink) (a : Ink) (i : W) := q i = p i + a

theorem Away.pin (r : Away G p q) (e : G.Adj x y) (eq : p x = p y) :
    ∃ a b, Basis a b ∧ zone p q a x ∧ ¬zone p q a y ∧ Fits G p q (zone p q a) a b y := by
  let a := p x + q x
  let b := p y + q y
  have jump (i : W) : q i = p i + (p i + q i) := by
    rw [← add_assoc,(ink_zero _ _).mpr rfl,zero_add]
  have first : q x = p x + a := jump x
  have last : q y = p y + b := jump y
  have ny : ¬zone p q a y := fun h =>
    r.1 e (first.trans ((congrArg (· + a) eq).trans h.symm))
  have basis : Basis a b :=
    ⟨fun h => r.2 x ((ink_zero _ _).mp h).symm,fun h => r.2 y ((ink_zero _ _).mp h).symm,
      fun h => ny (last.trans (congrArg (p y + ·) h.symm))⟩
  refine ⟨a,b,basis,first,ny,r.1,fun _ h => h,?_,last⟩
  intro i h
  have z : p i + q i ≠ 0 := fun k => r.2 i ((ink_zero _ _).mp k).symm
  have ne : p i + q i ≠ a := fun k => h ((jump i).trans (congrArg (p i + ·) k))
  have one := (show ∀ u v w : Ink, u ≠ 0 → v ≠ 0 → u ≠ v → w ≠ 0 → w ≠ u →
    w = v ∨ w = u + v by decide +kernel) a b _ basis.left basis.right basis.diff z ne
  exact one.imp (fun k => (jump i).trans (congrArg (p i + ·) k))
    (fun k => (jump i).trans (congrArg (p i + ·) k))

theorem away_iff (d : Defect G x y p) (e : G.Adj x y) :
    (∃ q, Away G p q) ↔
      ∃ (a b : Ink) (S : W → Prop), Basis a b ∧ S x ∧ ¬S y ∧ Clear G p S a b y := by
  constructor
  · rintro ⟨q,r⟩
    obtain ⟨a,b,f,h,u,k⟩ := r.pin e d.1
    exact ⟨a,b,_,f,h,u,k.clear f.left⟩
  rintro ⟨a,b,S,f,h,t,k⟩
  obtain ⟨q,g⟩ := (exact_shore d h t f.left).mpr k
  exact ⟨q,g.away f⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Shift
