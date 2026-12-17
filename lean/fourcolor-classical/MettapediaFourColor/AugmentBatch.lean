import MettapediaFourColor.AugmentPhase

/-!
# Changing a matching along a whole family of paths

Index the incoming edges, retaining their endpoints in the ambient graph.
Old partners stay inside the operated set. Thus the change is a disjoint
union of augmenting paths and possibly neutral alternating circuits.
Only one new free endpoint is needed to certify strict progress.
-/
namespace FourColor.Augment
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} {G M : SimpleGraph V} {q : V → F2}

structure Batch (G M : SimpleGraph V) (I : Type) where
  l : I → V
  r : I → V
  left : Function.Injective l
  right : Function.Injective r
  apart : ∀ i j, l i ≠ r j
  edge : ∀ i, G.Adj (l i) (r i)
  closed : ∀ i y, M.Adj (l i) y ∨ M.Adj (r i) y → ∃ j, l j = y ∨ r j = y
  first : ∃ i, Free M (l i) ∨ Free M (r i)

namespace Batch
variable {I : Type} (b : Batch G M I)

def active (x : V) := ∃ i, b.l i = x ∨ b.r i = x

def put (x y : V) := ∃ i, b.l i = x ∧ b.r i = y ∨ b.r i = x ∧ b.l i = y

theorem put_symm {x y : V} (h : b.put x y) : b.put y x := by
  obtain ⟨i,h⟩ := h
  exact ⟨i,h.elim (fun a => .inr a.symm) (fun a => .inl a.symm)⟩

theorem put_active {x y : V} (h : b.put x y) : b.active x := by
  obtain ⟨i,h⟩ := h
  exact ⟨i,h.imp And.left And.left⟩

theorem put_edge {x y : V} (h : b.put x y) : G.Adj x y := by
  obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact b.edge i
  exact (b.edge i).symm

theorem put_unique {x y z : V} (h : b.put x y) (k : b.put x z) : y = z := by
  obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h <;> obtain ⟨j,⟨e,rfl⟩|⟨e,rfl⟩⟩ := k
  · rw [b.left e]
  · exact (b.apart i j e.symm).elim
  · exact (b.apart j i e).elim
  rw [b.right e]

def result : SimpleGraph V where
  Adj x y := b.put x y ∨ M.Adj x y ∧ ¬b.active x ∧ ¬b.active y
  symm := ⟨fun _ _ h => h.imp (b.put_symm ·) fun k => ⟨k.1.symm,k.2.2,k.2.1⟩⟩
  loopless := ⟨fun _ h => h.elim (fun e => (b.put_edge e).ne rfl) (fun e => e.1.ne rfl)⟩

theorem occupied {x : V} (h : b.active x) : ¬Free b.result x := by
  intro f
  obtain ⟨i,rfl|rfl⟩ := h
  · exact f _ (.inl ⟨i,.inl ⟨rfl,rfl⟩⟩)
  exact f _ (.inl ⟨i,.inr ⟨rfl,rfl⟩⟩)

theorem propagate {x y : V} (a : b.active x) (h : M.Adj x y) : b.active y := by
  obtain ⟨i,rfl|rfl⟩ := a
  · exact b.closed i _ (.inl h)
  exact b.closed i _ (.inr h)

theorem free_iff (x : V) : Free b.result x ↔ Free M x ∧ ¬ b.active x := by
  constructor
  · intro f
    have d := fun a => b.occupied a f
    exact ⟨fun y e => f y (.inr ⟨e,d,fun h => d (b.propagate h e.symm)⟩),d⟩
  rintro ⟨f,n⟩ y (p|h)
  · exact n (b.put_active p)
  exact f y h.1

theorem move (s : State G M q) : Move G M b.result := by
  refine ⟨⟨fun _ _ h => h.elim (b.put_edge ·) (fun a => s.sub a.1),?_⟩,
    fun x f => ((b.free_iff x).mp f).1,?_⟩
  · rintro x y z (h|h) (k|k)
    · exact b.put_unique h k
    · exact (k.2.1 (b.put_active h)).elim
    · exact (h.2.1 (b.put_active k)).elim
    exact s.unique h.1 k.1
  obtain ⟨i,h|h⟩ := b.first
  · exact ⟨_,h,b.occupied ⟨i,.inl rfl⟩⟩
  exact ⟨_,h,b.occupied ⟨i,.inr rfl⟩⟩

/-- A vertex mask describes a simultaneous sign change. Surviving
edges must have constant mask, released pairs must end with unlike signs. -/
theorem repair (s : State G M q) (flip : V → F2)
    (cut : ∀ x y, G.Adj x y → ¬M.Adj x y → flip x ≠ flip y → b.put x y)
    (release : ∀ x y, b.active x → M.Adj x y →
      q x + flip x ≠ q y + flip y) :
    State G b.result (fun x => q x + flip x) := by
  refine ⟨(b.move s).sub,(b.move s).unique,?_⟩
  intro x y g h
  by_cases e : M.Adj x y
  · exact release x y (Classical.byContradiction fun n =>
      h (.inr ⟨e,n,fun a => n (b.propagate a e.symm)⟩)) e
  have same : flip x = flip y :=
    Classical.byContradiction fun k => h (.inl (cut x y g e k))
  simpa only [same,ne_eq,add_left_inj] using s.signs g e

variable [Fintype V]

theorem strict (s : State G M q) : rank b.result < rank M :=
  descent (b.move s).keep (b.move s).gain

theorem joint (s : State G M q) {r : V → F2} (t : State G b.result r) :
    Compatible G M b.result q ∧ rank b.result < rank M :=
  ⟨(exact_repair s (b.move s).toPairingChange).mpr ⟨r,t⟩,b.strict s⟩

end Batch
end
end FourColor.Augment
