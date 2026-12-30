import MettapediaFourColor.LocalPortWeaveThread

/-!
# Exact repair without exceptions and a packing bound with exceptions
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Weave
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor Push
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {A : W → Ink → Prop}
  {i j k : W} {S T : Finset W} {n : ℕ}

/-- A successful assignment with at most n exceptions to the two proposals. -/
def Within (H : SimpleGraph W) (p q : W → Ink) (A : W → Ink → Prop) (n : ℕ) :=
  ∃ r : W → Ink, Vertex.Proper H r ∧ (∀ i, A i (r i)) ∧
    ∃ B : Finset W, B.card ≤ n ∧ ∀ i, Outside p q i (r i) → i ∈ B

/-- All sites forced to use the second proposal. -/
def Take (H : SimpleGraph W) (p q : W → Ink) (A : W → Ink → Prop) (j : W) :=
  ∃ i, ¬A i (p i) ∧ From H p q i j

def least (H : SimpleGraph W) (p q : W → Ink) (A : W → Ink → Prop) (j : W) :=
  if Take H p q A j then q j else p j

theorem Take.next (h : Take H p q A i) (e : H.Adj i j)
    (eq : q i = p j) : Take H p q A j := by
  obtain ⟨k,u,v⟩ := h
  exact ⟨k,u,v.tail ⟨e,eq⟩⟩

theorem Take.mandatory (h : Take H p q A i) (ok : Vertex.Proper H r)
    (allow : ∀ i, A i (r i)) (m : Mix p q r) : r i = q i := by
  obtain ⟨k,u,v⟩ := h
  have b := (m k).resolve_left (fun e => u (e ▸ allow k))
  exact Push.forced ok m b v

theorem least_proper (a : Vertex.Proper H p) (b : Vertex.Proper H q) :
    Vertex.Proper H (least H p q A) := by
  intro i j e
  unfold least
  split_ifs with x y y
  · exact b e
  · exact fun t => y (x.next e t)
  · exact fun t => x (y.next e.symm t.symm)
  exact a e

theorem least_ok (no : ∀ S, ¬Blocked H p q A S) (i : W) :
    A i (least H p q A i) := by
  unfold least
  split
  · next h =>
      obtain ⟨k,e,f⟩ := h
      obtain ⟨S,g⟩ := thread_of_path f
      exact by_contra fun m => no S ⟨k,i,e,m,g⟩
  next h => exact by_contra fun m => h ⟨i,m,.refl⟩

theorem least_mix : Mix p q (least H p q A) := by
  intro i
  unfold least
  split <;> simp

theorem zero_iff (a : Vertex.Proper H p) (b : Vertex.Proper H q) :
    Within H p q A 0 ↔ ∀ S, ¬Blocked H p q A S := by
  constructor
  · rintro ⟨r,h,u,B,size,mem⟩ S block
    obtain ⟨i,_,x⟩ := block.witness h u
    exact (Nat.not_lt.mpr size) (Finset.card_pos.mpr ⟨_,mem i x⟩)
  intro no
  refine ⟨_,least_proper a b,least_ok no,∅,le_rfl,?_⟩
  intro i x
  exact (Or.elim (least_mix (H := H) (p := p) (q := q) (A := A) i) x.1 x.2).elim

/-- Disjoint conflict paths count distinct necessary exceptions. -/
theorem packing {I : Type} [Fintype I] (R : I → Finset W)
    (b : ∀ i, Blocked H p q A (R i))
    (d : Pairwise fun i j => Disjoint (R i) (R j))
    (h : Within H p q A n) : Fintype.card I ≤ n := by
  obtain ⟨r,u,v,B,small,mem⟩ := h
  choose t inside outside using fun i => (b i).witness u v
  let f : I → B := fun i => ⟨t i,mem _ (outside i)⟩
  have inj : Function.Injective f := by
    intro i j eq
    by_contra diff
    have e : t i = t j := congrArg Subtype.val eq
    exact Finset.disjoint_left.mp (d diff) (inside i) (e.symm ▸ inside j)
  exact (Fintype.card_le_of_injective f inj).trans ((Fintype.card_coe B).le.trans small)

end
end FourColor.Augment.Local.Port.Dual.Moment.Weave
