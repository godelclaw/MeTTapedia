import Mettapedia.Combinatorics.WitnessRigidity.MirrorPriceTilt

/-!
# A separated rectangle partition forces disjoint squares

After reversing a distinguished bit in the column, every class of
diagonal cells with the same rectangle index forces a full square.
Its area and its required reflection are independent of any extra cells
in that rectangle.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MirrorPrice
open Finset
open scoped Classical

variable {I X : Type*}

noncomputable section

variable {K : Type*}

structure Cube (I X : Type*) where
  odd : Finset X
  even : Finset X
  bit : I → X → Bool
  turn : I → X → X
  inv : ∀ i x, turn i (turn i x) = x
  diff : ∀ i x, bit i (turn i x) ≠ bit i x
  same : ∀ i j x, i ≠ j → bit i (turn j x) = bit i x
  toEven : ∀ i, ∀ x ∈ odd, turn i x ∈ even
  toOdd : ∀ i, ∀ x ∈ even, turn i x ∈ odd

structure Split (C : Cube I X) (K : Type*) where
  left : K → Finset X
  right : K → Finset X
  axis : K → I
  legal : ∀ k, ∀ x ∈ left k, ∀ y ∈ right k, C.bit (axis k) x ≠ C.bit (axis k) y
  covers : ∀ x ∈ C.odd, ∀ y ∈ C.even, ∃! k, x ∈ left k ∧ y ∈ right k

def reflect (C : Cube I X) (i : I) (z : X × X) := (C.turn i z.2,C.turn i z.1)

theorem twice (C : Cube I X) (i : I) (z : X × X) : reflect C i (reflect C i z) = z := by
  simp [reflect,C.inv]

theorem exchange (C : Cube I X) (i j : I) (h : j ≠ i) (z : X × X) :
    C.bit i (reflect C j z).1 = C.bit i z.2 ∧ C.bit i (reflect C j z).2 = C.bit i z.1 :=
  ⟨C.same i j _ h.symm,C.same i j _ h.symm⟩

namespace Split

variable {C : Cube I X} (P : Split C K)

def edge (i : I) (x : X) (hx : x ∈ C.odd) : K :=
  (P.covers x hx _ (C.toEven i x hx)).exists.choose

theorem hit (i : I) (x : X) (hx : x ∈ C.odd) :
    x ∈ P.left (P.edge i x hx) ∧ C.turn i x ∈ P.right (P.edge i x hx) :=
  (P.covers x hx _ (C.toEven i x hx)).exists.choose_spec

theorem forced (i : I) (x : X) (hx : x ∈ C.odd) : P.axis (P.edge i x hx) = i := by
  obtain ⟨l,r⟩ := P.hit i x hx
  by_contra h
  exact P.legal _ _ l _ r (C.same _ _ x h).symm

def group (i : I) (k : K) :=
  C.odd.filter fun x => x ∈ P.left k ∧ C.turn i x ∈ P.right k

theorem label {i : I} {x : X} {k : K} (h : x ∈ P.group i k) :
    ∃ hx : x ∈ C.odd, P.edge i x hx = k := by
  obtain ⟨hx,t⟩ := mem_filter.mp h
  exact ⟨hx,(P.covers x hx _ (C.toEven i x hx)).unique (P.hit i x hx) t⟩

theorem orient {i : I} {x y : X} {k : K} (h : x ∈ P.group i k) (g : y ∈ P.group i k) :
    P.axis k = i ∧ C.bit i x = C.bit i y := by
  obtain ⟨hx,e⟩ := P.label h
  have a : P.axis k = i := e ▸ P.forced i x hx
  have b := P.legal k x (mem_filter.mp h).2.1 _ (mem_filter.mp g).2.2
  rw [a] at b
  have d := C.diff i y
  exact ⟨a,by cases e₁ : C.bit i x <;> cases e₂ : C.bit i y <;>
    cases e₃ : C.bit i (C.turn i y) <;> simp_all⟩

def core (i : I) : Finset (X × X) :=
  (C.odd ×ˢ C.even).filter fun z => ∃ k, z.1 ∈ P.group i k ∧ C.turn i z.2 ∈ P.group i k

theorem closed (i : I) (z : X × X) (h : z ∈ P.core i) : reflect C i z ∈ P.core i := by
  obtain ⟨hz,k,l,r⟩ := mem_filter.mp h
  obtain ⟨x,y⟩ := mem_product.mp hz
  exact mem_filter.mpr ⟨mem_product.mpr ⟨C.toOdd i _ y,C.toEven i _ x⟩,
    k,r,by simpa [reflect,C.inv] using l⟩

theorem inside {i : I} {z : X × X} (h : z ∈ P.core i) :
    ∃ k, P.axis k = i ∧ z.1 ∈ P.left k ∧ z.2 ∈ P.right k := by
  obtain ⟨_,k,l,r⟩ := mem_filter.mp h
  exact ⟨k,(P.orient l r).1,(mem_filter.mp l).2.1,by simpa [C.inv] using (mem_filter.mp r).2.2⟩

theorem apart (i j : I) (ne : i ≠ j) : Disjoint (P.core i) (P.core j) := by
  apply disjoint_left.mpr
  intro z a b
  obtain ⟨k,u,t⟩ := P.inside a
  obtain ⟨l,v,w⟩ := P.inside b
  obtain ⟨x,y⟩ := mem_product.mp (mem_filter.mp a).1
  have e := (P.covers _ x _ y).unique t w
  exact ne (u.symm.trans ((congrArg P.axis e).trans v))

def chart : Chart I (X × X) where
  board := C.odd ×ˢ C.even
  part := P.core
  flip := reflect C
  row i z := C.bit i z.1
  col i z := C.bit i z.2
  sub _ _ h := (mem_filter.mp h).1
  disjoint := P.apart
  closed := P.closed
  inv i z _ := twice C i z
  legal i z h := by
    obtain ⟨k,rfl,l,r⟩ := P.inside h
    exact P.legal k _ l _ r
  swap := fun i j h z _ => exchange C i j h z

end Split

end

end Mettapedia.Combinatorics.WitnessRigidity.MirrorPrice
