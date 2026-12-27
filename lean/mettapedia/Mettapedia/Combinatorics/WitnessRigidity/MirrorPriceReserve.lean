import Mettapedia.Combinatorics.WitnessRigidity.MirrorPriceThree

/-!
# Reserve a whole three-face as soon as one of its diagonals is used

The four antipodal cells admit three perfect matchings. A pair from
one matching intersects every pair from either other matching.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MirrorPrice
open Finset
open scoped Classical

variable {I X : Type*}

noncomputable section

variable [Fintype I]

namespace Cube

variable (C : Cube I X)

def near (x y : X × X) : Prop :=
  x = y ∨ (C.directions x).card = 3 ∧ ∃ i ∈ C.directions x, reflect C i x = y

theorem same_set {x y : X × X} (h : C.near x y) : C.directions x = C.directions y := by
  rcases h with rfl|⟨_,i,_,rfl⟩
  · rfl
  · exact (C.unchanged i _).symm

theorem back {x y : X × X} (h : C.near x y) : C.near y x := by
  have t := C.same_set h
  rcases h with rfl|⟨n,i,hi,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨t ▸ n,i,t ▸ hi,twice C i x⟩

theorem forward (inj : C.Faithful) {x y z : X × X} (h : C.near x y) (g : C.near y z) :
    C.near x z := by
  rcases h with rfl|⟨n,i,hi,rfl⟩
  · exact g
  rcases g with rfl|⟨_,j,hj,rfl⟩
  · exact Or.inr ⟨n,i,hi,rfl⟩
  rw [C.unchanged] at hj
  by_cases e : j = i
  · subst j
    exact Or.inl (twice C i x).symm
  obtain ⟨k,hk,a,b⟩ := C.third n hj hi e
  exact Or.inr ⟨n,k,hk,(C.compose inj n hj hi hk e a b).symm⟩

end Cube

namespace Split

variable {C : Cube I X} {K : Type*} (P : Split C K)

def reserve (i : I) := (C.odd ×ˢ C.even).filter fun z => ∃ x ∈ P.core i, C.near x z

theorem base (i : I) : P.core i ⊆ P.reserve i :=
  fun x h => mem_filter.mpr ⟨(mem_filter.mp h).1,x,h,Or.inl rfl⟩

theorem active {i : I} {x : X × X} (h : x ∈ P.core i) : i ∈ C.directions x :=
  (C.mem i x).mpr (P.chart.legal _ _ h)

theorem marked {i : I} {z : X × X} (h : z ∈ P.reserve i) : i ∈ C.directions z := by
  obtain ⟨_,x,hx,t⟩ := mem_filter.mp h
  rw [← C.same_set t]
  exact P.active hx

theorem reserve_closed (inj : C.Faithful) (i : I) (z : X × X) (h : z ∈ P.reserve i) :
    reflect C i z ∈ P.reserve i := by
  have v := P.marked h
  obtain ⟨hz,x,hx,t⟩ := mem_filter.mp h
  have e := C.same_set t
  rcases t with rfl|t
  · exact P.base i (P.closed i x hx)
  obtain ⟨a,b⟩ := mem_product.mp hz
  have g : C.near z (reflect C i z) := Or.inr ⟨e ▸ t.1,i,v,rfl⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨C.toOdd i _ b,C.toEven i _ a⟩,
    x,hx,C.forward inj (Or.inr t) g⟩

theorem exclusion (inj : C.Faithful) (i j : I) (ne : i ≠ j) :
    Disjoint (P.reserve i) (P.reserve j) := by
  apply disjoint_left.mpr
  intro z a b
  obtain ⟨_,x,hx,h⟩ := mem_filter.mp a
  obtain ⟨_,y,hy,g⟩ := mem_filter.mp b
  have same := (C.same_set h).trans (C.same_set g).symm
  have hi := P.active hx
  have hj := P.active hy
  rw [← same] at hj
  have no := disjoint_left.mp (P.apart i j ne)
  rcases C.forward inj h (C.back g) with rfl|⟨n,k,hk,rfl⟩
  · exact no hx hy
  by_cases u : k = i
  · subst k
    exact no (P.closed _ _ hx) hy
  have t := P.closed _ _ hy
  by_cases v : k = j
  · subst k
    rw [twice] at t
    exact no hx t
  rw [C.compose inj n hj hk hi (Ne.symm v) ne (Ne.symm u)] at t
  exact no (P.closed _ _ hx) t

def extended (inj : C.Faithful) : Chart I (X × X) where
  board := C.odd ×ˢ C.even
  part := P.reserve
  flip := reflect C
  row i z := C.bit i z.1
  col i z := C.bit i z.2
  sub _ _ h := (mem_filter.mp h).1
  disjoint := P.exclusion inj
  closed := P.reserve_closed inj
  inv i z _ := twice C i z
  legal i z h := (C.mem i z).mp (P.marked h)
  swap := fun i j h z _ => exchange C i j h z

end Split

end

end Mettapedia.Combinatorics.WitnessRigidity.MirrorPrice
