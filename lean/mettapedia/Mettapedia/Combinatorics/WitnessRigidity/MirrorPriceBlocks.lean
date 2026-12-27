import Mettapedia.Combinatorics.WitnessRigidity.MirrorPriceDiagonals

/-!
# Counting active labels on both sides of every direction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MirrorPrice
open Finset
open scoped Classical

variable {I X : Type*}

noncomputable section

namespace Split

variable {K : Type*} {C : Cube I X} (P : Split C K)

theorem memCore (i : I) (z : X × X) : z ∈ P.core i ↔ z ∈ C.odd ×ˢ C.even ∧
    ∃ k, z.1 ∈ P.group i k ∧ C.turn i z.2 ∈ P.group i k := mem_filter

variable [Fintype K]

def live (i : I) (b : Bool) :=
  univ.filter fun k => ∃ x ∈ P.group i k, C.bit i x = b

def num (i : I) (b : Bool) := (P.live i b).card

theorem single {i : I} {b : Bool} {k : K} (h : k ∈ P.live i b) :
    P.axis k = i ∧ ∀ x ∈ P.group i k, C.bit i x = b := by
  obtain ⟨_,x,hx,e⟩ := mem_filter.mp h
  exact ⟨(P.orient hx hx).1,fun _ g => (P.orient g hx).2.trans e⟩

theorem count [Fintype I] : (∑ i, (P.num i true + P.num i false)) ≤ Fintype.card K := by
  let L : I × Bool → Finset K := fun p => P.live p.1 p.2
  have sep : (↑(univ : Finset (I × Bool)) : Set (I × Bool)).PairwiseDisjoint L := by
    intro p _ q _ ne
    apply disjoint_left.mpr
    intro k hp hq
    have d := (P.single hp).1.symm.trans (P.single hq).1
    obtain ⟨i,b⟩ := p
    obtain ⟨j,c⟩ := q
    change i = j at d
    subst j
    obtain ⟨_,x,hx,e⟩ := mem_filter.mp hp
    exact ne (Prod.ext rfl (e.symm.trans ((P.single hq).2 _ hx)))
  have h := card_le_univ (univ.biUnion L)
  rw [card_biUnion sep,Fintype.sum_prod_type] at h
  simpa only [Fintype.sum_bool,L,num] using h

omit [Fintype K] in
theorem distinct (i : I) (k l : K) (ne : k ≠ l) :
    Disjoint (P.group i k) (P.group i l) := by
  apply disjoint_left.mpr
  intro x a b
  obtain ⟨hx,t⟩ := P.label a
  obtain ⟨_,u⟩ := P.label b
  exact ne (t.symm.trans u)

theorem sizes (i : I) (b : Bool) :
    (∑ k ∈ P.live i b, (P.group i k).card) = (C.odd.filter fun x => C.bit i x = b).card := by
  have sep : (↑(P.live i b) : Set K).PairwiseDisjoint (P.group i) :=
    fun k _ l _ => P.distinct i k l
  rw [← card_biUnion sep]
  congr 1
  ext x
  constructor
  · intro h
    obtain ⟨k,hk,hx⟩ := mem_biUnion.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(P.single hk).2 _ hx⟩
  · intro h
    obtain ⟨hx,e⟩ := mem_filter.mp h
    have g : x ∈ P.group i (P.edge i x hx) := mem_filter.mpr ⟨hx,P.hit i x hx⟩
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,x,g,e⟩,g⟩

theorem square (i : I) (b : Bool) : side P.chart (fun _ => 1) i b =
    ∑ k ∈ P.live i b, (P.group i k).card ^ 2 := by
  let A (k : K) := P.group i k ×ˢ (P.group i k).image (C.turn i)
  have sep : (↑(P.live i b) : Set K).PairwiseDisjoint A := by
    intro k _ l _ ne
    apply disjoint_left.mpr
    intro z hk hl
    exact disjoint_left.mp (P.distinct i k l ne) (mem_product.mp hk).1 (mem_product.mp hl).1
  have e : (P.core i).filter (fun z => C.bit i z.1 = b) = (P.live i b).biUnion A := by
    ext z
    constructor
    · intro h
      obtain ⟨t,hb⟩ := mem_filter.mp h
      obtain ⟨_,k,l,r⟩ := (P.memCore i z).mp t
      exact mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,_,l,hb⟩,
        mem_product.mpr ⟨l,mem_image.mpr ⟨_,r,C.inv i _⟩⟩⟩
    · intro h
      obtain ⟨k,hk,t⟩ := mem_biUnion.mp h
      obtain ⟨l,r⟩ := mem_product.mp t
      obtain ⟨y,hy,ey⟩ := mem_image.mp r
      refine mem_filter.mpr ⟨(P.memCore i z).mpr ⟨mem_product.mpr ⟨(mem_filter.mp l).1,?_⟩,
        k,l,?_⟩,(P.single hk).2 _ l⟩
      · rw [← ey]
        exact C.toEven i _ (mem_filter.mp hy).1
      · rw [← ey,C.inv]
        exact hy
  have inj : Function.Injective (C.turn i) := Function.LeftInverse.injective
    (g := C.turn i) (C.inv i)
  simp only [side,chart,sum_const,smul_eq_mul,mul_one]
  change ((P.core i).filter (fun z => C.bit i z.1 = b)).card = _
  rw [e,card_biUnion sep]
  exact sum_congr rfl fun k _ => by
    dsimp only [A]
    rw [card_product,card_image_of_injective _ inj,sq]

end Split

end

end Mettapedia.Combinatorics.WitnessRigidity.MirrorPrice
