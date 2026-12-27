import Mettapedia.Combinatorics.WitnessRigidity.ParityPriceUpper

/-!
# Project a rectangle partition to independent pairs of word partitions

The local tests can quantify over the two sixteen-element sides alone.
Neither the number of rectangles nor their existence is an input.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ParityPrice
open Finset MirrorPrice
open scoped Classical

variable {I X : Type*}

noncomputable section

abbrev Groups := Bool → Finset (Finset Word)

structure Partition (i : D) (G : Groups) : Prop where
  live : ∀ b, ∀ U ∈ G b, U.Nonempty
  where_mem : ∀ b, ∀ U ∈ G b, ∀ x ∈ U, x ∈ words true ∧ x i = b
  unique : ∀ b, ∀ x ∈ words true, x i = b → ∃! U, U ∈ G b ∧ x ∈ U

def forced (i : D) (G : Groups) :=
  board.filter fun z => ∃ b, ∃ U ∈ G b, z.1 ∈ U ∧ change i z.2 ∈ U

def extended (i : D) (G : Groups) :=
  board.filter fun z => ∃ x ∈ forced i G, six.near x z

def cost (i : D) (G : Groups) := ∑ z ∈ extended i G, wt z

def halfCost (i : D) (G : Groups) (b : Bool) :=
  ∑ z ∈ extended i G with z.1 i = b, wt z

def high (i : D) (G : Groups) := 2 * max (halfCost i G true) (halfCost i G false)

theorem hit_group {K : Type*} {C : Cube I X} (R : Split C K) (i : I) (x : X)
    (hx : x ∈ C.odd) : x ∈ R.group i (R.edge i x hx) :=
  mem_filter.mpr ⟨hx,R.hit i x hx⟩

variable {K : Type*} [Fintype K] (P : Split six K)

def project (i : D) : Groups := fun b => (P.live i b).image (P.group i)

theorem number (i : D) (b : Bool) : (project P i b).card = P.num i b := by
  apply card_image_of_injOn
  intro k hk l _ e
  obtain ⟨_,x,hx,_⟩ := mem_filter.mp hk
  by_contra v
  exact disjoint_left.mp (P.distinct i k l v) hx (e ▸ hx)

theorem partitions (i : D) : Partition i (project P i) where
  live b U h := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    obtain ⟨_,x,hx,_⟩ := mem_filter.mp hk
    exact ⟨x,hx⟩
  where_mem b U h x hx := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    exact ⟨(P.label hx).choose,(P.single hk).2 _ hx⟩
  unique b x hx e := by
    let k := P.edge i x hx
    have hg : x ∈ P.group i k := hit_group P i x hx
    have hl : k ∈ P.live i b := mem_filter.mpr ⟨mem_univ _,x,hg,e⟩
    refine ⟨_,⟨mem_image.mpr ⟨_,hl,rfl⟩,hg⟩,?_⟩
    rintro U ⟨hu,hx'⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    obtain ⟨_,q⟩ := P.label hx'
    exact congrArg (P.group i) q.symm

theorem same_core (i : D) : forced i (project P i) = P.core i := by
  ext z
  rw [P.memCore]
  constructor
  · intro h
    obtain ⟨t,b,U,hu,hx,hy⟩ := mem_filter.mp h
    obtain ⟨k,_,rfl⟩ := mem_image.mp hu
    exact ⟨t,k,hx,hy⟩
  · rintro ⟨t,k,hx,hy⟩
    have hl : k ∈ P.live i (z.1 i) := mem_filter.mpr ⟨mem_univ _,_,hx,rfl⟩
    exact mem_filter.mpr ⟨t,_,_,mem_image.mpr ⟨k,hl,rfl⟩,hx,hy⟩

theorem same_ext (i : D) : extended i (project P i) = P.reserve i := by
  rw [extended,same_core]
  rfl

theorem same_price (i : D) : cost i (project P i) = raw P i := by
  rw [cost,same_ext]
  rfl

theorem same_high (i : D) : high i (project P i) = higher P i := by
  rw [high,halfCost,halfCost,same_ext]
  rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.ParityPrice
