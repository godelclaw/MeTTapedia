import Mettapedia.Combinatorics.WitnessRigidity.CoreProjection
import Mettapedia.Combinatorics.WitnessRigidity.Projective

/-!
# Disjoint products of a finite relation and a free cube

On a product domain an affine Boolean output touching a free bit
is a literal of that bit. Every other output depends only on the
finite relation. Hence the number of terms in a disjoint union of
parallel cubes is bounded independently of the ambient dimension.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y y x z : Finset ι}
variable {f g h : Finset ι → F} {D : Finset (Finset ι)}

variable {S T R : Finset ι} {m : ℕ} {C : Finset (Finset ι)}
  {q : Finset ι → Finset ι}

omit [Fintype ι] in
theorem LinearForm.free_bit (hg : LinearForm g) (hd : ∀ t ∈ C, Disjoint t R)
    (hb : ∀ t ∈ C, ∀ z ⊆ R, g (t ∪ z) = 0 ∨ g (t ∪ z) = 1) :
    (∀ t ∈ C, ∀ z ⊆ R, g (t ∪ z) = g t) ∨
    ∃ j ∈ R, ∃ b, ∀ t ∈ C, ∀ z ⊆ R, g (t ∪ z) = flip b (WitnessRigidity.bit F j z) := by
  by_cases hn : ∃ j ∈ R, slope g j ≠ 0
  · obtain ⟨j,hj,h⟩ := hn
    obtain ⟨b,e⟩ : ∃ b : Bool, slope g j = (if b then -1 else 1) := by
      rcases slope_sign _ 1 h one_ne_zero with he|he
      · exact ⟨false,he⟩
      · exact ⟨true,he⟩
    refine Or.inr ⟨j,hj,b,?_⟩
    intro t ht z hz
    have ne : j ∉ t := fun jt => disjoint_left.mp (hd t ht) jt hj
    have edge (u) (hu : u ⊆ R) (n : j ∉ u) :
        g (t ∪ u) = flip b 0 ∧ g (t ∪ insert j u) = flip b 1 := by
      have l := hb t ht u hu
      have r := hb t ht (insert j u) (insert_subset hj hu)
      have eq : g (t ∪ insert j u) = g (t ∪ u) + (if b then -1 else 1) := by
        rw [union_insert,hg.step (by simp [n,ne]),e]
      exact (show ∀ x y : F, ∀ b : Bool, x = 0 ∨ x = 1 → y = 0 ∨ y = 1 →
        y = x + (if b then -1 else 1) → x = flip b 0 ∧ y = flip b 1 by decide)
          _ _ b l r eq
    by_cases h : j ∈ z
    · have h₁ := (edge (z.erase j) ((erase_subset ..).trans hz) (notMem_erase _ _)).2
      rwa [insert_erase h,← show WitnessRigidity.bit F j z = 1 from ite_eq_left h] at h₁
    · rw [WitnessRigidity.bit,ite_eq_right h]
      exact (edge z hz h).1
  push Not at hn
  refine Or.inl ?_
  intro t ht z hz
  rw [hg.expand (t ∪ z),sum_union ((hd t ht).mono_right hz),
    sum_eq_zero (s := z) (fun j hj => hn j (hz hj)),add_zero,← hg.expand t]

/-- Every branch has the same free coordinates and the same literal
reads. The remaining outputs are determined by the branch. -/
structure ParallelCubes (f : Finset ι → F) (C : Finset (Finset ι))
    (R : Finset ι) (q : Finset ι → Finset ι) : Prop where
  disjoint : ∀ t ∈ C, Disjoint t R
  direct : ∀ t ∈ C, ∀ z ⊆ R, q (t ∪ z) ∩ R = z
  unique : Set.InjOn (fun p : Finset ι × Finset ι => q (p.1 ∪ p.2))
    (C ×ˢ R.powerset : Finset (Finset ι × Finset ι))
  exact : (C ×ˢ R.powerset).image (fun p => q (p.1 ∪ p.2)) = hits f
  columns : ∀ i, (∀ t ∈ C, ∀ z ⊆ R, bit F i (q (t ∪ z)) = bit F i (q t)) ∨
    ∃ j ∈ R, ∃ b, ∀ t ∈ C, ∀ z ⊆ R, bit F i (q (t ∪ z)) = flip b (bit F j z)

theorem ParallelCubes.count (h : ParallelCubes f C R q) :
    weight f = C.card * 2^R.card := by
  change (hits f).card = _
  rw [← h.exact,card_image_of_injOn h.unique,card_product,card_powerset]

def branches (f : Finset ι → F) (S T : Finset ι) :=
  T.powerset.filter fun t => projected f S t ≠ 0

theorem AffineProjection.parallel (a : AffineProjection f S) (ht : T ⊆ S)
    (e : ∀ x, projected f S (x ∩ T) = projected f S x) :
    ∃ q, ParallelCubes f (branches f S T) (S \ T) q := by
  let C := branches f S T
  let R := S \ T
  have ds : Disjoint T R := disjoint_sdiff_self_right
  have rs : R ⊆ S := sdiff_subset
  have sub (t) (h : t ∈ C) := mem_powerset.mp (mem_filter.mp h).1
  have hd (t) (h : t ∈ C) := ds.mono_left (sub t h)
  have cut (t) (h : t ∈ C) (z) (hz : z ⊆ R) : (t ∪ z) ∩ T = t := by
    rw [union_inter_distrib_right,inter_eq_left.mpr (sub t h),
      disjoint_iff_inter_eq_empty.mp (ds.symm.mono_left hz),union_empty]
  obtain ⟨q,_,inv,_⟩ := a.inverse
  have hit (t) (h : t ∈ C) (z) (hz : z ⊆ R) :
      f (q (t ∪ z)) ≠ 0 ∧ q (t ∪ z) ∩ S = t ∪ z := by
    have hu : projected f S (t ∪ z) ≠ 0 := by
      rw [← e,cut t h z hz]
      exact (mem_filter.mp h).2
    obtain ⟨x,hx,he⟩ := (a.extension _).mp hu
    rw [inter_eq_left.mpr (union_subset ((sub t h).trans ht) (hz.trans rs))] at he
    rw [← he,inv x hx]
    exact ⟨hx,rfl⟩
  have direct (t) (h : t ∈ C) (z) (hz : z ⊆ R) : q (t ∪ z) ∩ R = z := by
    rw [← inter_eq_right.mpr rs,← inter_assoc,(hit t h z hz).2,union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp (hd t h),empty_union,inter_eq_left.mpr hz]
  refine ⟨q,hd,direct,?_,?_,?_⟩
  · rintro ⟨t,z⟩ h ⟨u,v⟩ k he
    obtain ⟨ht,hz⟩ := mem_product.mp h
    obtain ⟨hu,hv⟩ := mem_product.mp k
    replace hz := mem_powerset.mp hz
    replace hv := mem_powerset.mp hv
    change q (t ∪ z) = q (u ∪ v) at he
    apply Prod.ext
    · have eq := congrArg (fun x => x ∩ S) he
      rw [(hit t ht z hz).2,(hit u hu v hv).2] at eq
      exact (cut t ht z hz).symm.trans ((congrArg (fun x => x ∩ T) eq).trans (cut u hu v hv))
    · exact (direct t ht z hz).symm.trans
        ((congrArg (fun x => x ∩ R) he).trans (direct u hu v hv))
  · ext x
    rw [mem_image,mem_hits]
    constructor
    · rintro ⟨⟨t,z⟩,h,rfl⟩
      obtain ⟨ht,hz⟩ := mem_product.mp h
      exact (hit _ ht _ (mem_powerset.mp hz)).1
    intro hx
    have he : projected f S (x ∩ T) ≠ 0 := by
      rw [e]; exact (a.extension x).mpr ⟨x,hx,rfl⟩
    refine ⟨(x ∩ T,x ∩ R),mem_product.mpr ⟨mem_filter.mpr
      ⟨mem_powerset.mpr inter_subset_right,he⟩,mem_powerset.mpr inter_subset_right⟩,?_⟩
    change q (x ∩ T ∪ x ∩ R) = x
    rw [← inter_union_distrib_left,show T ∪ R = S from union_sdiff_of_subset ht,inv _ hx]
  intro i
  obtain ⟨L,hl,u⟩ := a i
  have eq (t) (h : t ∈ C) (z) (hz : z ⊆ R) : bit F i (q (t ∪ z)) = L (t ∪ z) := by
    rw [← u _ (hit t h z hz).1,(hit t h z hz).2]
  rcases hl.free_bit hd (fun t h z hz => by rw [← eq t h z hz]; exact bit_eq_zero_or_one ..)
    with b|⟨j,hj,b,m⟩
  · left
    intro t h z hz
    have eq₀ := eq t h ∅ (empty_subset _)
    rw [union_empty] at eq₀
    rw [eq t h z hz,b t h z hz,eq₀]
  · exact Or.inr ⟨j,hj,b,fun t h z hz => (eq t h z hz).trans (m t h z hz)⟩

theorem Vanishes.parallel_endpoint (h : Vanishes f m) (hm : m+2 ≤ Fintype.card ι)
    (t : 2 * weight f = 3 * 2^m) (base : Spin.ThroughEight (Option ι)) :
    ∃ C R q, C.card ≤ 24 ∧ m ≤ R.card + 4 ∧ ParallelCubes f C R q := by
  obtain ⟨S,T,hc,ht,sz,a,_,e⟩ := h.endpoint_core hm t base
  obtain ⟨q,b⟩ := a.parallel ht e
  have he : T.card + (S \ T).card = m+2 := by
    have := card_le_card ht
    rw [card_sdiff_of_subset ht]
    omega
  have eq : 8 * (branches f S T).card = 3 * 2^T.card := by
    apply mul_right_cancel₀ (show 2^(S \ T).card ≠ (0:ℕ) from ne_of_gt (Nat.two_pow_pos _))
    rw [mul_assoc,← b.count,mul_assoc,← pow_add,he,pow_add]
    omega
  have := Nat.pow_le_pow_right (by decide : 0 < 2) sz
  exact ⟨_,_,_,by omega,by omega,b⟩

end Mettapedia.Combinatorics.WitnessRigidity
