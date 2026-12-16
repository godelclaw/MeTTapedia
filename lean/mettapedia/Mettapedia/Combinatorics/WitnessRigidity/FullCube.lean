import Mettapedia.Combinatorics.WitnessRigidity.Compression

/-!
# Minimum supports over arbitrary fields

Projection onto a minimum pivot is a bijection. Each bit of the inverse
is affine, and every such affine section gives a minimum support.
In characteristic different from two the section uses only pins and
possibly complemented copies.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}
variable {S : Finset ι} {m d : ℕ} {L : Layer ι} {C : ι → Output ι}
  {q : Finset ι → Finset ι}
variable {E : Type*} [Field E] [DecidableEq E] {A : Finset (Finset ι)}

structure FullCube (K : Type*) [Field K] (A : Finset (Finset ι)) (S : Finset ι)
    (q : Finset ι → Finset ι) : Prop where
  reads : AffineBits K q
  direct : ∀ z ⊆ S, q z ∩ S = z
  exact : S.powerset.image q = A

omit [Fintype ι] [DecidableEq K] in
theorem FullCube.inj (h : FullCube K A S q) :
    Set.InjOn q (S.powerset : Set (Finset ι)) := by
  intro x hx y hy he
  rw [← h.direct _ (mem_powerset.mp hx),← h.direct _ (mem_powerset.mp hy),he]

omit [Fintype ι] [DecidableEq K] in
theorem FullCube.card (h : FullCube K A S q) : A.card = 2^S.card := by
  rw [← h.exact,card_image_of_injOn h.inj,card_powerset]

theorem Pivot.full (p : Pivot f S) (hw : weight f = 2^S.card) :
    ∃ q, FullCube K (hits f) S q := by
  have eq (z) (x) (hx : x ∈ cell f S (z ∩ S)) (i) :
      predict f S i z = bit K i x := by
    have h₀ : ¬ 0 < weight (residual f S i) := by have := p.residual_bound i; omega
    rw [← predict_restrict (Subset.refl _) f i z,← predict_eq (mem_cell.mp hx).2]
    exact (inactive_prediction h₀ (mem_cell.mp hx).1).symm
  let q (z : Finset ι) := univ.filter fun i => predict f S i z = 1
  have he (z) (x) (hx : x ∈ cell f S (z ∩ S)) : q z = x := by
    ext i
    simp [q,eq z x hx,bit]
  refine ⟨q,fun i => ?_,fun z hz => ?_,?_⟩
  · have hh (z) : bit K i (q z) = predict f S i z := by
      obtain ⟨x,hx⟩ := p.nonempty (inter_subset_right (s₁ := z))
      rw [he z x hx,eq z x hx]
    simp_rw [hh]
    exact p.predict_linear i
  · obtain ⟨x,hx⟩ := p.nonempty (inter_subset_right (s₁ := z))
    rw [he z x hx,(mem_cell.mp hx).2,inter_eq_left.mpr hz]
  · ext x
    rw [mem_image,mem_hits]
    constructor
    · rintro ⟨z,_,rfl⟩
      obtain ⟨x,hx⟩ := p.nonempty (inter_subset_right (s₁ := z))
      rw [he z x hx]; exact (mem_cell.mp hx).1
    · intro hx
      exact ⟨x ∩ S,mem_powerset.mpr inter_subset_right,he _ _ (mem_cell.mpr ⟨hx,
        (inter_eq_left.mpr inter_subset_right).symm⟩)⟩

theorem FullCube.signed (h : FullCube K A S q) :
    ∃ f : Finset ι → K, Vanishes f S.card ∧ hits f = A := by
  let g (x : Finset ι) := if x ⊆ S then (-1:K)^x.card else 0
  have he (x) : g x ≠ 0 ↔ x ∈ S.powerset := by simp [g]
  have hi : Set.InjOn q {x | g x ≠ 0} :=
    fun x hx y hy => h.inj ((he x).mp hx) ((he y).mp hy)
  refine ⟨transfer q g,(parity_on K S).transfer h.reads,?_⟩
  ext x
  rw [mem_hits,transfer_ne hi,← h.exact,mem_image]
  simp only [he]

theorem Realizable.full_iff (hn : Fintype.card ι = d+m) (hw : A.card = 2^m) :
    Realizable K d A ↔ ∃ S q, S.card = m ∧ FullCube K A S q := by
  rw [realizable_order hn]
  constructor
  · rintro ⟨f,h,rfl⟩
    change weight f = 2^m at hw
    have hp := Nat.two_pow_pos m
    obtain ⟨S,p,hs⟩ := h.small_pivot (by omega) (by omega)
    obtain ⟨q,hq⟩ := p.toPivot.full (by rwa [hs])
    exact ⟨S,q,hs,hq⟩
  · rintro ⟨S,q,rfl,hq⟩
    exact hq.signed

omit [Fintype ι] [DecidableEq K] in
theorem FullCube.basis (h : FullCube K A S q) (ht : (2:K) ≠ 0) : CopyBasis A S := by
  classical
  intro i
  have hb := (h.reads i).boolean (S := S) ht (fun z _ => bit_eq_zero_or_one K i (q z))
  have lift (x) (hx : x ∈ A) : ∃ z ⊆ S, q z = x := by
    simpa only [← h.exact,mem_image,mem_powerset] using hx
  rcases hb with e|e|⟨j,hj,e|e⟩
  · refine ⟨false,.inl (fun x hx => ?_)⟩
    obtain ⟨z,hz,rfl⟩ := lift x hx
    have := e z hz
    by_cases hi : i ∈ q z <;> simp_all [bit,flip]
  · refine ⟨true,.inl (fun x hx => ?_)⟩
    obtain ⟨z,hz,rfl⟩ := lift x hx
    have := e z hz
    by_cases hi : i ∈ q z <;> simp_all [bit,flip]
  · refine ⟨false,.inr ⟨j,hj,fun x hx => ?_⟩⟩
    obtain ⟨z,hz,rfl⟩ := lift x hx
    have := e z hz
    have eq : bit F j (q z) = bit F j z := by
      simpa [bit,hj] using congrArg (bit F j) (h.direct z hz)
    rw [eq]
    by_cases hi : i ∈ q z <;> by_cases he : j ∈ z <;> simp_all [bit,flip]
  · refine ⟨true,.inr ⟨j,hj,fun x hx => ?_⟩⟩
    obtain ⟨z,hz,rfl⟩ := lift x hx
    have := e z hz
    have eq : bit F j (q z) = bit F j z := by
      simpa [bit,hj] using congrArg (bit F j) (h.direct z hz)
    rw [eq]
    by_cases hi : i ∈ q z <;> by_cases he : j ∈ z <;> simp_all [bit,flip]

theorem CopyBasis.full (h : CopyBasis A S) (hw : A.card = 2^S.card)
    (K : Type*) [Field K] : ∃ q, FullCube K A S q := by
  have hp : projection A S = S.powerset := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      exact mem_powerset.mpr inter_subset_right
    · rw [card_powerset,h.card,hw]
  obtain ⟨q,hq,eq⟩ := h.decode K
  have rep (z) (hz : z ⊆ S) : ∃ x ∈ A, x ∩ S = z := by
    have hm := mem_powerset.mpr hz
    rwa [← hp,projection,mem_image] at hm
  refine ⟨q,hq,fun z hz => ?_,?_⟩
  · obtain ⟨x,hx,rfl⟩ := rep z hz
    rw [eq x hx]
  · ext x
    rw [mem_image]
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨x,hx,rfl⟩ := rep z (mem_powerset.mp hz)
      rwa [eq x hx]
    · exact fun hx => ⟨_,mem_powerset.mpr inter_subset_right,eq x hx⟩

theorem Realizable.minimum_iff (hn : Fintype.card ι = d+m)
    (ht : (2:K) ≠ 0) (hw : A.card = 2^m) :
    Realizable K d A ↔ ∃ S, CopyBasis A S ∧ S.card = m := by
  rw [Realizable.full_iff hn hw]
  constructor
  · rintro ⟨S,q,hs,hq⟩
    exact ⟨S,hq.basis ht,hs⟩
  · rintro ⟨S,h,rfl⟩
    obtain ⟨q,hq⟩ := h.full hw K
    exact ⟨_,_,rfl,hq⟩

end Mettapedia.Combinatorics.WitnessRigidity
