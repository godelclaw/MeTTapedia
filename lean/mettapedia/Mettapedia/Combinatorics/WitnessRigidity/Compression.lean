import Mettapedia.Combinatorics.WitnessRigidity.CopyBasis

/-!
# Exact projection along a copy basis

Deleting pinned and repeated bits preserves signed vanishing order
over every field. The statement applies to any support size. At one
coordinate above the order, realizability reduces to a single affine
zero-set test on the compressed cube.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}
variable {S : Finset ι} {m d : ℕ} {L : Layer ι} {C : ι → Output ι}
  {q : Finset ι → Finset ι}
variable {E : Type*} [Field E] [DecidableEq E] {A : Finset (Finset ι)}

def projection (A : Finset (Finset ι)) (S : Finset ι) :=
  A.image fun x => x ∩ S

omit [Fintype ι] in
theorem CopyBasis.injective (h : CopyBasis A S) :
    Set.InjOn (fun x => x ∩ S) (A : Set (Finset ι)) := by
  intro x hx y hy he
  apply ext_bit (K := F)
  intro i
  obtain ⟨b,hb|⟨j,hj,hb⟩⟩ := h i
  · exact (hb x hx).trans (hb y hy).symm
  have eq : bit F j x = bit F j y := by simpa [bit,hj] using congrArg (bit F j) he
  rw [hb x hx,hb y hy,eq]

omit [Fintype ι] in
theorem CopyBasis.card (h : CopyBasis A S) : (projection A S).card = A.card :=
  card_image_of_injOn h.injective

theorem CopyBasis.face_hits (h : CopyBasis (hits f) S) :
    hits (face f S) = projection (hits f) S := by
  have inj : Set.InjOn (fun x => x ∩ S) {x | f x ≠ 0} :=
    fun x hx y hy => h.injective (mem_hits.mpr hx) (mem_hits.mpr hy)
  ext z
  rw [mem_hits,projection,mem_image]
  change transfer (fun x => x ∩ S) f z ≠ 0 ↔ _
  simp only [transfer_ne inj,mem_hits]

omit [DecidableEq K] in
theorem CopyBasis.decode (h : CopyBasis A S) (K : Type*) [Field K] :
    ∃ q : Finset ι → Finset ι, AffineBits K q ∧ ∀ x ∈ A, q (x ∩ S) = x := by
  classical
  have col (i : ι) : ∃ u : Finset ι → K, LinearForm u ∧
      (∀ z, u z = 0 ∨ u z = 1) ∧ ∀ x ∈ A, u (x ∩ S) = bit K i x := by
    obtain ⟨b,hb|⟨j,hj,hb⟩⟩ := h i
    · cases b
      · refine ⟨_,LinearForm.const 0,fun _ => .inl rfl,fun x hx => ?_⟩
        by_cases hi : i ∈ x <;> simp_all [bit,flip]
      · refine ⟨_,LinearForm.const 1,fun _ => .inr rfl,fun x hx => ?_⟩
        by_cases hi : i ∈ x <;> simp_all [bit,flip]
    · cases b
      · refine ⟨_,LinearForm.bit K j,bit_eq_zero_or_one K j,fun x hx => ?_⟩
        have := hb _ hx
        by_cases hi : i ∈ x <;> by_cases he : j ∈ x <;> simp_all [bit,flip]
      · refine ⟨_,(LinearForm.const 1).sub (LinearForm.bit K j),?_,fun x hx => ?_⟩
        · intro z; by_cases he : j ∈ z <;> simp [bit,he]
        have := hb _ hx
        by_cases hi : i ∈ x <;> by_cases he : j ∈ x <;> simp_all [bit,flip]
  choose u hu bitu he using col
  let q (z : Finset ι) := univ.filter fun i => u i z = 1
  have read (z i) : bit K i (q z) = u i z := by
    rcases bitu i z with e|e <;> simp [bit,q,e]
  refine ⟨q,fun i => ?_,fun x hx => ext_bit (K := K) (fun i => ?_)⟩
  · simp_rw [read]
    exact hu _
  · rw [read,he i x hx]

theorem CopyBasis.order_iff (h : CopyBasis A S) (K : Type*) [Field K] [DecidableEq K] (m : ℕ) :
    (∃ f : Finset ι → K, Vanishes f m ∧ hits f = A) ↔
    ∃ g : Finset ι → K, Vanishes g m ∧ hits g = projection A S := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨_,hf.project S,h.face_hits⟩
  · rintro ⟨g,hg,e⟩
    obtain ⟨q,hq,eq⟩ := h.decode K
    have read (z : Finset ι) (hz : g z ≠ 0) : ∃ x ∈ A, x ∩ S = z := by
      have hh := mem_hits.mpr hz
      rwa [e,projection,mem_image] at hh
    have inj : Set.InjOn q {z | g z ≠ 0} := by
      apply inverse_injOn (q := fun x => x ∩ S)
      intro z hz
      obtain ⟨x,hx,rfl⟩ := read z hz
      rw [eq x hx]
    refine ⟨_,hg.transfer hq,?_⟩
    ext x
    rw [mem_hits,transfer_ne inj]
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨x,hx,rfl⟩ := read z hz
      rwa [eq x hx]
    · intro hx
      exact ⟨x ∩ S,mem_hits.mp (by rw [e]; exact mem_image_of_mem _ hx),eq x hx⟩

theorem CopyBasis.affine_iff (h : CopyBasis A S)
    (hn : Fintype.card ι = d+m) (hs : S.card = m+1) :
    Realizable K d A ↔ ∃ g : Finset ι → K, LinearForm g ∧
      ∀ z, z ∈ projection A S ↔ z ⊆ S ∧ g z ≠ 0 := by
  rw [realizable_order hn,h.order_iff]
  constructor
  · rintro ⟨f,hf,e⟩
    have hid : face f S = f := by
      have aux : ∀ x, f x ≠ 0 → id (x ∩ S) = x := by
        intro x hx
        have := mem_hits.mpr hx
        rw [e,projection,mem_image] at this
        obtain ⟨y,_,rfl⟩ := this
        exact inter_eq_left.mpr inter_subset_right
      have he := transfer_inverse (q := fun x => x ∩ S) (r := id) aux
      rwa [transfer_id] at he
    obtain ⟨g,hg,he⟩ := hf.affine_face hs.le
    rw [hid] at he
    exact ⟨g,hg,fun z => by rw [← e,he,mem_hits,alternatingOn_ne]⟩
  · rintro ⟨g,hg,e⟩
    refine ⟨alternatingOn S g,?_,?_⟩
    · simpa only [hs,Nat.add_sub_cancel] using alternatingOn_order hg S
    · ext z; rw [mem_hits,alternatingOn_ne,e]

end Mettapedia.Combinatorics.WitnessRigidity
