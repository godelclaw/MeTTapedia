import Mettapedia.Combinatorics.WitnessRigidity.Degree

/-!
# Transport of signed witness tables

Summing a table over fibres composes exactly. If every output bit is
affine in the input bits, the order cannot fall. No injectivity is
required for this direction. A separate injectivity condition on the
support suffices for preserving weight, even for signed tables.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J L K : Type*} [Fintype ι] [Fintype J] [Fintype L]
  [DecidableEq ι] [DecidableEq J] [DecidableEq L] [Field K]
variable {p : Finset ι → Finset J} {q : Finset J → Finset L}
  {f : Finset ι → K} {m : ℕ}

def transfer (p : Finset ι → Finset J) (f : Finset ι → K) (z : Finset J) : K :=
  ∑ x : Finset ι with p x = z, f x

omit [DecidableEq ι] in
theorem transfer_sum (p : Finset ι → Finset J) (f : Finset ι → K)
    (P : Finset J → Prop) [DecidablePred P] :
    (∑ z : Finset J with P z, transfer p f z) = ∑ x : Finset ι with P (p x), f x := by
  unfold transfer
  rw [sum_filter, sum_filter (fun x => P (p x)),
    ← sum_fiberwise univ p (fun x => if P (p x) then f x else 0)]
  apply sum_congr rfl
  intro z _
  have aux := sum_ite_irrel (P z) (univ.filter fun x => p x = z) f (fun _ => 0)
  rw [sum_const_zero] at aux
  rw [← aux]
  exact sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2])

@[simp] theorem transfer_id (f : Finset ι → K) : transfer id f = f := by
  funext x
  simp [transfer,sum_filter]

omit [Fintype L] [DecidableEq ι] in
theorem transfer_comp (q : Finset J → Finset L) (p : Finset ι → Finset J) (f : Finset ι → K) :
    transfer q (transfer p f) = transfer (q ∘ p) f := by
  funext z
  exact transfer_sum p f (fun u => q u = z)

def AffineBits (K : Type*) [Field K] (p : Finset ι → Finset J) : Prop :=
  ∀ j, LinearForm (fun x => bit K j (p x))

omit [Fintype ι] [DecidableEq ι] in
theorem LinearForm.const (c : K) : LinearForm (fun _ : Finset ι => c) :=
  ⟨c,fun _ => 0,by simp⟩

omit [Fintype J] in
theorem Vanishes.test (h : Vanishes f m) (hp : AffineBits K p)
    (S : Finset J) (hs : S.card < m) :
    ∑ x : Finset ι with p x ∩ S = ∅, f x = 0 := by
  induction S using Finset.induction_on generalizing f m with
  | empty => simpa [face] using h ∅ hs
  | @insert j S hj ih =>
    rw [card_insert_of_notMem hj] at hs
    have H := ih (h.mul_linear ((LinearForm.const 1).sub (hp j))) (by omega)
    rw [sum_filter] at H ⊢
    refine Eq.trans (sum_congr rfl ?_) H
    intro x _
    by_cases h₀ : j ∈ p x
    · simp [bit,h₀,inter_insert_of_mem]
    · simp [bit,h₀,inter_insert_of_notMem]

theorem Vanishes.transfer (h : Vanishes f m) (hp : AffineBits K p) :
    Vanishes (WitnessRigidity.transfer p f) m := by
  intro S hs
  unfold face
  rw [transfer_sum]
  exact h.test hp S hs

theorem Vanishes.scale (h : Vanishes f m) (c : K) : Vanishes (fun x => c * f x) m := by
  intro S hs
  unfold face
  rw [← mul_sum]
  exact mul_eq_zero_of_right _ (h S hs)

omit [Fintype J] [DecidableEq ι] in
theorem transfer_zero (hf : ∀ x, f x ≠ 0 → p x ≠ z) : transfer p f z = 0 := by
  apply sum_eq_zero
  intro x hx
  by_contra hn
  exact hf x hn (mem_filter.mp hx).2

omit [Fintype J] [DecidableEq ι] in
theorem transfer_hit (hinj : Set.InjOn p {x | f x ≠ 0}) {x : Finset ι} (hx : f x ≠ 0) :
    transfer p f (p x) = f x := by
  unfold transfer
  apply sum_eq_single_of_mem x (s := univ.filter fun u => p u = p x) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  intro z hz ne
  by_contra h₀
  exact ne (hinj h₀ hx (mem_filter.mp hz).2)

omit [Fintype J] [DecidableEq ι] in
theorem transfer_ne (hinj : Set.InjOn p {x | f x ≠ 0}) (z : Finset J) :
    transfer p f z ≠ 0 ↔ ∃ x, f x ≠ 0 ∧ p x = z := by
  constructor
  · intro hn
    by_contra! h
    exact hn (transfer_zero h)
  · rintro ⟨x,hx,rfl⟩
    rwa [transfer_hit hinj hx]

omit [DecidableEq ι] in
theorem weight_transfer [DecidableEq K] (hinj : Set.InjOn p {x | f x ≠ 0}) :
    weight (transfer p f) = weight f := by
  have he : (univ.filter fun z => transfer p f z ≠ 0) =
      (univ.filter fun x => f x ≠ 0).image p := by
    ext z; simp [transfer_ne hinj]
  unfold weight
  rw [he,card_image_of_injOn]
  intro x hx z hz
  exact hinj (mem_filter.mp hx).2 (mem_filter.mp hz).2

/-- A parity table confined to a face has order equal to the face dimension. -/
theorem parity_on (K : Type*) [Field K] (S : Finset ι) :
    Vanishes (fun x : Finset ι => if x ⊆ S then (-1:K)^x.card else 0) S.card := by
  intro T ht
  rw [face_empty, ← sum_filter]
  have eq : Tᶜ.powerset.filter (fun x => x ⊆ S) = (S \ T).powerset := by
    ext x; simp [Finset.subset_sdiff, subset_compl_iff_disjoint_right, and_comm]
  have ne : (S \ T).Nonempty :=
    sdiff_nonempty.mpr (fun h => ht.not_ge (card_le_card h))
  rw [eq]
  have hh := congrArg (fun z : ℤ => (z : K)) (sum_powerset_neg_one_pow_card_of_nonempty ne)
  simpa only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_zero] using hh

end Mettapedia.Combinatorics.WitnessRigidity
