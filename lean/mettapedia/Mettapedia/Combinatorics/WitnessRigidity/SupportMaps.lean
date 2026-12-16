import Mettapedia.Combinatorics.WitnessRigidity.Transport

/-!
# Affine maps defined on a support

Coordinates of a map on the cube need only have affine descriptions
where the input table is nonzero. Outside that domain they can be
extended as bits in any fashion. This condition composes, preserves
vanishing order, and interacts well with partial inverses.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J L K : Type*} [Fintype ι] [Fintype J] [Fintype L]
  [DecidableEq ι] [DecidableEq J] [DecidableEq L] [Field K]
  {q : Finset ι → Finset J} {p : Finset J → Finset L}
  {f g : Finset ι → K} {m : ℕ}

def AffineOnSupport (f : Finset ι → K) (q : Finset ι → Finset J) : Prop :=
  ∀ j, ∃ u : Finset ι → K, LinearForm u ∧ ∀ x, f x ≠ 0 → bit K j (q x) = u x

omit [Fintype ι] [Fintype J] [DecidableEq ι] in
theorem AffineBits.on_support (hq : AffineBits K q) (f : Finset ι → K) :
    AffineOnSupport f q := fun j => ⟨_,hq j,fun _ _ => rfl⟩

omit [Fintype ι] [Fintype J] [DecidableEq ι] in
theorem AffineOnSupport.mono (hq : AffineOnSupport f q)
    (h : ∀ x, g x ≠ 0 → f x ≠ 0) : AffineOnSupport g q := by
  intro j
  obtain ⟨u,hu,he⟩ := hq j
  exact ⟨u,hu,fun x hx => he _ (h _ hx)⟩

omit [Fintype J] in
theorem Vanishes.test_on (h : Vanishes f m) (hq : AffineOnSupport f q)
    (S : Finset J) (hs : S.card < m) :
    ∑ x : Finset ι with q x ∩ S = ∅, f x = 0 := by
  induction S using Finset.induction_on generalizing f m with
  | empty => simpa [face] using h ∅ hs
  | @insert j S hj ih =>
    rw [card_insert_of_notMem hj] at hs
    obtain ⟨u,hu,he⟩ := hq j
    have H := ih (h.mul_linear ((LinearForm.const 1).sub hu))
      (hq.mono (fun x hx e => hx (by simp [e]))) (by omega)
    rw [sum_filter] at H ⊢
    refine Eq.trans (sum_congr rfl ?_) H
    intro x _
    by_cases hx : f x = 0
    · simp [hx]
    rw [← he x hx]
    by_cases h₀ : j ∈ q x
    · simp [bit,h₀,inter_insert_of_mem]
    · simp [bit,h₀,inter_insert_of_notMem]

theorem Vanishes.transfer_on (h : Vanishes f m) (hq : AffineOnSupport f q) :
    Vanishes (WitnessRigidity.transfer q f) m := by
  intro S hs
  unfold face
  rw [transfer_sum]
  exact h.test_on hq S hs

omit [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J] in
theorem inverse_injOn {X Y : Type*} {p : X → Y} {q : Y → X}
    {s : X → K} (hq : ∀ x, s x ≠ 0 → q (p x) = x) :
    Set.InjOn p {x | s x ≠ 0} :=
  fun x hx y hy e => (hq x hx).symm.trans ((congrArg q e).trans (hq y hy))

theorem transfer_inverse {r : Finset J → Finset ι} (hr : ∀ x, f x ≠ 0 → r (q x) = x) :
    transfer r (transfer q f) = f := by
  rw [transfer_comp]
  funext x
  have he : Set.InjOn (r ∘ q) {x | f x ≠ 0} :=
    fun u hu v hv e => (hr u hu).symm.trans (e.trans (hr v hv))
  by_cases hx : f x ≠ 0
  · have h := transfer_hit he hx
    rwa [Function.comp_apply,hr _ hx] at h
  · rw [not_not.mp hx]
    exact transfer_zero fun z hz e => hx ((hr z hz).symm.trans e ▸ hz)

end Mettapedia.Combinatorics.WitnessRigidity
