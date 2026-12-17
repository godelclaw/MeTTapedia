import Mettapedia.Combinatorics.WitnessRigidity.BoundaryDecompose
import Mettapedia.Combinatorics.WitnessRigidity.DenseSigns

/-!
# Replacing each coordinate by at most two minimum events

This affine equivalence preserves order, signs and weight. Every
positive coordinate restriction now has minimum weight.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


def SparseOnes (f : Finset ι → F) (n : ℕ) :=
  ∀ i, weight (cut F i true f) ≤ 2^n

omit [DecidableEq ι] in
theorem image_le {J : Type*} [Fintype J] [DecidableEq J]
    {p : Finset ι → Finset J} (inj : Set.InjOn p {x | f x ≠ 0})
    {i : J} (e : ∀ x, f x ≠ 0 → bit F i (p x) = g x) :
    weight (cut F i true (transfer p f)) ≤ weight (f*g) := by
  let S := univ.filter (fun x => (f*g) x ≠ 0)
  have w : weight (cut F i true (transfer p f)) ≤ (S.image p).card := by
    apply card_le_card
    intro y hy
    have d := (mem_filter.mp hy).2
    simp [cut_apply,onSide] at d
    obtain ⟨x,hx,rfl⟩ := (transfer_ne inj y).mp d.2
    refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    simp [hx,← e x hx,bit,d.1]
  exact w.trans card_image_le

omit [DecidableEq ι] in
theorem small_image {J : Type*} [Fintype J] [DecidableEq J]
    {p : Finset ι → Finset J} (inj : Set.InjOn p {x | f x ≠ 0})
    {i : J} (h : Piece f n g) (e : ∀ x, f x ≠ 0 → bit F i (p x) = g x) :
    weight (cut F i true (transfer p f)) ≤ 2^n :=
  (image_le inj e).trans h.2.2

def Limited (f : Finset ι → F) (P : ℕ → Prop) (g : Finset ι → F) :=
  LinearForm g ∧ (∀ x, f x ≠ 0 → g x = 0 ∨ g x = 1) ∧ P (weight (f*g))

theorem limited_recode {q : Finset ι → F} (ind : Indicator q) (P : ℕ → Prop)
    (down : ∀ a b, a ≤ b → P b → P a)
    (pieces : ∀ i, ∃ b u v, Limited (twist q) P u ∧ Limited (twist q) P v ∧ side i b = u+v) :
    ∃ (g : Finset (ι × Bool) → F) (p : Finset ι → Finset (ι × Bool)) (k : Finset (ι × Bool) → Finset ι),
      SignCode.Realizes g q p k ∧ ∀ j, P (weight (cut F j true g)) := by
  classical
  choose b u v a d z using pieces
  let L (w : ι × Bool) := if w.2 then u w.1 else v w.1
  have sm (w) : Limited (twist q) P (L w) := by
    rcases w with ⟨i,_|_⟩
    · exact d i
    exact a i
  let p (x : Finset ι) := univ.filter fun w => L w x = 1
  have on (w x) (hx : twist q x ≠ 0) : bit F w (p x) = L w x := by
    rcases (sm w).2.1 x hx with l|l <;> simp [p,bit,l]
  let R (i : ι) := bit F (i,true) + bit F (i,false)
  let A (i : ι) := if b i then R i else (fun y => 1 - R i y)
  have aff (i) : LinearForm (A i) := by
    have t : LinearForm (R i) := (LinearForm.bit ..).add (LinearForm.bit ..)
    unfold A
    split
    · exact t
    exact (LinearForm.const 1).sub t
  have inv (i x) (hx : twist q x ≠ 0) : A i (p x) = bit F i x := by
    have e : R i (p x) = side i (b i) x := by
      rw [z]
      simp only [R,Pi.add_apply,on _ _ hx,L,ite_true,Bool.false_eq_true,ite_false]
    unfold A
    rw [ite_apply,e]
    cases hb : b i <;> by_cases l : i ∈ x <;> simp [l,side,onSide,bit]
  let k (y : Finset (ι × Bool)) := univ.filter fun i => A i y = 1
  have left (x) (hx : twist q x ≠ 0) : k (p x) = x := by
    ext i
    simp [k,inv i x hx,bit]
  have inj := inverse_injOn left
  refine ⟨transfer p (twist q),p,k,⟨?_,?_,?_,?_,rfl⟩,
    fun w => down _ _ (image_le inj (on w)) (sm w).2.2⟩
  · intro y hy
    exact (ind y).resolve_left hy
  · exact fun w => ⟨_,(sm w).1,fun x hx => on w x ((twist_ne ..).mpr hx)⟩
  · intro i
    refine ⟨_,aff i,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (transfer_ne inj y).mp hy
    rw [left x hx,inv i x hx]
  exact fun x hx => left x ((twist_ne ..).mpr hx)

theorem First.recode {q : Finset ι → F} (h : First (twist q) n r)
    (big : 3 ≤ n) (ind : Indicator q) :
    ∃ (g : Finset (ι × Bool) → F) (p : Finset ι → Finset (ι × Bool)) (k : Finset (ι × Bool) → Finset ι),
      SignCode.Realizes g q p k ∧ SparseOnes g n := by
  exact limited_recode ind (fun w => w ≤ 2^n) (fun _ _ h t => h.trans t) (h.pieces big)

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
