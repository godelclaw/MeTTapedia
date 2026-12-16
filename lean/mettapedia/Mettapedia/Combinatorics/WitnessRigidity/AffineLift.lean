import Mettapedia.Combinatorics.WitnessRigidity.Separation
import Mettapedia.Combinatorics.WitnessRigidity.SupportMaps

/-!
# Classifying small signed tables by an affine function

Over every field a table of order at least m with support strictly
between 2^m and 3·2^(m-1) is a lossless affine lift of an alternating
affine function on m+1 coordinates. The converse needs no upper bound
on the support. All maps, coefficients and recovery conditions are
specified only on the relevant support.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}
variable {S : Finset ι} {m : ℕ} {q : Finset ι → Finset ι}

/-- Alternate the sign of a function on a subcube, extending it by zero. -/
def alternatingOn (S : Finset ι) (g : Finset ι → K) (z : Finset ι) : K :=
  if z ⊆ S then (-1:K)^z.card * g z else 0

omit [Fintype ι] [DecidableEq K] in
theorem alternatingOn_ne :
    alternatingOn S g z ≠ 0 ↔ z ⊆ S ∧ g z ≠ 0 := by simp [alternatingOn]

omit [DecidableEq K] in
theorem alternatingOn_order (hg : LinearForm g) (S : Finset ι) :
    Vanishes (alternatingOn S g) (S.card-1) := by
  have he : alternatingOn S g = fun x =>
      (if x ⊆ S then (-1:K)^x.card else 0) * g x := by
    funext x; simp [alternatingOn,ite_mul]
  rw [he]
  exact (parity_on K S).mul_linear hg

omit [DecidableEq K] in
theorem Vanishes.affine_face (hf : Vanishes f m) (hs : S.card ≤ m+1) :
    ∃ g, LinearForm g ∧ face f S = alternatingOn S g := by
  let g (x : Finset ι) := face f S ∅ - ∑ j ∈ x, face f (S.erase j) ∅
  refine ⟨g,⟨face f S ∅,fun j => -face f (S.erase j) ∅,?_⟩,?_⟩
  · intro x
    simp [g,sub_eq_add_neg]
  funext x
  by_cases hx : x ⊆ S
  · have he : (-1:K)^x.card * face f S x = g x := hf.affine hs hx
    rw [alternatingOn,ite_eq_left hx,← he,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,
      one_pow,one_mul]
  · rw [alternatingOn,ite_eq_right hx,face_zero_outside f hx]

/-- Recover exactly the same signed values by mapping the support of
a single affine function back into the original cube. -/
structure AffineLift (f : Finset ι → K) (S : Finset ι)
    (g : Finset ι → K) (q : Finset ι → Finset ι) : Prop where
  linear : LinearForm g
  reads : AffineOnSupport (alternatingOn S g) q
  section_on : ∀ z, alternatingOn S g z ≠ 0 → q z ∩ S = z
  exact : transfer q (alternatingOn S g) = f

omit [DecidableEq K] in
theorem AffineLift.order (h : AffineLift f S g q) : Vanishes f (S.card-1) :=
  h.exact ▸ (alternatingOn_order h.linear S).transfer_on h.reads

omit [DecidableEq K] in
theorem AffineLift.face_eq (h : AffineLift f S g q) : face f S = alternatingOn S g := by
  rw [← h.exact]
  exact transfer_inverse (r := fun x => x ∩ S) h.section_on

theorem AffineLift.weight_eq (h : AffineLift f S g q) :
    weight f = (S.powerset.filter fun z => g z ≠ 0).card := by
  rw [← h.exact,weight_transfer (inverse_injOn (q := fun x => x ∩ S) h.section_on)]
  have he : (univ.filter fun z => alternatingOn S g z ≠ 0) =
      S.powerset.filter fun z => g z ≠ 0 := by ext; simp [alternatingOn_ne]
  exact congrArg Finset.card he

theorem SmallPivot.lift (p : SmallPivot f Y) (hi : 0 < weight (residual f Y i)) :
    ∃ g q, AffineLift f (insert i Y) g q := by
  classical
  let S := insert i Y
  let r (x : Finset ι) := x ∩ S
  have hr : Set.InjOn r {x | f x ≠ 0} := p.injective hi
  have hs : S.card ≤ Y.card + 1 := card_insert_le ..
  obtain ⟨g,hg,he⟩ := p.lower.affine_face hs
  change transfer r f = alternatingOn S g at he
  let q (z : Finset ι) := if h : ∃ x, f x ≠ 0 ∧ r x = z then h.choose else ∅
  have inv (x) (hx : f x ≠ 0) : q (r x) = x := by
    have H : ∃ u, f u ≠ 0 ∧ r u = r x := ⟨x,hx,rfl⟩
    rw [show q (r x) = H.choose from dite_eq_left H]
    exact hr H.choose_spec.1 hx H.choose_spec.2
  refine ⟨g,q,hg,?_,?_,?_⟩
  · intro j
    obtain ⟨L,hL,h⟩ := p.recover hi j
    refine ⟨L,hL,?_⟩
    intro z hz
    rw [← he,transfer_ne hr] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    rw [inv _ hx]
    exact (h _ hx).symm
  · intro z hz
    rw [← he,transfer_ne hr] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    rw [inv _ hx]
  · rw [← he]
    exact transfer_inverse inv

theorem Vanishes.lift_iff (lo : 2^m < weight f) (hi : 2*weight f < 3*2^m) :
    Vanishes f m ↔ ∃ S g q, S.card = m+1 ∧ AffineLift f S g q := by
  constructor
  · intro h
    obtain ⟨Y,p⟩ := exists_pivot (weight_pos.mp ((Nat.two_pow_pos m).trans lo))
    have hy : Y.card = m := by
      have := p.le h
      by_contra hn
      have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+1 ≤ Y.card by omega)
      rw [pow_succ] at he
      have := p.minimum
      omega
    obtain ⟨i,hi'⟩ := exists_residual (Y := Y) (f := f) (by rwa [hy])
    have sp : SmallPivot f Y := ⟨p,by rwa [hy]⟩
    obtain ⟨g,q,hq⟩ := sp.lift hi'
    exact ⟨_,_,_,by rw [card_insert_of_notMem (p.active_outside hi'),hy],hq⟩
  · rintro ⟨S,g,q,hs,hq⟩
    simpa only [hs,Nat.add_sub_cancel] using hq.order

theorem DegreeLE.lift_iff {d : ℕ} (hn : Fintype.card ι = d+m)
    (lo : 2^m < weight f) (hi : 2*weight f < 3*2^m) :
    DegreeLE f d ↔ ∃ S g q, S.card = m+1 ∧ AffineLift (twist f) S g q := by
  rw [degree_iff,hn,Nat.add_sub_cancel_left]
  exact Vanishes.lift_iff (by rwa [weight_twist]) (by rwa [weight_twist])

end Mettapedia.Combinatorics.WitnessRigidity
