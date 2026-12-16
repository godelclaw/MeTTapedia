import Mettapedia.Combinatorics.WitnessRigidity.Evaluations
import Mettapedia.Combinatorics.WitnessRigidity.Compile
import Mettapedia.Combinatorics.WitnessRigidity.Separation

/-!
# Affine recovery from two additional coordinates

Interpolate a centered residual at chosen support points one point at
a time. Each step reads at most one more physical bit. When the points
determine the restrictions of centered forms, the resulting interpolation
is exact on the entire support.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y y x z : Finset ι}
variable {f g h : Finset ι → F} {D : Finset (Finset ι)}

theorem Centered.scale (hg : Centered f Y g) (c : F) :
    Centered f Y (fun x => g x * c) := by
  refine ⟨hg.linear.mul_right c,?_⟩
  intro u hu
  simp only [face,← mul_assoc,← sum_mul]
  change face (fun x => f x * g x) Y u * c = 0
  rw [hg.zero u hu,zero_mul]

/-- Every residual vanishes at the selected observations. -/
def Interpolates (f : Finset ι → F) (Y S : Finset ι) (D : Finset (Finset ι)) : Prop :=
  ∀ j, ∃ g L, Centered f Y g ∧ ZeroOn D g ∧ LinearForm L ∧
    ∀ a, bit F j a = L (a ∩ S) + g a

omit [Fintype ι] in
theorem LinearForm.limit {K : Type*} [Field K] {L : Finset ι → K}
    (h : LinearForm L) (S : Finset ι) : LinearForm (fun a => L (a ∩ S)) := by
  obtain ⟨c,b,e⟩ := h
  refine ⟨c,fun i => if i ∈ S then b i else 0,?_⟩
  intro a
  dsimp
  rw [e,← sum_filter]
  congr 2

variable {S : Finset ι}

theorem Interpolates.step (h : Interpolates f Y S D) (x : Finset ι) :
    ∃ T, S ⊆ T ∧ T.card ≤ S.card+1 ∧ Interpolates f Y T (insert x D) := by
  by_cases hx : ∃ i g L, Centered f Y g ∧ ZeroOn D g ∧ LinearForm L ∧
      (∀ a, bit F i a = L (a ∩ S) + g a) ∧ g x ≠ 0
  · obtain ⟨i,g,L,hg,zg,hl,el,gx⟩ := hx
    refine ⟨insert i S,subset_insert ..,card_insert_le ..,?_⟩
    intro j
    obtain ⟨u,M,hu,zu,hm,em⟩ := h j
    let c := u x / g x
    have corr := ((LinearForm.bit F i).sub (hl.limit S)).mul_right c
    refine ⟨_,_,hu.sub (hg.scale c),?_,(hm.limit S).add corr,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · dsimp [c]
        rw [mul_div_cancel₀ _ gx,sub_self]
      · simp [zu a ha,zg a ha]
    intro a
    have bi : bit F i (a ∩ insert i S) = bit F i a := by simp [bit]
    rw [inter_assoc,inter_eq_right.mpr (subset_insert i S),bi,el,em]
    ring
  refine ⟨S,Subset.refl _,Nat.le_succ _,?_⟩
  intro j
  obtain ⟨u,M,hu,zu,hm,em⟩ := h j
  refine ⟨u,M,hu,?_,hm,em⟩
  intro a ha
  rcases mem_insert.mp ha with rfl|ha
  · by_contra hn
    exact hx ⟨j,u,M,hu,zu,hm,em,hn⟩
  exact zu a ha

theorem Pivot.interpolate (p : Pivot f Y) (D : Finset (Finset ι)) :
    ∃ S, Y ⊆ S ∧ S.card ≤ Y.card + D.card ∧ Interpolates f Y S D := by
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨Y,Subset.refl _,by simp,?_⟩
    intro j
    refine ⟨_,_,p.centered_bit j,zeroOn_empty _,p.predict_linear j,?_⟩
    intro a
    rw [predict_restrict (Subset.refl Y), deviation,add_sub_cancel]
  | @insert x D hx ih =>
    obtain ⟨S,hs,hc,h⟩ := ih
    obtain ⟨T,ht,hb,k⟩ := h.step x
    exact ⟨T,hs.trans ht,by rw [card_insert_of_notMem hx]; omega,k⟩

/-- All physical bits are affine on the selected coordinates when
restricted to the support of the given table. -/
def AffineProjection {K : Type*} [Field K] (f : Finset ι → K) (S : Finset ι) : Prop :=
  ∀ j, ∃ L, LinearForm L ∧ ∀ x, f x ≠ 0 → L (x ∩ S) = bit K j x

omit [Fintype ι] in
theorem AffineProjection.injective {K : Type*} [Field K] {u : Finset ι → K}
    (a : AffineProjection u S) : Set.InjOn (fun x => x ∩ S) {x | u x ≠ 0} := by
  intro x hx z hz e
  apply ext_bit (K := K)
  intro j
  obtain ⟨L,_,h⟩ := a j
  exact (h x hx).symm.trans ((congrArg L e).trans (h z hz))

theorem Interpolates.exact (h : Interpolates f Y S D)
    (separates : ∀ g, Centered f Y g → ZeroOn D g → ¬ Live f g) : AffineProjection f S := by
  intro j
  obtain ⟨g,L,hg,zg,hl,e⟩ := h j
  refine ⟨L,hl,?_⟩
  intro a ha
  simpa only [not_live (separates g hg zg) ha,add_zero] using (e a).symm

/-- Inclusive endpoint bound, preserving any prescribed pivot. -/
theorem Pivot.plus_two (p : Pivot f Y) (t : 2 * weight f ≤ 3 * 2^Y.card) :
    ∃ S, Y ⊆ S ∧ S.card ≤ Y.card+2 ∧ AffineProjection f S := by
  obtain ⟨x,z,_,_,kill⟩ := p.two_evaluations t
  obtain ⟨S,hs,hc,h⟩ := p.interpolate {x,z}
  have := card_insert_le x ({z} : Finset (Finset ι))
  rw [card_singleton] at this
  refine ⟨S,hs,by omega,h.exact ?_⟩
  intro g hg zg
  exact kill g hg (zg x (by simp)) (zg z (by simp))

end Mettapedia.Combinatorics.WitnessRigidity
