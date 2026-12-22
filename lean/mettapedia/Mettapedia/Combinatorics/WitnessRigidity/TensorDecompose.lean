import Mettapedia.Combinatorics.WitnessRigidity.TensorSplit
import Mettapedia.Combinatorics.WitnessRigidity.TensorIndependent

/-!
# Every bound on a refinement factors through a single fibre
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Tensor
open Finset MvPolynomial
open scoped Classical
open Jet Mass

variable {n k : ℕ}

variable {Y Z : Type*}

theorem Bound.factor {f : Point n → Y} {g : Point (n+k) → Z} {c : ℚ}
    (l : Bound g c) (read : Z → Y)
    (old : ∀ x t, read (g (join x t)) = f x) :
    ∃ (x : Point n) (a b : ℚ), Bound f a ∧ Bound (g ∘ join x) b ∧ a*b ≤ c := by
  have cp := l.pos
  obtain ⟨t,w,h,i,v⟩ := l
  obtain ⟨q,r,j,d⟩ := t.factor (n := n) (k := k)
  let W := part g read w
  have lo (x : Point n) := subpart g read h (f x) (join x) (old x)
  have pay (x : Point n) (u : Point k) : (r x).load u ≤ w ((g ∘ join x) u) :=
    ((d x).2 u).trans (i _)
  have wp (x : Point n) : 0 < W (f x) := (total_pos h (pay x)).trans_le (lo x)
  let ratio (x : Point n) := W (f x) / q.load x
  obtain ⟨x,_,m⟩ := exists_min_image univ ratio univ_nonempty
  have pos : 0 < ratio x := div_pos (wp x) (q.load_pos x)
  let a := (∑ y ∈ univ.image f, W y) / ratio x / q.cost
  refine ⟨x,a,ratio x,⟨q,fun y => W y / ratio x,?_,?_,?_⟩,
    ⟨r x,w,h,pay x,?_⟩,?_⟩
  · exact fun y => div_nonneg (part_nonneg _ _ h _) pos.le
  · intro y
    refine (le_div_iff₀ pos).mpr ?_
    rw [mul_comm]
    exact (le_div_iff₀ (q.load_pos y)).mp (m y (mem_univ _))
  · unfold a
    rw [div_mul_cancel₀ _ q.cost_pos.ne']
    simp_rw [div_eq_mul_inv]
    rw [sum_mul]
  · refine (lo x).trans ?_
    calc
      _ = ratio x * q.load x := (div_mul_cancel₀ _ (q.load_pos x).ne').symm
      _ ≤ ratio x * (r x).cost := mul_le_mul_of_nonneg_left (d x).1 pos.le
  · unfold a
    rw [div_right_comm,div_mul_cancel₀ _ pos.ne']
    exact (div_le_iff₀ q.cost_pos).mpr ((disjoint g read h _).trans
      (v.trans (mul_le_mul_of_nonneg_left j cp.le)))

theorem Bound.relabel {f : Point n → Y} {g : Point n → Z} {a : ℚ}
    (h : Bound f a) (l : Z → Y) (e : ∀ x, f x = l (g x)) (u : Function.Injective l) :
    Bound g a := by
  obtain ⟨t,w,r,p,c⟩ := h
  refine ⟨t,w ∘ l,fun _ => r _,fun x => ?_,?_⟩
  · simpa only [e,Function.comp_apply] using p x
  rw [show f = l ∘ g from funext e,image_comp,sum_image u.injOn] at c
  exact c

theorem Bound.iff_cross {f : Point n → Y} {g : Point k → Z} {c : ℚ} :
    Bound (Tensor.cross f g) c ↔ ∃ a b, Bound f a ∧ Bound g b ∧ a*b ≤ c := by
  constructor
  · intro l
    obtain ⟨x,a,b,h,r,d⟩ := l.factor (f := f) Prod.fst (fun x t => by rw [cross_join])
    refine ⟨a,b,h,r.relabel (fun z => (f x,z)) (cross_join f g x) ?_,d⟩
    exact fun _ _ i => congrArg Prod.snd i
  rintro ⟨a,b,h,r,d⟩
  obtain ⟨t,w,l,i,v⟩ := h.cross r
  exact ⟨t,w,l,i,v.trans (mul_le_mul_of_nonneg_right d t.cost_pos.le)⟩

end Mettapedia.Combinatorics.WitnessRigidity.Tensor
