import Mettapedia.Combinatorics.WitnessRigidity.TensorPair

/-!
# Upper bounds multiply for independent observations
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Tensor
open Finset MvPolynomial
open scoped Classical
open Jet Mass

variable {n k : ℕ}

variable {Y Z : Type*}

def cross (f : Point n → Y) (g : Point k → Z) (u : Point (n+k)) : Y × Z :=
  let v := (stack n k).symm u
  (f v.1,g v.2)

theorem cross_join (f : Point n → Y) (g : Point k → Z) (x : Point n) (t : Point k) :
    cross f g (join x t) = (f x,g t) := by
  change cross f g (stack n k (x,t)) = _
  simp [cross]

theorem cross_image (f : Point n → Y) (g : Point k → Z) :
    @Finset.image _ _ (Classical.typeDecidableEq _) (cross f g) univ = (univ.image f) ×ˢ (univ.image g) := by
  let _ : DecidableEq (Y × Z) := Classical.typeDecidableEq _
  ext ⟨y,z⟩
  rw [mem_product]
  constructor
  · intro l
    obtain ⟨u,_,e⟩ := mem_image.mp l
    rw [← e]
    exact ⟨mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _)⟩
  rintro ⟨l,r⟩
  obtain ⟨x,_,rfl⟩ := mem_image.mp l
  obtain ⟨t,_,rfl⟩ := mem_image.mp r
  exact mem_image.mpr ⟨join x t,mem_univ _,cross_join _ _ _ _⟩

def Trial.pair (s : Trial n) (t : Trial k) : Trial (n+k) where
  I := s.I × t.I
  p i := both (s.p i.1) (t.p i.2)
  w i := s.w i.1 * t.w i.2
  test _ := escapes (s.test _) (t.test _)
  pos _ := mul_pos (s.pos _) (t.pos _)
  some := ⟨Classical.choice s.some,Classical.choice t.some⟩

theorem Trial.pair_cost (s : Trial n) (t : Trial k) :
    s.cost*t.cost ≤ (s.pair t).cost := by
  rw [cost,cost,cost,sum_mul_sum]
  change _ ≤ ∑ i : s.I × t.I, s.w i.1 * t.w i.2 * rate (both (s.p i.1) (t.p i.2)).totalDegree
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (both_rate _ _) (mul_pos (s.pos i) (t.pos j)).le

theorem Trial.pair_load (s : Trial n) (t : Trial k) (x : Point n) (v : Point k) :
    (s.pair t).load (join x v) ≤ s.load x * t.load v := by
  rw [load,load,load,sum_mul_sum]
  change (∑ i : s.I × t.I, s.w i.1 * t.w i.2 * score (both (s.p i.1) (t.p i.2)) (join x v)) ≤ _
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  apply le_trans _ (mul_mul_mul_comm _ _ _ _).ge
  exact mul_le_mul_of_nonneg_left (both_score (s.test i) (t.test j) x v)
    (mul_pos (s.pos i) (t.pos j)).le

theorem Bound.cross {f : Point n → Y} {g : Point k → Z} {a b : ℚ}
    (l : Bound f a) (r : Bound g b) : Bound (cross f g) (a*b) := by
  have ab := mul_pos l.pos r.pos
  obtain ⟨s,u,h,j,c⟩ := l
  obtain ⟨t,v,m,i,d⟩ := r
  refine ⟨s.pair t,fun p => u p.1 * v p.2,fun p => mul_nonneg (h _) (m _),?_,?_⟩
  · intro z
    obtain ⟨x,y,rfl⟩ := onto z
    rw [cross_join]
    exact (s.pair_load t x y).trans
      (mul_le_mul (j x) (i y) (t.load_pos _).le (h _))
  erw [cross_image f g]
  rw [sum_product,← sum_mul_sum]
  refine (mul_le_mul c d (total_pos m i).le ((total_pos h j).trans_le c).le).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (s.pair_cost t) ab.le

end Mettapedia.Combinatorics.WitnessRigidity.Tensor
