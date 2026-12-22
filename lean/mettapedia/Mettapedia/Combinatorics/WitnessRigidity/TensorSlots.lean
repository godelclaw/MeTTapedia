import Mettapedia.Combinatorics.WitnessRigidity.TensorScale
import Mettapedia.Combinatorics.WitnessRigidity.TensorDecompose

/-!
# An operational meaning for the test bound
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Tensor
open Finset MvPolynomial
open scoped Classical
open Jet Mass

variable {n k : ℕ}

variable {Y Z : Type*} {f : Point n → Y} {a : ℚ}

/-- Every slot identifies the old output. For a fixed input, slots must
be distinct. Inputs with the same old output may reuse a slot. -/
def Slots (f : Point n → Y) (a : ℚ) (Z : Type*) : Prop :=
  ∃ (t : Trial n) (D : ℕ) (s : Finset Z) (read : Z → Y) (A : Point n → Finset Z),
    0 < D ∧ (∀ x, A x ⊆ s) ∧ (∀ x z, z ∈ A x → read z = f x) ∧
    (∀ x, #(A x) * t.cost = D * t.load x) ∧ (#s : ℚ) ≤ D * a

theorem Slots.bound (v : Slots f a Z) : Bound f a := by
  obtain ⟨t,D,s,read,A,j,u,i,l,h⟩ := v
  let c (y : Y) := #(s.filter (fun z => read z = y))
  have p : 0 < (D : ℚ) := by exact_mod_cast j
  refine ⟨t,fun y => c y * t.cost / D,
    fun y => div_nonneg (mul_nonneg (Nat.cast_nonneg _) t.cost_pos.le) p.le,?_,?_⟩
  · intro x
    have e : #(A x) ≤ c (f x) := card_le_card fun z r => mem_filter.mpr ⟨u x r,i x z r⟩
    rw [le_div_iff₀ p,mul_comm,← l]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) t.cost_pos.le
  have b : ∑ y ∈ univ.image f, c y ≤ #s :=
    (sum_card_fiberwise_eq_card_filter _ _ _).trans_le (card_filter_le _ _)
  have b' : ∑ y ∈ univ.image f, (c y : ℚ) ≤ (#s : ℚ) := by exact_mod_cast b
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,← sum_mul,← div_eq_mul_inv,div_le_iff₀ p]
  exact (mul_le_mul_of_nonneg_right (b'.trans h) t.cost_pos.le).trans_eq (by ring)

theorem Bound.slots (v : Bound f a) : Slots f a (Y × ℕ) := by
  obtain ⟨t,w,i,h,l⟩ := v
  obtain ⟨D,j,c,d,p,q⟩ := clear (univ.image f) w i t
  have b : 0 < (D : ℚ) := by exact_mod_cast j
  have e (x : Point n) : d x ≤ c (f x) := by
    apply Nat.cast_le (α := ℚ) |>.mp
    apply le_of_mul_le_mul_right _ t.cost_pos
    rw [q,p _ (mem_image_of_mem _ (mem_univ _))]
    exact mul_le_mul_of_nonneg_left (h _) b.le
  let block (y : Y) (r : ℕ) := ({y} : Finset Y) ×ˢ range r
  let s := (univ.image f).biUnion fun y => block y (c y)
  refine ⟨t,D,s,Prod.fst,fun x => block (f x) (d x),j,?_,?_,?_,?_⟩
  · intro x z r
    obtain ⟨g,m⟩ := mem_product.mp r
    exact mem_biUnion.mpr ⟨f x,mem_image_of_mem _ (mem_univ _),
      mem_product.mpr ⟨g,mem_range.mpr ((mem_range.mp m).trans_le (e x))⟩⟩
  · exact fun _ _ r => mem_singleton.mp (mem_product.mp r).1
  · intro x
    simpa [block] using q x
  have count : #s ≤ ∑ y ∈ univ.image f, c y := by
    refine card_biUnion_le.trans ?_
    simp [block]
  apply le_of_mul_le_mul_right _ t.cost_pos
  have r : (#s : ℚ) ≤ ∑ y ∈ univ.image f, (c y : ℚ) := by exact_mod_cast count
  refine (mul_le_mul_of_nonneg_right r t.cost_pos.le).trans ?_
  rw [sum_mul,sum_congr rfl p,← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left l b.le

theorem slots_iff : Slots f a (Y × ℕ) ↔ Bound f a := ⟨Slots.bound,Bound.slots⟩

theorem slots_cross {g : Point k → Z} :
    Slots (cross f g) a ((Y × Z) × ℕ) ↔
      ∃ b c, Slots f b (Y × ℕ) ∧ Slots g c (Z × ℕ) ∧ b*c ≤ a := by
  simp only [slots_iff,Bound.iff_cross]

end Mettapedia.Combinatorics.WitnessRigidity.Tensor
