import Mettapedia.Combinatorics.WitnessRigidity.TensorCompose

/-!
# Finite mixtures of tests and their upper bounds
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Tensor
open Finset MvPolynomial
open scoped Classical
open Jet Mass

variable {n k : ℕ}

variable {Y : Type*}

structure Trial (n : ℕ) where
  I : Type
  [finite : Fintype I]
  p : I → Test n
  w : I → ℚ
  test : ∀ i, p i ≠ 0
  pos : ∀ i, 0 < w i
  some : Nonempty I

attribute [instance] Trial.finite

def Trial.cost (t : Trial n) := ∑ i, t.w i * rate (t.p i).totalDegree
def Trial.load (t : Trial n) (x : Point n) := ∑ i, t.w i * score (t.p i) x

theorem Trial.cost_pos (t : Trial n) : 0 < t.cost :=
  sum_pos (fun i _ => mul_pos (t.pos i) (rate_pos _))
    (by let := t.some; exact univ_nonempty)

theorem Trial.load_pos (t : Trial n) (x : Point n) : 0 < t.load x :=
  sum_pos (fun i _ => mul_pos (t.pos i) (score_pos _ _))
    (by let := t.some; exact univ_nonempty)

def Bound (f : Point n → Y) (a : ℚ) : Prop :=
  ∃ (t : Trial n) (w : Y → ℚ), (∀ y, 0 ≤ w y) ∧ (∀ x, t.load x ≤ w (f x)) ∧
    ∑ y ∈ univ.image f, w y ≤ a * t.cost

theorem total_pos {f : Point n → Y} {t : Trial n} {w : Y → ℚ}
    (h : ∀ y, 0 ≤ w y) (l : ∀ x, t.load x ≤ w (f x)) :
    0 < ∑ y ∈ univ.image f, w y :=
  (t.load_pos 0).trans_le ((l 0).trans (single_le_sum (fun y _ => h y)
    (mem_image_of_mem f (mem_univ 0))))

theorem Bound.pos {f : Point n → Y} {a : ℚ} (h : Bound f a) : 0 < a := by
  obtain ⟨t,w,u,v,b⟩ := h
  exact pos_of_mul_pos_left ((total_pos u v).trans_le b) t.cost_pos.le

theorem Bound.count (f : Point n → Y) : Bound f (#(univ.image f)) := by
  let t : Trial n := ⟨Unit, fun _ => 1, fun _ => 1, fun _ => one_ne_zero,
    fun _ => one_pos, inferInstance⟩
  refine ⟨t,fun _ => 1,fun _ => zero_le_one,fun x => ?_,?_⟩
  · simpa [t,Trial.load] using score_le (1 : Test n) x
  simp [t,Trial.cost,rate]

theorem duality {f : Point n → Y} {a b : ℚ} (s : Supports f a) (h : Bound f b) :
    a ≤ b := by
  obtain ⟨μ,p,u,r⟩ := s
  obtain ⟨t,w,l,d,v⟩ := h
  apply le_of_mul_le_mul_right _ t.cost_pos
  refine le_trans ?_ ((u.charge w l).trans v)
  calc
    _ = ∑ i, t.w i * (a * rate (t.p i).totalDegree) := by
      rw [Trial.cost,mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ ≤ ∑ i, t.w i * ∑ x, μ x * score (t.p i) x :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (r _ (t.test i)) (t.pos i).le
    _ = ∑ x, μ x * t.load x := by
      simp_rw [Trial.load,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (d x) (p x)

end Mettapedia.Combinatorics.WitnessRigidity.Tensor
