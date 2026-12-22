import Mettapedia.Combinatorics.WitnessRigidity.MassTrace
import Mettapedia.Combinatorics.WitnessRigidity.JetJoin

/-!
# Using one distribution of mass for every test

Each output can receive at most one unit in total. The same allocation
has to work simultaneously for all formal polynomials.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mass
open Finset
open scoped Classical
open Jet

variable {I Y : Type*} [Fintype I] {n : ℕ}

def Budget (f : I → Y) (μ : I → ℚ) : Prop :=
  ∀ y, ∑ x ∈ univ.filter (fun x => f x = y), μ x ≤ 1

def Funds (μ : Point n → ℚ) (b : ℚ) : Prop :=
  ∀ p : Test n, p ≠ 0 → b * rate p.totalDegree ≤ ∑ x, μ x * score p x

def Shared (f : Point n → Y) : Prop :=
  ∃ μ : Point n → ℚ, (∀ x, 0 ≤ μ x) ∧ Budget f μ ∧ Funds μ (2^n)

theorem Budget.charge {f : I → Y} {μ : I → ℚ} (h : Budget f μ)
    (w : Y → ℚ) (b : ∀ y, 0 ≤ w y) :
    ∑ i, μ i * w (f i) ≤ ∑ y ∈ univ.image f, w y := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image f)
    (g := f) (fun i j => mem_image_of_mem f j)]
  apply sum_le_sum
  intro y _
  calc
    _ = ∑ i ∈ univ.filter (fun i => f i = y), μ i * w y :=
      sum_congr rfl fun i a => by rw [(mem_filter.mp a).2]
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (b _) (h _)

theorem Shared.wide {f : Point n → Y} (h : Shared f) : Wide f := by
  obtain ⟨μ,a,b,c⟩ := h
  intro p z w v u
  refine (c p z).trans (le_trans ?_ (b.charge w v))
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (a x)
  obtain ⟨d,t,e⟩ := least z x
  have g := u x d t
  rw [e] at g
  exact g

theorem Shared.count {f : Point n → Y} (h : Shared f) :
    2^n ≤ #(univ.image f) := h.wide.count

theorem start (f : Point 0 → Y) : Shared f := by
  refine ⟨fun _ => 1, fun _ => zero_le_one, ?_, ?_⟩
  · intro y
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => zero_le_one))
    simp [Point]
  intro p z
  have v : MvPolynomial.eval (0 : Point 0) p ≠ 0 := by
    intro q
    apply z
    have e : (MvPolynomial.C : F →+* Test 0).comp (MvPolynomial.eval (0 : Point 0)) =
        RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp
      exact fun i => Fin.elim0 i
    calc p = MvPolynomial.C (MvPolynomial.eval (0 : Point 0) p) :=
            (DFunLike.congr_fun e p).symm
         _ = 0 := by rw [q,map_zero]
  refine le_trans ?_ (single_le_sum (f := fun x => 1 * score p x)
    (fun x _ => mul_nonneg zero_le_one (score_pos p x).le) (mem_univ 0))
  rw [pow_zero,one_mul,one_mul,score_eval v]
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem Funds.mul {μ : Point n → ℚ} {b : ℚ} (h : Funds μ b)
    (a : ∀ x, 0 ≤ μ x) (t : 0 ≤ b) {r : Test n} (u : r ≠ 0)
    {d : ℕ} (e : r.totalDegree ≤ d) :
    Funds (fun x => μ x * score r x) (b * rate d) := by
  intro p z
  have s := (MvPolynomial.totalDegree_mul r p).trans (Nat.add_le_add_right e _)
  have l := mul_le_mul_of_nonneg_left (rate_anti s) t
  rw [rate_add,← mul_assoc] at l
  refine l.trans ((h _ (mul_ne_zero u z)).trans (sum_le_sum fun x _ => ?_))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (score_mul u z x) (a x)

end Mettapedia.Combinatorics.WitnessRigidity.Mass
