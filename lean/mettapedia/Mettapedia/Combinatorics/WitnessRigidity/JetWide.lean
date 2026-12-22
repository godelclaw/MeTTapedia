import Mettapedia.Combinatorics.WitnessRigidity.JetMean
import Mettapedia.Combinatorics.WitnessRigidity.JetOrder

/-!
# Weighted observations and refinement

The test is a formal polynomial. No nonvanishing hypothesis on its
values as a function is needed.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Jet
open Finset MvPolynomial
open scoped Classical

variable {n k : ℕ} {Y Z : Type*}

def Wide (f : Point n → Y) : Prop :=
  ∀ (p : Test n), p ≠ 0 → ∀ w : Y → ℚ, (∀ y, 0 ≤ w y) → Pays p (w ∘ f) →
    2^n * rate p.totalDegree ≤ ∑ y ∈ univ.image f, w y

theorem origin (f : Point 0 → Y) : Wide f := by
  intro p h w b t
  have v : eval (0 : Point 0) p ≠ 0 := by
    intro z
    apply h
    have e : (C : F →+* Test 0).comp (eval (0 : Point 0)) = RingHom.id _ := by
      apply ringHom_ext
      · intro a; simp
      exact fun i => Fin.elim0 i
    calc p = C (eval (0 : Point 0) p) := (DFunLike.congr_fun e p).symm
         _ = 0 := by rw [z,map_zero]
  have l := t 0 0 (by rw [shift_zero]; exact v)
  simp [pay] at l
  have u := rate_anti (Nat.zero_le p.totalDegree)
  rw [show rate 0 = 1 by simp [rate]] at u
  rw [pow_zero,one_mul]
  exact (u.trans l).trans (single_le_sum (fun y _ => b y) (mem_image_of_mem f (mem_univ _)))

theorem Wide.count {f : Point n → Y} (h : Wide f) :
    2^n ≤ #(univ.image f) := by
  have e := h 1 one_ne_zero (fun _ => 1) (fun _ => zero_le_one) (by
    intro x d _
    exact pow_le_one₀ (by norm_num) (by norm_num))
  simp [rate] at e
  exact_mod_cast e

def part (g : Point k → Z) (read : Z → Y) (w : Z → ℚ) (y : Y) : ℚ :=
  ∑ z ∈ (univ.image g).filter (fun z => read z = y), w z

theorem part_nonneg (g : Point k → Z) (read : Z → Y) {w : Z → ℚ}
    (b : ∀ z, 0 ≤ w z) (y : Y) : 0 ≤ part g read w y :=
  sum_nonneg fun z _ => b z

theorem disjoint (g : Point k → Z) (read : Z → Y) {w : Z → ℚ}
    (b : ∀ z, 0 ≤ w z) (s : Finset Y) :
    ∑ y ∈ s, part g read w y ≤ ∑ z ∈ univ.image g, w z := by
  unfold part
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun z _ => ?_
  simp only [sum_ite_eq]
  split <;> [exact le_rfl;exact b _]

theorem subpart {I : Type*} [Fintype I] (g : Point k → Z) (read : Z → Y)
    {w : Z → ℚ} (b : ∀ z, 0 ≤ w z) (y : Y) (v : I → Point k)
    (e : ∀ i, read (g (v i)) = y) :
    ∑ z ∈ univ.image (g ∘ v), w z ≤ part g read w y := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => b z)
  intro z a
  obtain ⟨i,_,rfl⟩ := mem_image.mp a
  exact mem_filter.mpr ⟨mem_image_of_mem g (mem_univ _),e i⟩

theorem Wide.refine {f : Point n → Y} (h : Wide f)
    (g : Point (n+k) → Z) (read : Z → Y)
    (lift : ∀ (p : Test (n+k)), p ≠ 0 → ∀ w : Z → ℚ, (∀ z, 0 ≤ w z) →
      Pays p (w ∘ g) → ∃ (q : Test n) (c : ℚ), q ≠ 0 ∧ 0 < c ∧
        2^k * rate p.totalDegree ≤ rate q.totalDegree * c ∧
        Pays q (fun x => part g read w (f x) / c)) : Wide g := by
  intro p a w b t
  obtain ⟨q,c,z,v,l,r⟩ := lift p a w b t
  have u := h q z (fun y => part g read w y / c)
    (fun y => div_nonneg (part_nonneg _ _ b y) v.le) r
  simp_rw [div_eq_mul_inv] at u
  rw [← sum_mul,← div_eq_mul_inv] at u
  rw [pow_add,mul_assoc]
  refine (mul_le_mul_of_nonneg_left l (by positivity)).trans ?_
  rw [← mul_assoc]
  exact ((le_div_iff₀ v).mp u).trans (disjoint g read b _)

end Mettapedia.Combinatorics.WitnessRigidity.Jet
