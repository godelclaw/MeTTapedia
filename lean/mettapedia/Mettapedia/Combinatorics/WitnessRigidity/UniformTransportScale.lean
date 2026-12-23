import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportInduction

/-!
# Moving between counting and probability laws
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
open Finset JointTest TreeTransport
open scoped Classical


variable {X Y : Type*}

def uniform (s : Finset X) : X → ℝ := (s.card : ℝ)⁻¹ • mark s

theorem uniform_scale (s : Finset X) (h : s.Nonempty) :
    (s.card : ℝ) • uniform s = mark s := by
  have hh : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
  rw [uniform,smul_smul,mul_inv_cancel₀ hh,one_smul]

variable [Fintype X] [Fintype Y]

theorem uniform_law {s : Finset X} (h : s.Nonempty) : Law (uniform s) := by
  have hh : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
  refine ⟨fun x => mul_nonneg (by positivity) (mark_nn s x),?_⟩
  simp only [uniform,Pi.smul_apply,smul_eq_mul,← mul_sum,mark_sum,inv_mul_cancel₀ hh]

theorem cost_scale (a : ℝ) (π : X × Y → ℝ) (d : X → Y → ℝ) :
    cost (a • π) d = a * cost π d := by
  simp [cost,mean,mul_assoc,mul_sum]

variable {p r : X → ℝ} {q s : Y → ℝ} {π ρ : X × Y → ℝ}

theorem scale (hj : Joint p q π) {a : ℝ} (ha : 0 ≤ a) :
    Joint (a • p) (a • q) (a • π) := by
  refine ⟨fun z => mul_nonneg ha (hj.nn z),?_,?_⟩
  · intro x
    simp [← mul_sum,hj.row]
  intro y
  simp [← mul_sum,hj.col]

theorem combine (hj : Joint p q π) (hk : Joint r s ρ) :
    Joint (p+r) (q+s) (π+ρ) := by
  refine ⟨fun z => add_nonneg (hj.nn z) (hk.nn z),?_,?_⟩
  · intro x
    simp [sum_add_distrib,hj.row,hk.row]
  intro y
  simp [sum_add_distrib,hj.col,hk.col]

theorem Block.units (B : Block X Y) :
    Joint (uniform (rows B.a)) (uniform (cols B.a)) (uniform B.a) ∧
    Joint (uniform (rows B.a)) (uniform (cols B.a)) (uniform B.b) := by
  simp only [uniform,B.left.1,B.left.2,B.count]
  exact ⟨scale B.left.joint (by positivity),scale B.other (by positivity)⟩

theorem cost_mark (s : Finset (X × Y)) (d : X → Y → ℝ) :
    cost (mark s) d = ∑ z ∈ s, d z.1 z.2 := by
  simp [cost,mean,mark,ite_mul,Function.uncurry]

theorem block_unit (s : Finset (X × Y)) (d : X → Y → ℝ) (h : s.Nonempty) :
    (s.card : ℝ) * cost (uniform s) d = cost (mark s) d := by
  rw [← cost_scale,uniform_scale _ h]


end Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
