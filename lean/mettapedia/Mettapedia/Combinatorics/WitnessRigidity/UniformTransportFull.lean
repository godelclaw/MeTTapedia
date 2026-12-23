import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportObservation

/-!
# Exact criterion for the largest possible penalty of two readings
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
open Finset JointTest TreeTransport
open scoped Classical


open ObservationLaw

variable {X Y Z T : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ} {d : X → Y → ℝ}

theorem cost_le_one (hp : Law p) (hj : Joint p q π) (h : UnitPrice d) :
    cost π d ≤ 1 :=
  (mean_mono hj.nn (g := fun _ => 1) (fun z => (h z.1 z.2).2)).trans
    (mean_const (hj.law hp) 1).le

theorem cost_lt_one (hp : Law p) (hj : Joint p q π) (h : UnitPrice d)
    {x : X} {y : Y} (hxy : 0 < π (x,y)) (hd : d x y < 1) : cost π d < 1 := by
  apply lt_of_lt_of_eq _ (mean_const (hj.law hp) 1)
  exact sum_lt_sum (fun z _ => mul_le_mul_of_nonneg_left (h z.1 z.2).2 (hj.nn z))
    ⟨(x,y),mem_univ _,mul_lt_mul_of_pos_left hd hxy⟩

theorem cost_lower (hp : Law p) (hj : Joint p q π) {a : ℝ}
    (h : ∀ x y, 0 < p x → 0 < q y → a ≤ d x y) : a ≤ cost π d := by
  apply le_trans (mean_const (hj.law hp) a).symm.le
  apply sum_le_sum
  rintro ⟨x,y⟩ _
  rcases (hj.nn (x,y)).eq_or_lt with he|he
  · simp [← he]
  exact mul_le_mul_of_nonneg_left
    (h x y (he.trans_le (hj.le_row _ _)) (he.trans_le (hj.le_col _ _))) he.le

variable {f : X → Z} {g : Y → Z} {u : X → T} {v : Y → T}

theorem full_miss (hp : Law p) (hq : Law q) :
    penalty (miss f g) (miss u v) p q = 1 ↔
      Equal p q f g ∧ Equal p q u v ∧
        ∀ x y, 0 < p x → 0 < q y → f x = g y → u x ≠ v y := by
  rw [full_iff hp hq (unit_miss _ _) (unit_miss _ _),value_zero hp hq,value_zero hp hq]
  constructor
  · rintro ⟨hf,hu,h⟩
    refine ⟨hf,hu,?_⟩
    intro x y hx hy ha hb
    obtain ⟨π,hπ,he,hm⟩ := common_entry hp hq hf hx hy ha
    have hl := value_le hp hq hπ (miss f g + miss u v)
    rw [h,cost_plus,he,zero_add] at hl
    exact (cost_lt_one hp hπ (unit_miss u v) hm (by simp [miss,hb])).not_ge hl
  rintro ⟨hf,hu,hh⟩
  obtain ⟨π,hπ,he⟩ := attained hp hq (miss f g + miss u v)
  refine ⟨hf,hu,le_antisymm ?_ ?_⟩
  · simpa [(value_zero hp hq).mpr hf] using unit_le hp hq (unit_miss u v) (miss f g)
  rw [← he]
  apply cost_lower hp hπ
  intro x y hx hy
  by_cases h : f x = g y
  · simp [miss,h,hh x y hx hy h]
  simp [miss,h]
  split <;> norm_num


end Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
