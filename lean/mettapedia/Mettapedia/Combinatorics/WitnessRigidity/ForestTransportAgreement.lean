import Mettapedia.Combinatorics.WitnessRigidity.ForestTransportReduction
import Mettapedia.Combinatorics.WitnessRigidity.ForestTransportMirror

/-!
# The small-support bound holds for every pair of laws on the common space
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
open Finset JointTest TreeTransport UniformTransport
open scoped Classical


variable {X I : Type*} [Fintype X] [Fintype I]

theorem value_on {p q : X → ℝ} (hp : Law p) (hq : Law q) {d e : X → X → ℝ}
    (h : ∀ x y, 0 < p x → 0 < q y → d x y = e x y) :
    value p q d = value p q e := by
  have hh {π} (hj : Joint p q π) : cost π d = cost π e := by
    apply sum_congr rfl
    rintro ⟨x,y⟩ _
    rcases (hj.nn (x,y)).eq_or_lt with hl|hl
    · simp [← hl]
    simp [Function.uncurry,h x y (hl.trans_le (hj.le_row _ _)) (hl.trans_le (hj.le_col _ _))]
  obtain ⟨π,hπ,he⟩ := attained hp hq d
  obtain ⟨ρ,hρ,hf⟩ := attained hp hq e
  exact le_antisymm ((value_le hp hq hρ d).trans (hh hρ).le |>.trans hf.le)
    ((value_le hp hq hπ e).trans (hh hπ).symm.le |>.trans he.le)

theorem saving_on {p q : X → ℝ} (hp : Law p) (hq : Law q) {d e : I → X → X → ℝ}
    (h : ∀ i x y, 0 < p x → 0 < q y → d i x y = e i x y) :
    saving d p q = saving e p q := by
  unfold saving gap
  congr 1
  · apply value_on hp hq
    intro x y hx hy
    exact sum_congr rfl fun i _ => by rw [h i x y hx hy]
  exact sum_congr rfl fun i _ => by rw [value_on hp hq (h i)]

def views (σ : Palette I X) (i : I) := miss (reading σ i) (reading σ i)

variable {σ : Palette I X} {p q : Bool × X → ℝ}

theorem apart_eq (hp : Law p) (hq : Law q) (ha : Apart p q) (σ : Palette I X) :
    saving (views σ) p q = saving (tests (mirror σ)) p q := by
  apply saving_on hp hq
  intro i x y hx hy
  have hn : x ≠ y := by rintro rfl; exact ha _ hx hy
  simp [views,tests,miss,two_points,hn]

theorem common_bound [Nonempty I] {m : ℕ} (hm : 0 < m)
    (h : LocalForest left (right σ) (Fintype.card I * m))
    (hp : Law p) (hq : Law q) (hs : min (live p).card (live q).card ≤ m) :
    (Fintype.card I : ℝ) * saving (views σ) p q ≤
      (Fintype.card I - 1 : ℝ) * (2 - 1 / m) := by
  rcases disjoint_witness hp hq (d := views σ) (fun i => miss_triangle _) with hz|hh
  · have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hu : (1:ℝ) / m ≤ 1 := div_le_self zero_le_one hm'
    rw [hz,mul_zero]
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos)) (by linarith)
  obtain ⟨r,s,hr,ht,ha,h₁,h₂,hl⟩ := hh
  rw [apart_eq hr ht ha σ] at hl
  exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans
    (local_bound hm (mirror_forest h) hr ht
      ((min_le_min (card_le_card h₁) (card_le_card h₂)).trans hs))

end Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
