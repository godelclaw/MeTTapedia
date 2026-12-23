import Mettapedia.Combinatorics.WitnessRigidity.JointTestEvent
import Mettapedia.Combinatorics.WitnessRigidity.JointTestRegion

/-!
# Local optimality for transportation costs

Swapping the targets of two shipments preserves both marginal laws. We
keep track of strict preferences. Indifferences can be resolved later.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
open Finset JointTest
open scoped Classical


variable {X Y : Type*}

def Prefers (d : X → Y → ℝ) (x : X) (y : Y) (u : X) (v : Y) : Prop :=
  d x y + d u v < d x v + d u y

def Aligned (d e : X → Y → ℝ) : Prop :=
  ∀ x y u v, Prefers d x y u v → ¬ Prefers e x v u y

def Stable (π : X × Y → ℝ) (d : X → Y → ℝ) : Prop :=
  ∀ x y u v, 0 < π (x,y) → 0 < π (u,v) → ¬ Prefers d x v u y

variable [Fintype X] [Fintype Y]

def cost (π : X × Y → ℝ) (d : X → Y → ℝ) : ℝ := mean π (Function.uncurry d)

def Best (p : X → ℝ) (q : Y → ℝ) (π : X × Y → ℝ) (d : X → Y → ℝ) : Prop :=
  ∀ ρ, Joint p q ρ → cost π d ≤ cost ρ d

variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ} {d : X → Y → ℝ}

theorem attains (hp : Law p) (hq : Law q) (d : X → Y → ℝ) :
    ∃ π, Joint p q π ∧ Best p q π d := by
  have he (ρ : X × Y → ℝ) : ρ ∈ region p q 0 ↔ Joint p q ρ := by
    simp [region, mean]
  have hn : (region p q 0).Nonempty := ⟨_,(he _).mpr (independent hp hq)⟩
  have hc : Continuous (fun ρ => cost ρ d) :=
    continuous_finsetSum _ fun z _ => (continuous_apply z).mul continuous_const
  obtain ⟨π,hπ,h⟩ := (compact_region _).exists_isMinOn hn hc.continuousOn
  exact ⟨π,(he π).mp hπ,fun ρ hρ => h ((he ρ).mpr hρ)⟩

def atom {A : Type*} (x : A) (a : ℝ) : A → ℝ := fun y => if y = x then a else 0

theorem atom_cost (x : X) (y : Y) (a : ℝ) :
    cost (atom (x,y) a) d = a * d x y := by
  simp [cost, mean, atom, ite_mul]

theorem cost_add (π ρ : X × Y → ℝ) (d : X → Y → ℝ) :
    cost (π+ρ) d = cost π d + cost ρ d := by
  simp [cost,mean,add_mul,sum_add_distrib]

theorem cost_sub (π ρ : X × Y → ℝ) (d : X → Y → ℝ) :
    cost (π-ρ) d = cost π d - cost ρ d := by
  simp [cost,mean,sub_mul,sum_sub_distrib]

def swap (π : X × Y → ℝ) (x : X) (y : Y) (u : X) (v : Y) (a : ℝ) :=
  π - atom (x,y) a - atom (u,v) a + atom (x,v) a + atom (u,y) a

theorem swapped (h : Joint p q π) {x u : X} {y v : Y} {a : ℝ}
    (ha : 0 ≤ a) (h₁ : a ≤ π (x,y)) (h₂ : a ≤ π (u,v)) (hne : x ≠ u) :
    Joint p q (swap π x y u v a) := by
  constructor
  · intro z
    have hz (t : X × Y) : 0 ≤ atom t a z := by unfold atom; split <;> simp [ha]
    apply add_nonneg _ (hz _)
    apply add_nonneg _ (hz _)
    by_cases hxy : z = (x,y)
    · simp [hxy,atom,hne,h₁]
    by_cases huv : z = (u,v)
    · subst z
      simp [atom,hne.symm,h₂]
    simp [atom,hxy,huv,h.nn z]
  · intro i
    simp [swap,atom,sum_add_distrib,sum_sub_distrib,h.row,ite_and]
    ring
  · intro j
    simp [swap,atom,sum_add_distrib,sum_sub_distrib,h.col,ite_and]

theorem Best.stable (hb : Best p q π d) (h : Joint p q π) : Stable π d := by
  intro x y u v hx hu hf
  have hne : x ≠ u := by
    rintro rfl
    unfold Prefers at hf
    linarith
  let a := min (π (x,y)) (π (u,v))
  have ha : 0 < a := lt_min hx hu
  have hc := hb _ (swapped h ha.le (min_le_left _ _) (min_le_right _ _) hne)
  simp only [swap,cost_add,cost_sub,atom_cost] at hc
  exact (mul_lt_mul_of_pos_left hf ha).not_ge (by linarith)


end Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
