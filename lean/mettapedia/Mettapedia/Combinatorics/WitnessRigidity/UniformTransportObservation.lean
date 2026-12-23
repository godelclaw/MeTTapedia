import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportMaximum
import Mettapedia.Combinatorics.WitnessRigidity.ObservationLawMatch

/-!
# Revealing which reading has to agree

The marginal laws of each reading can agree even if the two complete
records have disjoint supports.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
open Finset JointTest TreeTransport
open scoped Classical


open ObservationLaw

variable {X Y Z : Type*}

def miss (f : X → Z) (g : Y → Z) (x : X) (y : Y) : ℝ := if f x = g y then 0 else 1

theorem unit_miss (f : X → Z) (g : Y → Z) : UnitPrice (miss f g) := by
  intro x y
  unfold miss
  split <;> norm_num

theorem integral_miss (f : X → Z) (g : Y → Z) : Integral (miss f g) := by
  intro x y
  unfold miss
  split
  · exact ⟨0,by simp⟩
  exact ⟨1,by simp⟩

theorem ultra_miss (f : X → Z) : Ultra (miss f f) := by
  refine ⟨fun x => by simp [miss],fun x y => by simp [miss,eq_comm],?_⟩
  intro x y z
  rw [le_max_iff]
  unfold miss
  split_ifs <;> grind

variable [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}
variable {f : X → Z} {g : Y → Z}

theorem miss_zero (hj : Joint p q π) : cost π (miss f g) = 0 ↔ Agrees π f g := by
  constructor
  · intro h x y hp
    by_contra hn
    have hh : π (x,y) * miss f g x y ≤ cost π (miss f g) :=
      single_le_sum (f := fun z => π z * Function.uncurry (miss f g) z)
        (fun z _ => mul_nonneg (hj.nn z) ((unit_miss f g) _ _).1) (mem_univ _)
    rw [h] at hh
    exact hp.not_ge (by simpa [miss,hn] using hh)
  intro h
  apply sum_eq_zero
  rintro ⟨x,y⟩ _
  rcases (hj.nn (x,y)).eq_or_lt with he|he
  · simp [← he]
  simp [miss,h x y he]

theorem value_zero (hp : Law p) (hq : Law q) :
    value p q (miss f g) = 0 ↔ Equal p q f g := by
  constructor
  · intro h
    obtain ⟨π,hπ,he⟩ := attained hp hq (miss f g)
    exact agree_equal hπ ((miss_zero hπ).mp (he.trans h))
  intro h
  obtain ⟨π,hπ,ha⟩ := (equal_iff hp.nn hq.nn).mp h
  exact le_antisymm ((value_le hp hq hπ _).trans ((miss_zero hπ).mpr ha).le)
    (value_nn hp hq (fun x y => (unit_miss f g x y).1))

theorem common_entry (hp : Law p) (hq : Law q) (h : Equal p q f g)
    {x : X} {y : Y} (hx : 0 < p x) (hy : 0 < q y) (he : f x = g y) :
    ∃ π, Joint p q π ∧ cost π (miss f g) = 0 ∧ 0 < π (x,y) := by
  obtain ⟨hj,ha⟩ := plan_of_equal hp.nn hq.nn h
  refine ⟨_,hj,(miss_zero hj).mpr ha,?_⟩
  simpa [matchMass,he] using div_pos (mul_pos hx hy) (hx.trans_le (le_mass hp.nn f x))


end Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
