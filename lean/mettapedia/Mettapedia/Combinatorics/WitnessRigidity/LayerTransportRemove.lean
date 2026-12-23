import Mettapedia.Combinatorics.WitnessRigidity.LayerTransportResolution

/-!
# Reinserting one shipment after the other readings are balanced
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw
open scoped Classical


variable {X Y Z : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {x : X} {y : Y} {a : ℝ} {f : X → Z} {g : Y → Z}

theorem atom_mass (x : X) (a : ℝ) (f : X → Z) (z : Z) :
    mass (atom x a) f z = if f x = z then a else 0 := by
  rw [mass,sum_eq_single x]
  · simp [atom]
  · intro y _ h
    simp [atom,h]
  simp

omit [Fintype X] in
theorem remove_nn (hp : ∀ z, 0 ≤ p z) (hx : a ≤ p x) :
    ∀ z, 0 ≤ (p - atom x a) z := by
  intro z
  by_cases h : z = x
  · simp [h,atom,hx]
  simp [atom,h,hp]

theorem replace_one (hp : Law p) (hq : Law q) (ha : 0 ≤ a)
    (hx : a ≤ p x) (hy : a ≤ q y) (he : Equal (p - atom x a) (q - atom y a) f g) :
    ∃ π, Joint p q π ∧ cost π (miss f g) = a * miss f g x y ∧ a ≤ π (x,y) := by
  obtain ⟨ρ,hρ,hh⟩ := (equal_iff (remove_nn hp.nn hx) (remove_nn hq.nn hy)).mp he
  have hj : Joint (atom x a) (atom y a) (atom (x,y) a) := by
    refine ⟨fun z => by unfold atom; split <;> simp [ha],?_,?_⟩
    · intro z; simp [atom,ite_and]
    intro z; simp [atom,ite_and]
  have hk := combine hρ hj
  rw [sub_add_cancel,sub_add_cancel] at hk
  exact ⟨_,hk,by rw [cost_add,(miss_zero hρ).mpr hh,atom_cost,zero_add],
    by simpa [atom] using hρ.nn (x,y)⟩

theorem match_one (hp : Law p) (hq : Law q) (ha : 0 ≤ a)
    (hx : a ≤ p x) (hy : a ≤ q y) (he : Equal p q f g) (hh : f x = g y) :
    ∃ π, Joint p q π ∧ cost π (miss f g) = 0 ∧ a ≤ π (x,y) := by
  have hu : Equal (p - atom x a) (q - atom y a) f g := by
    intro z
    rw [mass_sub,mass_sub,atom_mass,atom_mass,he z,hh]
  simpa [miss,hh] using replace_one hp hq ha hx hy hu

theorem missed_entry (hp : Law p) {π} (hj : Joint p q π) (hh : f x = g y) :
    cost π (miss f g) ≤ 1 - π (x,y) := by
  rw [le_sub_iff_add_le,← (hj.law hp).total,← sum_erase_add _ _ (mem_univ (x,y))]
  unfold cost mean
  rw [← sum_erase_add _ _ (mem_univ (x,y))]
  simp only [Function.uncurry,miss,hh,ite_true,mul_zero,add_zero]
  apply add_le_add_left
  exact sum_le_sum fun z _ => mul_le_of_le_one_right (hj.nn z) ((unit_miss f g) z.1 z.2).2

end Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
