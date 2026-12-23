import Mettapedia.Combinatorics.WitnessRigidity.ObservationLawWitness

/-!
# All inspection budgets, with the same plan

A menu can contain overlapping sets of coordinates. Static tests fix
one set per comparison. In the stronger test an observer can select
any allowed set using the entire left endpoint.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y] {A : I → Type*}
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}
variable {f : X → ∀ i, A i} {g : Y → ∀ i, A i}
variable [Fintype I]
variable {J : Type*} {M : J → Finset I → Prop} {b : J → ℝ}

def Fixed (f : X → ∀ i, A i) (g : Y → ∀ i, A i) (π : X × Y → ℝ)
    (M : J → Finset I → Prop) (b : J → ℝ) :=
  ∀ j s, M j s → error f g π s ≤ b j

def Adaptive (f : X → ∀ i, A i) (g : Y → ∀ i, A i) (π : X × Y → ℝ)
    (M : J → Finset I → Prop) (b : J → ℝ) :=
  ∀ j (Q : X → Finset I), (∀ x, M j (Q x)) → mean π (bit (caught f g Q)) ≤ b j

def Prices (δ : ℝ) (M : J → Finset I → Prop) (b : J → ℝ) :=
  ∃ u : I → ℝ, Law u ∧ ∀ j s, M j s → δ * weight u s ≤ b j

omit [Fintype I] in
theorem Adaptive.fixed (h : Adaptive f g π M b) : Fixed f g π M b :=
  fun j s hs => h j (fun _ => s) (fun _ => hs)

theorem Fixed.prices [Nonempty I] (hp : Law p) (hπ : Joint p q π)
    (h : Fixed f g π M b) : Prices (gap p q f g) M b := by
  obtain ⟨u,hu,he⟩ := lower_profile hp hπ f g
  exact ⟨u,hu,fun j s hs => (he s).trans (h j s hs)⟩

theorem Prices.realize (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (hc : Prices (gap p q f g) M b) :
    ∃ π, Joint p q π ∧ Adaptive f g π M b := by
  obtain ⟨u,hu,hb⟩ := hc
  obtain ⟨π,hπ,he⟩ := allocate hp hq h hu
  refine ⟨π,hπ,?_⟩
  intro j Q hQ
  rw [he]
  obtain ⟨x₀,_⟩ := hp.exists_le 0 (by simp)
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun z => weight u (Q z)) univ_nonempty
  refine (mean_mono (rest_nn hp.nn q f g) (g := fun _ => weight u (Q x))
    (fun z => hx z (mem_univ z))).trans ?_
  unfold mean
  rw [← sum_mul]
  exact hb j _ (hQ x)

theorem menus [Nonempty I] (hp : Law p) (hq : Law q) (h : Deletions p q f g) :
    ((∃ π, Joint p q π ∧ Fixed f g π M b) ↔ Prices (gap p q f g) M b) ∧
    ((∃ π, Joint p q π ∧ Adaptive f g π M b) ↔ Prices (gap p q f g) M b) := by
  refine ⟨⟨fun ⟨_,hπ,hf⟩ => hf.prices hp hπ,?_⟩,
    ⟨fun ⟨_,hπ,ha⟩ => ha.fixed.prices hp hπ,Prices.realize hp hq h⟩⟩
  intro hc
  obtain ⟨π,hπ,ha⟩ := hc.realize hp hq h
  exact ⟨π,hπ,ha.fixed⟩

end Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
