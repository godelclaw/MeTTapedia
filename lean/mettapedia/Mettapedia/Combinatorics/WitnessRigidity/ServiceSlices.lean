import Mettapedia.Combinatorics.WitnessRigidity.ServiceTight

/-!
# Tightness after serving the first coordinate
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}
variable {X' Z' Y' : Type*} [Fintype X'] [Fintype Z'] [Preorder Y']
variable {d' : X' → Y'} {s' : Z' → Y'} {p' q' : ℕ} {a : Finset (X × X')}

def flip (u : Finset (X × X')) := u.map (Equiv.prodComm _ _).toEmbedding

def fiber (u : Finset (X × X')) (y : X') := univ.filter (fun x => (x,y) ∈ u)

omit [Fintype X] [Fintype X'] in
theorem mem_flip {x : X} {y : X'} : (y,x) ∈ flip a ↔ (x,y) ∈ a := by
  simp [flip]

omit [Fintype X'] in
theorem mem_fiber {x : X} {y : X'} : x ∈ fiber a y ↔ (x,y) ∈ a := by
  simp [fiber]

omit [Fintype X] [Fintype X'] in
theorem flip_card (a : Finset (X × X')) : (flip a).card = a.card := card_map _

theorem fiber_card (a : Finset (X × X')) : a.card = ∑ y, (fiber a y).card := by
  have he : a = univ.filter (fun b => b ∈ a) := by ext; simp
  conv => lhs;rw [he,card_filter,Fintype.sum_prod_type,sum_comm]
  simp only [fiber,card_filter]

/-- Serve the first coordinate of each request and rotate the pair. -/
def step (d : X → Y) (s : Z → Y) (u : Finset (X × X')) :=
  univ.filter (fun t : X' × Z => t.2 ∈ access d s (fiber u t.1))

theorem mem_step {z : Z} {y : X'} :
    (y,z) ∈ step d s a ↔ ∃ x, (x,y) ∈ a ∧ d x ≤ s z := by
  simp [step,mem_access,mem_fiber]

theorem step_card (d : X → Y) (s : Z → Y) (a : Finset (X × X')) :
    (step d s a).card = ∑ y, (access d s (fiber a y)).card := by
  have he (y) : fiber (flip (step d s a)) y = access d s (fiber a y) := by
    ext z
    simp [mem_fiber,mem_flip,mem_step,mem_access]
  rw [← flip_card,fiber_card]
  simp only [he]

theorem step_bound (h : Factor d s p q) (a : Finset (X × X')) :
    a.card*q ≤ (step d s a).card*p := by
  rw [step_card,fiber_card,sum_mul,sum_mul]
  exact sum_le_sum fun _ _ => factor_hall.mp h _

theorem step_eq (h : Factor d s p q) (a : Finset (X × X')) :
    a.card*q = (step d s a).card*p ↔ ∀ y, Tight d s p q (fiber a y) := by
  rw [step_card,fiber_card,sum_mul,sum_mul,
    sum_eq_sum_iff_of_le (fun y (_ : y ∈ univ) => factor_hall.mp h (fiber a y))]
  simp [Tight]

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
