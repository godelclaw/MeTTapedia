import Mettapedia.Combinatorics.WitnessRigidity.MaskPriceAdaptive

/-!
# Reward the omission of a designated position together with a second one
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
namespace TwoHalves
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {p : Word G → Bool} {ψ : Equiv.Perm G}
variable {x : Word G} {a b : NZ G}

def unitReward (a : NZ G) (s : Finset (Site G)) : ℕ :=
  if Sum.inl a ∈ s ∧ s.card = 2 then 1 else 0

def paid (a : NZ G) (Q : Word G → Finset (Site G)) :=
  ∑ x, unitReward a (Q x)

omit [Fintype G] in
theorem on_pair (a b : NZ G) : unitReward a (pair a b) = 1 := by
  simp [unitReward,pair]

omit [Fintype G] in
theorem unpaid (a : NZ G) : unitReward a ∅ = 0 := by simp [unitReward]

theorem optimal (hp : Alternates p) (ψ : Equiv.Perm G) (a : NZ G)
    {Q : Word G → Finset (Site G)} (hq : Record (test ψ p) Q) :
    paid a Q ≤ 2 * (errors p (test ψ p)).card := by
  have he : ∑ x ∈ errors p (test ψ p), unitReward a (Q x) ≤ (errors p (test ψ p)).card := by
    have hu (x : Word G) : unitReward a (Q x) ≤ 1 := by unfold unitReward; split <;> decide
    simpa using sum_le_sum (s := errors p (test ψ p)) (fun x _ => hu x)
  rw [paid,savings hp hq _ (unpaid a),two_mul]
  exact Nat.add_le_add he he

theorem adaptive (h : Binary G) (hp : Alternates p) (ψ : Equiv.Perm G) (a : NZ G) :
    ∃ u : QueryTree (Site G) Bool Bool (Fintype.card (Site G)),
      Fresh ∅ u ∧ Solves (Value (test ψ p)) u ∧
        paid a (omitted u) = 2 * (errors p (test ψ p)).card := by
  obtain ⟨u,hu,hv,hw⟩ := choose_pair h hp ψ a
  refine ⟨u,hu,hv,?_⟩
  have he (x : Word G) (hx : x ∈ errors p (test ψ p)) : unitReward a (omitted u x) = 1 := by
    rw [hw x ((mem_error x).mp hx),on_pair]
  rw [paid,savings hp (record_of_tree (fun _ _ z => z) hv) _ (unpaid a),sum_congr rfl he]
  simp [two_mul]

theorem at_error (h : Binary G) (hp : Alternates p) (hx : p x ≠ test ψ p x)
    (a : NZ G) (s : Finset (Site G)) :
    unitReward a (leave (test ψ p) s x) =
      if pair a (mate ψ a (left x)) = s then 1 else 0 := by
  have hh := matched h hp hx a
  by_cases he : pair a (mate ψ a (left x)) = s
  · subst s
    rw [leave,ite_eq_left hh.2,on_pair,ite_eq_left rfl]
  rw [ite_eq_right he,leave]
  split
  · rename_i hs
    unfold unitReward
    apply ite_eq_right
    rintro ⟨hi,hc⟩
    exact incompatible hp (extremal h hp ψ) hh.1 hc
      (show Sum.inl a ∈ pair a (mate ψ a (left x)) by simp [pair]) hi he x hh.2 hs
  exact unpaid _

end TwoHalves

end Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
