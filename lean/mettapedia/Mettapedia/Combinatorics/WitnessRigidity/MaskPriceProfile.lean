import Mettapedia.Combinatorics.WitnessRigidity.MaskPriceFrequency

/-!
# Identical distributions of the number of admissible masks
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
namespace TwoHalves
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {p : Word G → Bool} {ψ : Equiv.Perm G}
variable {x : Word G} {a b : NZ G}

theorem number [Nonempty (NZ G)] (h : Binary G) (hp : Alternates p) (ψ : Equiv.Perm G)
    (x : Word G) :
    multiplicity (test ψ p) 2 x = if p x = test ψ p x then 1 else Fintype.card (NZ G) := by
  have hc := faced h hp ψ
  have he := extremal h hp ψ
  split
  · exact hit_count he hc ‹_›
  rename_i hx
  have hh := (arithmetic hp he hc (by decide) hx).1
  rw [show Fintype.card (Site G) = Fintype.card (NZ G) + Fintype.card (NZ G) from
    Fintype.card_sum] at hh
  omega

theorem profile [Nonempty (NZ G)] (h : Binary G) (hp : Alternates p) (ψ : Equiv.Perm G)
    (w : ℕ → ℕ) :
    ∑ x, w (multiplicity (test ψ p) 2 x) =
      (hits p (test ψ p)).card * w 1 +
      (errors p (test ψ p)).card * w (Fintype.card (NZ G)) := by
  rw [← sum_filter_add_sum_filter_not univ (fun x => p x = test ψ p x)]
  congr 1
  · rw [sum_congr rfl (fun x hx => congrArg w ((number h hp ψ x).trans
      (ite_eq_left (mem_filter.mp hx).2))),sum_const,smul_eq_mul]
    rfl
  rw [sum_congr rfl (fun x hx => congrArg w ((number h hp ψ x).trans
    (ite_eq_right (mem_filter.mp hx).2))),sum_const,smul_eq_mul]
  rfl

theorem identical [Nonempty (NZ G)] (h : Binary G) (hp : Alternates p)
    (ψ ψ' : Equiv.Perm G) (j : ℕ) :
    (univ.filter (fun x => multiplicity (test ψ p) 2 x = j)).card =
    (univ.filter (fun x => multiplicity (test ψ' p) 2 x = j)).card := by
  have he := ParityFace.total (p := p) (f := test ψ p)
  have he' := ParityFace.total (p := p) (f := test ψ' p)
  rw [exception_count h] at he he'
  have hh := Nat.add_right_cancel (he.trans he'.symm)
  let w := fun i : ℕ => if i = j then (1 : ℕ) else 0
  have eq := profile h hp ψ w
  rw [exception_count h,hh,← exception_count h p ψ',← profile h hp ψ' w] at eq
  simpa [w] using eq

end TwoHalves

end Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
