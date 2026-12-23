import Mettapedia.Combinatorics.WitnessRigidity.ParityFaceCover
import Mathlib.Data.Nat.Prime.Basic
import Mettapedia.Algebra.QuantaleWeakness

/-!
# Bennett weakness forces a power of two

The completion worlds here are masks of a specified size. Histories
that find the same mask count as a single world.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ParityFace
open Finset LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} {p f : (I → Bool) → Bool}
variable [Fintype I] [DecidableEq I] {d : ℕ}

open Mettapedia.Algebra.QuantaleWeakness

def multiplicity (f : (I → Bool) → Bool) (d : ℕ) (x : I → Bool) :=
  bennettWeakness (choices f d x)

omit [DecidableEq I] in
theorem hit_count (h : Extremal p f d) (hc : Faced f d) {x : I → Bool}
    (hx : p x = f x) : multiplicity f d x = 1 := by
  simp [multiplicity,bennettWeakness,singleton_choice h hc hx]

theorem arithmetic (hp : Alternates p) (h : Extremal p f d) (hc : Faced f d)
    (hd : 0 < d) {x : I → Bool} (hx : p x ≠ f x) :
    multiplicity f d x * d = Fintype.card I ∧
    (multiplicity f d x + 1) * (errors p f).card = 2 ^ Fintype.card I := by
  have he : multiplicity f d x * d = Fintype.card I := error_count hp h hc hx
  refine ⟨he,?_⟩
  apply Nat.eq_of_mul_eq_mul_right hd
  rw [(equality hp hc.many).mpr h, mul_comm (multiplicity f d x + 1),
    mul_assoc,add_mul,he,one_mul]

theorem necessary (hp : Alternates p) (h : Extremal p f d) (hc : Faced f d)
    (hd : 0 < d) :
    ∃ m : ℕ, m ≤ Fintype.card I ∧ Fintype.card I = (2^m - 1) * d ∧
      ∀ x, p x ≠ f x → multiplicity f d x = 2^m - 1 := by
  have he := (equality hp hc.many).mpr h
  have hn : 0 < (errors p f).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at he
    exact (by positivity : 0 < 2 ^ Fintype.card I * d).ne he.symm
  obtain ⟨x,hx⟩ := card_pos.mp hn
  obtain ⟨ha,hb⟩ := arithmetic hp h hc hd ((mem_error x).mp hx)
  obtain ⟨m,hm,hw⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show multiplicity f d x + 1 ∣ 2 ^ Fintype.card I from ⟨_,hb.symm⟩)
  have heq : 2^m - 1 = multiplicity f d x := by omega
  refine ⟨m,hm,by rw [heq,ha],fun y hy => ?_⟩
  rw [heq]
  exact Nat.eq_of_mul_eq_mul_right hd ((arithmetic hp h hc hd hy).1.trans ha.symm)

end Mettapedia.Combinatorics.WitnessRigidity.ParityFace
