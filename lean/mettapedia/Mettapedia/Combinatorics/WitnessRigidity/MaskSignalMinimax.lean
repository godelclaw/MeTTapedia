import Mettapedia.Combinatorics.WitnessRigidity.MaskSignalRecover

/-!
# The exact multiplicative error drops to one in a single read
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
open MaskPrice MaskPrice.TwoHalves
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {p f : Word G → Bool} {ψ : Equiv.Perm G}
variable {a : NZ G} {j k n b : ℕ} {c : ℝ}

theorem minimax (h : Binary G) (hp : Alternates p) (hsize : Fintype.card G = 2 * n^2)
    (hc : Comparison p ψ a (n^2) b) (hs : Separation (test (Equiv.refl G) p) (test ψ p) k)
    (hk : 2*k + 2 = Fintype.card (Site G)) (hpos : 0 < k) :
    Estimable p a j c ↔ (if j < k then (n : ℝ) else 1) ≤ c := by
  by_cases hj : j < k
  · rw [ite_eq_left hj]
    exact ⟨necessary hc (hs.2.1.1 j hj),constant_estimate h hp hsize⟩
  rw [ite_eq_right hj]
  exact ⟨one_le h hp,fun ha => (exact_recovery h hp hk hpos ha).mono (not_lt.mp hj)⟩

open MaskPrice.TwoHalves.Twist

theorem jump (r : ℕ) (hr : 0 < r) :
    ∃ p : Word (Mix (V r)) → Bool, Alternates p ∧
      ∀ (reads : ℕ) (factor : ℝ),
        Estimable p (axis (V r)) reads factor ↔
          (if reads < 2 * 4^r - 2 then (2 : ℝ)^r else 1) ≤ factor := by
  obtain ⟨p,b,hp,hc,hs⟩ := family r hr
  have he : 1 < 4^r := Nat.one_lt_pow (by omega) (by decide)
  have heq : 4^r = (2^r)^2 := by rw [pow_right_comm]; rfl
  have hh : Binary (Mix (V r)) := by
    apply Twist.binary
    intro x
    funext i
    exact (by decide : ∀ a : ZMod 2, a+a = 0) (x i)
  have hs' : Fintype.card (Mix (V r)) = 2 * (2^r)^2 := by rw [group_size,heq]
  have ht := heq ▸ hc
  refine ⟨p,hp,fun j c => ?_⟩
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    (minimax (j := j) (c := c) hh hp hs' ht hs (by rw [sites,group_size]; omega) (by omega))

end Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
