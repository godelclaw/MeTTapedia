import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderSpectrum
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Distinct congruence labels for a prescribed correction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

namespace Arithmetic

open Completion

variable {H L t l z x y u w : ℕ}

namespace Spectrum

variable {k s m M : ℕ}

namespace Bound

variable {P : ℕ → ℕ} {Y : ℕ}

structure Labels (k : ℕ) (P : ℕ → ℕ) : Prop where
  size : 2 ≤ k
  prime : ∀ i ∈ Ico 1 k, (P i).Prime
  large : ∀ i ∈ Ico 1 k, k < P i
  small : ∀ i ∈ Ico 1 k, P i ≤ k^2
  separate : Set.InjOn P (Ico 1 k : Finset ℕ)

def total (P : ℕ → ℕ) (k : ℕ) := ∏ i ∈ Ico 1 k, P i

theorem Labels.upper (h : Labels k P) : total P k ≤ (k^2)^k := by
  calc
    _ ≤ ∏ _i ∈ Ico 1 k, k^2 := prod_le_prod' h.small
    _ ≤ _ := by
      rw [prod_const,Nat.card_Ico]
      have := h.size
      exact Nat.pow_le_pow_right (by positivity) (by omega)

theorem Labels.positive (h : Labels k P) : 0 < total P k :=
  prod_pos fun i hi => (h.prime i hi).pos

theorem Labels.above (h : Labels k P) : k < total P k := by
  have he : 1 ∈ Ico 1 k := mem_Ico.mpr ⟨le_rfl,h.size⟩
  exact (h.large _ he).trans_le (Nat.le_of_dvd h.positive (dvd_prod_of_mem _ he))

theorem Labels.choose (h : Labels k P) :
    ∃ t, k < t ∧ t ≤ 2*total P k ∧ ∀ i ∈ Ico 1 k, P i ∣ 2*t-i := by
  have hn : ∀ i ∈ Ico 1 k, P i ≠ 0 := fun i hi => (h.prime i hi).ne_zero
  have hp : Set.Pairwise (Ico 1 k : Finset ℕ) (fun i j => (P i).Coprime (P j)) := by
    intro i hi j hj hij
    exact (Nat.coprime_primes (h.prime _ hi) (h.prime _ hj)).mpr (h.separate.ne hi hj hij)
  let a := fun i => i*((P i+1)/2)
  let b := Nat.chineseRemainderOfFinset a P _ hn hp
  have hb : b.val < total P k := Nat.chineseRemainderOfFinset_lt_prod a P hn hp
  have ha := h.above
  refine ⟨b.val+total P k,by omega,by omega,?_⟩
  intro i hi
  have hx := (h.prime _ hi).odd_of_ne_two (by have := h.large _ hi; have := h.size; omega)
  obtain ⟨j,hj⟩ := hx
  have he : 2*a i = i+i*P i := by
    unfold a
    rw [show 2*(i*((P i+1)/2)) = i*(2*((P i+1)/2)) by ring,
      show 2*((P i+1)/2) = 1+P i by omega]
    ring
  have ht : 2*a i ≡ i [MOD P i] := by rw [he,Nat.add_mul_modulus_modEq_iff]
  have hs : b.val+total P k ≡ a i [MOD P i] :=
    by
      simpa only [add_zero] using (b.property i hi).add
        (show total P k ≡ 0 [MOD P i] from Nat.modEq_zero_iff_dvd.mpr (dvd_prod_of_mem _ hi))
  exact ((hs.mul_left 2).trans ht).symm.dvd'

end Bound

end Spectrum

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
