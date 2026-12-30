import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderSmallExample

/-!
# Counting multiples among the survivors of an interval sieve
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

namespace Sieve

variable {S : Finset ℕ} {r p A B D W : ℕ}

def Clean (S : Finset ℕ) (i : ℕ) := ∀ p ∈ S, ¬ p ∣ i
def Primes (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p
def kept (S : Finset ℕ) (A B : ℕ) := (Ioc A B).filter (Clean S)
def divs (s : Finset ℕ) (p : ℕ) := s.filter (p ∣ ·)

theorem Clean.product (hs : Primes S) (hp : p.Prime) (hn : p ∉ S) {i : ℕ} :
    Clean S (i*p) ↔ Clean S i := by
  constructor
  · intro h q hq hd
    exact h q hq (hd.trans (dvd_mul_right _ _))
  intro h q hq hd
  have hc := (Nat.coprime_primes (hs _ hq) hp).mpr (show q ≠ p from fun he => hn (he ▸ hq))
  exact h q hq (hc.dvd_mul_right.mp hd)

theorem divided (A B : ℕ) (hs : Primes S) (hp : p.Prime) (hn : p ∉ S) :
    (divs (kept S A B) p).card = (kept S (A/p) (B/p)).card := by
  have he : divs (kept S A B) p = (kept S (A/p) (B/p)).image (· * p) := by
    ext i
    simp only [divs,kept,mem_filter,mem_Ioc,mem_image]
    constructor
    · rintro ⟨⟨⟨hl,hu⟩,hc⟩,hd⟩
      have hh := Nat.div_mul_cancel hd
      refine ⟨i/p,⟨⟨?_,?_⟩,(Clean.product hs hp hn).mp (by rwa [hh])⟩,hh⟩
      · rw [Nat.div_lt_iff_lt_mul hp.pos,hh]
        exact hl
      exact Nat.div_le_div_right hu
    rintro ⟨j,⟨⟨hl,hu⟩,hc⟩,rfl⟩
    exact ⟨⟨⟨(Nat.div_lt_iff_lt_mul hp.pos).mp hl,(Nat.le_div_iff_mul_le hp.pos).mp hu⟩,
      (Clean.product hs hp hn).mpr hc⟩,dvd_mul_left _ _⟩
  rw [he,card_image_of_injective _ (fun i j h => Nat.eq_of_mul_eq_mul_right hp.pos h)]

theorem count (A B : ℕ) (hs : Primes S) (hp : p.Prime) (hn : p ∉ S) :
    (kept (insert p S) A B).card + (kept S (A/p) (B/p)).card = (kept S A B).card := by
  have he : kept (insert p S) A B = (kept S A B).filter (fun i => ¬ p ∣ i) := by
    ext i
    simp [kept,Clean,and_assoc,and_comm,and_left_comm]
  rw [he,← divided A B hs hp hn,add_comm]
  exact card_filter_add_card_filter_not (p ∣ ·)

end Sieve

end Bound

end Spectrum

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
