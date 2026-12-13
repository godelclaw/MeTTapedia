module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Signed permutations of Fourier frequencies

The number of distinct modes enters the covariance of a trigonometric frame.
An odd relabelling of coordinate values commutes with the action in any
dimension. In dimension three this reduces two families of orbit counts
to finite computations.
-/

@[expose] public section

namespace Mettapedia.FluidDynamics.NavierStokes

variable {d : ℕ}

/-- Distinct integer frequencies obtained by permuting coordinates and
choosing their signs independently. -/
def signedOrbit (k : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (Finset.univ : Finset (Equiv.Perm (Fin d) × (Fin d → Bool))).image
    fun (σ, ε) i => if ε i then k (σ i) else -k (σ i)

/-- Odd maps preserve the orbit as an image, even when they identify modes. -/
theorem image_signedOrbit (k : Fin d → ℤ) {f : ℤ → ℤ} (hf : ∀ a, f (-a) = -f a) :
    (signedOrbit k).image (fun x => f ∘ x) = signedOrbit (f ∘ k) := by
  unfold signedOrbit
  rw [Finset.image_image]
  congr 1
  funext p i
  simp [Function.comp_def, apply_ite f, hf]

private theorem card_signedOrbit_le {a b c e : ℤ}
    (ha : a ≠ 0) (hab : a ≠ b) (han : a ≠ -b) (hb : b = 0 → e = 0) :
    (signedOrbit ![c, e, 0]).card ≤ (signedOrbit ![a, b, 0]).card := by
  let g (x : ℤ) := if x = a then c else if x = b then e else 0
  let f (x : ℤ) := g x - g (-x)
  have hf (x : ℤ) : f (-x) = -f x := by simp [f]
  have h : f ∘ ![a, b, 0] = ![c, e, 0] := by
    funext i
    fin_cases i <;> simp [f, g] <;> split_ifs <;> omega
  rw [← h, ← image_signedOrbit _ hf]
  exact Finset.card_image_le

/-- A nonzero axial frequency has three possible positions and two signs. -/
theorem card_signedOrbit_axis {a : ℤ} (ha : a ≠ 0) :
    (signedOrbit ![a, 0, 0]).card = 6 := by
  have base : (signedOrbit ![1, 0, 0]).card = 6 := by decide +kernel
  rw [← base]
  exact le_antisymm (card_signedOrbit_le (by decide) (by decide) (by decide) (by simp))
    (card_signedOrbit_le ha ha (by simpa) (by simp))

/-- Two nonzero coordinates of different magnitudes give six placements
and four independent sign choices. -/
theorem card_signedOrbit_pair {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (han : a ≠ -b) : (signedOrbit ![a, b, 0]).card = 24 := by
  have base : (signedOrbit ![2, 1, 0]).card = 24 := by decide +kernel
  rw [← base]
  exact le_antisymm (card_signedOrbit_le (by decide) (by decide) (by decide) (by simp))
    (card_signedOrbit_le ha hab han (by simp [hb]))

end Mettapedia.FluidDynamics.NavierStokes
