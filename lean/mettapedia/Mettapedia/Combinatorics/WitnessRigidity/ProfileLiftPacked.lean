import Mettapedia.Combinatorics.WitnessRigidity.ProfileLiftInteger

/-!
# A finite certificate for a uniform exponential rate

Each 32-bit cell contains a neighbour (low byte), a growth weight
(next two bytes) and a contraction weight (high byte). Rows use three
consecutive cells, starting with the least significant bits. A fixed
point indicates an absent label.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProfileLift
open Finset DynamicCover Profile ColourBias TreeBias BranchCount
open scoped Classical

universe u

open Filter

variable {d e : ℕ} [NeZero d]

def cell (z : ℕ) (x : Fin d) (i : Colour) := z >>> (32*(3*x.val+i.val))

def step (z : ℕ) (x : Fin d) (i : Colour) : Fin d := Fin.ofNat d (cell z x i % 256)
def growth (z : ℕ) (x : Fin d) (i : Colour) := (cell z x i >>> 8) % 65536
def decay (z : ℕ) (x : Fin d) (i : Colour) := (cell z x i >>> 24) % 256

abbrev Reversible (d z : ℕ) [NeZero d] :=
  ∀ (x : Fin d) (i : Colour), step z (step z x i) i = x

def base {z : ℕ} (h : Reversible d z) : Base (Fin d) := ⟨step z,h⟩

abbrev Valid {z : ℕ} (h : Reversible d z) (e : ℕ) :=
  (∑ x, ((base h).ports x).card) = 2*e ∧
  ∀ x, (base h).Test (growth z) (decay z) 14999 10000 99 100 50000 200 x

def Achievable (x : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∃ G : Graph, Fintype.card G.A = n/2 ∧
    Fintype.card G.B = n - n/2 ∧ Enough.{u} G (x^n)

theorem Valid.rate {z : ℕ} {h : Reversible d z} (ok : Valid h e)
    {x : ℝ} (hx : 1 ≤ x) (lt : x^(2*d) < (3/2)^e) : Achievable.{u} x := by
  have H := Base.of_test (by decide : 0 < 10000) (by decide : 0 < 100)
    (by decide : 1 ≤ 50000) ok.2
  exact H.separation ok.1 (by norm_num) (by norm_num) (by norm_num) hx
    (by rwa [Fintype.card_fin])

end Mettapedia.Combinatorics.WitnessRigidity.ProfileLift
