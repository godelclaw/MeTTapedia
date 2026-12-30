import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorTrade

/-!
# Bounding total incidence by the rank and support moments
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {P : Finset (Finset J)} {τ : J → Fin r} {G : Finset I}
variable {F : Finset J → Mask r l → Fin t → Finset I}
variable {Z : I → Finset J} {X Y : Finset J}

variable {z : I → ℕ} {H : Finset I}


theorem price_one (hb : 0 < b) (he : b = 6*p) (hk : k = b^2*w) (h z : ℕ) :
    6*k*b ≤ 6*k*points b h (level b w z) + (2*b*k*(h-1)+12*k) + 3*b*z := by
  have hh := points_lower hb w h z
  have hc : 3*cut b h = b*(h-1) := by
    unfold cut
    have hg : 3*(b/3) = b := by omega
    linarith [congrArg (· * (h-1)) hg]
  rw [hk]
  linarith only [Nat.mul_le_mul_left (3*b^2) hh, Nat.mul_le_mul_left (3*b) (Nat.mul_div_le z b),
    congrArg (fun x : ℕ => 2*b^2*w*x) hc]

theorem price_all (hb : 0 < b) (he : b = 6*p) (hk : k = b^2*w)
    (G : Finset I) (Z : I → Finset J) (z : I → ℕ) :
    6*k*b*G.card ≤ 6*k*(∑ i ∈ G, saving b w Z z i) +
      (2*b*k*(∑ i ∈ G, ((Z i).card-1))+12*k*G.card) + 3*b*(∑ i ∈ G, z i) := by
  have hh := sum_le_sum (s := G) fun i _ => price_one hb he hk (Z i).card (z i)
  simp only [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum] at hh
  unfold saving score
  linarith

theorem sufficient (hb : 0 < b) (he : b = 6*p) (hk : k = b^2*w)
    (hu : 0 < u) (hn : 0 < n) (hl : k*u ≤ 2*n)
    (hh : n ≤ k*u) (hg : G.card ≤ n)
    (hm : (∑ i ∈ G, ((Z i).card-1)) + n ≤ d*u)
    (hz : (∑ i ∈ G, z i) + d*n ≤ k^2*u)
    (hr : (b+2)*k*u ≤ b*m) :
    2*b*G.card ≤ b*m + ∑ i ∈ G, saving b w Z z i := by
  have ht := trade hu hn hl hh (show n ≤ d*u by omega) (by omega)
  have hp : 0 < k := pos_of_mul_pos_left (hn.trans_le hh) (Nat.zero_le _)
  apply le_of_mul_le_mul_left _ (show 0 < 6*k by positivity)
  linarith only [price_all hb he hk G Z z, Nat.mul_le_mul_left (2*b*k) hm,
    Nat.mul_le_mul_left (3*b) hz, Nat.mul_le_mul_left b ht,
    Nat.mul_le_mul_left (6*k) hr, Nat.mul_le_mul_left (12*k) (hg.trans hh),
    Nat.mul_le_mul_left (6*k*b) hg]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
