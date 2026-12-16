import Mettapedia.Combinatorics.WitnessRigidity.SpinHints
import Mettapedia.Combinatorics.WitnessRigidity.TritShapes

/-!
# The small quadratic classification without assumptions

The catalogue is exhaustive by contraction. Check the density and
the two possible large shapes once per entry. The resulting theorem
is uniform in the ambient type, including unused signs.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Spin
open scoped symmDiff

namespace Packed

variable {ι : Type*} [DecidableEq ι] {i j : ι} {x : Finset ι}
variable {a b k n r t : ℕ} {u v : Frame ι} {f g : Finset ι → F} {p q : Mask} {S T : Finset ι}
variable {A : ι → ι → F} {e : F}
variable {c m : ℕ} {book : List ℕ}
variable [Fintype ι] {z : F}

def good (n t : ℕ) : Bool :=
  let p := eval n t axis
  (p.score == 0) || (decide (64 ≤ p.score) &&
    (decide (n ≤ 4) || decide (64 < p.score)) &&
    (decide (n < 7) || cancels p || p.same (sphere n)))

theorem catalogue_good (hn : n ≤ 8) (ht : t ∈ catalogue n) :
    good n t = true := by
  have hc : ∀ i : Fin 9, (catalogue i.val).all (good i.val) = true := by decide +kernel
  exact List.all_eq_true.mp (hc ⟨n,by omega⟩) t ht

theorem certified (q : Quadratic f A) (pos : 0 < weight f) (sz : (vertices A).card = n)
    (le : n ≤ 8) (r : Represents v n t e f) (hc : good n t = true) :
    Classification f A := by
  obtain ⟨hs,d⟩ := r.covers q sz
  suffices aux : ∀ p : Mask, Reads v n p (fun x => e * f x) →
      (p.score = 0 ∨ (64 ≤ p.score ∧ (n ≤ 4 ∨ 64 < p.score)) ∧
        ((n < 7 ∨ cancels p = true) ∨ p.same (sphere n) = true)) →
      Classification f A by
    refine aux _ (r.reads le_rfl le) ?_
    simpa only [good,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using hc
  intro p rd gp
  have he := r.1
  have hw := rd.weight d le
  have w : weight (fun x => e * f x) = weight f := by simp [weight,he]
  rw [w] at hw
  have nz : p.score ≠ 0 := by intro h; rw [h,zero_mul] at hw; omega
  obtain ⟨⟨low,sharp⟩,shape⟩ := gp.resolve_left nz
  have count := Nat.two_pow_pos (Fintype.card ι)
  have lower := Nat.mul_le_mul_right (2^Fintype.card ι) low
  refine ⟨⟨by omega,?_⟩,?_⟩
  · intro hm
    rcases sharp with s|s
    · omega
    have := Nat.mul_lt_mul_of_pos_right s count
    omega
  intro big
  rcases shape with (small|fac)|cl
  · omega
  · exact Or.inl (cancels_factored q d hs he rd le (by omega) fac)
  right
  apply sphere_clique q d hs he
  intro x
  obtain ⟨k,hk,h⟩ := realize v x 8
  rw [Mask.eq_of_same cl] at rd
  exact (rd x k hk (h.mono le)).unique (sphere_reads v le x k hk (h.mono le))

theorem catalogue_covers [Nonempty ι] (q : Quadratic f A) (lf : Light f)
    (sz : (vertices A).card = n) (le : n ≤ 8) :
    Listed n (catalogue n) f := covered (by simp [catalogue]) levels q lf sz le

end Packed

theorem throughEight (ι : Type*) [Fintype ι] [DecidableEq ι] : ThroughEight ι := by
  intro f A q pos lf le
  have hn : 0 < (vertices A).card := by
    by_contra! h
    have hz := Packed.light_zero q lf (Nat.eq_zero_of_le_zero h)
    obtain ⟨x,hx⟩ := weight_pos.mp pos
    exact hx (hz x)
  obtain ⟨i,_⟩ := card_pos.mp hn
  let _ : Nonempty ι := ⟨i⟩
  obtain ⟨t,ht,v,e,r⟩ := Packed.catalogue_covers q lf rfl le
  exact Packed.certified q pos rfl le r (Packed.catalogue_good le ht)

end Spin
end Mettapedia.Combinatorics.WitnessRigidity
