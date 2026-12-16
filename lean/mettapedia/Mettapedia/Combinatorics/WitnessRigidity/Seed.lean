import Mettapedia.Combinatorics.WitnessRigidity.TopLayer
import Mettapedia.Combinatorics.WitnessRigidity.RowRank

/-!
# A ternary indicator is determined by its top and one witness

The leading layer recovers the direction of the affine span, over every
field. In the small ternary Boolean case the span intersects the cube in
exactly the original support. A single witness supplies all offsets at
once, even if the top coefficients were given up to a common factor.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f g : Finset ι → F}
  {x z : Finset ι} {m d : ℕ}

theorem pivot_order {K : Type*} [Field K] {f : Finset ι → K}
    (hn : Fintype.card ι = d+m) (hd : DegreeLE f d) : Vanishes (twist f) m := by
  simpa only [hn,Nat.add_sub_cancel_left] using degree_iff.mp hd

theorem Indicator.seed (hf : Indicator f) (hn : Fintype.card ι = d+m)
    (hd : DegreeLE f d) (hs : 2 * weight f < 3 * 2^m) (hz : f z ≠ 0) (x : Finset ι) :
    f x ≠ 0 ↔
      ∀ b, kernel (twist f) m b → (∑ i ∈ x, b i) = ∑ i ∈ z, b i := by
  have h := pivot_order hn hd
  have hl := h.leading_kernel (by rwa [weight_twist])
  constructor
  · intro hx b hb
    obtain ⟨c,hc⟩ := (hl b).mp hb
    rw [hc _ ((twist_ne ..).mpr hx),hc _ ((twist_ne ..).mpr hz)]
  · intro q
    have lo : 2^m ≤ weight f := by
      rw [← weight_twist f]
      exact h.minimum (weight_pos.mpr ⟨z,(twist_ne ..).mpr hz⟩)
    obtain ⟨a,b,he⟩ := (hf.affine_system_iff (r := d) hn hd lo hs).mpr (by omega)
    rw [he,system_truth] at hz ⊢
    intro j
    have hk : kernel (twist f) m (a j) := by
      refine (hl _).mpr ⟨b j, fun y hy => ?_⟩
      rw [twist_ne,he,system_truth] at hy
      exact hy j
    exact (q _ hk).trans (hz j)

theorem Indicator.eq_of_kernel (hf : Indicator f) (hg : Indicator g)
    (hn : Fintype.card ι = d+m) (hd : DegreeLE f d) (hd' : DegreeLE g d)
    (hs : 2 * weight f < 3 * 2^m) (hs' : 2 * weight g < 3 * 2^m)
    (hz : f z ≠ 0) (hz' : g z ≠ 0)
    (he : ∀ b, kernel (twist f) m b ↔ kernel (twist g) m b) : f = g := by
  funext x
  have h : f x ≠ 0 ↔ g x ≠ 0 := by
    simp only [hf.seed hn hd hs hz x, hg.seed hn hd' hs' hz' x, he]
  by_cases hx : f x ≠ 0
  · exact ((hf _).resolve_left hx).trans ((hg _).resolve_left (h.mp hx)).symm
  · have := mt h.mpr hx
    rw [not_not.mp hx, not_not.mp this]

theorem Indicator.eq_of_leading (hf : Indicator f) (hg : Indicator g)
    (hn : Fintype.card ι = d+m) (hd : DegreeLE f d) (hd' : DegreeLE g d)
    (hs : 2 * weight f < 3 * 2^m) (hs' : 2 * weight g < 3 * 2^m)
    (hz : f z ≠ 0) (hz' : g z ≠ 0) {c : F} (hc : c ≠ 0)
    (he : ∀ T : Finset ι, T.card = d →
      (∑ x ∈ T.powerset, (-1:F)^x.card * f x) =
        c * ∑ x ∈ T.powerset, (-1:F)^x.card * g x) : f = g := by
  apply hf.eq_of_kernel hg hn hd hd' hs hs' hz hz'
  intro b
  unfold kernel
  refine forall_congr' fun S => forall_congr' fun hS => ?_
  have hi (i) : entry (twist f) S i * b i = c * (entry (twist g) S i * b i) := by
    by_cases h : i ∈ S
    · rw [entry_of_mem (pivot_order hn hd) (by omega) h,
        entry_of_mem (pivot_order hn hd') (by omega) h, zero_mul,mul_zero]
    · rw [leading_entry,leading_entry,he _ (by rw [card_compl,card_insert_of_notMem h]; omega),
        mul_assoc]
  simp_rw [hi]
  rw [← mul_sum,mul_eq_zero,or_iff_right hc]

end Mettapedia.Combinatorics.WitnessRigidity
