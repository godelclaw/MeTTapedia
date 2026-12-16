import Mettapedia.Combinatorics.WitnessRigidity.Interpolation

/-!
# Reconstruction with a witness and leading coefficients alone

Translate the affine predictions to pass through the given witness.
The same ratios correct the translated predictions. In the ternary
Boolean case consistency is an exact membership test, with no division
by the probability of a witness.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}
variable {S : Finset ι} {m d : ℕ}
variable {a b : ι} {r : Option (ι × Finset ι)}

def anchored (v : ι → ι → K) (z x : Finset ι) (j : ι) : K :=
  (bit K j z - ∑ k ∈ z, v j k) + ∑ k ∈ x, v j k

omit [DecidableEq K] in
theorem Pivot.anchored_eq (p : Pivot f Y) (j : ι) (z x : Finset ι) :
    anchored (gradient f Y) z x j =
      bit K j z + (predict f Y j x - predict f Y j z) := by
  rw [anchored,p.predict_formula,p.predict_formula]
  ring

omit [DecidableEq K] in
theorem Reads.anchored {t : Axis ι K} (h : Reads f Y t) (p : Pivot f Y) (hz : f z ≠ 0)
    (x : Finset ι) : adjusted (WitnessRigidity.anchored (gradient f Y) z x) t x =
      adjusted (fun k => predict f Y k x) t x := by
  funext j
  have he := h z hz j
  rcases t with _|⟨i,b⟩
  · simp only [adjusted,p.anchored_eq] at he ⊢
    rw [he]
    ring
  · simp only [adjusted,p.anchored_eq] at he ⊢
    linear_combination he

theorem Selects.sum_rule (hr : Selects f Y r) (p : SmallPivot f Y) (x : Finset ι)
    (hx : ∀ j, bit K j x =
      adjusted (fun k => predict f Y k x) (selectedAxis f Y r) x j)
    (b : ι → K) (hb : rowKernel f (selectedRows Y r) b) :
    (∑ j ∈ x, b j) = ∑ j, offset f Y j * b j := by
  have hc := (hr.sufficient p).basic
  rw [sum_bit_weight,← hb.predict_sum hc p.toPivot x]
  simp_rw [hx]
  rcases r with _|⟨i,T⟩
  · rfl
  · exact hb.adjusted_sum hc (show T ∈ selectedRows Y (some (i,T))
      from mem_insert_self ..) i x

theorem Indicator.anchored_iff {f : Finset ι → F} (hf : Indicator f)
    (hd : DegreeLE f Yᶜ.card) (h : 2 * weight f < 3 * 2^Y.card) (hp : coefficient f Yᶜ ≠ 0)
    (hr : Selects (twist f) Y r) (hz : f z ≠ 0) (x : Finset ι) :
    f x ≠ 0 ↔
      ∀ j, bit F j x = adjusted (anchored (gradient (twist f) Y) z x)
        (selectedAxis (twist f) Y r) x j := by
  have p := hd.small h hp
  have u := hr.reads p
  have hz' := (twist_ne f z).mpr hz
  rw [u.anchored p.toPivot hz' x]
  constructor
  · intro hx
    exact u x ((twist_ne f x).mpr hx)
  · intro hx
    apply ((hr.sufficient p).seed p hf hz x).mpr
    intro b hb
    exact (hr.sum_rule p x hx b hb).trans (hr.sum_rule p z (u z hz') b hb).symm

end Mettapedia.Combinatorics.WitnessRigidity
