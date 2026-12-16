import Mettapedia.Combinatorics.WitnessRigidity.Readout

/-!
# Reconstructing every value from local coefficient data

The readout below uses a pivot value, a vector of offsets, a matrix of
slopes and optionally one vector of residual ratios. No witness is
needed. The formula returns zero on every invalid bit string.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}
variable {S : Finset ι} {m d : ℕ}

/-- Affine predictions from the coefficients and one optional axis. -/
def reconstruct (Y : Finset ι) (A : K) (u : ι → K) (v : ι → ι → K)
    (r : Axis ι K) (x : Finset ι) : K :=
  let μ (j) := u j + ∑ k ∈ x, v j k
  if ∀ j, bit K j x = adjusted μ r x j then
    (-1:K)^(x ∩ Y).card * A * fraction μ r x
  else 0

def Reads (f : Finset ι → K) (Y : Finset ι) (r : Axis ι K) : Prop :=
  ∀ x, f x ≠ 0 → ∀ j, bit K j x = adjusted (fun k => predict f Y k x) r x j

variable {r : Axis ι K}

omit [DecidableEq K] in
theorem Reads.unique (h : Reads f Y r)
    (hx : ∀ j, bit K j x = adjusted (fun k => predict f Y k x) r x j)
    (hz : f z ≠ 0) (hy : z ∩ Y = x ∩ Y) (hr : matchesAxis r x z) : z = x := by
  have he : (fun k => predict f Y k z) = fun k => predict f Y k x := by
    funext k
    simp only [predict,hy]
  apply ext_bit (K := K)
  intro j
  rw [h _ hz j,he,adjusted_agree _ hr,hx j]

theorem Pivot.reconstruct (p : Pivot f Y) (h : Reads f Y r) :
    f = WitnessRigidity.reconstruct Y (face f Y ∅) (offset f Y) (gradient f Y) r := by
  funext x
  let μ (j) := predict f Y j x
  have he : (fun j => offset f Y j + ∑ k ∈ x, gradient f Y j k) = μ :=
    funext fun j => (p.predict_formula j x).symm
  unfold WitnessRigidity.reconstruct
  dsimp only
  rw [he]
  split
  · rename_i hx
    have e := p.fraction_sum (inter_subset_right (s₁ := x)) r x
    have hu : (fun j => predict f Y j (x ∩ Y)) = μ :=
      funext fun j => predict_restrict Subset.rfl f j x
    rw [hu,p.mass_eq inter_subset_right] at e
    rw [← e, ← face_mul]
    unfold face
    rw [sum_eq_single_of_mem x (s := univ.filter fun z : Finset ι => z ∩ Y = x ∩ Y)
      (mem_filter.mpr ⟨mem_univ _,rfl⟩)]
    · rcases r with _|⟨i,b⟩
      · simp [fraction]
      · by_cases hi : i ∈ x <;> simp [fraction,hi,bit]
    · intro z hz hn
      by_contra ht
      exact hn (h.unique hx (left_ne_zero_of_mul ht) (mem_filter.mp hz).2
        ((fraction_bit ..).mp (right_ne_zero_of_mul ht)))
  · rename_i hn
    exact by_contra fun ht => hn (h _ ht)

theorem read_without_axis (h : ∀ i, ¬ 0 < weight (residual f Y i)) :
    Reads f Y none := fun _ hx j => inactive_prediction (h j) hx

theorem SmallPivot.read_axis (p : SmallPivot f Y) (hs : S.card < Y.card)
    (hi : response f Y S i ≠ 0) :
    Reads f Y (some (i,fun j => response f Y S j / response f Y S i)) :=
  fun x hx j => p.ratio_rule hs hi j x hx

theorem SmallPivot.reconstruct_min (p : SmallPivot f Y) (hw : weight f = 2^Y.card) :
    f = reconstruct Y (face f Y ∅) (offset f Y) (gradient f Y) none := by
  apply p.toPivot.reconstruct
  apply read_without_axis
  intro i
  have := p.residual_bound i
  omega

theorem SmallPivot.reconstruct_probe (p : SmallPivot f Y) {a b : ι} (ha : a ∈ Y)
    (hb : b ∈ Y) (hne : a ≠ b) (hi : 2 * entry f (Y.erase a) i * entry f (Y.erase b) i ≠ 0) :
    f = reconstruct Y (face f Y ∅) (offset f Y) (gradient f Y)
      (some (i,fun j => response f Y (probe Y i a b) j / response f Y (probe Y i a b) i)) := by
  apply p.toPivot.reconstruct
  apply p.read_axis (probe_lt ha hb hne i)
  rw [p.pair_response ha hb hne]
  exact div_ne_zero hi p.detects

end Mettapedia.Combinatorics.WitnessRigidity
