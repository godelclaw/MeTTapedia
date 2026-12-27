import MettapediaFourColor.LocalPortResidueTriple

/-!
# The third moment including repeated positions

For each ordered pair sum over the third position. If the third
repeats either member, the event is exactly the original pair.
On the diagonal these two exceptions coincide.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceOrbitIncidence
open SphericalTurns
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I X : Type*} {B : Finset X} {S : Finset I} {f : X → I → K}
  {j k : I}

def pairSum (B : Finset X) (f : X → I → K) (j k : I) :=
  ∑ z ∈ B, tie (f z j) (f z k)

def triples (S : Finset I) (b : I → K) :=
  ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, allThree (b i) (b j) (b k)

def Rare (B : Finset X) (f : X → I → K) (S : Finset I) : Prop :=
  ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S, j ≠ l → k ≠ l →
    3 * (∑ z ∈ B, allThree (f z j) (f z k) (f z l)) ≤ pairSum B f j k

open Finset

theorem third_row [DecidableEq I] (r : Rare B f S) (hj : j ∈ S) (hk : k ∈ S) :
    3 * (∑ z ∈ B, ∑ l ∈ S, allThree (f z j) (f z k) (f z l)) +
      (if j = k then 2 * B.card else 0) ≤ (S.card+4) * pairSum B f j k := by
  let c := pairSum B f j k
  have point (l) (hl : l ∈ S) :
      3 * (∑ z ∈ B, allThree (f z j) (f z k) (f z l)) +
          (if j = l then (if j = k then 2 * B.card else 0) else 0) ≤
        c + (if j = l then 2*c else 0) + (if k = l then 2*c else 0) := by
    by_cases q : j = k
    · subst k
      by_cases h : j = l
      · subst l
        simp [allThree,tie,c,pairSum]
        omega
      simpa only [ite_eq_right h,add_zero] using r j hj j hk l hl h h
    by_cases h : j = l
    · subst l
      simp only [allThree,tie,ite_true,mul_one,ite_eq_right q,ite_eq_right (Ne.symm q),
        c,pairSum]
      omega
    by_cases g : k = l
    · subst l
      have twice (a b : K) : allThree a b b = tie a b := by
        unfold allThree tie
        split <;> simp
      simp only [twice,ite_eq_right h,ite_true,add_zero,c,pairSum]
      omega
    rw [ite_eq_right h,ite_eq_right h,ite_eq_right g,add_zero,add_zero,add_zero]
    exact r _ hj _ hk _ hl h g
  have total := sum_le_sum point
  rw [sum_add_distrib,← mul_sum,sum_comm,
    sum_ite_eq_of_mem S j (fun _ => if j = k then 2 * B.card else 0) hj,
    sum_add_distrib,sum_add_distrib,Finset.sum_const,smul_eq_mul,
    sum_ite_eq_of_mem S j (fun _ => 2*c) hj,sum_ite_eq_of_mem S k (fun _ => 2*c) hk] at total
  change _ ≤ (S.card + 4) * c
  rw [add_mul]
  omega

theorem third_total (r : Rare B f S) :
    3 * (∑ z ∈ B, triples S (f z)) + S.card * (2 * B.card) ≤
      (S.card+4) * ∑ z ∈ B, mass S (f z) := by
  classical
  have line (j) (hj : j ∈ S) :
      3 * (∑ z ∈ B, ∑ k ∈ S, ∑ l ∈ S, allThree (f z j) (f z k) (f z l)) +
        2 * B.card ≤ (S.card+4) * ∑ z ∈ B, ∑ k ∈ S, tie (f z j) (f z k) := by
    have e := sum_le_sum (s := S) fun k hk => third_row r hj hk
    simp only [pairSum] at e
    rw [sum_add_distrib,← mul_sum,sum_ite_eq_of_mem S j (fun _ => 2*B.card) hj,
      ← mul_sum,sum_comm] at e
    conv_rhs => rw [sum_comm]
    exact e
  have h := sum_le_sum line
  rw [sum_add_distrib,← mul_sum,Finset.sum_const,smul_eq_mul,← mul_sum] at h
  unfold triples mass
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact h

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
