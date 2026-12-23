import Mettapedia.Combinatorics.WitnessRigidity.InspectionLiftPrices

/-!
# Simultaneous optimality for every pair with a full row opposite small rows
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
open LocalCertificate
universe w
variable {W : Type w} [Fintype W] [DecidableEq W] {k : ℕ}
variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {f : X → W → Bool} {g : Y → W → Bool}
open CompletionMoment

def tally (z : W → Bool) := (univ.filter (fun a => z a = true)).card

omit [DecidableEq W] in
theorem tally_flags {Z : Type*} (V : Z → W → Prop) (z : Z) :
    tally (flags V z) = weak V z := by
  unfold tally weak Mettapedia.Algebra.QuantaleWeakness.bennettWeakness
  congr 1
  ext a
  simp [flags]

omit [DecidableEq W] [Fintype X] in
theorem tally_lift {I : Type*} (L : Layout W I) (f : X → W → Bool) (x : X) (r : Tape L) :
    weak (valid L) (lifted L f (x,r)) = tally (f x) := by
  rw [← tally_flags,show lifted L f (x,r) = encode L (f x) r from rfl,truth]

omit [DecidableEq W] in
theorem optimal {n r : ℕ} (hp : Law p) (hq : Law q)
    (h : Represents k n r p q f g) {x : X} (hx : 0 < p x) (hm : k < tally (f x))
    (hb : ∀ y, 0 < q y → tally (g y) ≤ k) :
    (tally (f x)).choose k ≤ n ∧ (tally (f x) - 1).choose k ≤ r := by
  obtain ⟨I,R,_,_,_,u,A,a,b,t,V,hu,hlen,hwidth,ha,hb',hd,ht,hn⟩ := h
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, u i ≠ 0 by rw [hu.total]; simp)
  have he : weak V (a (x,i)) = tally (f x) := by rw [← tally_flags,ha]
  have hsmall (yr : Y × R) (hy : 0 < tensor q u yr) : weak V (b yr) ≤ k := by
    obtain ⟨y,j⟩ := yr
    rw [← tally_flags,hb']
    exact hb y (pos_of_mul_pos_left hy (hu.nn j))
  have hm' : k < weak V (a (x,i)) := he.symm ▸ hm
  obtain ⟨hc,hr⟩ := prices (tensor_law hp hu) (tensor_law hq hu) hd ht hn
    (x := (x,i)) (mul_pos hx ((hu.nn i).lt_of_ne hi.symm)) hm' hsmall
  obtain ⟨j,hj⟩ := (accepts _ _).mp (Nat.zero_le k |>.trans_lt hm')
  rw [← he,← hlen,← hwidth (a (x,i)) j]
  exact ⟨hc,hr j hj⟩

end Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
