import Mettapedia.Combinatorics.WitnessRigidity.AdviceFormula

/-!
# Sharper bit counts for the two-stage prefix representation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection.Rows SkipHosts Isolation LabelCover PrefixFormula PrefixFormula.Scale
open scoped Classical

noncomputable section

def allocation (v n : ℕ) := lookupCapacity v n (labels v) (height n)

def physical (v n : ℕ) := allocation v n * (height n + 2)

def arity (t d : ℕ) := (d+1)*t + (7*d+1)*height t + 8*d + 5

variable {v n t d : ℕ}

theorem lookup_size (hn : 4 ≤ n) (ht : 4 ≤ t) (hu : n ≤ t^2) :
    lookupSize t (height n) ≤ 5665*t^6 := by
  have hh : indexBits t ≤ t :=
    Nat.clog_le_of_le_pow ((show 2*t ≤ t^2 by nlinarith).trans (square_le_pow ht))
  have he : 4 ^ height n ≤ 4 * t^4 := by
    apply (four_height (by omega : 1 < n)).trans
    have hg := Nat.pow_le_pow_left hu 2
    rw [← pow_mul] at hg
    exact Nat.mul_le_mul_left 4 hg
  have hc := (cells (show 0 < t by omega)).2.le
  let m := 1 + t * (3*(4*t^4))
  have hs : lookupSize t (height n) ≤ 1 + (4*t)*(m+(1+100*(m+1))+1+1) := by
    unfold lookupSize rowSize label_size m
    gcongr
  have hp : 1 ≤ t^6 := Nat.one_le_pow _ _ (by omega)
  have hr : t ≤ t^6 := by simpa using
    (Nat.pow_le_pow_right (show 0 < t by omega) (by decide : 1 ≤ 6))
  unfold m at hs
  nlinarith only [hs,hp,hr]

theorem allocation_bound (hv : 1 ≤ v) (hn : 4 ≤ n) (ht : 4 ≤ labels v)
    (hu : n ≤ labels v ^ 2) :
    allocation v n ≤ 12000 * v * labels v ^ 6 := by
  have hh := Nat.mul_le_mul_left v (lookup_size hn ht hu)
  have hp := Nat.one_le_pow 6 (labels v) (show 0 < labels v by omega)
  have he := Nat.le_mul_of_pos_right v hp
  have hh' : n ≤ labels v ^ 6 := hu.trans
    (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 6))
  have ha := hh'.trans (Nat.le_mul_of_pos_left _ hv)
  unfold allocation lookupCapacity budget
  nlinarith only [hh,he,ha,hn]

theorem physical_bound (hv : 1 ≤ v) (hn : 4 ≤ n) (ht : 4 ≤ labels v)
    (hu : n ≤ labels v ^ 2) :
    physical v n ≤ 24000 * v * labels v ^ 7 := by
  have hh : height n ≤ labels v := Nat.clog_le_of_le_pow (hu.trans (square_le_pow ht))
  exact (Nat.mul_le_mul (allocation_bound hv hn ht hu)
    (show height n + 2 ≤ 2*labels v by omega)).trans_eq (by ring)

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
