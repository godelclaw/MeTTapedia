import Mettapedia.Combinatorics.WitnessRigidity.FairCubeOrbit

/-!
# Exact marginals and the unique mixture at any total mass
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FairCube
open Finset JointTest
open scoped Classical

variable {I : Type*}

noncomputable section

variable [Fintype I] {w : Table I}

def total (w : Table I) := ∑ x, ∑ y, w x y
def weight (w : Table I) (d : Vec I) := ∑ x, w x (diff x d)
def size (I : Type*) [Fintype I] := (Fintype.card (Vec I) : ℝ)

theorem size_pow : size I = (2:ℝ)^Fintype.card I := by
  simp [size]

theorem size_pos (I : Type*) [Fintype I] : 0 < size I := by
  rw [size_pow]
  positivity

theorem sum_translate (x : Vec I) (f : Vec I → ℝ) :
    (∑ y, f (diff x y)) = ∑ y, f y := Equiv.sum_comp (translate x) f

theorem sum_weight (w : Table I) : ∑ d, weight w d = total w := by
  unfold weight total
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_translate x (w x)

theorem symmetric (h : Fair w) (x y : Vec I) : w x y = w y x := by
  rw [h.entries x y,h.entries y x,exchange]

theorem Fair.law (h : Fair w) (x d : Vec I) :
    w x (diff x d) = weight w d / size I := by
  have he (u : Vec I) : w u (diff u d) = orbit w d := by rw [h.entries,cancel]
  rw [eq_div_iff (size_pos I).ne',weight,he]
  simp [he,size,mul_comm]

theorem Fair.row (h : Fair w) (x : Vec I) :
    ∑ y, w x y = total w / size I := by
  rw [← sum_translate x (w x)]
  simp_rw [h.law]
  simp only [div_eq_mul_inv,← sum_mul,sum_weight]

theorem Fair.col (h : Fair w) (y : Vec I) :
    ∑ x, w x y = total w / size I := by
  simpa only [symmetric h y] using h.row y

theorem formula :
    Fair w ↔ ∀ x y, w x y = weight w (diff x y) / size I := by
  constructor
  · intro h x y
    simpa only [cancel] using h.law x (diff x y)
  intro h
  apply fair_iff.mpr
  intro i x y
  rw [h x y,h (flip i x) (flip i y),same]

end

end Mettapedia.Combinatorics.WitnessRigidity.FairCube
