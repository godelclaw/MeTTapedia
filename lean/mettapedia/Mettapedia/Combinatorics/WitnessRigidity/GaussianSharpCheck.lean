import Mettapedia.Combinatorics.WitnessRigidity.GaussianSharpModel

/-!
# Exact evaluation certificates over the Gaussian integers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianSharp
open AddMonoidAlgebra GaussianTerm GaussianCover Matrix Finset
open scoped Classical

variable {r s t : R} {a b c : Col}

def sample (r : R) (a : Col) := value (rows r a)

def minor (r s t : R) (a b c : Col) :=
  sample r a * sample s b * sample t c - sample r a * sample s c * sample t b -
  sample r b * sample s a * sample t c + sample r b * sample s c * sample t a +
  sample r c * sample s a * sample t b - sample r c * sample s b * sample t a

theorem certificate :
    ∀ r s t : R, r < s → s < t → minor r s t 0 1 2 ≠ 0 := by
  decide +kernel

theorem columns :
    ∀ a b : Col, a ≠ b → ∃ r s : R,
      sample r a * sample s b ≠ sample r b * sample s a := by
  decide +kernel

theorem sound (h : r < s) (k : s < t) :
    (A.submatrix ![r,s,t] (![0,1,2] : Fin 3 → Col)).det ≠ 0 := by
  let B : Matrix (Fin 3) (Fin 3) P :=
    Matrix.of fun i j => (data (![r,s,t] i) ((![0,1,2] : Fin 3 → Col) j)).pol
  have E : A.submatrix ![r,s,t] (![0,1,2] : Fin 3 → Col) = (algebraMap P K).mapMatrix B := rfl
  rw [E,← RingHom.map_det]
  apply (map_ne_zero_iff _ (IsFractionRing.injective P K)).mpr
  intro z
  apply certificate _ _ _ h k
  apply GaussianInt.toComplex_injective
  have p := congrArg atTwo z
  rw [RingHom.map_det,map_zero,Matrix.det_fin_three] at p
  simpa [B,data,minor,sample,RingHom.mapMatrix_apply,specialize] using p

end Mettapedia.Combinatorics.WitnessRigidity.GaussianSharp
