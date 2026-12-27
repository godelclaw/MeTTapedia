import Mettapedia.Combinatorics.WitnessRigidity.GaussianCoverPlane
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Eight rows on the symmetric circuit with coefficients one plus fourth-root multiples of x
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianSharp
open AddMonoidAlgebra GaussianTerm GaussianCover Finset
open scoped Classical

abbrev R := Fin 8

inductive Letter
  | one | neg | i | negI | x | negX | ix | negIX

open Letter

def rows : R → Col → Letter := ![
  ![neg,x,one,x],
  ![ix,neg,one,x],
  ![neg,one,neg,one],
  ![ix,negX,neg,one],
  ![neg,one,negIX,x],
  ![i,neg,negI,one],
  ![neg,x,ix,one],
  ![ix,neg,ix,one]]

noncomputable def phase : Term :=
  ⟨0,Complex.I,by rw [show 4 = 2*2 from rfl,pow_mul,Complex.I_sq]; norm_num⟩

noncomputable def power : Term := ⟨1,1,one_pow _⟩

noncomputable def term : Letter → Term
  | one => 1
  | neg => -1
  | i => phase
  | negI => -phase
  | x => power
  | negX => -power
  | ix => phase*power
  | negIX => -(phase*power)

def value : Letter → GaussianInt
  | one => ⟨1,0⟩
  | neg => ⟨-1,0⟩
  | i => ⟨0,1⟩
  | negI => ⟨0,-1⟩
  | x => ⟨2,0⟩
  | negX => ⟨-2,0⟩
  | ix => ⟨0,2⟩
  | negIX => ⟨0,-2⟩

noncomputable def data (r : R) (j : Col) := term (rows r j)
noncomputable def A := matrix data

noncomputable def powers : Multiplicative ℤ →* ℂ where
  toFun j := (2 : ℂ)^j.toAdd
  map_one' := by simp
  map_mul' a b := by simp [zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]

noncomputable def atTwo : P →+* ℂ :=
  (AddMonoidAlgebra.lift ℂ ℂ ℤ powers).toRingHom

theorem specialize (a : Letter) : atTwo (term a).pol = GaussianInt.toComplex (value a) := by
  change (AddMonoidAlgebra.lift ℂ ℂ ℤ powers) (term a).pol = ((value a : GaussianInt) : ℂ)
  cases a <;> norm_num [term,phase,power,Term.pol,Term.deg_mul,Term.phase_mul,
    AddMonoidAlgebra.lift_single,smul_eq_mul,powers,value,GaussianInt.toComplex_def] <;> ring

end Mettapedia.Combinatorics.WitnessRigidity.GaussianSharp
