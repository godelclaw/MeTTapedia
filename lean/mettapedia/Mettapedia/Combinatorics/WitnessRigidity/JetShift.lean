import Mettapedia.Combinatorics.WitnessRigidity.JetMass

/-!
# Translation and extraction of a coefficient in the tail variables
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Jet
open Finset MvPolynomial
open scoped Classical

variable {n : ℕ}

def shift (x : Point n) : Test n →+* Test n :=
  eval₂Hom C fun i => X i + C (x i)

theorem shift_C (x : Point n) (a : F) : shift x (C a) = C a := eval₂Hom_C _ _ _
theorem shift_X (x : Point n) (i : Fin n) : shift x (X i) = X i + C (x i) :=
  by simp [shift]

theorem shift_zero (x : Point n) (p : Test n) : (shift x p).coeff 0 = eval x p := by
  have eq : (constantCoeff : Test n →+* F).comp (shift x) = eval x := by
    apply ringHom_ext
    · intro a; simp [shift_C]
    intro i; simp [shift_X]
  exact DFunLike.congr_fun eq p

theorem head_C (a : F) : finSuccEquiv F n (C a) = Polynomial.C (C a) := by
  rw [finSuccEquiv_apply,eval₂Hom_C]; rfl

theorem split (x : Point n) (i : F) (p : Test (n+1)) :
    finSuccEquiv F n (shift (Fin.cons i x) p) =
      Polynomial.taylor (C i) ((finSuccEquiv F n p).map (shift x)) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [shift_C, head_C, Polynomial.map_C, shift_C, Polynomial.taylor_C]
  | add p q hp hq => rw [map_add,map_add,map_add, Polynomial.map_add,map_add,hp,hq]
  | mul_X p j hp =>
    rw [map_mul,map_mul,map_mul, Polynomial.map_mul,Polynomial.taylor_mul,hp,shift_X,
      map_add,head_C]
    cases j using Fin.cases
    · rw [finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.taylor_X,Fin.cons_zero]
    rw [finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.taylor_C,
      shift_X, map_add,Fin.cons_succ]

def extract (d : Fin n →₀ ℕ) (p : Polynomial (Test n)) : Polynomial F :=
  p.sum fun j a => Polynomial.monomial j (a.coeff d)

theorem extract_coeff (d : Fin n →₀ ℕ) (p : Polynomial (Test n)) (j : ℕ) :
    (extract d p).coeff j = (p.coeff j).coeff d := by
  rw [extract,Polynomial.sum,Polynomial.finsetSum_coeff,Finset.sum_eq_single j]
  · simp
  · intro l _ e
    simp [Polynomial.coeff_monomial,e]
  intro u
  simp [Polynomial.notMem_support_iff.mp u]

theorem extract_add (d : Fin n →₀ ℕ) (p q : Polynomial (Test n)) :
    extract d (p + q) = extract d p + extract d q := by
  ext j
  simp [extract_coeff]

theorem extract_monomial (d : Fin n →₀ ℕ) (j : ℕ) (a : Test n) :
    extract d (Polynomial.monomial j a) = Polynomial.monomial j (a.coeff d) := by
  ext l
  by_cases e : j = l
  · subst l; simp [extract_coeff]
  simp [extract_coeff,Polynomial.coeff_monomial,e]

theorem extract_taylor (d : Fin n →₀ ℕ) (p : Polynomial (Test n)) (i : F) :
    extract d (Polynomial.taylor (C i) p) = Polynomial.taylor i (extract d p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,extract_add,extract_add,map_add,hp,hq]
  | monomial j a =>
    rw [extract_monomial,Polynomial.taylor_monomial,Polynomial.taylor_monomial]
    ext l
    rw [extract_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_add_C_pow, Polynomial.coeff_X_add_C_pow, ← map_pow,
      ← map_natCast (C : F →+* Test n), ← map_mul, mul_comm a, coeff_C_mul, mul_comm]

end Mettapedia.Combinatorics.WitnessRigidity.Jet
