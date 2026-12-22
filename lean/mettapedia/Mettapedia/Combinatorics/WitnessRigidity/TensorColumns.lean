import Mettapedia.Combinatorics.WitnessRigidity.MassLift

/-!
# A polynomial in two groups of variables
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Tensor
open Finset MvPolynomial
open scoped Classical
open Jet Mass

variable {n k : ℕ}

abbrev Power (n : ℕ) := Fin n →₀ ℕ
abbrev Table (n k : ℕ) := MvPolynomial (Fin k) (Test n)

def axes (n k : ℕ) : (Fin k ⊕ Fin n) ≃ Fin (n+k) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm k n))

theorem left (x : Point n) (t : Point k) (i : Fin k) :
    join x t (axes n k (.inl i)) = t i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      rw [show axes n (k+1) (.inl 0) = 0 by rfl,join,Fin.cons_zero]
    | succ i =>
      rw [show axes n (k+1) (.inl i.succ) = (axes n k (.inl i)).succ by rfl,
        join, Fin.cons_succ, ih]
      rfl

theorem right (x : Point n) (t : Point k) (i : Fin n) :
    join x t (axes n k (.inr i)) = x i := by
  induction k with
  | zero =>
    rw [show axes n 0 (.inr i) = i by ext; simp [axes],join]
  | succ k ih =>
    rw [show axes n (k+1) (.inr i) = (axes n k (.inr i)).succ by
      ext; simp [axes]; omega, join, Fin.cons_succ, ih]

def columns (n k : ℕ) : Test (n+k) ≃+* Table n k :=
  (renameEquiv F (axes n k).symm).toRingEquiv.trans (sumRingEquiv F (Fin k) (Fin n))

def together (e : Power k) (d : Power n) : Power (n+k) :=
  Finsupp.mapDomain (axes n k) (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (e,d))

theorem entry (p : Test (n+k)) (e : Power k) (d : Power n) :
    ((columns n k p).coeff e).coeff d = p.coeff (together e d) := by
  obtain ⟨q,rfl⟩ := (renameEquiv F (axes n k)).surjective p
  unfold columns
  rw [RingEquiv.trans_apply]
  change ((sumRingEquiv F (Fin k) (Fin n) ((renameEquiv F (axes n k)).symm
    (renameEquiv F (axes n k) q))).coeff e).coeff d =
      (rename (axes n k) q).coeff (together e d)
  rw [AlgEquiv.symm_apply_apply,together,coeff_rename_mapDomain _ (axes n k).injective]
  change (AddMonoidAlgebra.coeff (AddMonoidAlgebra.mapDomainRingEquiv F
    Finsupp.sumFinsuppAddEquivProdFinsupp q)) (e,d) =
      (AddMonoidAlgebra.coeff q) (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (e,d))
  simp

theorem degrees (e : Power k) (d : Power n) :
    Finsupp.degree (together e d) = Finsupp.degree e + Finsupp.degree d := by
  rw [together,Finsupp.degree_mapDomain]
  simp only [Finsupp.degree_apply]
  change Finsupp.sum _ (fun _ x => x) = _
  rw [Finsupp.sum_fintype _ _ (by simp),Fintype.sum_sum_type]
  simp only [Finsupp.sumFinsuppAddEquivProdFinsupp]
  exact congrArg₂ (· + ·) (Finsupp.sum_fintype e (fun _ x => x) (by simp)).symm
    (Finsupp.sum_fintype d (fun _ x => x) (by simp)).symm

end Mettapedia.Combinatorics.WitnessRigidity.Tensor
