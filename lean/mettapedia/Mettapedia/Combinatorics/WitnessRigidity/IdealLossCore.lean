import Mettapedia.Combinatorics.WitnessRigidity.IdealLossSplit

/-!
# Certifying the small leading blocks at separate specializations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IdealLoss
open Finset Matrix SubsetTest ResidualKernel SquarePair
open scoped Classical

variable {K V Y D R : Type*} [Field K] [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [CommRing R] {h t p r : ℕ}

structure Choice (V : Type*) (t h p r : ℕ) where
  test : Fin r → Slice V (t-h)
  use : Fin r → Fin h
  base : Fin r → Finset V
  size : ∀ i, (base i).card + h + p = t + 2

def minor (u : Choice V t h p r) (a : Fin h → V → R) : Matrix (Fin r) (Fin r) R :=
  of (fun i j => lift (a (u.use j)) (u.base j) (u.test i))

def Certified (K V : Type*) [Field K] [DecidableEq V] (t p : ℕ) (q : ℕ → ℕ) :=
  ∀ h ≤ t, ∃ (u : Choice V t h p (q h)) (a : Fin h → V → K), IsUnit (minor u a)

omit [Fintype V] in
theorem map_minor (u : Choice V t h p r) (a : Fin h → V → R) (f : R →+* K) :
    (minor u a).map f = minor u (fun i j => f (a i j)) := by
  ext i j
  exact map_lift _ _ _ _

omit [Fintype V] [DecidableEq D] [Fintype D] in
theorem generic_minor (u : Choice V t h p r) (a : Fin h → V → K) (unit : IsUnit (minor u a))
    (H : Slice D h) : IsUnit (minor u (generic K ∘ pick H)) := by
  let R := MvPolynomial (D × V) K
  let X : Fin h → V → R := fun i v => MvPolynomial.X (pick H i,v)
  let g := algebraMap R (FieldOf K D V)
  let b := Function.extend (pick H) a 0
  let f := MvPolynomial.eval (Function.uncurry b)
  have e : (fun i j => f (X i j)) = a := by
    funext i j
    simp [X,f,b,(pick_inj H).extend_apply]
  have at_a : (minor u X).map f = minor u a := by rw [map_minor,e]
  have at_g : (minor u X).map g = minor u (generic K ∘ pick H) := map_minor _ _ _
  have ef : f (minor u X).det = ((minor u X).map f).det := f.map_det _
  have eg : g (minor u X).det = ((minor u X).map g).det := g.map_det _
  rw [← at_a,isUnit_iff_isUnit_det,← ef,isUnit_iff_ne_zero] at unit
  rw [← at_g,isUnit_iff_isUnit_det,← eg,isUnit_iff_ne_zero,← map_zero g,
    (IsFractionRing.injective R (FieldOf K D V)).ne_iff]
  exact fun eq => unit (by rw [eq,map_zero])

end Mettapedia.Combinatorics.WitnessRigidity.IdealLoss
