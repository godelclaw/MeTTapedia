import Mettapedia.Combinatorics.WitnessRigidity.EdgeRankSum

/-!
# An arbitrary permutation test controls every specialization including singular weights
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeRank
open Matrix Finset EdgePacking
open scoped Classical

variable {K F R W X V : Type*} [Field K] [Field F] [CommRing R]
  [Fintype W] [Fintype X] [Fintype V]

abbrev Functions (V K : Type*) [Field K] := FractionRing (MvPolynomial (V × V) K)

noncomputable def indet (K : Type*) [Field K] (a b : V) : Functions V K :=
  algebraMap _ _ (MvPolynomial.X (a,b) : MvPolynomial (V × V) K)

omit [Fintype V] in
theorem indet_regular : Regular (indet K (V := V)) := by
  let f := algebraMap (MvPolynomial (V × V) K) (Functions V K)
  have inj := IsFractionRing.injective (MvPolynomial (V × V) K) (Functions V K)
  constructor
  · intro a b eq
    exact MvPolynomial.X_ne_zero (R := K) (a,b) (inj (eq.trans (map_zero f).symm))
  intro a b c d ne diff eq
  unfold indet at eq
  rw [← map_mul,← map_mul] at eq
  let w : V × V → K := fun z => if z = (a,d) then 0 else 1
  have wrong := congrArg (MvPolynomial.eval w) (inj eq)
  simp [w,ne.symm,diff] at wrong

def product (u : V → V → K) (p : Equiv.Perm V) := ∏ v, u v (p v)

def test (A : W → X → Equiv.Perm V) (t : Equiv.Perm V → R) : Matrix W X R :=
  of (fun w x => t (A w x))

theorem singular (A : W → X → Equiv.Perm V) (u : V → V → K) :
    (test A (product u)).rank ≤ (test A (product (indet K))).rank := by
  let B : Matrix W X (MvPolynomial (V × V) K) :=
    of (fun w x => ∏ i, MvPolynomial.X (i,A w x i))
  let f := MvPolynomial.eval (Function.uncurry u)
  let g := algebraMap (MvPolynomial (V × V) K) (Functions V K)
  have left : B.map f = test A (product u) := by
    ext w x
    simp [B,f,test,product]
  have right : B.map g = test A (product (indet K)) := by
    ext w x
    simp [B,g,test,product,indet]
  rw [← left,← right]
  exact specialize B f g (IsFractionRing.injective _ _)

variable {T : Type*} [Fintype T]

def Expansion (t : Equiv.Perm V → K) (u : T → V → V → K) (c : T → K) :=
  ∀ p, t p = ∑ i, c i * product (u i) p

theorem Expansion.rank (A : W → X → Equiv.Perm V) {t : Equiv.Perm V → K}
    {u : T → V → V → K} {c : T → K} (h : Expansion t u c) :
    (test A t).rank ≤ Fintype.card T * (test A (product (indet K))).rank := by
  have eq : test A t = ∑ i, c i • test A (product (u i)) := by
    ext w x
    simp [test,h _,Matrix.sum_apply]
  rw [eq]
  exact finite_sum _ _ univ (fun i => singular A (u i))

end Mettapedia.Combinatorics.WitnessRigidity.EdgeRank
