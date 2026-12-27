import Mettapedia.Combinatorics.WitnessRigidity.PlaceArcNormalize

/-!
# Homogeneous binomials and the mixed identity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PlaceArc
open Finset Equiv EdgeRank MvPolynomial IsLocalRing
open scoped Classical

variable {K F R I J V T : Type*} [Field K] [Field F] [CommRing R]
variable (Q : I → I → I → I → Prop) (H : I → I → I → I → I → I → Prop)

structure Valid (x : I → R) : Prop where
  quad : ∀ i j k l, Q i j k l → x i * x l = x j * x k
  cube : ∀ i j k l m n, H i j k l m n →
    x i * x j * x k + x l * x m * x n = 0

def Flat (v : I → R) :=
  ∀ i j k l, Q i j k l → v i + v l = v j + v k

variable {Q H}

theorem Valid.scale {x : I → R} (a : Valid Q H x) (z : R) :
    Valid Q H (fun i => z * x i) := by
  constructor
  · intro i j k l q
    rw [mul_mul_mul_comm,mul_mul_mul_comm z (x j),a.quad i j k l q]
  intro i j k l m n q
  calc
    _ = z^3 * (x i * x j * x k + x l * x m * x n) := by ring
    _ = 0 := by rw [a.cube i j k l m n q,mul_zero]

theorem Valid.map {S : Type*} [CommRing S] {x : I → R} (a : Valid Q H x) (f : R →+* S) :
    Valid Q H (f ∘ x) := by
  constructor
  · intro i j k l q
    exact (map_mul f _ _).symm.trans ((congrArg f (a.quad i j k l q)).trans (map_mul f _ _))
  intro i j k l m n q
  simpa only [Function.comp_apply,map_add,map_mul,map_zero] using congrArg f (a.cube i j k l m n q)

theorem Valid.reflect {S : Type*} [CommRing S] {x : I → R}
    {f : R →+* S} (inj : Function.Injective f) (a : Valid Q H (f ∘ x)) : Valid Q H x := by
  constructor
  · intro i j k l q
    apply inj
    rw [map_mul,map_mul]
    exact a.quad _ _ _ _ q
  intro i j k l m n q
  apply inj
  simp only [map_add,map_mul,map_zero]
  exact a.cube _ _ _ _ _ _ q

theorem mixed {x y : I → R} (a : Valid Q H x) (b : Valid Q H y) (c : I → R)
    (e : ∀ i, c i = x i + y i) {i j k l} (q : Q i j k l) :
    c i * c l - c j * c k = x i * c l + c i * x l - x j * c k - c j * x k := by
  simp_rw [e]
  linear_combination b.quad i j k l q - a.quad i j k l q

end Mettapedia.Combinatorics.WitnessRigidity.PlaceArc
