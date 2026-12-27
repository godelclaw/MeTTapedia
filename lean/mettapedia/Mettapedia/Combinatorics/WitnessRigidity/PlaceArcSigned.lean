import Mettapedia.Combinatorics.WitnessRigidity.PlaceArcReduction
import Mettapedia.Combinatorics.WitnessRigidity.PlaceArcProducts

/-!
# Signed edge products satisfy the balanced quadrics and cubics
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PlaceArc
open Finset Equiv EdgeRank MvPolynomial IsLocalRing
open scoped Classical

variable {K F R I J V T : Type*} [Field K] [Field F] [CommRing R]
variable {Q : I → I → I → I → Prop} {H : I → I → I → I → I → I → Prop}

variable [Fintype V] [DecidableEq V]

def parity (a : Perm V) : ℤ := Perm.sign a

def square (a b c d : Perm V) :=
  parity a * parity d = parity b * parity c ∧
  ∀ i, List.Perm [a i,d i] [b i,c i]

def face (a b c d e f : Perm V) :=
  parity a * parity b * parity c + parity d * parity e * parity f = 0 ∧
  ∀ i, List.Perm [a i,b i,c i] [d i,e i,f i]

def signed (u : V → V → F) (a : Perm V) := signValue F a * product u a

theorem on_square (u : V → V → F) (a b c d : Perm V) (q : square a b c d) :
    signed u a * signed u d = signed u b * signed u c := by
  have eq : signValue F a * signValue F d = signValue F b * signValue F c := by
    simpa [signValue,parity] using congrArg (Int.castRingHom F) q.1
  unfold signed product
  rw [mul_mul_mul_comm,mul_mul_mul_comm (signValue F b),eq,← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun i _ => by simpa using ((q.2 i).map (u i)).prod_eq

omit [Fintype V] [DecidableEq V] in
theorem triple (a b c x y z : F) : a*x * (b*y) * (c*z) = a*b*c * (x*y*z) := by ring

theorem on_face (u : V → V → F) (a b c d e f : Perm V) (q : face a b c d e f) :
    signed u a * signed u b * signed u c + signed u d * signed u e * signed u f = 0 := by
  have eq : signValue F a * signValue F b * signValue F c +
      signValue F d * signValue F e * signValue F f = 0 := by
    simpa [signValue,parity] using congrArg (Int.castRingHom F) q.1
  have same : product u a * product u b * product u c =
      product u d * product u e * product u f := by
    unfold product
    simp only [← Finset.prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc]
      using ((q.2 i).map (u i)).prod_eq
  unfold signed
  rw [triple,triple (signValue F d),same,← add_mul,eq,zero_mul]

theorem signed_valid (u : V → V → F) : Valid square face (signed u) :=
  ⟨on_square _,on_face _⟩

end Mettapedia.Combinatorics.WitnessRigidity.PlaceArc
