import Mettapedia.Combinatorics.WitnessRigidity.PlaceArcSigned

/-!
# Reduce the two-term border problem to a field-independent test on partitions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PlaceArc
open Finset Equiv EdgeRank MvPolynomial IsLocalRing
open scoped Classical

variable {K F R I J V T : Type*} [Field K] [Field F] [CommRing R]
variable {Q : I → I → I → I → Prop} {H : I → I → I → I → I → I → Prop}

variable [Fintype V] [DecidableEq V]

def Pairs (a b c d : R) := a = b ∧ c = d ∨ a = c ∧ b = d

theorem pair {a b c d : K} (mul : a*d = b*c) (add : a+d = b+c) :
    Pairs a b c d := by
  have eq : (a-b)*(a-c) = 0 := by linear_combination a * add - mul
  rcases mul_eq_zero.mp eq with h|h
  · have e := sub_eq_zero.mp h
    rw [e] at add
    exact Or.inl ⟨e,(add_left_cancel add).symm⟩
  have e := sub_eq_zero.mp h
  rw [e,add_comm b] at add
  exact Or.inr ⟨e,(add_left_cancel add).symm⟩

def Coherent (w : Perm V → K) :=
  ∀ a b c d, square a b c d → Pairs (w a) (w b) (w c) (w d)

def Monochrome (w : Perm V → K) (p : Perm V) :=
  ∃ a b c d e f, face a b c d e f ∧ w a = w p ∧ w b = w p ∧ w c = w p ∧
    w d = w p ∧ w e = w p ∧ w f = w p

theorem impossible (odd : (2 : K) ≠ 0)
    (forces : ∀ w : Perm V → K, Coherent w → ∀ p, Monochrome w p)
    {w : Perm V → K} (valid : Valid square face w) (flat : Flat square w)
    (nz : ∃ i, w i ≠ 0) : False := by
  obtain ⟨p,hp⟩ := nz
  have pairs : Coherent w := fun a b c d q =>
    pair (valid.quad a b c d q) (flat a b c d q)
  obtain ⟨a,b,c,d,e,f,h,ha,hb,hc,hd,he,hf⟩ := forces w pairs p
  have no := valid.cube _ _ _ _ _ _ h
  rw [ha,hb,hc,hd,he,hf,← two_mul] at no
  exact mul_ne_zero odd (mul_ne_zero (mul_ne_zero hp hp) hp) no

end Mettapedia.Combinatorics.WitnessRigidity.PlaceArc
