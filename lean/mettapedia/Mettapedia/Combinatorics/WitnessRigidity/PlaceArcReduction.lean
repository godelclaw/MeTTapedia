import Mettapedia.Combinatorics.WitnessRigidity.PlaceArcEquations

/-!
# Two summands with arbitrary poles force a nonzero flat residual vector
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PlaceArc
open Finset Equiv EdgeRank MvPolynomial IsLocalRing
open scoped Classical

variable {K F R I J V T : Type*} [Field K] [Field F] [CommRing R]
variable {Q : I → I → I → I → Prop} {H : I → I → I → I → I → I → Prop}

variable (B : ValuationSubring F) (c : I → B) {x y : I → F}

theorem flat_of_poles (a : Valid Q H x) (b : Valid Q H y)
    (sum : ∀ i, B.subtype (c i) = x i + y i)
    (limit : ∀ i, residue B (c i) = 1)
    (z : B) (v : I → B) (reg : ∀ i, B.subtype (v i) = B.subtype z * x i) :
    Flat Q (residue B ∘ v) := by
  intro i j k l q
  have eq : z * (c i * c l - c j * c k) =
      v i * c l + c i * v l - v j * c k - c j * v k := by
    apply B.subtype_injective
    simp only [map_mul,map_add,map_sub,reg,mixed a b _ sum q]
    ring
  have flat := congrArg (residue B) eq
  simp only [map_mul,map_add,map_sub,limit,mul_one,one_mul,sub_self,mul_zero] at flat
  rw [← sub_add_eq_sub_sub] at flat
  exact sub_eq_zero.mp flat.symm

theorem residual [Fintype I] (a : Valid Q H x) (b : Valid Q H y)
    (sum : ∀ i, B.subtype (c i) = x i + y i)
    (limit : ∀ i, residue B (c i) = 1) [Nonempty I] :
    ∃ w : I → ResidueField B, Valid Q H w ∧ Flat Q w ∧ ∃ i, w i ≠ 0 := by
  obtain ⟨z,v,_,reg,unit⟩ := normalize B x
  have lift : Valid Q H v := by
    refine Valid.reflect B.subtype_injective ?_
    rw [show B.subtype ∘ v = _ from funext reg]
    exact a.scale _
  by_cases nz : ∃ i, residue B (v i) ≠ 0
  · exact ⟨_,lift.map (residue B),flat_of_poles B c a b sum limit z v reg,nz⟩
  push Not at nz
  have one : z = 1 := unit.resolve_right (by
    rintro ⟨i,h⟩
    exact one_ne_zero ((map_one (residue B)).symm.trans (h ▸ nz i)))
  have rem : Valid Q H (fun i => c i - v i) := by
    refine Valid.reflect B.subtype_injective ?_
    have e : B.subtype ∘ (fun i => c i - v i) = y := by
      funext i
      rw [Function.comp_apply,map_sub,reg,sum,one,map_one,one_mul,add_sub_cancel_left]
    rw [e]
    exact b
  have all : residue B ∘ (fun i => c i - v i) = fun _ => 1 := by
    funext i
    simp [limit,nz]
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨fun _ => 1,all ▸ rem.map (residue B),fun _ _ _ _ _ => rfl, i,one_ne_zero⟩

end Mettapedia.Combinatorics.WitnessRigidity.PlaceArc
