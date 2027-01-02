import Mettapedia.Combinatorics.WitnessRigidity.IntegralSectionContrast

/-!
# Additive encodings with a specified common denominator
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
open Finset SignedMarginal
open LocalDistribution (Agrees)
open scoped Classical

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → ℤ}
variable {F : Visible V}

noncomputable section

abbrev Law (V A : Type*) := (V → A) → ℤ
abbrev Operator (V A : Type*) := Law V A →+ Law V A

/-- After multiplying all marginals by D, choose a representative
depending only on the visible data, additively in the input. -/
structure Scaled (F : Visible V) (D : ℤ) (P : Operator V A) : Prop where
  recover : ∀ w s, F s → ∀ a, observe (P w) s a = D * observe w s a
  forget : ∀ u v, Realizes F (observe u) v → P u = P v

variable {P Q : Operator V A} {D E : ℤ}

def anchored (d : V → A) (F : Visible V) : Operator V A :=
  AddMonoidHom.mk' (project d F) (project_add d F)

theorem scaled_anchored (hf : Lower F) (d : V → A) :
    Scaled F 1 (anchored d F) := by
  constructor
  · intro w s hs a
    rw [one_mul]
    exact project_realizes hf d w s hs a
  · exact fun _ _ h => (same_iff hf d).mpr h

theorem observe_smul (D : ℤ) (w : Law V A) (s : Finset V) (a : V → A) :
    observe (D • w) s a = D * observe w s a := by
  simp [observe,Pi.smul_apply,mul_sum]

theorem observe_univ (w : Law V A) (a : V → A) : observe w univ a = w a := by
  have he (b : V → A) : Agrees univ b a ↔ b = a := by
    simp [Agrees,funext_iff]
  simp [observe,he,sum_filter]

theorem Scaled.comp (hp : Scaled F D P) (hq : Scaled F E Q) (w : Law V A) :
    P (Q w) = E • P w := by
  rw [← map_zsmul]
  apply hp.forget
  intro s hs a
  rw [observe_smul,hq.recover _ _ hs]

theorem Scaled.add (hp : Scaled F D P) (hq : Scaled F E Q) :
    Scaled F (D + E) (P + Q) := by
  constructor
  · intro w s hs a
    have hh : observe (P w + Q w) s a = observe (P w) s a + observe (Q w) s a := by
      simp [observe,sum_add_distrib]
    rw [AddMonoidHom.add_apply,hh,hp.recover _ _ hs,hq.recover _ _ hs,add_mul]
  · intro u v h
    simp only [AddMonoidHom.add_apply,hp.forget u v h,hq.forget u v h]

theorem decomposes (w : Law V A) : w = ∑ a, w a • atom a := by
  funext b
  simp [Finset.sum_apply,atom,zsmul_eq_mul]

theorem linear (P : Operator V A) (w : Law V A) (b : V → A) :
    P w b = ∑ a, w a * P (atom a) b := by
  conv => lhs; rw [decomposes w]
  simp only [map_sum,map_zsmul,Finset.sum_apply,Pi.smul_apply]
  simp

end

end Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
