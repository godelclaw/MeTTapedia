import Mettapedia.Combinatorics.WitnessRigidity.BinaryRealizationRows
import Mettapedia.Combinatorics.WitnessRigidity.GenericCompletionPrimitive
import Mettapedia.Combinatorics.WitnessRigidity.GenericCompletionBound

/-!
# Simultaneous sharpness for a specified constant row space

One polynomial factor works for every column list. Every choice
of greatest common divisor gives the same support sizes.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryRealization
open Finset Matrix MvPolynomial PrimitiveRows WideMinors LaminarMinors GenericCompletion ReachableRows
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

open MonomialChart

variable [Field K] {s : Finset (Fin r)} {j : Fin r → J} {D : Table r J K} [Fintype J]

theorem Anchored.constants_eq (h : Anchored s D) (big : Large (hybrid s D)) :
    constants (model s D) = constants (hybrid s D) :=
  Submodule.ext fun _ => h.within.same (h.large big) big

theorem Anchored.factor (h : Anchored s D) (wide : r < Fintype.card J)
    (big : Large (hybrid s D)) :
    ∃ g, Content (minors (model s D)) g ∧
      ∀ j, minors (model s D) j = g * minors (hybrid s D) j := by
  have prim := GenericCompletion.primitive wide big
  obtain ⟨d,eq⟩ := prim.multiple (q := minors (model s D)) big fun i j => by
    rw [mul_comm,mul_comm (minors (model s D) j)]
    exact h.within.cross (h.large big) big j i
  exact ⟨d,⟨fun i => ⟨_,eq i⟩,fun g div => prim.cancel (fun i => (eq i) ▸ div i)⟩,eq⟩

theorem quotient_size {p q : I → Poly σ K} {g d x : Poly σ K}
    (big : ∃ j, p j ≠ 0) (hd : Content p d) (eq : ∀ i, p i = d * q i)
    (hg : Content p g) {j : I} (e : p j = g * x) :
    x.support.card = (q j).support.card := by
  obtain ⟨i,hi⟩ := big
  have dn := ne_zero_of_dvd_ne_zero hi (hd.1 i)
  obtain ⟨b,hb⟩ := hd.2 g hg.1
  obtain ⟨c,hc⟩ := hg.2 d hd.1
  have unit : Single c := Single.of_dvd Single.one ⟨b,by
    apply mul_left_cancel₀ dn
    rw [mul_one,← mul_assoc,← hc,← hb]⟩
  have same := (eq j).symm.trans e
  rw [hc,mul_assoc] at same
  rw [mul_left_cancel₀ dn same,unit.size]

def Optimal (V : Submodule K (J → K)) (Y : Table r J (Poly σ K)) :=
  Large Y ∧ constants Y = V ∧
    ∀ j : Fin r → J, Function.Injective j →
      ∀ g p, Content (minors Y) g → minors Y j = g * p → p.support.card = profile V j

theorem Anchored.optimal (h : Anchored s D) (wide : r < Fintype.card J)
    (big : Large (hybrid s D)) :
    Optimal (Submodule.span K (Set.range fun i : s => D i.val)) (model s D) := by
  rw [← GenericCompletion.span wide big]
  obtain ⟨d,hd,eq⟩ := h.factor wide big
  refine ⟨h.large big,h.constants_eq big,fun j hj _ _ gp e => ?_⟩
  rw [quotient_size (h.large big) hd eq gp e,exact_count wide big hj]

end Mettapedia.Combinatorics.WitnessRigidity.BinaryRealization
