import Mettapedia.Combinatorics.WitnessRigidity.CubicConeLower

/-!
# Entrywise verification suffices for arbitrary coordinate types
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubicCone
open Finset CubicTest Module
open scoped Classical

variable {I J : Type*} [Fintype I] {w : I → ℚ} {x y z u : I → J → ℚ}
variable {a b c d : Cone (J → ℚ)}

def Entries (a b c d : J → ℚ) (x y z u : I → J → ℚ) (w : I → ℚ) : Prop :=
  ∀ i j k l, ∑ m, w m * (x m i * y m j * z m k * u m l) = a i * b j * c k * d l

/-- Rotate one slot to the end and apply a linear functional to it. -/
theorem rotate {v : J → ℚ} {f : I → ℚ} {c : ℚ} (p : Dual ℚ (J → ℚ))
    (h : ∀ j, ∑ i, w i * (x i j * f i) = v j * c) :
    ∑ i, w i * (f i * p (x i)) = c * p v := by
  have eq : ∑ i, (w i * f i) • x i = c • v := by
    funext j
    rw [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm,← h]
    apply sum_congr rfl
    intro i _
    rw [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_comm (f i)]
  have he := congrArg p eq
  simpa only [map_sum,map_smul,smul_eq_mul,mul_assoc] using he

theorem entries_iff : Entries a.target b.target c.target d.target x y z u w ↔
    Represents a b c d x y z u w := by
  constructor
  · intro e p q r t
    have first (j k l) : ∑ m, w m * (y m j * z m k * u m l * p (x m)) =
        b.target j * c.target k * d.target l * p a.target := by
      apply rotate
      intro i
      simpa only [mul_assoc] using e i j k l
    have second (k l) : ∑ m, w m * (z m k * u m l * p (x m) * q (y m)) =
        c.target k * d.target l * p a.target * q b.target := by
      apply rotate
      intro j
      simpa only [mul_assoc] using first j k l
    have third (l) : ∑ m, w m * (u m l * p (x m) * q (y m) * r (z m)) =
        d.target l * p a.target * q b.target * r c.target := by
      apply rotate
      intro k
      simpa only [mul_assoc] using second k l
    apply rotate
    intro l
    simpa only [mul_assoc] using third l
  exact fun h i j k l => h (LinearMap.proj i) (LinearMap.proj j) (LinearMap.proj k)
    (LinearMap.proj l)

end Mettapedia.Combinatorics.WitnessRigidity.CubicCone
