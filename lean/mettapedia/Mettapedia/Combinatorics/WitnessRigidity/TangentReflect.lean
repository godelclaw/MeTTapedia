import Mettapedia.Combinatorics.WitnessRigidity.TangentSection

/-!
# Transport of a reflected pair to the center
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Tangent

open Lift

open Twin
variable {X Y Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] {Q : X × X × Z → Y}
  {A : Type*} {c : X × X × Z} {u : X} {w : A → X × Z}

theorem Section.restore (h : Section Q c u w) (q : Quadratic Q) {a i j : A}
    (e : w i - w a = -(w j - w a)) :
    Q (c+(0,w i - w a)) = Q c := by
  let d : X × X × Z := (0,w i - w a)
  let t := c+(u,w a)
  have f : t+d = c+(u,w i) := by simp [t,d,add_assoc]
  have g : t-d = c+(u,w j) := by simp [t,d,e,sub_eq_add_neg,add_assoc]
  have r : Q (c+d) = Q (c-d) := sub_eq_zero.mp (h.sub q a i)
  have k := across q c d t
  have l : Q t = 0 := h.pos a
  rw [← r,f,g,h.pos,h.pos,l,zero_add,sub_zero,sub_zero,twice,neg_inj] at k
  exact k

def Section.into (h : Section Q c u w) (q : Quadratic Q) (a i : A) :
    (vertical q c).ker := ⟨_,h.sub q a i⟩

theorem Section.injective (h : Section Q c u w) (q : Quadratic Q) (a : A) :
    Function.Injective (h.into q a) := by
  intro i j e
  have t : w i - w a = w j - w a := congrArg Subtype.val e
  exact h.inj (congrArg Prod.fst (sub_left_inj.mp t))

theorem Section.bound [Fintype X] [Fintype Z] [Fintype A]
    (h : Section Q c u w) (q : Quadratic Q) :
    Fintype.card A ≤ 3^defect q c := by
  classical
  rcases isEmpty_or_nonempty A with i|i
  · simp
  obtain ⟨a⟩ := i
  simpa only [Energy.pow_card,defect] using Fintype.card_le_of_injective _ (h.injective q a)

end Tangent
end Mettapedia.Combinatorics.WitnessRigidity
