import Mettapedia.Combinatorics.WitnessRigidity.HexagonInvariant
import Mettapedia.Combinatorics.WitnessRigidity.HexagonShape

/-!
# Testing a quadratic vector of marks with only quadratic equations
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Hexagon

open Lift

open Routing

abbrev Tests := Disk ⊕ Cell ⊕ Unit

def test (m : Word) (w : Vec Disk) (h : F) : Vec Tests
  | .inl i => project m i - w i
  | .inr (.inl i) => row (expand w) m h i - row (expand w) m h (i.1,0)
  | .inr (.inr _) => row (expand w) m h (false,0) + row (expand w) m h (true,0)
      + center (expand w) h

theorem test_eq (m : Word) (w : Vec Disk) (h : F) :
    test m w h = 0 ↔ project m = w ∧ Accepts h m := by
  constructor
  · intro eq
    have e : project m = w := funext fun i => sub_eq_zero.mp (congrFun eq (.inl i))
    refine ⟨e,(descend ..).mp ?_⟩
    rw [e]
    exact ⟨fun i => sub_eq_zero.mp (congrFun eq (.inr (.inl i))),
      congrFun eq (.inr (.inr ()))⟩
  rintro ⟨rfl,a⟩
  obtain ⟨s,t⟩ := (descend ..).mpr a
  funext i
  rcases i with i|i|i
  · exact sub_self _
  · exact sub_eq_zero.mpr (s i)
  exact t

theorem expand_add (a b : Vec Disk) : expand (a+b) = expand a + expand b := by
  ext i
  simp [expand]
  split <;> simp

@[simp] theorem expand_zero : expand 0 = 0 := by ext; simp [expand]

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

theorem minus {f g : X → Y} (a : Quadratic f) (b : Quadratic g) :
    Quadratic (fun x => f x - g x) := by
  intro u v w
  have e : ∀ s t, polar (fun x => f x - g x) s t = polar f s t - polar g s t := by
    intro s t; dsimp only [polar]; abel
  rw [e,e,e,a,b]; abel

theorem eqs {m : X → Word} {w : X → Vec Disk} {h : X → F}
    (mq : Quadratic m) (wa : ∀ x y, w (x+y) = w x + w y)
    (ha : ∀ x y, h (x+y) = h x + h y) :
    Quadratic (fun x => test (m x) (w x) (h x)) := by
  have wz : w 0 = 0 := by simpa using (wa 0 0).symm
  have hz : h 0 = 0 := by simpa using (ha 0 0).symm
  have raw (i : Cell) : Quadratic (fun x => row (expand (w x)) (m x) (h x) i) := by
    have quad : Quadratic (fun x => (expand (w x) i)^2 +
        side i.2 * (h x - total (expand (w x)) (!i.1)) * expand (w x) i) := by
      intro u v t
      simp only [polar,total,wa,ha,wz,hz,expand_zero,expand_add,Pi.add_apply,Pi.zero_apply]
      ring
    simp only [row,sub_add_eq_add_sub]
    exact minus quad (components.mp mq i)
  have cq : Quadratic (fun x => center (expand (w x)) (h x)) := by
    intro u v t
    simp only [polar,total,center,wa,ha,wz,hz,expand_zero,expand_add,Pi.add_apply,Pi.zero_apply]
    ring
  apply components.mpr
  rintro (i|i|_)
  · apply minus
    · intro u v t
      have e := components.mp mq i.val u v t
      have d := components.mp mq tip u v t
      simp only [polar,project] at *
      linear_combination e - axis i * d
    intro u v t
    simp [polar,wa,wz]
  · exact minus (raw i) (raw (i.1,0))
  exact quadratic_law.add (quadratic_law.add (raw _) (raw _)) cq

end Hexagon
end Mettapedia.Combinatorics.WitnessRigidity
