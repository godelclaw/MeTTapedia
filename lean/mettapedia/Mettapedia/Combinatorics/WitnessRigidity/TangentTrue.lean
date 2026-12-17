import Mettapedia.Combinatorics.WitnessRigidity.TangentSlack

/-!
# A true center can keep only a small reflected intersection
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Tangent

open Lift

open Twin Palette
variable {I Y Z : Type*} [Fintype I] [AddCommGroup Y] [Module F Y]
  [Fintype Z] [AddCommGroup Z] [Module F Z] {Q : Vec I × Vec I × Z → Y}
variable {A : Type*} [Fintype A] {x b u : Vec I} {v : Z} {w : A → Vec I × Z}

omit [Fintype I] [Fintype Z] [Fintype A] in
theorem Section.same (h : Section Q (x,b,v) u w) (q : Quadratic Q) (s : Exact Q)
    (z : Q (x,b,v) = 0) {a i : A}
    (t : ∃ j, h.into q a i = -h.into q a j) {l : I} (d : x l = 0) :
    (w i).1 l = (w a).1 l := by
  obtain ⟨j,e⟩ := t
  have g : w i - w a = -(w j - w a) := congrArg Subtype.val e
  have r := (h.restore q g).trans z
  have f := (s x b).mp ⟨v,z⟩ l d
  have m : Valid x (b+((w i).1-(w a).1)) := by
    apply (s _ _).mp
    exact ⟨v+((w i).2-(w a).2),by
      change Q (x+0, b+((w i).1-(w a).1),v+((w i).2-(w a).2)) = 0 at r
      rwa [add_zero] at r⟩
  simpa only [Pi.add_apply,Pi.sub_apply,f,zero_add,sub_eq_zero] using m l d

theorem Section.true_bound (h : Section Q (x,b,v) u w) (q : Quadratic Q)
    (s : Exact Q) (z : Q (x,b,v) = 0) :
    2 * Fintype.card A ≤ 3^defect q (x,b,v) + 3^Clash.supportSize x := by
  classical
  rcases isEmpty_or_nonempty A with i|i
  · simp
  obtain ⟨a⟩ := i
  let g (t : A) : Vec (Clash.active x) := fun j => (w t).1 j.val
  have inj (i j) (p : ∃ k, h.into q a i = -h.into q a k)
      (r : ∃ k, h.into q a j = -h.into q a k) (t : g i = g j) : i = j := by
    apply h.inj
    funext l
    by_cases c : x l = 0
    · exact (h.same q s z p c).trans (h.same q s z r c).symm
    exact congrFun t ⟨l,c⟩
  apply (reflection _ (h.injective q a) g inj).trans_eq
  rw [Energy.pow_card (↥(vertical q (x,b,v)).ker),Fintype.card_fun,
    show Fintype.card F = 3 from ZMod.card _]
  unfold defect Clash.supportSize
  congr 2

end Tangent
end Mettapedia.Combinatorics.WitnessRigidity
