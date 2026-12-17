import Mettapedia.Combinatorics.WitnessRigidity.ClashErase

/-!
# A rank certificate for every vertical difference
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Palette

variable {I Y : Type*} [AddCommGroup Y] [Module F Y] {P : Input I → Y}
  {p : Input I} {d : Vec I}

def Agrees (P : Input I → Y) : Prop :=
  ∀ a b : Input I, a.1 = b.1 → P a = P b → Valid a.1 a.2 → Valid b.1 b.2

omit [Module F Y] [AddCommGroup Y] in
theorem agrees (s : Separating P) : Agrees P := fun a b _ => s a b

theorem erased_kernel (q : Quadratic P) (s : Agrees P)
    (g : Valid p.1 p.2) (c : P p = P (p + rise d)) (t : Vec (active d))
    (e : q.lin (rise d) (eraseAt p d t) = 0) : ∀ i, t i ≠ 1 := by
  intro i a
  exact erase_bad t i a (s (p+eraseAt p d t) (p+eraseAt p d t + rise d)
    (by simp [rise]) (translate q c _ e) (erase_valid g t))

theorem independent (q : Quadratic P) (s : Agrees P)
    (g : Valid p.1 p.2) (c : P p = P (p + rise d)) :
    Function.Injective ((q.lin (rise d)).rangeRestrict ∘ₗ eraseAt p d) := by
  rw [← LinearMap.ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro t h
  have e : q.lin (rise d) (eraseAt p d t) = 0 := congrArg Subtype.val h
  have a := erased_kernel q s g c t e
  have b := erased_kernel q s g c (-t) (by rw [map_neg,map_neg,e,neg_zero])
  ext i
  exact (by decide : ∀ x : F, x ≠ 1 → -x ≠ 1 → x = 0) _ (a i) (b i)

variable [Fintype I]

def supportSize (d : Vec I) := Fintype.card (active d)

noncomputable def rankAt (q : Quadratic P) (d : Vec I) := finrank F (q.lin (rise d)).range

theorem certificate (q : Quadratic P) (s : Agrees P)
    (g : Valid p.1 p.2) (c : P p = P (p + rise d)) :
    supportSize d ≤ rankAt q d := by
  classical
  have a := LinearMap.finrank_le_finrank_of_injective (independent q s g c)
  rw [show finrank F (Vec (active d)) = Fintype.card (active d) from finrank_pi _] at a
  exact a

omit [Fintype I] in
theorem same (q : Quadratic P) {a b : Input I}
    (c : P a = P (a + rise d)) (e : P b = P (b + rise d)) :
    q.lin (rise d) a = q.lin (rise d) b := by
  rw [Quadratic.lin_apply,Quadratic.lin_apply,symmetric,symmetric (q := P) _ b]
  simp only [polar,← c,← e,sub_self]

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
