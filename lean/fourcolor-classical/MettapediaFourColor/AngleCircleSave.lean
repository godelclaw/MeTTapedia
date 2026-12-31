import MettapediaFourColor.AngleCircleBook
import MettapediaFourColor.StraightAngleStage

/-!
# Every retained actual pair survives the numbered tests
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

structure Represents (g : Moves) (Γ : Graph) (S : Stage) (f : S.A → ℕ) : Prop where
  hit : ∀ {x y}, S.pairs x y → Listed Γ (f x) (f y)
  left : ∀ {x y}, S.pairs x y → f (S.step x) = g.go (f x) ∧ f (S.step.symm x) = g.back (f x)
  right : ∀ {x y}, S.pairs x y → f (S.step y) = g.go (f y) ∧ f (S.step.symm y) = g.back (f y)

variable {S : Stage} {f : S.A → ℕ} {g : Moves} {B : Book} {n : ℕ} {Γ : Graph}
  (rep : Represents g Γ S f) (ok : certified g B n Γ)
  {x y : S.A}

theorem prior {i : ℕ} (a : (S.cut i).pairs x y) : S.pairs x y := by
  induction i with
  | zero => exact a
  | succ i ih => exact ih a.1.1

include rep ok

theorem retained (i : ℕ) (u v : S.A) (a : (S.cut i).pairs u v) :
    Witness B (i+1) (f u) (f v) := by
  induction i generalizing u v with
  | zero => exact (certify ok (rep.hit a)).1
  | succ i ih =>
    obtain ⟨⟨old,⟨z,s,t⟩,⟨w,p,q⟩⟩,_⟩ := a
    have link := prior (S := S) (i := i) old
    have atU := rep.left link
    have atV := rep.right link
    obtain ⟨k,h,vk⟩ := ih _ _ old
    refine ⟨k,h,?_⟩
    by_cases b : i+1 < k
    · simp [alive];omega
    have ev := List.all_eq_true.mp (certify ok (rep.hit link)).2 (f v,k) h
    change explains g B n (f u) (f v) k at ev
    obtain h0|⟨_,bad⟩ := Bool.or_eq_true_iff.mp ev |>.imp_right Bool.and_eq_true_iff.mp
    · exact Bool.or_eq_true_iff.mpr (.inl h0)
    have face₁ := ih _ _ s
    have face₂ := ih _ _ t
    have face₃ := ih _ _ p
    have face₄ := ih _ _ q
    rw [atU.1] at face₁
    rw [atV.2,(rep.right (prior (S := S) (i := i) s)).1] at face₂
    rw [atV.1] at face₃
    rw [atU.2,(rep.right (prior (S := S) (i := i) p)).1] at face₄
    simp [present face₁ face₂ (le_of_not_gt b),present face₃ face₄ (le_of_not_gt b)] at bad

theorem lasting (a : (S.cut n).pairs x y) : (f y,0) ∈ B.get (f x) := by
  obtain ⟨k,h,u⟩ := retained rep ok n x y a
  have v := List.all_eq_true.mp (certify ok (rep.hit (prior a))).2 (f y,k) h
  change explains g B n (f x) (f y) k at v
  have : k = 0 := by
    simp [explains] at v
    simp [alive] at u
    omega
  exact this ▸ h

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
