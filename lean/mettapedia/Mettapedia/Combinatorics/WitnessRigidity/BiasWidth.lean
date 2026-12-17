import Mettapedia.Combinatorics.WitnessRigidity.MixedScore

/-!
# From bias to an upper bound on distinct continuations

If the ternary score is sufficiently far from zero, at most seven
independent slope readings are needed to identify the linear part
of a continuation. A single additional trit determines the offset.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace QuadraticCut

variable {ι : Type*} [DecidableEq ι] {X Y S T x y : Finset ι}
    {a : ι → ι → F} {i j : ι} {d : ι → F}
variable {f g : Finset ι → F} {u : Finset ι → F} {z : Finset ι}

/-- A prefix can be summarized by its offset and a basis of slope values. -/
theorem Cross.compress (h : Cross X Y f u a)
    (bound : ∀ T ⊆ Y, Free a X T → T.card ≤ 7) :
    ∃ T ⊆ Y, T.card ≤ 7 ∧ ∀ x ⊆ X, ∀ z ⊆ X, u x = u z →
      (∀ j ∈ T, read a x j = read a z j) → ∀ y ⊆ Y, f (x ∪ y) = f (z ∪ y) := by
  obtain ⟨T,sub,free,e⟩ := maximal a X Y
  refine ⟨T,sub,bound T sub free,?_⟩
  intro x hx z hz c b y hy
  rw [← sub_eq_zero,h x hx z hz y hy,c,sub_self,zero_add]
  exact sum_eq_zero fun j hj => sub_eq_zero.mpr (e x hx z hz b j (hy hj))

theorem Cross.seven (h : Cross X Y f u a)
    (big : 11 * 2^X.card * 2^Y.card ≤ 16 * test X Y f)
    (sub : T ⊆ Y) (free : Free a X T) : T.card ≤ 7 := by
  by_contra! gt
  obtain ⟨S,hs,sz⟩ := exists_subset_card_eq (show 8 ≤ T.card from gt)
  have e := h.bias (hs.trans sub) (free.sub hs)
  rw [sz] at e
  have sq := pow_le_pow_left₀ (by positivity) big 2
  have nz : 0 < ((2:ℤ)^X.card * 2^Y.card)^2 := by positivity
  norm_num at e
  linarith

/-- Continuations are functions of assignments on the remaining set.
Evaluate on arbitrary ambient assignments by discarding the other bits. -/
def continuations (f : Finset ι → F) (X Y : Finset ι) [Fintype ι] :=
  X.powerset.image fun x y => f (x ∪ (y ∩ Y))

theorem image_bound {A B C : Type*} [DecidableEq B] [DecidableEq C] {S : Finset A}
    {f : A → B} {g : A → C}
    (h : ∀ x ∈ S, ∀ z ∈ S, g x = g z → f x = f z) :
    (S.image f).card ≤ (S.image g).card := by
  classical
  have (x : S.image f) : ∃ a ∈ S, f a = x.val := mem_image.mp x.property
  choose s mem eq using this
  have le : Fintype.card (S.image f) ≤ Fintype.card (S.image g) := by
    apply Fintype.card_le_of_injective (fun x => (⟨g (s x),mem_image_of_mem g (mem x)⟩ :
      S.image g))
    intro x y he
    apply Subtype.ext
    exact (eq x).symm.trans ((h _ (mem x) _ (mem y) (congrArg Subtype.val he)).trans (eq y))
  simpa using le

theorem Cross.width [Fintype ι] (h : Cross X Y f u a)
    (big : 11 * 2^X.card * 2^Y.card ≤ 16 * test X Y f) :
    (continuations f X Y).card ≤ 6561 := by
  obtain ⟨T,_,sz,k⟩ := h.compress (fun _ s g => h.seven big s g)
  let code := fun x => (u x,fun j : T => read a x j.val)
  have le : (continuations f X Y).card ≤ (X.powerset.image code).card := by
    unfold continuations
    apply image_bound
    intro x hx z hz e
    have d := congrArg Prod.fst e
    have r := congrArg Prod.snd e
    funext y
    exact k x (mem_powerset.mp hx) z (mem_powerset.mp hz) d
      (fun j hj => congrFun r ⟨j,hj⟩) _ inter_subset_right
  apply le.trans
  apply (card_le_univ _).trans
  rw [Fintype.card_prod,Fintype.card_fun,ZMod.card,Fintype.card_coe]
  exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide : 0 < 3) sz)

theorem split_sum {R : Type*} [AddCommMonoid R] (g : Finset ι → R) (d : Disjoint X Y) :
    (∑ y ∈ Y.powerset, ∑ x ∈ X.powerset, g (x ∪ y)) = ∑ w ∈ (X ∪ Y).powerset, g w := by
  induction Y using Finset.induction_on generalizing g with
  | empty => simp
  | @insert j Y hj ih =>
    obtain ⟨hx,hy⟩ := disjoint_insert_right.mp d
    rw [union_insert,sum_powerset_insert hj,sum_powerset_insert (show j ∉ X ∪ Y by simp [hx,hj]),
      ih g hy]
    simp_rw [union_insert]
    exact congrArg _ (ih (fun w => g (insert j w)) hy)

def sparse (S : Finset ι) (f : Finset ι → F) :=
  16 * (S.powerset.filter fun x => f x ≠ 0).card ≤ 7 * 2^S.card

theorem signal (h : sparse (X ∪ Y) f) (d : Disjoint X Y) :
    11 * 2^X.card * 2^Y.card ≤ 16 * test X Y f := by
  have e (x) : score (f x) = 2 - 3 * (if f x ≠ 0 then (1:ℤ) else 0) := by
    unfold score
    split <;> simp_all
  rw [test,split_sum (fun w => score (f w)) d]
  simp_rw [e,sum_sub_distrib,← mul_sum]
  have z : (∑ x ∈ (X ∪ Y).powerset, if f x ≠ 0 then (1:ℤ) else 0) =
      ((X ∪ Y).powerset.filter fun x => f x ≠ 0).card := by rw [← sum_boole]
  rw [z,sum_const,nsmul_eq_mul,card_powerset,card_union_of_disjoint d,pow_add]
  unfold sparse at h
  rw [card_union_of_disjoint d,pow_add] at h
  have v := Int.ofNat_le.mpr h
  push_cast at v ⊢
  linarith

end QuadraticCut

end Mettapedia.Combinatorics.WitnessRigidity
