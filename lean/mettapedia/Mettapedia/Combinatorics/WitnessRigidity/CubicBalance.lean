import Mettapedia.Combinatorics.WitnessRigidity.ProbeBands

/-!
# A cubic indicator missing half by exactly one

In contrast with the quadratic obstruction, an affine ternary sum
and one selector bit allow an arbitrary number of inputs. The
all-ones word can be prescribed as a missing point.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}
variable {r : ℕ}
variable {B : ℕ}

open Spin

def Uses (S : Finset ι) (f : Finset ι → F) := ∀ x, f x = f (x ∩ S)

omit [Fintype ι] in
theorem Uses.same (h : Uses S f) (eq : x ∩ S = y ∩ S) : f x = f y :=
  (h x).trans ((congrArg f eq).trans (h y).symm)

def countAt (S : Finset ι) (f : Finset ι → F) (a : F) :=
  ∑ x ∈ S.powerset, if f x = a then 1 else (0 : ℕ)

omit [Fintype ι] in
theorem countAt_step (h : Uses S f) (hi : i ∉ S) {s : F} (nz : s ≠ 0) (t : F) :
    countAt (insert i S) (fun x => f x + s * bit F i x) (t-s) + countAt S f t = 2^S.card := by
  have rotate (a b c : F) (z : c ≠ 0) :
      (if a = b-c then 1 else 0) + (if a+c = b-c then 1 else 0) +
        (if a = b then 1 else 0) = (1:ℕ) := by revert a b c; decide
  unfold countAt
  rw [sum_powerset_insert hi,← sum_add_distrib,← sum_add_distrib,← card_powerset]
  refine (sum_const_nat (m := 1) ?_).trans (mul_one _)
  intro x hx
  have b := notMem_mono (mem_powerset.mp hx) hi
  have e : f (insert i x) = f x := h.same (by
    ext j
    by_cases v : j = i <;> simp [v,hi])
  simpa [e,bit,b] using rotate (f x) t s nz

theorem neighbours (S : Finset ι) :
    ∃ (L : Finset ι → F) (a b : F), Cost L 1 ∧ Uses S L ∧ L S ≠ a ∧
      countAt S L a + 1 = countAt S L b := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,1,0,(Cost.constant _).mono (by decide),fun _ => rfl,by simp,?_⟩
    simp [countAt]
  | @insert i S hi ih =>
    obtain ⟨L,a,b,c,h,_,w⟩ := ih
    obtain ⟨s,nz,d⟩ := (show ∀ x t : F, ∃ s : F, s ≠ 0 ∧ x+s ≠ t-s by decide) (L S) b
    have sc := (Cost.constant (ι := ι) s).mul (LinearForm.bit F i).cost
    refine ⟨fun x => L x + s * bit F i x,b-s,a-s,c.add sc,?_,?_,?_⟩
    · intro x
      have e : L x = L (x ∩ insert i S) := h.same (by ext; simp; tauto)
      dsimp only
      rw [← e]
      simp [bit]
    · have e : L (insert i S) = L S := h.same (by ext; simp; tauto)
      simpa [e,bit] using d
    have u := countAt_step h hi nz a
    have v := countAt_step h hi nz b
    omega

def atLevel (L : Finset ι → F) (a : F) (x : Finset ι) := if L x = a then (1:F) else 0

theorem atLevel_cost (c : Cost f 1) (a : F) : Cost (atLevel f a) 2 := by
  have t := c.sub ((Cost.constant a).mono (by decide : 0 ≤ 1))
  have eq : atLevel f a = fun x => 1 - (f x - a) * (f x - a) := by
    funext x
    exact (show ∀ u v : F, (if u = v then (1:F) else 0) = 1 - (u-v)*(u-v) by decide) _ _
  rw [eq]
  exact ((Cost.constant (1:F)).mono (by decide : 0 ≤ 2)).sub (t.mul t)

theorem off_by_one (S : Finset ι) (nz : S.Nonempty) :
    ∃ f : Finset ι → F, Cost f 3 ∧ Uses S f ∧ Indicator f ∧ f S = 0 ∧
      tally S f + 1 = 2^(S.card - 1) := by
  obtain ⟨i,hi⟩ := nz
  let Y := S.erase i
  have n : i ∉ Y := notMem_erase i _
  have ins : insert i Y = S := insert_erase hi
  obtain ⟨L,a,b,c,h,miss,step⟩ := neighbours Y
  let f (x : Finset ι) := bit F i x * atLevel L a x + (1-bit F i x) * (1-atLevel L b x)
  have cond (x) : f x = if i ∈ x then atLevel L a x else 1 - atLevel L b x := by
    by_cases v : i ∈ x <;> simp [f,bit,v]
  have drop (x) (hx : x ⊆ Y) : L (insert i x) = L x := by
    apply h.same
    ext j
    by_cases z : j = i <;> simp [z,n]
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · have one (k) := (Cost.constant (ι := ι) (1:F)).mono (Nat.zero_le k)
    have t := (LinearForm.bit F i).cost
    exact (t.mul (atLevel_cost c a)).add
      (((one 1).sub t).mul ((one 2).sub (atLevel_cost c b)))
  · intro x
    have e : L x = L (x ∩ S) := h.same (by
      have sub : Y ⊆ S := erase_subset ..
      rw [inter_assoc,inter_eq_right.mpr sub])
    rw [cond,cond]
    simp [atLevel,hi,e]
  · intro x
    rw [cond]
    simp only [atLevel]
    split_ifs <;> simp
  · rw [cond,ite_eq_left hi,atLevel,← ins,drop Y (Subset.refl _),ite_eq_right miss]
  have line (x) (hx : x ∈ Y.powerset) :
      present (f x) + present (f (insert i x)) + (if L x = b then 1 else 0) =
        1 + (if L x = a then 1 else 0) := by
    have t := mem_powerset.mp hx
    simp only [cond,atLevel,drop _ t,mem_insert_self,notMem_mono t n,ite_false,ite_true]
    split_ifs <;> decide
  have sum := sum_congr (s₁ := Y.powerset) rfl line
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_const_nat (m := 1) (fun _ _ => rfl),card_powerset,mul_one] at sum
  unfold tally
  rw [← ins,sum_powerset_insert n,card_insert_of_notMem n,Nat.add_sub_cancel]
  unfold countAt at step
  omega

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
