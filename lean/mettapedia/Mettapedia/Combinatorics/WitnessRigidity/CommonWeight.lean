import Mettapedia.Combinatorics.WitnessRigidity.BitRestriction

/-!
# Joint support of several independent low-degree tables

We prove the initial geometric lower envelope of the generalized
Hamming weights on the binary grid over any field. A deficient branch
is useful even when its own size is unknown. Its kernel is a subcode
on the other branch at full order.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Filtration

open Module

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  {f g : Finset ι → K} {Y y x : Finset ι} {i : ι} {b : Bool} {m r : ℕ}
  {U V : Submodule K (Finset ι → K)} {S : Finset (Finset ι)}

/-- S contains the union of the supports of all the tables in V. -/
def Carries (S : Finset (Finset ι)) (V : Submodule K (Finset ι → K)) :=
  ∀ f ∈ V, ∀ x, f x ≠ 0 → x ∈ S

omit [DecidableEq ι] in
theorem Carries.rank (h : Carries S V) : finrank K V ≤ S.card := by
  let L : V →ₗ[K] (S → K) :=
    { toFun := fun f x => f.val x.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective L := by
    intro f g e
    ext x
    by_cases hx : x ∈ S
    · exact congrFun e ⟨x,hx⟩
    rw [not_ne_iff.mp (mt (h f f.property x) hx),not_ne_iff.mp (mt (h g g.property x) hx)]
  simpa [finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

omit [Fintype ι] in
theorem Carries.branch (h : Carries S V) (i : ι) (b : Bool) :
    Carries (S.filter (onSide i b)) (V.map (cut K i b)) := by
  rintro _ ⟨f,hf,rfl⟩ x nz
  rw [cut_apply] at nz
  split at nz
  · exact mem_filter.mpr ⟨h f hf x nz,by assumption⟩
  contradiction

omit [Fintype ι] in
theorem Carries.opposite (h : Carries S V) (i : ι) (b : Bool) :
    Carries (S.filter (onSide i (!b))) (V ⊓ LinearMap.ker (cut K i b)) := by
  intro f hf x nz
  refine mem_filter.mpr ⟨h f hf.1 x nz,(other ..).mpr ?_⟩
  intro on
  exact nz (by simpa [cut_apply,on] using congrFun (LinearMap.mem_ker.mp hf.2) x)

theorem lower (v : V ≤ vanishing ι K (m+1)) (i : ι) (b : Bool) :
    V.map (cut K i b) ≤ vanishing ι K m := by
  rintro _ ⟨f,hf,rfl⟩
  exact order (m := m+1) (v hf) i b

omit [Fintype ι] in
theorem sides (S : Finset (Finset ι)) (i : ι) (b : Bool) :
    (S.filter (onSide i b)).card + (S.filter (onSide i (!b))).card = S.card := by
  rw [filter_congr (s := S) (fun x _ => other i b x)]
  exact card_filter_add_card_filter_not _

omit [Fintype ι] in
theorem separates (big : 1 < S.card) :
    ∃ i : ι, ∀ b : Bool, S.filter (onSide i b) ⊂ S := by
  obtain ⟨x,hx,y,hy,d⟩ := one_lt_card.mp big
  obtain ⟨i,hi⟩ : ∃ i : ι, ¬ (i ∈ x ↔ i ∈ y) :=
    by_contra (fun he => d (Finset.ext (fun i => by by_contra h; exact he ⟨i,h⟩)))
  refine ⟨i,fun b => ⟨filter_subset ..,fun h => hi ?_⟩⟩
  have e := ((mem_filter.mp (h hx)).2.trans (mem_filter.mp (h hy)).2.symm)
  by_cases a : i ∈ x <;> by_cases c : i ∈ y <;> simp_all

/-- An empty map kernel gives two half-order estimates at the same rank.
A nonempty one pays full order on the other side. -/
def Estimate (r m w : ℕ) := 2^r * (2 * 2^m) ≤ 2^r * w + 2 * 2^m

theorem Estimate.same {a b : ℕ} (h : Estimate r m a) (g : Estimate r m b) :
    Estimate r (m+1) (a+b) := by
  unfold Estimate at *
  rw [pow_succ]
  linarith

theorem Estimate.drop {s t a b : ℕ} (pos : 0 < t)
    (h : Estimate s m a) (g : Estimate t (m+1) b) :
    Estimate (s+t) (m+1) (a+b) := by
  unfold Estimate at *
  rw [pow_succ] at g
  rw [pow_add,pow_succ]
  have v := Nat.mul_le_mul_right (2^t) h
  have w := Nat.mul_le_mul_right (2^s) g
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) pos
  have q : 1 ≤ 2^s := Nat.one_le_pow s 2 (by decide)
  have e := Nat.mul_le_mul_right (2*2^m)
    (show 2^t + 2*2^s ≤ 2^s*2^t + 2 by nlinarith)
  linarith

theorem Estimate.base {w : ℕ} (h : r ≤ w) : Estimate r 0 w := by
  unfold Estimate
  by_cases e : r ≤ 1
  · interval_cases r <;> norm_num
    omega
  have := Nat.mul_le_mul_left (2^r) (show 2 ≤ w by omega)
  simp only [pow_zero,mul_one]
  omega

/-- For r independent words the union has at least
(2 − 2^(1−r)) times the ordinary minimum distance. -/
theorem Carries.generalized (h : Carries S V) (v : V ≤ vanishing ι K m) :
    Estimate (finrank K V) m S.card := by
  classical
  induction S using Finset.strongInductionOn generalizing m V with
  | _ S ih =>
    cases m with
    | zero => exact Estimate.base h.rank
    | succ m =>
      by_cases zero : finrank K V = 0
      · simp [Estimate,zero]
      by_cases small : S.card ≤ 1
      · obtain ⟨f,hf,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (mt Submodule.finrank_eq_zero.mpr zero)
        obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
          by_contra! hn
          exact nz (funext hn)
        have l := Vanishes.minimum (m := m+1) (v hf) (weight_pos.mpr ⟨x,hx⟩)
        have u : weight f ≤ S.card :=
          card_le_card (fun y hy => h f hf y (mem_filter.mp hy).2)
        rw [pow_succ] at l
        have : 0 < 2^m := by positivity
        omega
      obtain ⟨i,lt⟩ := separates (lt_of_not_ge small)
      have half (b) := ih _ (lt b) (h.branch i b) (lower v i b)
      by_cases kill : ∃ b, 0 < finrank K (V ⊓ LinearMap.ker (cut K i b) :
          Submodule K (Finset ι → K))
      · obtain ⟨b,hb⟩ := kill
        have g := ih _ (lt (!b)) (h.opposite i b) (inf_le_left.trans v)
        have ans := Estimate.drop hb (half b) g
        rwa [rank_nullity,sides] at ans
      have full (b) : finrank K (V.map (cut K i b)) = finrank K V := by
        have := Nat.eq_zero_of_not_pos (fun hn => kill ⟨b,hn⟩)
        simpa [this] using rank_nullity V (cut K i b)
      have a := half false
      have b := half (!false)
      rw [full] at a b
      rw [← sides S i false]
      exact Estimate.same a b

end Filtration

end Mettapedia.Combinatorics.WitnessRigidity
