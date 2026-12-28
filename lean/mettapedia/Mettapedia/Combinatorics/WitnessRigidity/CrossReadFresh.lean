import Mettapedia.Combinatorics.WitnessRigidity.CrossReadAccounting

/-!
# Independent readings on designated coordinates, with arbitrary side information elsewhere
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossRead
open Finset CrossMass
open scoped Classical

variable {I A B : Type*}

noncomputable section

def Ignores (f : Bits I → ℝ) (i : I) :=
  ∀ x y, (∀ j, j ≠ i → x j = y j) → f x = f y

def bit (i : I) (x : Bits I) : ℝ := if x i then 1 else 0

def trial (i j : I) (q : ℝ) (x : Bits I) : ℝ :=
  if x i = true ∧ x j = true then q else 1

variable [Fintype I]

def Fresh (m : Bits I → ℝ) (i : I) (t : ℝ) :=
  ∀ f, Ignores f i → ∑ x, m x * (bit i x * f x) = t * ∑ x, m x * f x

variable {m : Bits I → ℝ} {q t : ℝ} {f g : Bits I → ℝ}
variable {i j : I}

omit [Fintype I] in
theorem Ignores.mul (h : Ignores f i) (h' : Ignores g i) :
    Ignores (fun x => f x * g x) i :=
  fun x y he => congrArg₂ (· * ·) (h x y he) (h' x y he)

omit [Fintype I] in
theorem Ignores.bit_left (h : j ≠ i) : Ignores (bit j) i :=
  fun _ _ he => by simp only [bit,he j h]

theorem Fresh.trial {s : ℝ} (hi : Fresh m i t) (hj : Fresh m j s)
    (hne : j ≠ i) (fi : Ignores f i) (fj : Ignores f j) (q : ℝ) :
    ∑ x, m x * (CrossRead.trial i j q x * f x) =
      (1 - (1 - q) * t * s) * ∑ x, m x * f x := by
  have he (x : Bits I) :
      m x * (CrossRead.trial i j q x * f x) =
      m x * f x - (1 - q) * (m x * (bit i x * (bit j x * f x))) := by
    cases hx : x i <;> cases hy : x j <;> simp [CrossRead.trial,bit,hx,hy]
    ring
  simp_rw [he]
  rw [sum_sub_distrib,← mul_sum,hi _ ((Ignores.bit_left hne).mul fi),hj f fj]
  ring

variable {J : Type*} {u v : J → I}

def Pairs (u v : J → I) :=
  Function.Injective u ∧ Function.Injective v ∧ ∀ j k, u j ≠ v k

omit [Fintype I] in
theorem Pairs.avoids (h : Pairs u v) (q : ℝ) {j : J} {S : Finset J} (hj : j ∉ S) :
    Ignores (fun x => ∏ k ∈ S, trial (u k) (v k) q x) (u j) ∧
      Ignores (fun x => ∏ k ∈ S, trial (u k) (v k) q x) (v j) := by
  constructor <;> intro x y he <;> apply prod_congr rfl <;> intro k hk
  · have hn := h.1.ne (show k ≠ j from fun hh => hj (hh ▸ hk))
    simp only [trial,he _ hn,he _ (Ne.symm (h.2.2 _ _))]
  · have hn := h.2.1.ne (show k ≠ j from fun hh => hj (hh ▸ hk))
    simp only [trial,he _ hn,he _ (h.2.2 _ _)]

theorem Pairs.moment (h : Pairs u v) (hm : Distribution m)
    (hf : ∀ j, Fresh m (u j) t ∧ Fresh m (v j) t) (q : ℝ) (S : Finset J) :
    (∑ x, m x * ∏ j ∈ S, trial (u j) (v j) q x) =
      (1 - (1 - q) * t * t) ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp [hm.total]
  | @insert j S hj ih =>
    simp_rw [prod_insert hj]
    obtain ⟨hl,hr⟩ := h.avoids q hj
    rw [(hf j).1.trial (hf j).2 (Ne.symm (h.2.2 _ _)) hl hr q,ih,
      card_insert_of_notMem hj,pow_succ,mul_comm]

end

end Mettapedia.Combinatorics.WitnessRigidity.CrossRead
