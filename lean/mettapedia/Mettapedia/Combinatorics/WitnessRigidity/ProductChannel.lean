import Mettapedia.Combinatorics.WitnessRigidity.Evidence

/-!
# Independent channels on the cube

A channel assigns a two by two matrix to every coordinate. It can act
on any function, including a constraint. Only entries indexed by zero
and one are used. A left inverse at each bit gives a global left inverse.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J R : Type*} [DecidableEq ι] [CommSemiring R] [Fintype J]
  {U V x y z t : Finset ι} {f : Finset ι → R}

namespace Channel

abbrev Kernel (ι R : Type*) := ι → F → F → R

def entry (w : Kernel ι R) (U x y : Finset ι) :=
  ∏ i ∈ U, w i (bit F i x) (bit F i y)

def act (w : Kernel ι R) (U : Finset ι) (f : Finset ι → R) (x : Finset ι) :=
  ∑ y ∈ U.powerset, entry w U x y * f y

def compose (a b : Kernel ι R) : Kernel ι R :=
  fun i x y => a i x 1 * b i 1 y + a i x 0 * b i 0 y

theorem entry_compose (a b : Kernel ι R) (U x y : Finset ι) :
    entry (compose a b) U x y =
      ∑ z ∈ U.powerset, entry a U x z * entry b U z y := by
  let w (i) (v) := a i (bit F i x) v * b i v (bit F i y)
  change (∏ i ∈ U, (w i 1 + w i 0)) = _
  rw [← localMass_total]
  exact sum_congr rfl fun z _ => prod_mul_distrib

theorem act_compose (a b : Kernel ι R) (U : Finset ι) (f : Finset ι → R) :
    act (compose a b) U f = act a U (act b U f) := by
  funext x
  simp only [act,entry_compose,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

def Cancels (a b : Kernel ι R) : Prop :=
  ∀ i x y, (x = 0 ∨ x = 1) → (y = 0 ∨ y = 1) →
    compose a b i x y = if x = y then 1 else 0

variable {a b : Kernel ι R}

theorem Cancels.entry_eq (h : Cancels a b) (hx : x ⊆ U) (hy : y ⊆ U) :
    entry (compose a b) U x y = if x = y then 1 else 0 := by
  split
  · subst y
    apply prod_eq_one
    intro i _
    rw [h _ _ _ (bit_eq_zero_or_one ..) (bit_eq_zero_or_one ..),ite_eq_left rfl]
  · rename_i hn
    have e : x ∩ U ≠ y ∩ U := by rwa [inter_eq_left.mpr hx,inter_eq_left.mpr hy]
    rw [Ne,agree_iff] at e
    push Not at e
    obtain ⟨i,hi,he⟩ := e
    exact prod_eq_zero hi ((h _ _ _ (bit_eq_zero_or_one ..) (bit_eq_zero_or_one ..)).trans
      (ite_eq_right he))

theorem Cancels.inverse (h : Cancels a b) (hx : x ⊆ U) (f : Finset ι → R) :
    act a U (act b U f) x = f x := by
  rw [← act_compose,act,sum_eq_single_of_mem x (mem_powerset.mpr hx)]
  · rw [h.entry_eq hx hx,ite_eq_left rfl,one_mul]
  · intro y hy hn
    rw [h.entry_eq hx (mem_powerset.mp hy),ite_eq_right (Ne.symm hn),zero_mul]

section Bias

variable {K : Type*} [Field K] {p q : ι → K}

def chooseBias (p q : ι → K) (x : Finset ι) (i : ι) := if i ∈ x then q i else p i

def trial (p q : ι → K) : Kernel ι K :=
  fun i v => bernoulli (if v = 1 then q else p) i

def undo (p q : ι → K) : Kernel ι K :=
  trial (fun i => -p i / (q i - p i)) (fun i => (1-p i) / (q i - p i))

omit [DecidableEq ι] in
theorem undo_trial (hne : ∀ i, p i ≠ q i) : Cancels (undo p q) (trial p q) := by
  intro i x y hx hy
  have hn := sub_ne_zero.mpr (hne i).symm
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    simp [compose,undo,trial,bernoulli]
  · linear_combination -(div_mul_cancel₀ (-p i) hn)
  · linear_combination div_mul_cancel₀ (-p i) hn
  · linear_combination -(div_mul_cancel₀ (1-p i) hn)
  · linear_combination div_mul_cancel₀ (1-p i) hn

theorem trial_act [Fintype ι] (A : Finset (Finset ι)) (p q : ι → K) (x : Finset ι) :
    act (trial p q) univ (fun y => if y ∈ A then 1 else 0) x =
      partition A (bernoulli (chooseBias p q x)) := by
  have hb (i : ι) : trial p q i (bit F i x) =
      bernoulli (chooseBias p q x) i := by
    funext b
    by_cases h : i ∈ x <;> simp [trial,bit,bernoulli,chooseBias,h]
  simp only [act,entry,hb,mul_ite,mul_one,mul_zero,← sum_filter]
  have e : (univ : Finset ι).powerset.filter (fun y => y ∈ A) = A := by ext; simp
  rw [e]
  rfl

end Bias

end Channel

end Mettapedia.Combinatorics.WitnessRigidity
