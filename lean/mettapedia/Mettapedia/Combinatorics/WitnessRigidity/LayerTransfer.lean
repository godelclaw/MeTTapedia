import Mettapedia.Combinatorics.WitnessRigidity.LayerCharacteristic

/-!
# Interpolation by degree and weight

Rows index points and columns index basis functions. Both have
a natural number label, interpreted as weight for rows and degree
for columns. We ask for prescribed values on any collection of
weights. A pair of matrices transports interpolants by a change
of coefficients and a normalized combination of evaluations.
Both matrices preserve labels.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LayerClosure

structure Table (K X : Type*) where
  wt : X → ℕ
  eval : X → X → K

variable {K X Y Z : Type*} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
  {A : Table K X} {B : Table K Y} {C : Table K Z} {d : ℕ}

def Table.apply (A : Table K X) (c : X → K) (x : X) := ∑ t, A.eval x t * c t

def Table.Bounded (A : Table K X) (d : ℕ) (c : X → K) : Prop :=
  ∀ t, d < A.wt t → c t = 0

def Interpolate (A : Table K X) (d : ℕ) (E : Set ℕ) (v : ℕ → K) : Prop :=
  ∃ c, A.Bounded d c ∧ ∀ x, A.wt x ∈ E → A.apply c x = v (A.wt x)

def Preserves (A : Table K X) (B : Table K Y) (R : Y → X → K) : Prop :=
  ∀ y x, R y x ≠ 0 → B.wt y = A.wt x

/-- R sends evaluations to evaluations, P sends coefficients to coefficients. -/
def Transfer (A : Table K X) (B : Table K Y) : Prop :=
  ∃ R P : Y → X → K, Preserves A B R ∧ Preserves A B P ∧
    (∀ y, ∑ x, R y x = 1) ∧
    ∀ y t, ∑ x, R y x * A.eval x t = ∑ s, B.eval y s * P s t

structure Equivalent (A : Table K X) (B : Table K Y) : Prop where
  forward : Transfer A B
  backward : Transfer B A

variable {E : Set ℕ} {v : ℕ → K}

/-- The elementary matrix identity used for moving an interpolant. -/
theorem contracted {I J : Type*} [Fintype I] [Fintype J] (a : I → K) (b : I → J → K)
    (c : J → K) : ∑ i, a i * (∑ j, b i j * c j) = ∑ j, (∑ i, a i * b i j) * c j := by
  simp_rw [mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem Transfer.interpolate (h : Transfer A B) (ok : Interpolate A d E v) :
    Interpolate B d E v := by
  obtain ⟨R,P,hw,hg,unit,int⟩ := h
  obtain ⟨c,hc,he⟩ := ok
  refine ⟨fun s => ∑ t, P s t * c t,?_,?_⟩
  · intro s hs
    apply sum_eq_zero
    intro t _
    by_cases hz : P s t = 0
    · exact mul_eq_zero_of_left hz _
    exact mul_eq_zero_of_right _ (hc _ (by rwa [← hg _ _ hz]))
  intro y hy
  unfold Table.apply
  rw [contracted]
  simp_rw [← int y]
  rw [← contracted]
  calc
    _ = ∑ x, R y x * v (B.wt y) := by
      apply sum_congr rfl
      intro x _
      by_cases hz : R y x = 0
      · simp [hz]
      rw [hw _ _ hz]
      exact congrArg (R y x * ·) (he _ (by rwa [← hw _ _ hz]))
    _ = _ := by rw [← sum_mul,unit,one_mul]

theorem Equivalent.interpolate (h : Equivalent A B) :
    Interpolate A d E v ↔ Interpolate B d E v :=
  ⟨h.forward.interpolate,h.backward.interpolate⟩

theorem Equivalent.symm (h : Equivalent A B) : Equivalent B A :=
  ⟨h.backward,h.forward⟩

omit [Fintype X] [Fintype Z] in
theorem Preserves.trans {R : Y → X → K} {S : Z → Y → K}
    (h : Preserves A B R) (k : Preserves B C S) :
    Preserves A C (fun z x => ∑ y, S z y * R y x) := by
  intro z x ne
  obtain ⟨y,_,n⟩ := exists_ne_zero_of_sum_ne_zero ne
  exact (k z y (left_ne_zero_of_mul n)).trans (h y x (right_ne_zero_of_mul n))

theorem Transfer.trans (h : Transfer A B) (k : Transfer B C) : Transfer A C := by
  obtain ⟨R,P,hw,hg,unit,int⟩ := h
  obtain ⟨S,Q,hw',hg',unit',int'⟩ := k
  refine ⟨_,_,hw.trans hw',hg.trans hg',?_,?_⟩
  · intro z
    rw [sum_comm]
    simp_rw [← mul_sum,unit,mul_one,unit']
  intro z t
  rw [← contracted (S z) R (fun x => A.eval x t)]
  simp_rw [int]
  rw [contracted (S z) B.eval (fun y => P y t)]
  simp_rw [int']
  exact (contracted (C.eval z) Q (fun y => P y t)).symm

theorem Equivalent.trans (h : Equivalent A B) (k : Equivalent B C) : Equivalent A C :=
  ⟨h.forward.trans k.forward,k.backward.trans h.backward⟩

theorem Transfer.reindex (e : X ≃ Y) (w : ∀ x, B.wt (e x) = A.wt x)
    (i : ∀ x t, B.eval (e x) (e t) = A.eval x t) : Transfer A B := by
  classical
  let R : Y → X → K := fun y x => if e.symm y = x then 1 else 0
  have hw : Preserves A B R := by
    intro y x h
    obtain rfl : e.symm y = x := by simpa [R] using h
    simpa using w (e.symm y)
  refine ⟨R,R,hw,hw,fun y => by simp [R],?_⟩
  intro y t
  simp [R,ite_mul,mul_ite]
  simp [Equiv.symm_apply_eq]
  simpa using (i (e.symm y) t).symm

theorem Equivalent.reindex (e : X ≃ Y) (w : ∀ x, B.wt (e x) = A.wt x)
    (i : ∀ x t, B.eval (e x) (e t) = A.eval x t) : Equivalent A B :=
  ⟨Transfer.reindex e w i,Transfer.reindex e.symm
    (fun y => by simpa using (w (e.symm y)).symm)
    (fun y t => by simpa using (i (e.symm y) (e.symm t)).symm)⟩

theorem Equivalent.refl (A : Table K X) : Equivalent A A :=
  reindex (Equiv.refl X) (fun _ => rfl) (fun _ _ => rfl)

end LayerClosure

end Mettapedia.Combinatorics.WitnessRigidity
