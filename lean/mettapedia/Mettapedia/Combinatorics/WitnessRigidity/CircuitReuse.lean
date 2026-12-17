import Mettapedia.Combinatorics.WitnessRigidity.CircuitPromise

/-!
# One use of a finite alphabet pays for all later uses

Substitute a gate of degree r+1 on S, with at most s+1 distinct
values there. Any degree d polynomial using the gate as an additional
indeterminate has a representative of degree at most d + s*r on S.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Circuit

open Observation

variable {X K : Type*} [Field K] {V : Set (X → K)} {S : Set X}
  {f g : X → K} {d r s k : ℕ} {D : Finset K}

theorem splice (h : Fits V S d f) (vals : ∀ x ∈ S, f x ∈ D)
    (parts : ∀ a ∈ D, Fits V {x ∈ S | f x = a} k g) :
    Fits V S ((#D-1)*d+k) g := by
  classical
  choose! u hu eq using parts
  let v (a : K) (x : X) := (if f x = a then 1 else 0 : K) * u a x
  have t : Fits V S ((#D-1)*d+k) (fun x => ∑ a ∈ D, v a x) :=
    Fits.law.sum fun a ha => (h.test vals a ha).mul (fits (hu a ha))
  apply t.congr
  intro x hx
  simp only [v,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,ite_eq_left (vals x hx)]
  exact eq _ (vals x hx) _ ⟨hx,rfl⟩

theorem uses (h : Fits V S (r+1) f) (vals : ∀ x ∈ S, f x ∈ D)
    (size : #D ≤ s+1) (n : ℕ) :
    Fits V S (n+s*r) (fun x => f x ^ n) := by
  by_cases a : n ≤ s
  · have t := Fits.prod (univ : Finset (Fin n)) (fun _ => f) (fun _ => r+1) (fun _ _ => h)
    rw [sum_const_nat (fun _ _ => rfl),card_univ,Fintype.card_fin,Nat.mul_add,Nat.mul_one] at t
    simp only [prod_const,card_univ,Fintype.card_fin] at t
    exact t.mono (by have := Nat.mul_le_mul_right r a; omega)
  apply Fits.mono (d := (#D-1)*(r+1)+0)
  · have := Nat.mul_le_mul_right (r+1) (show #D-1 ≤ s by omega)
    rw [Nat.mul_add s,Nat.mul_one] at this
    omega
  apply splice h vals
  intro b _
  exact ⟨_,constant (b ^ n),fun x hx => congrArg (· ^ n) hx.2.symm⟩

theorem reuse (h : Fits V S (r+1) f) (vals : ∀ x ∈ S, f x ∈ D)
    (size : #D ≤ s+1) (u : g ∈ power (insert f V) d) :
    Fits V S (d+s*r) g := by
  classical
  refine power_induction Fits.law ?_ u
  intro n hn v hv
  let A := univ.filter (fun i => v i = f)
  let B := univ.filter (fun i => ¬ v i = f)
  have size' : #A + #B = n := by
    unfold A B
    rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
  have rest : (fun x => ∏ i ∈ B, v i x) ∈ power V #B := by
    have t := product B v (fun _ => 1) (V := V) fun i hi =>
      observe ((Set.mem_insert_iff.mp (hv i)).resolve_left (mem_filter.mp hi).2)
    simpa using t
  apply (((uses h vals size #A).mul (fits rest)).mono
    (show #A+s*r+#B ≤ d+s*r by omega)).congr
  intro x _
  rw [← prod_filter_mul_prod_filter_not univ (fun i => v i = f)]
  have t : ∏ i ∈ A, v i x = f x ^ #A := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi => congrFun (mem_filter.mp hi).2 x
  exact congrArg (· * ∏ i ∈ B, v i x) t.symm

theorem eliminate (h : Fits V S (r+1) f) (vals : ∀ x ∈ S, f x ∈ D)
    (size : #D ≤ s+1) (u : Fits (insert f V) S d g) :
    Fits V S (d+s*r) g := by
  obtain ⟨w,t,e⟩ := u
  exact (reuse h vals size t).congr e

end Circuit
end Mettapedia.Combinatorics.WitnessRigidity
