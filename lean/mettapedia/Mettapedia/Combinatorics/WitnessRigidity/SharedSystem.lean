import Mettapedia.Combinatorics.WitnessRigidity.TernaryLift

/-!
# One common correction with unbounded mixed image

The trit h is the square of the number of active sites. The multiplier
1+h is always its own inverse. This gives unique lifts on all masks.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Lift.Shared

variable {I : Type*} [Fintype I]

abbrev Input (I : Type*) := Vec I × Vec I × Vec I × F
abbrev Output (I : Type*) := Vec I × Vec I × F

def system (p : Input I) : Output I :=
  let (x,y,w,h) := p
  (fun i => (1+h)*w i - x i ^ 2,
   fun i => y i * (1+h-w i),
   h - (∑ i, w i)^2)

def flag (x : Vec I) : F := (∑ i, x i ^ 2)^2

def aux (x : Vec I) : Vec I × F := (fun i => (1+flag x)*x i ^ 2, flag x)

theorem inv (z : F) : (1 + z^2)^2 = 1 := by revert z; decide

theorem one_add_ne (z : F) : 1 + z^2 ≠ 0 := by revert z; decide

theorem factor (a b : F) : b*(1-a^2) = 0 ↔ (a = 0 → b = 0) := by
  revert a b
  decide

theorem zero : system (0 : Input I) = 0 := by
  ext i <;> simp [system]

theorem solution (x y w : Vec I) (h : F) :
    system (x,y,w,h) = 0 ↔ (w,h) = aux x ∧ Valid x y := by
  have separate : system (x,y,w,h) = 0 ↔
      (∀ i, (1+h)*w i = x i ^ 2) ∧ (∀ i, y i*(1+h-w i) = 0) ∧ h = (∑ i, w i)^2 := by
    simp [system,Prod.ext_iff,funext_iff,sub_eq_zero]
  have read (g : F) (sq : ∃ t, g = t^2) (i : I) :
      y i*(1+g-(1+g)*x i ^ 2) = 0 ↔ (x i = 0 → y i = 0) := by
    obtain ⟨t,rfl⟩ := sq
    rw [show y i*(1+t^2-(1+t^2)*x i ^ 2) = (1+t^2)*(y i*(1-x i^2)) by ring,
      mul_eq_zero,or_iff_right (one_add_ne t),factor]
  rw [separate]
  constructor
  · rintro ⟨a,b,c⟩
    have d : (1+h)^2 = 1 := c.symm ▸ inv _
    have val : w = fun i => (1+h)*x i ^ 2 := by
      ext i
      rw [← a i,← mul_assoc,← pow_two,d,one_mul]
    have eq : h = flag x := by
      rw [c]
      conv_lhs => rw [val,← mul_sum,mul_pow,d,one_mul]
      rfl
    refine ⟨Prod.ext (by simpa [aux,← eq] using val) eq,fun i => (read h ⟨_,c⟩ i).mp ?_⟩
    simpa [val] using b i
  rintro ⟨r,v⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
  refine ⟨fun i => ?_,fun i => (read _ ⟨_,rfl⟩ i).mpr (v i),?_⟩
  · rw [← mul_assoc,← pow_two,flag,inv,one_mul]
  · rw [← mul_sum,mul_pow,flag,inv,one_mul]

theorem projects : Exact (system (I := I)) := by
  intro x y
  constructor
  · rintro ⟨⟨w,h⟩,q⟩
    exact ((solution ..).mp q).2
  exact fun v => ⟨aux x,(solution ..).mpr ⟨rfl,v⟩⟩

theorem bilinear (p q : Input I) :
    polar system p q =
    ((fun i => p.2.2.2 * q.2.2.1 i + q.2.2.2 * p.2.2.1 i - 2*p.1 i*q.1 i),
     (fun i => p.2.1 i*(q.2.2.2 - q.2.2.1 i) + q.2.1 i*(p.2.2.2 - p.2.2.1 i)),
     -2 * (∑ i, p.2.2.1 i) * (∑ i, q.2.2.1 i)) := by
  unfold polar
  rw [zero]
  ext i <;> simp [system,sum_add_distrib] <;> ring

theorem quadratic : Quadratic (system (I := I)) := by
  intro p q r
  simp only [bilinear]
  ext i <;> simp [sum_add_distrib] <;> ring

end Mettapedia.Combinatorics.WitnessRigidity.Lift.Shared
