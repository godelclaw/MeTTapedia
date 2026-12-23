import Mettapedia.Combinatorics.WitnessRigidity.ParityFaceSquare

/-!
# Correlation with parity and the exact boundary count
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ParityFace
open Finset LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} {p f : (I → Bool) → Bool}
variable [Fintype I] [DecidableEq I] {d : ℕ}

def Alternates (p : (I → Bool) → Bool) := ∀ i x, p (flip i x) ≠ p x

def errors (p f : (I → Bool) → Bool) := univ.filter (fun x => p x ≠ f x)
def hits (p f : (I → Bool) → Bool) := univ.filter (fun x => p x = f x)
def free (f : (I → Bool) → Bool) (x : I → Bool) := univ.filter (Safe f x)

theorem mem_error (x : I → Bool) : x ∈ errors p f ↔ p x ≠ f x := by simp [errors]
theorem mem_hit (x : I → Bool) : x ∈ hits p f ↔ p x = f x := by simp [hits]
omit [DecidableEq I] in
theorem mem_free (x : I → Bool) (i : I) : i ∈ free f x ↔ Safe f x i := by simp [free]

omit [Fintype I] [DecidableEq I] in
theorem exchange (hp : Alternates p) (x : I → Bool) (i : I) (h : Safe f x i) :
    p x = f x ↔ p (flip i x) ≠ f (flip i x) := by
  have hh := hp i x
  rw [← show f x = f (flip i x) from h]
  revert hh
  cases p x <;> cases f x <;> cases p (flip i x) <;> decide

theorem total : (hits p f).card + (errors p f).card = 2 ^ Fintype.card I := by
  have he := card_filter_add_card_filter_not (s := (univ : Finset (I → Bool)))
    (fun x => p x = f x)
  simpa [hits,errors,Fintype.card_fun] using he

theorem edge_sum (hp : Alternates p) :
    ∑ x ∈ hits p f, (free f x).card = ∑ x ∈ errors p f, (free f x).card := by
  have hd (t : Finset (I → Bool)) :
      ∑ x ∈ t, (free f x).card = ∑ i, ∑ x ∈ t, if Safe f x i then 1 else 0 := by
    rw [sum_comm]
    simp [free]
  rw [hd,hd]
  apply sum_congr rfl
  intro i _
  rw [hits,errors,sum_filter,sum_filter]
  refine Fintype.sum_equiv (show Function.Involutive (flip i) from twice i).toPerm _ _ ?_
  intro x
  change (if p x = f x then (if Safe f x i then 1 else 0) else 0) =
    (if p (flip i x) ≠ f (flip i x) then (if Safe f (flip i x) i then 1 else 0) else 0)
  have he : Safe f (flip i x) i ↔ Safe f x i := by simp [Safe,eq_comm]
  by_cases hx : Safe f x i
  · simp [he,hx,exchange hp x i hx]
  simp [he,hx]

end Mettapedia.Combinatorics.WitnessRigidity.ParityFace
