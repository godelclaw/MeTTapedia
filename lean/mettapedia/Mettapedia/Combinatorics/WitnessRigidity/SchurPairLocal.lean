import Mettapedia.Combinatorics.WitnessRigidity.SchurPairDual

/-!
# Orthogonality on any subset of positions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g w v : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

def Orth (w : I → ℚ) (s : Finset I) (A B : Code I) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, tally w s (x*y) = 0

omit [Fintype I] in
theorem Orth.flip (h : Orth w s A B) : Orth w s B A :=
  fun x hx y hy => by rw [mul_comm]; exact h y hy x hx

omit [Fintype I] in
theorem Orth.sub (h : Orth w s A B) (a : T ≤ A) (b : U ≤ B) : Orth w s T U :=
  fun x hx y hy => h x (a hx) y (b hy)

omit [Fintype I] in
theorem orth_iff : Orth w s A B ↔ ∀ x ∈ A*B, tally w s x = 0 := by
  constructor
  · intro h x hx
    refine Submodule.mul_induction_on hx h ?_
    intro u v hu hv
    rw [map_add,hu,hv,add_zero]
  exact fun h x hx y hy => h _ (mul_mem_mul hx hy)

omit [Fintype I] in
theorem tally_part (w x : I → ℚ) (s : Finset I) :
    tally (restrict s w) univ (restrict s x) = tally w s x :=
  (sum_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl) (fun i => w i * x i)).symm

omit [Fintype I] in
theorem Orth.into (h : Orth w s A B) :
    part A s ≤ perp (restrict s w) (part B s) := by
  rintro _ ⟨x,hx,rfl⟩
  apply mem_perp.mpr
  rintro _ ⟨y,hy,rfl⟩
  exact (tally_part w (x*y) s).trans (h x hx y hy)

omit [Fintype I] in
theorem Orth.bound (h : Orth w s A B) (ne : ∀ i ∈ s, w i ≠ 0) :
    dim A s + dim B s ≤ s.card := by
  have eq := perp_rank (w := restrict s w) (fun i => ne i i.property) (part B s)
  rw [Fintype.card_coe] at eq
  have m := mono h.into
  unfold dim
  omega

omit [Fintype I] in
theorem Orth.exact (h : Orth w s A B) (ne : ∀ i ∈ s, w i ≠ 0)
    (e : s.card ≤ dim A s + dim B s) :
    part A s = perp (restrict s w) (part B s) :=
  perp_span (fun i => ne i i.property) h.into (by rw [Fintype.card_coe]; exact e)

theorem Orth.total (h : Orth w univ A B) (ne : ∀ i, w i ≠ 0) :
    Rank A + Rank B ≤ Fintype.card I := by
  simpa only [dim_univ,card_univ] using h.bound (fun i _ => ne i)

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
