import Mettapedia.Combinatorics.WitnessRigidity.SeedChoiceFull

/-!
# Full alternating sums compose under NAND on disjoint inputs
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
variable {I W O : Type*} [Fintype I] [DecidableEq I]
variable {f : (I → Bool) → Bool} {v : (I → Bool) → ℤ}
variable {J : Type*} [Fintype J] [DecidableEq J]
variable {g : (J → Bool) → Bool} {w : (J → Bool) → ℤ}

def nand (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) (x : I ⊕ J → Bool) :=
  !(f (x ∘ Sum.inl) && g (x ∘ Sum.inr))

def tensor (v : (I → Bool) → ℤ) (w : (J → Bool) → ℤ) (x : I ⊕ J → Bool) :=
  v (x ∘ Sum.inl) * w (x ∘ Sum.inr)

omit [Fintype I] [Fintype J] in
theorem pair_weight (hv : Alternating v) (hw : Alternating w) :
    Alternating (tensor v w) := by
  intro i x
  cases i with
  | inl i =>
    have h₁ : ParityFace.flip (Sum.inl i) x ∘ Sum.inl =
        ParityFace.flip i (x ∘ Sum.inl) := by ext; simp [ParityFace.flip]
    have h₂ : ParityFace.flip (Sum.inl i) x ∘ Sum.inr = x ∘ Sum.inr := by
      ext; simp [ParityFace.flip]
    rw [tensor,h₁,h₂,hv,neg_mul,tensor]
  | inr j =>
    have h₁ : ParityFace.flip (Sum.inr j) x ∘ Sum.inl = x ∘ Sum.inl := by
      ext; simp [ParityFace.flip]
    have h₂ : ParityFace.flip (Sum.inr j) x ∘ Sum.inr =
        ParityFace.flip j (x ∘ Sum.inr) := by ext; simp [ParityFace.flip]
    rw [tensor,h₁,h₂,hw,mul_neg,tensor]

theorem test_nand [Nonempty I] (hv : Alternating v) (hw : Alternating w)
    (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) :
    test (tensor v w) (nand f g) = -(test v f * test w g) := by
  rw [← zero_sub (test v f * test w g),← zero (pair_weight hv hw)]
  unfold test
  rw [eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq,← sum_sub_distrib]
  symm
  let e := Equiv.sumArrowEquivProdArrow I J Bool
  rw [sum_mul_sum,← Fintype.sum_prod_type']
  apply Fintype.sum_equiv e
  intro x
  cases hf : f (x ∘ Sum.inl) <;> cases hg : g (x ∘ Sum.inr) <;>
    simp [nand,tensor,e,Equiv.sumArrowEquivProdArrow,hf,hg]

theorem combine [Nonempty I] (hf : Full f) (hg : Full g) : Full (nand f g) := by
  obtain ⟨v,hv,ht⟩ := hf
  obtain ⟨w,hw,hu⟩ := hg
  exact ⟨_,pair_weight hv hw,by rw [test_nand hv hw]; exact neg_ne_zero.mpr (mul_ne_zero ht hu)⟩

end Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
