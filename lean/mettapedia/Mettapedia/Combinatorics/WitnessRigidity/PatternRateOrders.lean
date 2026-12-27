import Mettapedia.Combinatorics.WitnessRigidity.PatternRateLimit

/-!
# Local rankings and the price of changing the continuation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PatternRate
open Finset Priced SpokeFit
open scoped Classical

variable {W X P : Type*} {R : W → X → Prop} {r k n m : ℕ} [Fintype W]
variable {I Q : Type*} [Fintype I] [Preorder P] [LinearOrder Q]

/-- Moving a row ahead of w in q must be safe at this single continuation.
No order is imposed on the rest of the matrix. -/
def Respects (R : W → X → Prop) (p : W → X → P) (q : W → Q)
    (w : W) (x : X) :=
  ∀ v, R v x → q v ≤ q w → p v x ≤ p w x

noncomputable def incidence (R : W → X → Prop) (p : W → X → P) (q : I → W → Q)
    (w : W) (x : X) := univ.filter (fun i => Respects R p (q i) w x)

/-- If every possible private observation admits d of the given orders,
the cost of switching between them is at most the reciprocal fraction. -/
theorem orders {p : W → X → P} {d : ℕ} (q : I → W → Q)
    (h : ∀ w x, R w x → d ≤ (incidence R p q w x).card) :
    width R p univ * d ≤ Fintype.card I * ordered R := by
  obtain ⟨s,_,priv,eq⟩ := width_attained R p univ
  rw [← eq]
  choose x diag u using fun w : s => priv w w.property
  let f (w : s) := incidence R p q w (x w)
  have bound (i : I) : (univ.filter fun w : s => i ∈ f w).card ≤ ordered R := by
    let a := univ.filter fun w : s => i ∈ f w
    have low : (a.image Subtype.val).card ≤ width R (fixed (q i)) univ := by
      apply card_le_width (subset_univ _)
      intro w hw
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
      have ok : Respects R p (q i) v (x v) := (mem_filter.mp (mem_filter.mp hv).2).2
      refine ⟨x v,diag v,fun t ht rt le => ?_⟩
      obtain ⟨b,_,rfl⟩ := mem_image.mp ht
      exact u v _ b.property rt (ok b rt le)
    rw [card_image_of_injective _ Subtype.val_injective] at low
    exact low.trans (le_ordered _)
  calc
    _ = ∑ _w : s, d := by simp
    _ ≤ ∑ w : s, (f w).card := sum_le_sum (fun w _ => h _ _ (diag w))
    _ = ∑ i : I, (univ.filter fun w : s => i ∈ f w).card := by
      simp only [f,incidence,card_filter,mem_filter,mem_univ,true_and]
      rw [sum_comm]
    _ ≤ ∑ _i : I, ordered R := sum_le_sum (fun i _ => bound i)
    _ = _ := by simp

theorem switching {p : W → X → P} (q : I → W → Q)
    (h : ∀ w x, R w x → ∃ i, Respects R p (q i) w x) :
    width R p univ ≤ Fintype.card I * ordered R := by
  rw [← Nat.mul_one (width R p univ)]
  apply orders q
  intro w x e
  obtain ⟨i,u⟩ := h w x e
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,u⟩⟩

theorem column_orders [Fintype X] (p : W → X → Q) :
    width R p univ ≤ Fintype.card X * ordered R :=
  switching (fun x w => p w x) (fun _ x _ => ⟨x,fun _ _ l => l⟩)

end Mettapedia.Combinatorics.WitnessRigidity.PatternRate
