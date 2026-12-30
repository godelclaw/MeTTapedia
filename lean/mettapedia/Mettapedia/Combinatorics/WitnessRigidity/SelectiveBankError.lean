import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankSample

/-!
# Exact error counts independent of the handling of intermediate inputs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation
open scoped Classical

noncomputable section

variable {I W : Type*} [Fintype I] {G : I → I → Prop} {x : Bits I}
variable {m h r : ℕ}

open ArcSample (Arc)

variable {b : Bank (Arc G) m h} {e : Names G m h ↪ W}

def errors (r : ℕ) (b : Bank (Arc G) m h) (e : Names G m h ↪ W) (x : Bits I) :=
  univ.filter (fun w : Coins G m r => ¬Success (holds b e x) (filters e) (run r e w x))

theorem exact_failures (r : ℕ) (b : Bank (Arc G) m h) (e : Names G m h ↪ W) (x : Bits I) :
    (errors r b e x).card =
      (failed (events G x) b).card *
        (misses (A := Fin (threshold r * 2)) (events G x)).card := by
  rw [← card_product]
  apply congrArg Finset.card
  ext w
  simp only [errors,mem_filter,mem_univ,true_and,failure,mem_product,mem_failed]

theorem pointwise (hg : Good r (events G) b) (e : Names G m h ↪ W) (x : Bits I) :
    4*(errors r b e x).card ≤ Fintype.card (Coins G m r) := by
  simp only [exact_failures,Coins,Fintype.card_prod,Fintype.card_fin]
  by_cases hx : threshold r*(events G x).card ≤ Fintype.card (Arc G)
  · rw [← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 (hg.few x hx).le) (card_le_univ _)
  rw [mul_left_comm]
  refine Nat.mul_le_mul ((card_le_univ _).trans (by simp)) ?_
  have hk : 0 < threshold r := by unfold threshold; positivity
  exact miss_all (m := threshold r) (b := 2) (events G x) hk (le_of_not_ge hx)

theorem separation (ha : (arcs G).card ≤ 100 * Fintype.card I)
    (hh : 0 < h) (hg : Good r (events G) b) (e : Names G m h ↪ W) :
    Separates (fun x => Success (holds b e x) (filters e))
      (fun j => e none ∈ filters e j) (Legal G) (Allowed G) := by
  intro x j hj
  refine ⟨fun hx => (alone_success (unique hh hx) _ _).mp hj,?_⟩
  rcases j with i|w
  · intro _
    by_contra hn
    have hc : Fintype.card (Arc G) ≤ 256 * (events G x).card := by
      simp only [events_card,Arc,Fintype.card_coe]
      unfold Allowed at hn
      omega
    exact (fallback i).mp hj (hg.all x hc i)
  exact fun hk => (negative _ hk).elim

theorem positive_count [Fintype W] (e : Names G m h ↪ W) :
    (univ.filter fun j => e none ∈ filters e j).card = width m := by
  have he : (univ.filter fun j => e none ∈ filters e j) =
      univ.image (Sum.inl : Fin (width m) → Index W m) := by
    ext j
    cases j <;> simp
  rw [he,card_image_of_injective _ Sum.inl_injective,card_univ,Fintype.card_fin]

end

end Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
