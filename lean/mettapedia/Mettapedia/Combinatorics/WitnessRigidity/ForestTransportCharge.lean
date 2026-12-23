import Mettapedia.Combinatorics.WitnessRigidity.ForestTransportLift

/-!
# Orienting each edge pays its matched mass out of a different endpoint
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
open Finset JointTest TreeTransport UniformTransport
open scoped Classical


variable {E V : Type*} [Fintype V] {a b : E → V} {s : Finset E}

theorem Forest.charge (h : Forest a b s) {w : V → ℝ} (hw : ∀ x, 0 ≤ w x) (r : V) :
    (∑ e ∈ s, min (w (a e)) (w (b e))) + w r ≤ ∑ v, w v := by
  obtain ⟨f,hf,hr,hi⟩ := h r
  have hn : r ∉ s.image f := fun h => by
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    exact hr x hx he
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (insert r (s.image f)))
    (f := w) (fun i _ _ => hw i))
  rw [sum_insert hn,add_comm (w r),sum_image hi]
  refine add_le_add_left (sum_le_sum ?_) _
  intro e he
  rcases hf e he with he'|he' <;> rw [he']
  · exact min_le_left _ _
  exact min_le_right _ _

variable {I X : Type*} [Fintype I] [Fintype X]

def active (σ : Palette I X) (p q : X → ℝ) :=
  univ.filter (fun z : I × X => 0 < p z.2 ∧ 0 < q (σ z.1 z.2))

theorem active_bound (σ : Palette I X) (p q : X → ℝ) :
    (active σ p q).card ≤ Fintype.card I * min (live p).card (live q).card := by
  have he (f : Palette I X) : Function.Injective (fun z : I × X => (z.1,f z.1 z.2)) := by
    rintro ⟨i,x⟩ ⟨j,y⟩ hh
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl,hx⟩ := hh
    rw [(f _).injective hx]
  rw [mul_min_of_nonneg _ _ (Nat.zero_le _),le_min_iff]
  constructor
  · have hs : active σ p q ⊆ (univ : Finset I) ×ˢ live p := by
      intro z hz
      simp only [active,mem_filter,mem_univ,true_and] at hz
      simp [live,hz.1]
    simpa using card_le_card hs
  have hs : (active σ p q).image (fun z => (z.1,σ z.1 z.2)) ⊆
      (univ : Finset I) ×ˢ live q := by
    apply image_subset_iff.mpr
    intro z hz
    simp only [active,mem_filter,mem_univ,true_and] at hz
    simp [live,hz.2]
  simpa [card_image_of_injective _ (he σ)] using card_le_card hs

def weight (p q : X → ℝ) (v : Bool × X) := if v.1 then q v.2 else p v.2

theorem private_bound {σ : Palette I X} {p q : X → ℝ} (hp : Law p) (hq : Law q)
    (h : Forest left (right σ) (active σ p q)) (r : Bool × X) :
    (∑ i, ∑ x, min (p x) (q (σ i x))) + weight p q r ≤ 2 := by
  have hw (v) : 0 ≤ weight p q v := by unfold weight; split; exact hq.nn _; exact hp.nn _
  have ht : ∑ v, weight p q v = 2 := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    norm_num [weight,hp.total,hq.total]
  have hc := h.charge hw r
  rw [ht] at hc
  rw [← Fintype.sum_prod_type' (fun i x => min (p x) (q (σ i x)))]
  apply le_trans _ hc
  refine le_of_eq (congrArg (· + weight p q r) ?_)
  symm
  apply sum_subset (subset_univ _)
  rintro ⟨i,x⟩ _ hn
  change min (p x) (q (σ i x)) = 0
  simp only [active,mem_filter,mem_univ,true_and] at hn
  exact le_antisymm (le_of_not_gt (fun h => hn (lt_min_iff.mp h))) (le_min (hp.nn _) (hq.nn _))

end Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
