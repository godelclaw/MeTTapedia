import Mettapedia.Combinatorics.WitnessRigidity.SortedPriceExpectation

/-!
# One global law meeting all local price bounds
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SortedPrice
open Finset Quantile
open scoped Classical

variable {I K : Type*} {A : I → Type*} [∀ i, LinearOrder (A i)]
variable {R : (∀ i, A i) → Prop}

noncomputable section

variable [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
variable {μ : ∀ i, A i → K} {m : K}

omit [∀ i, LinearOrder (A i)] [LinearOrder K] [IsStrictOrderedRing K] in
theorem push_price {Ω : Type*} (s : Finset Ω) (w : Ω → K) (f : Ω → ∀ i, A i)
    (p : (∀ i, A i) → K) :
    price (s.image f) (mass s w f) id p = price s w f p := by
  have he : ∀ z ∈ s, f z ∈ s.image f := fun _ hz => mem_image_of_mem f hz
  unfold price
  rw [← sum_fiberwise_of_maps_to he (fun z => w z * p (f z))]
  apply sum_congr rfl
  intro x _
  rw [mass,sum_mul]
  apply sum_congr rfl
  intro z hz
  simp only [mem_filter] at hz
  rw [hz.2,id]

/-- Every price observation has its own feasible law. -/
def Within (R : (∀ i, A i) → Prop) (μ : ∀ i, A i → K) (m : K)
    (p : (∀ i, A i) → K) (b : K) :=
  ∃ s w, Realizes s w id μ m ∧ (∀ x ∈ s, R x) ∧ price s w id p ≤ b

omit [∀ i, LinearOrder (A i)] in
theorem within_of_samples {Ω : Type*} {s : Finset Ω} {w : Ω → K} {f : Ω → ∀ i, A i}
    {p : (∀ i, A i) → K} {b : K}
    (h : Realizes s w f μ m) (hs : ∀ z ∈ s, R (f z)) (hb : price s w f p ≤ b) :
    Within R μ m p b := by
  refine ⟨_,_,h.push,?_,(push_price s w f p).trans_le hb⟩
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact hs z hz

variable [Fintype I] [∀ i, Fintype (A i)]
variable {E : Type*} {J : E → Type*} [∀ e, Fintype (J e)] (ρ : ∀ e, J e → I)
variable (S : ∀ e, (∀ j, A (ρ e j)) → Prop)
variable (p : ∀ e, (∀ j, A (ρ e j)) → K) (b : E → K)

/-- Each price may initially have its own coupling. Repetitions of a scope
may use different legal domains and different prices. -/
theorem glue_budgets (hs : ∀ e, Stable (S e)) (hp : ∀ e, SubmodularOn (S e) (p e))
    (hμ : Rows μ m) (hm : 0 ≤ m) :
    (∀ e, Within (S e) (fun j => μ (ρ e j)) m (p e) (b e)) ↔
      ∃ t w, Sorted t w μ m ∧
        (∀ x ∈ t, ∀ e, S e (fun j => x (ρ e j))) ∧
        ∀ e, price t w (fun x j => x (ρ e j)) (p e) ≤ b e := by
  constructor
  · intro h
    obtain ⟨t,w,hg,he⟩ := (Quantile.simultaneous ρ S hs hμ hm).mp fun e => by
      obtain ⟨z,u,hz,hu,_⟩ := h e
      exact ⟨z,u,hz,hu⟩
    refine ⟨t,w,hg,he,fun e => ?_⟩
    obtain ⟨z,u,hz,hu,hprice⟩ := h e
    apply le_trans _ hprice
    refine submodular_price (hs e) (hp e) hz (hg.toRealizes.restrict (ρ e)) hu
      (fun x hx => he x hx e) ?_
    intro x hx y hy
    exact (hg.chain x hx y hy).imp (fun h j => h (ρ e j)) (fun h j => h (ρ e j))
  · rintro ⟨t,w,hg,he,hb⟩ e
    exact within_of_samples (hg.toRealizes.restrict (ρ e)) (fun x hx => he x hx e) (hb e)

end

end Mettapedia.Combinatorics.WitnessRigidity.SortedPrice
