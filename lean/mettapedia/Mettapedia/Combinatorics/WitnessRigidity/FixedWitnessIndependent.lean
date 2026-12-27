import Mettapedia.Combinatorics.WitnessRigidity.FixedWitnessClosure

/-!
# Two simultaneous strict tests combine even at correlated thresholds
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
open Finset Priced
open scoped Classical

variable {W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w v : W} {s d t : Finset W} {u : W → ℝ} {x : X} {ε : ℝ}

variable {V Y : Type*} {S : V → Y → Prop} {q : V → Y → ℝ}
  {a : V} {e : Finset V} {y : Y} {δ : ℝ}

/-- Set thresholds using one chosen test per index. Missing indices impose
no restriction. This lemma lets a second observer keep its test fixed. -/
theorem Intersection.conditional (h : Intersection R p w d ε) (live : ∃ x, R w x)
    {I : Type*} (s : Finset I) (f : I → W) (mem : ∀ i ∈ s, f i ∈ d)
    (P : I → Prop) (b : I → ℝ)
    (separate : ∀ i ∈ s, ∃ z, R w z ∧ (R (f i) z → P i → b i + ε < gap p w (f i) z)) :
    ∃ x, R w x ∧ ∀ i ∈ s, R (f i) x → P i → b i < gap p w (f i) x := by
  obtain ⟨x,hx,t⟩ := h.list live (s.filter P) f (fun _ m => mem _ (mem_filter.mp m).1) b
    (by
      intro i hi
      obtain ⟨z,hz,r⟩ := separate i (mem_filter.mp hi).1
      exact ⟨z,hz,fun k => r k (mem_filter.mp hi).2⟩)
  exact ⟨x,hx,fun i hi r k => t i (mem_filter.mpr ⟨hi,k⟩) r⟩

theorem Intersection.product (h : Intersection R p w d ε) (k : Intersection S q a e δ)
    (left : ∃ x, R w x) (right : ∃ y, S a y) :
    Intersection (pair R S) (tensor p q) (w,a) (d ×ˢ e) (ε+δ) := by
  intro b separate
  have : Nonempty X := ⟨left.choose⟩
  have : Nonempty Y := ⟨right.choose⟩
  choose! z live ok using separate
  obtain ⟨x,hx,t⟩ := h.conditional left (d ×ˢ e) Prod.fst
    (fun _ m => (mem_product.mp m).1) (fun i => S i.2 (z i).2)
    (fun i => b i + δ - gap q a i.2 (z i).2) (by
      intro i hi
      refine ⟨(z i).1,(live i hi).1,fun r l => ?_⟩
      have u := ok i hi ⟨r,l⟩
      simp only [gap_tensor] at u
      linarith)
  obtain ⟨y,hy,s⟩ := k.conditional right (d ×ˢ e) Prod.snd
    (fun _ m => (mem_product.mp m).2) (fun i => R i.1 x)
    (fun i => b i - gap p w i.1 x) (by
      intro i hi
      exact ⟨(z i).2,(live i hi).2,fun l r => by linarith [t i hi r l]⟩)
  refine ⟨(x,y),⟨hx,hy⟩,fun i hi r => ?_⟩
  simp only [gap_tensor]
  linarith [s i hi r.2 r.1]

/-- If both observers can benefit from adapting, independent assignments
of their offsets already realize the sum of the two gains. -/
theorem fail_product (h : ¬ Intersection R p w d ε) (k : ¬ Intersection S q a e δ) :
    ¬ Intersection (pair R S) (tensor p q) (w,a) (d ×ˢ e) (ε+δ) := by
  unfold Intersection at h k
  push Not at h k
  obtain ⟨b,bad,can⟩ := h
  obtain ⟨c,miss,adm⟩ := k
  intro t
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,ok⟩ := t (fun i => b i.1 + c i.2) (by
    intro i hi
    obtain ⟨z,hz,f⟩ := bad _ (mem_product.mp hi).1
    obtain ⟨l,hl,g⟩ := miss _ (mem_product.mp hi).2
    refine ⟨(z,l),⟨hz,hl⟩,fun r => ?_⟩
    simp only [gap_tensor]
    linarith [f r.1,g r.2])
  obtain ⟨v,hv,r,l⟩ := can x hx
  obtain ⟨j,hj,s,m⟩ := adm y hy
  have wrong := ok (v,j) (mem_product.mpr ⟨hv,hj⟩) ⟨r,s⟩
  simp only [gap_tensor] at wrong
  linarith

end Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
