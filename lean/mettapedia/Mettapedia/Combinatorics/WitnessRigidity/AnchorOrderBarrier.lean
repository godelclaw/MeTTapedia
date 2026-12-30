import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderFill

/-!
# Bounding the first failure by the height of an approximate dual certificate
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

namespace Completion

variable {H L : ℕ} {t δ : ℝ} {f : X → ℝ}

theorem price_one (hp : integral R p H) {x y : Fin n → X} (hr : Power _ R x y)
    (h : 0 < bill p x y) : 1 ≤ bill p x y := by
  choose v hv using fun i => (hp _ _ (hr i)).1
  have he : bill p x y = ((∑ i, v i : ℤ):ℝ) := by
    rw [Int.cast_sum]
    exact sum_congr rfl fun i _ => hv i
  rw [he] at h ⊢
  have hh : 0 < ∑ i, v i := by exact_mod_cast h
  exact_mod_cast (show 1 ≤ ∑ i, v i by omega)

theorem barrier [Fintype X] (hp : integral R p H) (ht : 0 ≤ t) (hd : 0 < δ)
    (hl : (L:ℝ)*δ = 1) (he : ∀ i j, R i j → p i j ≤ adjust c t f i j + δ)
    (hf : Fails R c p n) : L ≤ n := by
  obtain ⟨x,y,hb,⟨hr,hs⟩,hh⟩ := hf
  have h := sum_le_sum (s := univ) (fun i _ => he _ _ (hr i))
  rw [sum_add_distrib,← bill,← bill,hb.adjust,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  have : (L:ℝ)*δ ≤ (n:ℝ)*δ := by
    linarith [price_one hp hr hh,mul_nonpos_of_nonneg_of_nonpos ht hs]
  exact_mod_cast le_of_mul_le_mul_right this hd

structure Table (c p : X → X → ℝ) (H L : ℕ) : Prop where
  source : Normal c
  target : Normal p
  input : integral (allEdges X) c H
  output : integral (allEdges X) p H
  fails : ¬ Refines (allEdges X) c (allEdges X) p
  first : ∀ k, Fails (allEdges X) c p k → L ≤ k

def Full (n H L : ℕ) := ∃ (X : Type) (_ : Fintype X) (c p : X → X → ℝ),
  Fintype.card X = n ∧ Table c p H L

theorem Full.necessary (h : Full n H L) : Necessary n H L := by
  obtain ⟨X,fin,c,p,hn,ht⟩ := h
  exact ⟨X,fin,allEdges X,c,p,hn,fun _ => trivial,ht.source,ht.target,ht.input,ht.output,
    ht.fails,ht.first⟩

structure Instance (R : X → X → Prop) (c p : X → X → ℝ) (H L : ℕ) (t δ : ℝ)
    (f : X → ℝ) : Prop where
  refl : ∀ i, R i i
  source : Normal c
  target : Normal p
  input : integral R c H
  integer : ∀ i j, R i j → ∃ z : ℤ, p i j = z
  fails : ¬ Refines R c R p
  band : Band R c p t δ f
  multiplier : 0 ≤ t
  step : 0 < δ
  length : (L:ℝ)*δ = 1
  height : t*H + δ ≤ H

theorem Instance.extend [Fintype X] {u v : ℤ} (h : Instance R c p H L t δ f)
    (hu : |u| ≤ H) (hv : |v| ≤ H) (hc : (v:ℝ) ≤ t*u-1) :
    Table (fill R c u) (fill R (shift p f) v) H L := by
  have hp := bounded (rounded h.band h.multiplier h.step.le h.height h.input h.integer) hv
  refine ⟨normalized h.refl h.source _,normalized h.refl (change h.target f) _,
    bounded h.input hu,hp,preserved h.fails f,?_⟩
  exact fun _ => barrier hp h.multiplier h.step h.length fun i j _ =>
    allowance h.band h.step.le hc i j

end Completion

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
