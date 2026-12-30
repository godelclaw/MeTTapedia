import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderExact

/-!
# One price per product word and the exact cost given that price
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I : Type*} {Y K : I → Type*} {R : ∀ i, Y i → Y i → Prop}
variable {g : ∀ i, Y i → K i} {p : ∀ i, Y i → ℕ} {h : ∀ i, K i → ℕ}

variable [Fintype I]

def total (p : ∀ i, Y i → ℕ) (y : ∀ i, Y i) := ∑ i, p i (y i)

theorem aggregate (hr : ∀ i, Rise (R i) (g i) (p i)) :
    Rise (Product R) (fun y i => g i (y i)) (total p) := by
  intro y z hv he hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact sum_lt_sum (fun j _ => (hr j).le (hv j) (congrFun he j))
    ⟨i,mem_univ _,hr _ _ _ (hv i) (congrFun he i) hi⟩

def bottom (h : ∀ i, K i → ℕ) (k : ∀ i, K i) (i : I) : Letter h i := ⟨k i,0⟩

omit [Fintype I] in
theorem bottom_reaches (h : ∀ i, K i → ℕ) (k l : ∀ i, K i) :
    Product (chain h) (bottom h k) (bottom h l) := fun _ _ => le_rfl

variable [∀ i, Fintype (K i)] {V C : Type*}

omit [Fintype I] [∀ i, Fintype (K i)] in
theorem bottom_inj {P : Type*} [Preorder P] {p : (∀ i, Letter h i) → P}
    {f : (∀ i, Letter h i) → C} (hf : Rise (Product (chain h)) f p) :
    Function.Injective (f ∘ bottom h) := by
  intro k l he
  have hh : bottom h k = bottom h l := by
    by_contra hn
    exact (hf _ _ (bottom_reaches h k l) he hn).asymm
      (hf _ _ (bottom_reaches h l k) (Eq.symm he) (Ne.symm hn))
  exact funext fun i => congrArg Sigma.fst (congrFun hh i)

theorem aggregate_min [Fintype C] {e : (∀ i, Letter h i) → V} (he : Function.Injective e) :
    (∃ F : C → Finset V,
      Anchors (Competes (Product (chain h)) (fun _ z => total (rank h) z)) e F) ↔
      (∏ i, Fintype.card (K i)) ≤ Fintype.card C := by
  rw [filters chain_self he,← Fintype.card_pi]
  constructor
  · rintro ⟨_,hf⟩
    exact Fintype.card_le_of_injective _ (bottom_inj hf)
  intro hn
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hn
  have hh := aggregate (chain_rise h)
  exact ⟨fun y => j (fun i => (y i).1),fun _ _ hv he' => hh _ _ hv (j.injective he')⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
