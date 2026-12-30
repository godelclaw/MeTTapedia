import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderPrice

/-!
# Coloring a product of distinct relations with one sum of ranks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I : Type*} {Y K : I → Type*} {R : ∀ i, Y i → Y i → Prop}
variable {g : ∀ i, Y i → K i} {p : ∀ i, Y i → ℕ} {h : ∀ i, K i → ℕ}

def Product (R : ∀ i, Y i → Y i → Prop) (y z : ∀ i, Y i) := ∀ i, R i (y i) (z i)

variable [Fintype I]

def Layer (h : ∀ i, K i → ℕ) :=
  Σ k : (∀ i, K i), Fin ((∑ i, h i (k i)) + 1)

def bound [∀ i, Fintype (K i)] (h : ∀ i, K i → ℕ) :=
  ∑ k : (∀ i, K i), ((∑ i, h i (k i)) + 1)

def layer (hp : ∀ i y, p i y ≤ h i (g i y)) (y : ∀ i, Y i) : Layer h :=
  ⟨fun i => g i (y i),⟨∑ i, p i (y i),Nat.lt_succ_of_le (sum_le_sum (fun i _ => hp i (y i)))⟩⟩

theorem layer_proper (hr : ∀ i, Rise (R i) (g i) (p i)) (hp : ∀ i y, p i y ≤ h i (g i y)) :
    Proper (Product R) (layer hp) := by
  intro y z hv he
  have hh (i) : g i (y i) = g i (z i) := congrFun (congrArg Sigma.fst he) i
  have hs : ∑ i, p i (y i) = ∑ i, p i (z i) :=
    congrArg (fun t : Layer h => t.2.val) he
  funext i
  by_contra hn
  exact hs.not_lt (sum_lt_sum (fun j _ => (hr j).le (hv j) (hh j))
    ⟨i,mem_univ _,hr _ _ _ (hv i) (hh i) hn⟩)

instance [∀ i, Fintype (K i)] : Fintype (Layer h) := by unfold Layer;infer_instance

theorem layer_card [∀ i, Fintype (K i)] (h : ∀ i, K i → ℕ) :
    Fintype.card (Layer h) = bound h := by
  simp [Layer,bound,Fintype.card_sigma]

theorem layer_upper [∀ i, Fintype (K i)] (hr : ∀ i, Rise (R i) (g i) (p i))
    (hp : ∀ i y, p i y ≤ h i (g i y)) :
    ∃ f : (∀ i, Y i) → Fin (bound h), Proper (Product R) f := by
  let e := Fintype.equivFinOfCardEq (layer_card h)
  exact ⟨e ∘ layer hp,fun _ _ hv he => layer_proper hr hp _ _ hv (e.injective he)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
