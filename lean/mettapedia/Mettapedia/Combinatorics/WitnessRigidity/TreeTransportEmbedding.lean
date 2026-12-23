import Mettapedia.Combinatorics.WitnessRigidity.TreeTransportGraph

/-!
# From random ultrametrics to a law on actual weighted trees

The implication takes the two source theorems as explicit hypotheses.
It preserves the entire law of distances, not only the stretch factor.
The output does not prescribe root degrees or a scale grid.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
open Finset JointTest
open scoped Classical


/-- The two mathematical inputs. Both include finite carriers of arbitrary size. -/
def FourPointRealization : Prop :=
  ∀ (V : Type) [Fintype V] (d : V → V → ℝ),
    ((∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
      (∀ x y z u, d x y + d z u ≤ max (d x z + d y u) (d x u + d y z))) ↔
    ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (ι : V → Fin m) (w : Fin m → Fin m → ℝ),
      T.IsTree ∧ (∀ a b, w a b = w b a) ∧ (∀ a b, T.Adj a b → 0 < w a b) ∧
      ∀ x y : V, ∀ p : T.Walk (ι x) (ι y), p.IsPath →
        ((p.support.zip p.support.tail).map fun e : Fin m × Fin m => w e.1 e.2).sum = d x y

def HierarchicalBound (C : ℝ) : Prop :=
  ∀ (V : Type) [MetricSpace V] [Fintype V], ∃ ν : PMF (V → V → ℝ), ν.support.Finite ∧
    (∀ T ∈ ν.support, (∀ x, T x x = 0) ∧ (∀ x y, T x y = T y x) ∧
      (∀ x y z, T x z ≤ max (T x y) (T y z)) ∧ ∀ x y, dist x y ≤ T x y) ∧
    ∀ x y : V, ∑' T, (ν T).toReal * T x y ≤ C * (harmonic (Fintype.card V) : ℝ) * dist x y

variable {V : Type} [Fintype V]

theorem realize (hb : FourPointRealization) {d : V → V → ℝ} (h : Four d) :
    ∃ T : Tree V, T.distance = d := by
  obtain ⟨m,G,ι,w,hG,hs,hp,he⟩ := (hb _ d).mp h
  let T : Tree V := ⟨m,G,ι,w,hG,hs,hp⟩
  refine ⟨T,funext fun x => funext fun y => ?_⟩
  exact he x y _ (hG.existsUnique_path (ι x) (ι y)).choose_spec.left

variable [MetricSpace V]

def Embeds (μ : PMF (Tree V)) (c : ℝ) : Prop :=
  μ.support.Finite ∧
    (∀ T ∈ μ.support, Function.Injective T.label ∧ Ultra T.distance ∧
      ∀ x y, dist x y ≤ T.distance x y) ∧
    ∀ x y, expect μ (fun T => T.distance x y) ≤ c * dist x y

theorem lift_embedding (hb : FourPointRealization) (ν : PMF (V → V → ℝ)) (c : ℝ)
    (hf : ν.support.Finite)
    (hν : ∀ d ∈ ν.support, Ultra d ∧ ∀ x y, dist x y ≤ d x y)
    (hc : ∀ x y, expect ν (fun d => d x y) ≤ c * dist x y) :
    ∃ μ : PMF (Tree V), Embeds μ c ∧ μ.map Tree.distance = ν ∧
      ∀ g : (V → V → ℝ) → ℝ, expect μ (g ∘ Tree.distance) = expect ν g := by
  obtain ⟨μ,hm,he,hs,hg⟩ := lift_law hf Tree.distance
    (fun d hd => realize hb (hν d hd).1.four)
  refine ⟨μ,⟨hm,?_,?_⟩,he,hg⟩
  · intro T hT
    have hh := hν _ (hs T hT)
    exact ⟨T.injective hh.2,hh⟩
  intro x y
  exact (hg (fun d => d x y)).le.trans (hc x y)

theorem weighted_trees (hb : FourPointRealization) {C : ℝ} (h : HierarchicalBound C)
    (X : Type) [MetricSpace X] [Fintype X] :
    ∃ μ : PMF (Tree X), Embeds μ (C * (harmonic (Fintype.card X) : ℝ)) := by
  obtain ⟨ν,hf,hν,hc⟩ := h X
  obtain ⟨μ,he,_⟩ := lift_embedding hb ν (C * (harmonic (Fintype.card X) : ℝ)) hf (by
    intro d hd
    obtain ⟨hz,hs,hu,hl⟩ := hν d hd
    exact ⟨⟨hz,hs,hu⟩,hl⟩) hc
  exact ⟨μ,he⟩


end Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
