import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderRounding

/-!
# Filling an incomplete matrix while keeping every original balanced sum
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

def allEdges (X : Type*) (_ _ : X) := True

def fill (R : X → X → Prop) (q : X → X → ℝ) (v : ℤ) (i j : X) :=
  if R i j then q i j else (v:ℝ)

theorem normalized (hr : ∀ i, R i i) (hp : Normal p) (v : ℤ) : Normal (fill R p v) :=
  fun i => by simp [fill,hr i,hp i]

theorem bounded {v : ℤ} (h : integral R p H) (hv : |v| ≤ H) :
    integral (allEdges X) (fill R p v) H := by
  intro i j _
  unfold fill
  split
  · exact h i j ‹_›
  exact ⟨⟨_,rfl⟩,by exact_mod_cast hv⟩

theorem agrees (v : ℤ) {x y : Fin n → X} (h : Power _ R x y) :
    bill (fill R p v) x y = bill p x y := by
  exact sum_congr rfl fun i _ => ite_eq_left (h i)

variable {u v : ℤ}

theorem allowance (h : Band R c p t δ f) (hd : 0 ≤ δ)
    (huv : (v:ℝ) ≤ t*u-1) (i j : X) :
    fill R (shift p f) v i j ≤ adjust (fill R c u) t (part f) i j + δ := by
  by_cases hg : R i j
  · have hh := (h i j hg).2
    unfold adjust at hh
    simp only [fill,hg,ite_true,adjust,part,shift]
    linarith
  simp only [fill,hg,ite_false,adjust]
  linarith [spread f i j]

theorem preserved [Fintype X] (hf : ¬ Refines R c R p) (f : X → ℝ) :
    ¬ Refines (allEdges X) (fill R c u) (allEdges X) (fill R (shift p f) v) := by
  intro hh
  apply hf
  intro k x y hb he
  have hc : Dangerous (allEdges X) (fill R c u) (Fin k) x y :=
    ⟨fun _ => trivial,by rw [agrees _ he.1]; exact he.2⟩
  have hp := (hh _ _ _ hb hc).2
  rw [agrees _ he.1,charge _ hb] at hp
  exact ⟨he.1,hp⟩

end Completion

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
