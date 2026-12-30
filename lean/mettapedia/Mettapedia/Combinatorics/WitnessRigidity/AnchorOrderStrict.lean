import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderOrigin

/-!
# A sufficient path criterion for complete tables with identical strict entry signs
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

variable {G : Paths} {u w V Z : ℕ} {v q : G.Values H}

def Strict (n H L : ℕ) := ∃ (X : Type) (_ : Fintype X) (c p : X → X → ℝ),
  Fintype.card X = n ∧ Table c p H L ∧ Same (allEdges X) c p

theorem Strict.full (h : Strict n H L) : Full n H L := by
  obtain ⟨X,fin,c,p,hn,ht,_⟩ := h
  exact ⟨X,fin,c,p,hn,ht⟩

def Example (n H L : ℕ) :=
  ∃ (G : Paths) (v : G.Values H) (u w : ℕ), G.sites = n ∧ Valid v L u w ∧
    2*(G.l+G.x) < L ∧ Near G.graph v.cost H

theorem Example.prepare (h : Example n H L) (hH : 2 ≤ H) :
    ∃ (X : Type) (_ : Fintype X) (R : X → X → Prop) (c p : X → X → ℝ)
      (t δ : ℝ) (f : X → ℝ), Fintype.card X = n ∧
      Ready R c p H L t δ f ∧ Near R c H ∧ Same R c (shift p f) := by
  obtain ⟨G,v,u,w,he,hv,hl,hn⟩ := h
  obtain ⟨c,p,t,δ,f,hf,hc⟩ := hv.ready hl hn
  obtain ⟨g,hg,hs⟩ := hf.protect hc hH
  exact ⟨G.Vertex,inferInstance,G.graph,c,p,t,δ,g,(Fintype.card_fin _).trans he,hg,hc,hs⟩

theorem Example.strict (h : Example n H L) (hH : 2 ≤ H) : Strict n H L := by
  obtain ⟨X,fin,R,c,p,t,δ,f,hn,hr,_,hs⟩ := h.prepare hH
  have he : ((-2:ℤ):ℝ) ≤ t*((-1:ℤ):ℝ)-1 := by
    norm_num
    linarith [hr.low,hr.step]
  have h₁ : |(-1:ℤ)| ≤ H := by rw [abs_le]; omega
  have h₂ : |(-2:ℤ)| ≤ H := by rw [abs_le]; omega
  refine ⟨X,fin,_,_,hn,hr.toInstance.extend h₁ h₂ he,?_⟩
  intro i j _ hij
  by_cases hg : R i j
  · simpa only [fill,hg,ite_true] using hs i j hg hij
  norm_num [fill,hg]

theorem impossible_unit (h : Strict n 1 L) : False := by
  obtain ⟨X,fin,c,p,_,ht,hs⟩ := h
  have he : c = p := by
    funext i j
    by_cases h : i = j
    · subst j
      rw [ht.source,ht.target]
    obtain ⟨⟨a,ha⟩,hc⟩ := ht.input i j trivial
    obtain ⟨⟨b,hb⟩,hp⟩ := ht.output i j trivial
    have hh := hs i j trivial h
    rw [ha,hb] at hh ⊢
    rw [ha] at hc
    rw [hb] at hp
    have hx : |a| ≤ (1:ℤ) := by exact_mod_cast hc
    have hy : |b| ≤ (1:ℤ) := by exact_mod_cast hp
    have hz : (0:ℤ) < a*b := by exact_mod_cast hh
    rw [abs_le] at hx hy
    exact_mod_cast (show a = b by nlinarith)
  exact ht.fails (by rw [he]; exact fun _ _ _ _ h => h)

end Completion

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
