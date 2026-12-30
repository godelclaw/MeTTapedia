import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderTrace

/-!
# Reducing the exception to a test on the three path totals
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

theorem Ends.near (h : Ends v) : Near G.graph v.cost H := by
  constructor
  · intro i j hg hn
    have hh : (1:ℤ) ≤ |v.fee i j| := by
      rcases location v hg hn with ⟨k,hk,hv,_⟩|⟨k,hk,hv,_⟩|⟨k,hk,hv⟩
      · rw [hv]
        exact (h.shared _ hk).1
      · rw [hv]
        exact (h.left _ hk).1
      rw [hv,h.right _ hk]
      exact_mod_cast h.positive
    unfold Paths.Values.cost
    exact_mod_cast hh
  have hh (i j : G.Vertex) (hg : G.graph i j) (hn : i ≠ j) :
      |v.cost i j| = H ∨
      (|v.shared| < (G.l:ℤ)*H ∧ i.val = G.l ∧ j.val = G.l-1) ∨
      (|v.fst-v.shared| < (G.x:ℤ)*H ∧ i = G.root ∧ j = G.first) := by
    have he (hc : |v.fee i j| = H) : |v.cost i j| = H := by
      unfold Paths.Values.cost
      exact_mod_cast hc
    rcases location v hg hn with ⟨k,hk,hv,hi,hj⟩|⟨k,hk,hv,hi⟩|⟨k,hk,hv⟩
    · rcases (h.shared _ hk).2 with hc|⟨heq,ht⟩
      · exact .inl (he (hv ▸ hc))
      exact .inr (.inl ⟨ht,by omega,by omega⟩)
    · rcases (h.left _ hk).2 with hc|⟨heq,ht⟩
      · exact .inl (he (hv ▸ hc))
      exact .inr (.inr ⟨ht,hi heq⟩)
    exact .inl (he (hv ▸ h.right _ hk))
  rcases h.choice with ha|ha
  · have hl := G.join.trans G.beyond
    refine ⟨⟨G.l,hl⟩,⟨G.l-1,by omega⟩,?_⟩
    intro i j hg hn
    rcases hh i j hg hn with h₁|⟨_,h₂,h₃⟩|⟨ht,_⟩
    · exact .inl h₁
    · exact .inr ⟨Fin.ext h₂,Fin.ext h₃⟩
    exact (ht.ne ha).elim
  refine ⟨G.root,G.first,?_⟩
  intro i j hg hn
  rcases hh i j hg hn with h₁|⟨ht,_⟩|⟨_,he⟩
  · exact .inl h₁
  · exact (ht.ne ha).elim
  exact .inr he

end Completion

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
