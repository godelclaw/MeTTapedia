import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderOffset

/-!
# Reversing the source price without losing the obstruction at zero cost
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

theorem toll_nonpos {a b : ℝ} {g : G.Vertex → ℝ}
    (h : ∀ i j, G.graph i j → G.toll a b g i j ≤ 0) : a ≤ 0 ∧ b ≤ 0 := by
  have hh (i : G.Vertex) : g i ≤ g G.root := by
    refine Paths.follows ?_ _
    intro i j hne hp
    have := h i j (.inr (.inr ⟨hne,hp⟩))
    simpa [Paths.toll,hne] using this
  have h₁ := h G.root G.first (.inr (.inl ⟨rfl,.inl rfl⟩))
  have h₂ := h G.root G.second (.inr (.inl ⟨rfl,.inr rfl⟩))
  simp [Paths.toll,G.different] at h₁
  simp [Paths.toll,G.different.symm] at h₂
  constructor <;> linarith [hh G.first,hh G.second]

def reverse (c : X → X → ℝ) (i j : X) := -c i j
def remainder (p c : X → X → ℝ) (i j : X) := p i j - c i j

theorem rev_normal (h : Normal c) : Normal (reverse c) := by
  intro i
  simp [reverse,h i]

theorem rem_normal (h : Normal p) (hc : Normal c) : Normal (remainder p c) := by
  intro i
  simp [remainder,h i,hc i]

theorem reversed (hv : v.fst = -(u:ℤ)) (hw : v.snd = (w:ℤ))
    (hV : q.fst = -(V:ℤ)) (hZ : q.snd = (Z:ℤ)) (h : u*Z = w*V+1) :
    ¬ Refines G.graph (reverse v.cost) G.graph (remainder q.cost v.cost) := by
  intro hf
  obtain ⟨s,f,_,he⟩ := (duality (rev_normal v.norm) (rem_normal q.norm v.norm)).mp hf
  let t := 1-s
  let g := fun i : G.Vertex => f i + q.potential i.val - t*v.potential i.val
  have hl (i j : G.Vertex) (hg : G.graph i j) :
      G.toll (-V-t*(-u:ℝ)) (Z-t*w) g i j ≤ 0 := by
    have := he i j hg
    simp only [Paths.toll,g,t,remainder,reverse,adjust,Paths.Values.cost,Paths.Values.fee] at this ⊢
    split_ifs at this ⊢ <;> simp only [hv,hw,hV,hZ,Int.cast_add,Int.cast_sub,Int.cast_neg,
      Int.cast_natCast,Int.cast_zero] at this <;> linarith
  obtain ⟨ha,hb⟩ := toll_nonpos hl
  have hh : (u:ℝ)*Z = (w:ℝ)*V+1 := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg w),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg u)]

end Completion

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
