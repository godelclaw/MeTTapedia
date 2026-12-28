import Mettapedia.Combinatorics.WitnessRigidity.SkipTraceSlice
import Mettapedia.Combinatorics.WitnessRigidity.GapPrices

/-!
# Conditioning on other blocks preserves a bound on conflicts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RereadGap
open Finset CrossRead CrossMass SkipLaw SkipTrace
open scoped Classical

noncomputable section

variable {I B : Type*} [Fintype I] [Fintype B]
variable {G : I → I → Prop} {x y z : Bits I} {U F : Finset I}
variable {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable {H K : Finset (I × I)} {side : I → Bool} {t : Bool}
variable {h r e ℓ k g D : ℕ}

def Allows (G : I → I → Prop) (g : ℕ) (d : B → Block I) :=
  ∀ x, Pass d x → (conflicts G x).card ≤ g

/-- This records the frozen coordinates and the passing histories.
The graph constraint is supplied separately. -/
abbrev Histories (d : B → Block I) (a c : B) (U : Finset I)
    (z : Bits I) (w : Bits I → ℝ) :=
  Cell (fun _ _ => False) d a c U z w

omit [Fintype I] [Fintype B] in
theorem no_edges (d : B → Block I) : Correct (fun _ _ => False) d :=
  fun _ _ _ _ hh => hh.elim

omit [Fintype I] in
theorem frozen_pass {v : Bits I} (h : Histories d a c U z w)
    (hx : w x ≠ 0) (hy : w y ≠ 0)
    (ha : Fits (view I) (recordOf (d a) U z x) v)
    (hc : Fits (view I) (recordOf (d c) U z y) v) :
    Pass d (restore U z v) := by
  intro j
  by_cases hj : j = a
  · subst j
    exact (d a).pass _ _ (agree_view (h.frozen x hx) ha) (h.win x hx a)
  by_cases hl : j = c
  · subst j
    exact (d c).pass _ _ (agree_view (h.frozen y hy) hc) (h.win y hy c)
  refine (d j).pass x _ (fun i hi => ?_) (h.win x hx j)
  have hu := h.others x hx (mem_out hi hj hl)
  simp [restore,hu,h.frozen x hx i hu]

theorem Allows.safe (hg : Allows G g d) (h : Histories d a c U z w) :
    Safe (residual G U) g (view I) (view I) (used d a c U z w) where
  feasible := h.slice.realizable
  bound := by
    rintro l r v ⟨_,x,hx,rfl,rfl⟩ ⟨_,y,hy,rfl,rfl⟩ ha hc
    refine le_trans (card_le_card ?_) (hg _ (frozen_pass h hx hy ha hc))
    rintro ⟨i,j⟩ he
    obtain ⟨⟨he,h₁,h₂⟩,hi,hj⟩ := conflict.mp he
    exact conflict.mpr ⟨he,by simp [restore,h₁,hi],by simp [restore,h₂,hj]⟩

theorem supported (hp : Pins G F z m) (hu : U ⊆ F)
    (hw : ∀ x, m x ≠ 0 → P x → Pass d x)
    (ho : ∀ x, m x ≠ 0 → P x → outside d a c x ⊆ U) :
    Histories d a c U z (keep m P) where
  valid := no_edges d
  pos := keep_pos hp.pos _
  win x hx := hw x (kept hx).1 (kept hx).2
  frozen _ hx i hi := (hp.support (kept hx).1).2 i (hu hi)
  others x hx := ho x (kept hx).1 (kept hx).2

end

end Mettapedia.Combinatorics.WitnessRigidity.RereadGap
