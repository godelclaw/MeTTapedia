import Mettapedia.Combinatorics.WitnessRigidity.SkipTraceOutside

/-!
# Selected pairs at fixed boundary states satisfy the splicing hypothesis
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipTrace
open Finset CrossMass CrossRead SkipLaw
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {x y z : Bits I} {i j : I} {U F : Finset I}
variable {b : Block I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable [Fintype B]

def used (d : B → Block I) (a c : B) (U : Finset I) (z : Bits I) (w : Bits I → ℝ)
    (l r : Transcript I) :=
  ∃ x, w x ≠ 0 ∧ recordOf (d a) U z x = l ∧ recordOf (d c) U z x = r

theorem Cell.slice (h : Cell G d a c U z w) :
    Slice (residual G U) (view I) (view I) (used d a c U z w)
      (recordOf (d a) U z) (recordOf (d c) U z) w where
  pos := h.pos
  active x hx := ⟨x,hx,rfl,rfl⟩
  follow x _ := ⟨self_fits _ _ _ _,self_fits _ _ _ _⟩
  realizable := by
    rintro l r ⟨x,_,rfl,rfl⟩
    exact ⟨x,self_fits _ _ _ _,self_fits _ _ _ _⟩
  legal := by
    rintro l r v ⟨_,x,hx,rfl,rfl⟩ ⟨_,y,hy,rfl,rfl⟩ ha hc
    exact h.combine hx hy ha hc

theorem Cell.separate (h : Cell G d a c U z w)
    (hs : ∀ x, w x ≠ 0 → ∀ i ∈ (d a).reads x, i ∈ (d c).reads x → i ∈ U) :
    Separate (view I) (view I) (used d a c U z w) := by
  rintro l r ⟨x,hx,rfl,rfl⟩
  rw [reads_id _ (h.frozen x hx),reads_id _ (h.frozen x hx)]
  exact disjoint_left.mpr fun i hi hj =>
    (mem_sdiff.mp hi).2 (hs x hx i (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1)

variable [Fintype I]

theorem Cell.of_pins (hg : Correct G d) (hp : Pins G F z m) (hu : U ⊆ F)
    (hw : ∀ x, m x ≠ 0 → P x → Pass d x)
    (ho : ∀ x, m x ≠ 0 → P x → outside d a c x ⊆ U) :
    Cell G d a c U z (keep m P) where
  valid := hg
  pos := keep_pos hp.pos P
  win x hx := hw x (kept hx).1 (kept hx).2
  frozen _ hx i hi := (hp.support (kept hx).1).2 i (hu hi)
  others x hx := ho x (kept hx).1 (kept hx).2

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipTrace
