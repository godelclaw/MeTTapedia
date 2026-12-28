import Mettapedia.Combinatorics.WitnessRigidity.SkipTraceBlock

/-!
# Fixing the other blocks does not require guessing a set of addresses
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipTrace
open Finset CrossMass CrossRead SkipLaw
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {x y z : Bits I} {i j : I} {U F : Finset I}
variable {b : Block I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable [Fintype B]

def Pass (d : B → Block I) (x : Bits I) := ∀ j, (d j).accepts x

def Correct (G : I → I → Prop) (d : B → Block I) := ∀ x, Pass d x → Legal G x

def outside (d : B → Block I) (a c : B) (x : Bits I) :=
  (univ.filter fun k => k ≠ a ∧ k ≠ c).biUnion fun k => (d k).reads x

theorem mem_out {k : B} (h : i ∈ (d k).reads x) (ha : k ≠ a) (hc : k ≠ c) :
    i ∈ outside d a c x :=
  mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,ha,hc⟩,h⟩

theorem stable_out (d : B → Block I) (a c : B) : Stable (outside d a c) := by
  intro x y he
  unfold outside
  apply biUnion_congr rfl
  intro k hk
  obtain ⟨_,ha,hc⟩ := mem_filter.mp hk
  exact (d k).fixed x y fun _ hi => he _ (mem_out hi ha hc)

def residual (G : I → I → Prop) (U : Finset I) (i j : I) := G i j ∧ i ∉ U ∧ j ∉ U

structure Cell (G : I → I → Prop) (d : B → Block I) (a c : B)
    (U : Finset I) (z : Bits I) (w : Bits I → ℝ) : Prop where
  valid : Correct G d
  pos : ∀ x, 0 ≤ w x
  win : ∀ x, w x ≠ 0 → Pass d x
  frozen : ∀ x, w x ≠ 0 → Agrees z x U
  others : ∀ x, w x ≠ 0 → outside d a c x ⊆ U

theorem Cell.combine (h : Cell G d a c U z w)
    (hx : w x ≠ 0) (hy : w y ≠ 0) {v : Bits I}
    (ha : Fits (view I) (recordOf (d a) U z x) v)
    (hc : Fits (view I) (recordOf (d c) U z y) v) :
    Legal (residual G U) v := by
  have hh : Pass d (restore U z v) := by
    intro k
    by_cases hk : k = a
    · subst k
      exact (d a).pass _ _ (agree_view (h.frozen x hx) ha) (h.win x hx a)
    by_cases hl : k = c
    · subst k
      exact (d c).pass _ _ (agree_view (h.frozen y hy) hc) (h.win y hy c)
    refine (d k).pass x _ (fun i hi => ?_) (h.win x hx k)
    have hu := h.others x hx (mem_out hi hk hl)
    simp [restore,hu,h.frozen x hx i hu]
  intro i j he hi hj
  apply h.valid _ hh he.1
  · simp [restore,he.2.1,hi]
  · simp [restore,he.2.2,hj]

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipTrace
