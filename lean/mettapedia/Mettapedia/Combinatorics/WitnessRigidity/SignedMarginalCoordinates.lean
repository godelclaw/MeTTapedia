import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalExtension

/-!
# An integral change of coordinates for all observation families
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
open Finset LocalDistribution
open scoped Classical

variable {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [AddCommGroup M]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → M}

noncomputable section

variable {F : Visible V} {p q : Data V A M}

def zeta (d : V → A) (w : (V → A) → M) (a : V → A) :=
  observe w (support d a) a

/-- This transform works over any abelian group. -/
def coordinates (d : V → A) : ((V → A) → M) ≃+ ((V → A) → M) where
  toFun := zeta d
  invFun v := extend (fun _ => True) d (fun _ => v)
  left_inv w := by
    refine moments_injective d fun a => ?_
    rw [realizes_moments]
    simp [moments,zeta]
  right_inv v := by
    funext a
    unfold zeta
    rw [realizes_moments]
    simp [moments]
  map_add' u v := by
    funext a
    simp [zeta,observe,sum_add_distrib]

/-- Recover any pattern from its list of nondefault coordinates. -/
theorem occurs (d : V → A) (v : (V → A) → M) : ∃ w, zeta d w = v :=
  (coordinates d).surjective v

def project (d : V → A) (F : Visible V) (w : (V → A) → M) :=
  extend F d (observe w)

theorem zeta_project (d : V → A) (F : Visible V) (w : (V → A) → M) (a : V → A) :
    zeta d (project d F w) a = if F (support d a) then zeta d w a else 0 :=
  realizes_moments F d (observe w) a

theorem project_realizes (hf : Lower F) (d : V → A) (w : (V → A) → M) :
    Realizes F (observe w) (project d F w) := realizes hf (coherent F _) d

theorem fixed_iff (hf : Lower F) (d : V → A) (w : (V → A) → M) :
    project d F w = w ↔ Sparse d F w := by
  constructor
  · intro h
    exact h ▸ (show Sparse d F (project d F w) from sparse hf d _)
  · intro h
    exact (unique hf (fun _ _ _ => rfl : Realizes F (observe w) w) h).symm

theorem same_iff (hf : Lower F) (d : V → A) {u v : (V → A) → M} :
    project d F u = project d F v ↔ Realizes F (observe u) v := by
  constructor
  · intro h s hs a
    rw [← project_realizes hf d v s hs a,← h,project_realizes hf d u s hs a]
  · intro h
    apply moments_injective d
    intro a
    change zeta d _ a = zeta d _ a
    rw [zeta_project,zeta_project]
    unfold zeta
    split
    · next ha => exact (h _ ha a).symm
    · rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
