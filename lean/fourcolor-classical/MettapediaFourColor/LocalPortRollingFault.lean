import MettapediaFourColor.LocalPortRollingCriteria

/-!
# Counting one edge fault, even on a rim that may repeat vertices
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {H G : SimpleGraph W} {p q : W → Ink} {P : (W → Ink) → Prop}
  {k d : ℕ} [NeZero k] {z : Fin k → W} {f : Fin d → W}
  {E : Patch k d} {c : Fin d → Ink} {i : Fin d} {t : Site k d}

def Patch.miss (E : Patch k d) (i : Fin d) (t : Site k d) (w : Word k)
    (c : Fin d → Ink) :=
  c i = paste w c t ∧ ∀ ⦃j l⦄, E.edge j l → paste w c j = paste w c l →
    (j = .inr i ∧ l = t) ∨ (j = t ∧ l = .inr i)

/-- Only the other endpoint of the marked edge needs a unique
name among the neighbours of the marked centre. -/
def Named (E : Patch k d) (z : Fin k → W) (f : Fin d → W) (i : Fin d) (t : Site k d) :=
  ∀ s, (E.edge (.inr i) s ∨ E.edge s (.inr i)) → paste z f s = paste z f t → s = t

namespace Real
variable (R : Real E H G z f)
include R

omit [NeZero k] in
theorem centre (s : Site k d) (e : paste z f s = f i) : s = .inr i := by
  cases s with
  | inl l => exact (R.away i l e.symm).elim
  | inr j => exact congrArg Sum.inr (R.unique e)

omit [NeZero k] in
theorem named_centre (j : Fin d) : Named E z f i (.inr j) :=
  fun l _ e => R.centre l e

theorem miss_iff (name : Named E z f i t) (ok : Vertex.Proper H p) :
    Defect G (f i) (paste z f t) (put f p z c) ↔ E.miss i t (see H z p).word c := by
  have eq : put f p z c (f i) = put f p z c (paste z f t) ↔
      c i = paste (see H z p).word c t := by
    rw [R.location, R.atSite, add_left_inj]
  constructor
  · intro h
    refine ⟨eq.mp h.1, ?_⟩
    intro j l edge same
    have same' : put f p z c (paste z f j) = put f p z c (paste z f l) := by
      rw [R.atSite, R.atSite, same]
    rcases h.2 (R.newEdge edge) same' with ⟨a,b⟩ | ⟨a,b⟩
    · obtain rfl := R.centre j a
      exact .inl ⟨rfl,name l (.inl edge) b⟩
    obtain rfl := R.centre l b
    exact .inr ⟨name j (.inr edge) a,rfl⟩
  intro h
  refine ⟨eq.mpr h.1, ?_⟩
  intro x y e same
  rcases (R.adj _ _).mp e with e | ⟨j,l,edge,rfl,rfl⟩
  · rw [R.stays e, R.stays e.symm] at same
    exact (ok e same).elim
  rw [R.atSite, R.atSite, add_left_inj] at same
  rcases h.2 edge same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨rfl,rfl⟩

end Real

end
end FourColor.Augment.Local.Port.Dual.Rolling
