import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalAlgebra

/-!
# Observation histories with changing reference assignments
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
open Finset LocalDistribution
open scoped Classical

variable {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [AddCommGroup M]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → M}

noncomputable section

variable {F : Visible V} {p q : Data V A M}
variable {H : Visible V} {u v : (V → A) → M} {e : V → A}

abbrev End (V A M : Type*) := ((V → A) → M) → (V → A) → M

/-- A map is a section of restriction to F, simultaneously over
every other downward-closed family of future observations. -/
structure Section (F : Visible V) (P : End V A M) : Prop where
  lower : Lower F
  preserves : ∀ w, Realizes F (observe w) (P w)
  exact : ∀ H, Lower H → ∀ u v,
    Realizes H (observe (P u)) (P v) ↔ Realizes (H ⊓ F) (observe u) v

variable {P Q : End V A M}

theorem section_project (d : V → A) (hf : Lower F) :
    Section F (project d F : End V A M) := by
  refine ⟨hf,project_realizes hf d,?_⟩
  intro H hh u v
  rw [← same_iff hh d,meet,meet,same_iff (hh.meet hf)]

theorem Section.comp (hp : Section F P) (hq : Section H Q) :
    Section (F ⊓ H) (P ∘ Q) := by
  refine ⟨hp.lower.meet hq.lower,?_,?_⟩
  · intro w s hs a
    exact (hp.preserves (Q w) s hs.1 a).trans (hq.preserves w s hs.2 a)
  · intro J hj u v
    rw [Function.comp_apply,Function.comp_apply,hp.exact J hj,
      hq.exact _ (hj.meet hp.lower),inf_assoc]

theorem Section.eq_iff (hp : Section F P) : P u = P v ↔ Realizes F (observe u) v := by
  constructor
  · intro h s hs a
    rw [← hp.preserves v s hs a,← h,hp.preserves u s hs a]
  · intro h
    have hh := hp.exact ⊤ (fun _ _ _ _ => trivial) u v
    rw [top_inf_eq] at hh
    have hr := hh.mpr h
    funext a
    have hh := hr univ trivial a
    have he (f : (V → A) → M) : observe f univ a = f a := by
      unfold observe
      have eq : ∀ b, Agrees univ b a ↔ b = a := by
        intro b
        simp [Agrees,funext_iff]
      rw [sum_eq_single a]
      · intro b hb hne
        exact (hne ((eq b).mp (mem_filter.mp hb).2)).elim
      · exact fun hn => (hn (mem_filter.mpr ⟨mem_univ _,(eq a).mpr rfl⟩)).elim
    rw [he,he] at hh
    exact hh.symm

theorem Section.absorb (hp : Section F P) (hq : Section H Q) (h : F ≤ H) (w : (V → A) → M) :
    P (Q w) = P w := by
  symm
  exact hp.eq_iff.mpr (fun s hs => hq.preserves w s (h s hs))

theorem Section.idempotent (hp : Section F P) (w : (V → A) → M) :
    P (P w) = P w := hp.absorb hp le_rfl w

theorem Section.repeat (hp : Section F P) (hq : Section H Q) (w : (V → A) → M) :
    P (Q (P w)) = P (Q w) := (hp.comp hq).absorb hp inf_le_left w

theorem Section.commute_iff (hp : Section F P) (hq : Section H Q) :
    Function.Commute P Q ↔ ∀ w, P w = w → P (Q w) = Q w := by
  constructor
  · intro h w hw
    rw [h w,hw]
  · intro h w
    exact (hp.repeat hq w).symm.trans (h _ (hp.idempotent w))

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
