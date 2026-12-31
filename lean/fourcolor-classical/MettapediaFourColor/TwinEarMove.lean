import MettapediaFourColor.TwinEarPivot

/-!
# Sliding a cycle across a single edge
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region RimWord RingCut
open SimpleGraphDartRotation
variable {W : Type} {H : SimpleGraph W} {A B L R : Set W} {z z' : Fin 6 → W} {x y : W} {ρ : Data H}

def replace (z : Fin 6 → W) (k : Fin 6) (x : W) (i : Fin 6) :=
  if i = k then x else z i

theorem at_pivot (z : Fin 6 → W) (k : Fin 6) (x : W) : replace z k x k = x :=
  ite_eq_left rfl

theorem beside {i k} (h : i ≠ k) : replace z k x i = z i := ite_eq_right h

variable {k : Fin 6} (s : Fence H A B z) (p : Pivot H A z k x)
include s p

theorem Pivot.separate (i) : z i ≠ x := fun h => (s.outside i).1 (h.symm ▸ p.inside)

theorem Pivot.move :
    Fence H (A \ {x}) (Insert.insert (z k) B) (replace z k x) := by
  have far := p.separate s
  have across : x ∉ B := Set.disjoint_left.mp s.apart p.inside
  refine ⟨?_,?_,?_,s.width,s.long,?_,?_,?_,?_⟩
  · intro i j e
    by_cases f : i = k
    · rw [f,at_pivot] at e
      by_cases g : j = k
      · exact f.trans g.symm
      rw [beside g] at e
      exact (far _ e.symm).elim
    rw [beside f] at e
    by_cases g : j = k
    · rw [g,at_pivot] at e
      exact (far _ e).elim
    rw [beside g] at e
    exact s.dist e
  · intro i
    have d : i + 1 ≠ i := (show ∀ j : Fin 6, j + 1 ≠ j by decide +kernel) i
    by_cases f : i = k
    · subst k
      rw [at_pivot,beside d]
      exact p.after.symm
    rw [beside f]
    by_cases g : i + 1 = k
    · rw [g,at_pivot,eq_sub_of_add_eq g]
      exact p.before
    rw [beside g]
    exact s.rim i
  · intro i j e
    by_cases f : i = k
    · subst k
      rw [at_pivot] at e
      have n : j ≠ i := fun d => e.ne (by rw [d,at_pivot])
      rw [beside n] at e
      exact ((p.rim j e.symm).resolve_left n).symm
    rw [beside f] at e
    by_cases g : j = k
    · subst k
      rw [at_pivot] at e
      exact (p.rim i e).resolve_left f
    rw [beside g] at e
    exact s.chord i j e
  · intro i
    by_cases h : i = k
    · rw [h,at_pivot]
      exact ⟨fun g => g.2 rfl,fun g => (g.resolve_right across).symm |> far k⟩
    rw [beside h]
    exact ⟨fun m => (s.outside i).1 m.1,
      fun m => h (s.dist (m.resolve_right (s.outside i).2))⟩
  · intro v a b
    by_cases h : v = x
    · exact ⟨k,(at_pivot _ _ _).trans h.symm⟩
    obtain ⟨i,rfl⟩ := s.all _ (fun m => a ⟨m,h⟩) (fun m => b (.inr m))
    exact ⟨i,beside (fun d => b (.inl (congrArg z d)))⟩
  · rw [Set.disjoint_left]
    intro v h m
    exact (s.outside k).1 ((m.resolve_right (Set.disjoint_left.mp s.apart h.1)) ▸ h.1)
  · rintro u v a (rfl|b) e
    · exact a.2 (p.unique a.1 e.symm)
    exact s.cut a.1 b e

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
