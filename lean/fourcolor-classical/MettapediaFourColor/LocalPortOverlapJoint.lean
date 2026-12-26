import MettapediaFourColor.LocalPortOverlapCut

/-!
# An overlapping cover of the exterior by two bipartite graphs

Label the two leaves on each side with its bit. Include both
roots in each induced subgraph. Every vertex must be in at least
one piece. The two high bits need no agreement on the overlap,
because we use a different palette on each side. The two requested
equalities concern disjoint palettes.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Overlap
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}

open Bend
variable {x y k w s t : W} {a : Bool}


/-- The first piece consists of the zeros of b and the second of
the ones of c. Each includes both roots. The remaining vertices
may belong to both. -/
structure Cover (H : SimpleGraph W) (z : Fin 6 → W) (b c : W → F2) : Prop where
  first : Viable H b
  second : Viable H c
  even : b ∘ z = profile false
  odd : c ∘ z = profile true
  total : ∀ i, b i = 0 ∨ c i = 1

theorem restore (disk : PlanarCuts H z) (u : Cover H z b c) :
    ∃ p, Vertex.Proper H p ∧ Fill (p ∘ z) := by
  by_contra! no
  obtain ⟨p,h,f⟩ := match_leaf disk no u.first u.even
  obtain ⟨q,k,g⟩ := match_leaf disk no u.second u.odd
  let d (i : W) : F2 := if i = z 3 then 1 else b i
  have off : z 0 ≠ z 3 := by
    intro eq
    have eq1 : p (z 0) = p (z 2) := f
    exact h.1 (disk.rim 2) (eq1.symm.trans (congrArg p eq))
  have leaf : z 2 ≠ z 3 := (disk.rim 2).ne
  have last : z 4 ≠ z 3 := (disk.rim 3).ne.symm
  have one (i) (t : b i = 1) : d i = 1 := by unfold d; split <;> simp [t]
  have alt : Alternates z d := by
    refine ⟨?_,one _ (congrFun u.even 1),?_,?_,?_,one _ (congrFun u.even 5)⟩
    · exact (ite_eq_right off).trans (congrFun u.even 0)
    · exact (ite_eq_right leaf).trans (congrFun u.even 2)
    · exact ite_eq_left rfl
    exact (ite_eq_right last).trans (congrFun u.even 4)
  let r (i : W) := if d i = 0 then p i else q i
  have tag (i) : bit (ink 2) (r i) = d i := by
    unfold r d
    by_cases e : i = z 3
    · subst i
      simpa only [ite_true,one_ne_zero,ite_false,k.2] using
        (show c (z 3) = 1 from congrFun u.odd 3)
    rw [ite_eq_right e]
    split
    · exact h.2 _
    next nz =>
      rw [k.2,(u.total i).resolve_left nz]
      exact ((show ∀ x : F2, x ≠ 0 → x = 1 by decide +kernel) _ nz).symm
  have l : Lift H d r := by
    refine ⟨fun i j e eq => ?_,tag⟩
    have same := (tag i).symm.trans ((congrArg _ eq).trans (tag j))
    unfold r at eq
    rw [same] at eq
    split at eq
    · exact h.1 e eq
    exact k.1 e eq
  apply no r l.1
  apply (fill_iff alt l).mpr
  left
  constructor
  · simpa only [r,alt.a,alt.c,ite_true] using (show p (z 0) = p (z 2) from f)
  simpa only [r,alt.d,alt.f,one_ne_zero,ite_false] using (show q (z 3) = q (z 5) from g)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Overlap
