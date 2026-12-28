import MettapediaFourColor.LocalPortBatchPath

/-!
# Transport both prescribed endpoints, including all colour names
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)

namespace Batch
variable {W : Type} {G H : SimpleGraph W} {p q r : W → Ink} {d e : Ink} {b : W → F2}

variable {c : W → F2}

/-- A change of observed direction is free at the level of cut
reachability, since two different readings cover every edge. -/
theorem read_path [Finite W] (h : Path H b c) (hp : Vertex.Proper H p)
    (u : d ≠ 0) (old : cut d p = b) (v : e ≠ 0) :
    ∃ r, Vertex.Route H p r ∧ Vertex.Proper H r ∧ cut e r = c := by
  induction h using Relation.ReflTransGen.head_induction_on generalizing p d with
  | refl =>
    obtain ⟨r,g,m⟩ := (lift_bit v).mp (show Viable H c from old ▸ cut_viable hp u)
    by_cases ne : d = e
    · subst d
      have l : Round H p r e :=
        (round_iff v).mpr ⟨hp,g,fun i => (congrFun old i).trans (m i).symm⟩
      exact ⟨r,l.route,g,funext m⟩
    obtain ⟨f,n,fd,fe⟩ :=
      (show ∀ d e : Ink, ∃ f : Ink, f ≠ 0 ∧ d ≠ f ∧ f ≠ e
        by decide +kernel) d e
    have t : Together H c (cut f r) := by
      rw [← show cut e r = c from funext m]
      exact (transfer g v n fe.symm).mpr ⟨r,⟨v,g,g,fun _ => Or.inl rfl⟩,rfl⟩
    rw [← old] at t
    obtain ⟨w,s,k⟩ := (transfer hp u n fd).mp t
    have l : Round H w r f := (round_iff n).mpr ⟨s.last,g,fun i => congrFun k i⟩
    exact ⟨r,s.route.trans l.route,g,funext m⟩
  | head first _ ih =>
    obtain ⟨f,n,ne⟩ := (show ∀ d : Ink, ∃ f : Ink, f ≠ 0 ∧ d ≠ f by decide +kernel) d
    rw [← old] at first
    obtain ⟨q,h,k⟩ := (transfer hp u n ne).mp first
    obtain ⟨r,t,g,m⟩ := ih h.last n k
    exact ⟨r,h.route.trans t,g,m⟩

theorem same_class [Finite W] (hp : Vertex.Proper H p) (hq : Vertex.Proper H q)
    (u : d ≠ 0) (v : e ≠ 0) :
    Vertex.Route H p q ↔ Path H (cut d p) (cut e q) := by
  refine ⟨of_route hp u v,fun h => ?_⟩
  obtain ⟨r,t,g,m⟩ := read_path h hp u rfl v
  have last : Round H r q e := (round_iff v).mpr ⟨g,hq,fun i => congrFun m i⟩
  exact t.trans last.route

end Batch
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
