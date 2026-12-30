import MettapediaFourColor.LocalPortSpinClosed

/-!
# Even an arbitrary final switch needs preparation
-/
namespace FourColor.Augment.Local.Port.Vertex.Spin
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Cube Loom

variable {V : Type} {H : SimpleGraph V} {p q r u : V → Ink} {B : V → Prop} {x y : V}

/-- For each old boundary colour, either its site keeps the colour,
one of the two known moves occurs, or a joined site takes it over. -/
theorem Guard.last (h : Guard H B p q r) (a : Vertex.Step H p q) (b : Vertex.Step H p r)
    (fp : Full B p) (fq : Full B q) (fr : Full B r) (s : Vertex.Step H p u) : Full B u := by
  intro c
  obtain ⟨i,bi,rfl⟩ := fp c
  by_cases ne : p i = u i
  · exact ⟨i,bi,ne.symm⟩
  rcases h i (u i) bi ne with l|l|⟨j,bj,d,k⟩
  · rw [same s a ne l.symm]
    exact fq _
  · rw [same s b ne l.symm]
    exact fr _
  · refine ⟨j,bj,?_⟩
    have m := reroot s ne
    rw [← d] at m k
    rw [m,Vertex.flip,ite_eq_left k]
    exact (show ∀ x y : Ink, y + (x+y) = x by decide +kernel) _ _

section
variable {n : ℕ} {K : SimpleGraph (Point n)} {t u : Point n → Ink}

theorem Zone.last (h : Bounds K) (z : Zone before t) (e : Vertex.Step K t u) : Full Rim u := by
  induction z generalizing K u with
  | row i =>
    have a := (circuit h i).1
    have b := (circuit h i).2.1
    exact (guarded h i).last a.1 b.1 (complete i)
      ((inside h i a).full complete) ((inside h i b).full complete) e
  | @left p _ ih =>
    have k := pulled (spin n).symm e
    rw [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] at k
    have d := full_pull _ spin_rim (ih h.backwards k)
    simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using d
  | @right p _ ih =>
    have k := pulled (spin n) e
    rw [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] at k
    have d := full_pull _ unspin_rim (ih h.forwards k)
    simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using d

theorem last_blocked (h : Bounds K)
    (l : ReflTransGen (Solitary K Rim) (before 0) t) (e : Vertex.Step K t u) :
    Full Rim u := by
  apply Zone.last h _ e
  clear e
  induction l with
  | refl => exact .row _
  | tail _ w ih => exact Zone.stay h ih (fun b i => inside b i) w

end

end
end FourColor.Augment.Local.Port.Vertex.Spin
