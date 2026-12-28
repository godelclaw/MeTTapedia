import MettapediaFourColor.LocalPortBatchTogether

/-!
# An exact law for any prescribed sequence of directions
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

/-- Consecutive repetitions can be merged into a single round. -/
def Reduced : Ink → List Ink → Prop
  | d, [] => d ≠ 0
  | d, e :: ds => d ≠ 0 ∧ d ≠ e ∧ Reduced e ds

theorem Reduced.nonzero {ds : List Ink} (h : Reduced d ds) : d ≠ 0 := by
  cases ds with
  | nil => exact h
  | cons => exact h.1

def Run (G H : SimpleGraph W) : (W → Ink) → Ink → List Ink → Prop
  | p,d,[] => ∃ q, Round H p q d ∧ Vertex.Proper G q
  | p,d,e :: ds => ∃ q, Round H p q d ∧ Run G H q e ds

/-- At the last cut it is the full graph that must be bipartite on
each side. Earlier pairs of cuts only need to cover the exterior. -/
def WalkTo (G H : SimpleGraph W) : (W → F2) → ℕ → Prop
  | b,0 => Viable G b
  | b,n+1 => ∃ c, Together H b c ∧ WalkTo G H c n

variable {ds ts : List Ink} {n : ℕ}

theorem run_iff (sub : H ≤ G) (hp : Vertex.Proper H p) (schedule : Reduced d ds) :
    Run G H p d ds ↔ WalkTo G H (cut d p) ds.length := by
  induction ds generalizing p d with
  | nil => exact one_iff sub hp schedule.nonzero
  | cons e ds ih =>
    rw [Run,List.length_cons,WalkTo]
    obtain ⟨u,ne,h⟩ := schedule
    constructor
    · rintro ⟨q,g,c⟩
      exact ⟨_,(transfer hp u h.nonzero ne).mpr ⟨q,g,rfl⟩,(ih g.last h).mp c⟩
    rintro ⟨b,t,tail⟩
    obtain ⟨q,g,rfl⟩ := (transfer hp u h.nonzero ne).mp t
    exact ⟨q,g,(ih g.last h).mpr tail⟩

theorem Run.retime (sub : H ≤ G) (hp : Vertex.Proper H p) (s : Reduced d ds)
    (t : Reduced d ts) (eq : ds.length = ts.length) (h : Run G H p d ds) :
    Run G H p d ts := by
  rw [run_iff sub hp s] at h
  rwa [run_iff sub hp t,← eq]

theorem Run.finish [Finite W] (h : Run G H p d ds) :
    ∃ r, Vertex.Route H p r ∧ Vertex.Proper G r := by
  induction ds generalizing p d with
  | nil =>
    obtain ⟨q,l,r⟩ := h
    exact ⟨q,l.route,r⟩
  | cons e ds ih =>
    obtain ⟨q,l,t⟩ := h
    obtain ⟨r,k,u⟩ := ih t
    exact ⟨r,l.route.trans k,u⟩

theorem Round.merge (h : Round H p q d) (k : Round H q r d) : Round H p r d :=
  (round_iff h.nz).mpr ⟨h.start,k.last,fun i => (h.fixed i).trans (k.fixed i)⟩

theorem WalkTo.mono (sub : H ≤ G) (h : WalkTo G H b n) : Viable H b := by
  cases n with
  | zero =>
    obtain ⟨p,h,c⟩ := h
    exact ⟨p,fun _ _ g => h (sub g),c⟩
  | succ =>
    obtain ⟨_,e,_⟩ := h
    exact e.left

end Batch
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
