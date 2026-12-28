import MettapediaFourColor.LocalPortBatchSchedule

/-!
# Whole Kempe classes as connected components of a graph of cuts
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

abbrev Path (H : SimpleGraph W) := Relation.ReflTransGen (Together H)

theorem same_field (hp : Vertex.Proper H p) (u : d ≠ 0) (v : e ≠ 0) :
    Path H (cut d p) (cut e p) := by
  by_cases ne : d = e
  · rw [ne]
  exact .single ((transfer hp u v ne).mpr ⟨p,⟨u,hp,hp,fun _ => Or.inl rfl⟩,rfl⟩)

/-- The first and last coordinate are free choices for unrestricted reachability. -/
theorem of_route (hp : Vertex.Proper H p) (u : d ≠ 0) (v : e ≠ 0)
    (r : Vertex.Route H p q) : Path H (cut d p) (cut e q) := by
  induction r generalizing e with
  | refl => exact same_field hp u v
  | @tail x y t step ih =>
    obtain ⟨a,nz,i,rfl⟩ := step
    have round := Round.single (x := i) (Vertex.route_proper hp t) nz
    have k := ih nz
    rw [show cut a x = cut a (Vertex.flip H x a i) from funext round.fixed] at k
    exact k.trans (same_field round.last nz v)

theorem path_to_walk {c : W → F2} (h : Path H b c) (ok : Viable G c) :
    ∃ n, WalkTo G H b n := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0,ok⟩
  | head e _ ih =>
    obtain ⟨n,k⟩ := ih
    exact ⟨n+1,_,e,k⟩

theorem alternating (u : d ≠ 0) (v : e ≠ 0) (ne : d ≠ e) (n : ℕ) :
    ∃ ds, Reduced d ds ∧ List.length ds = n ∧ ∀ t ∈ ds, t = d ∨ t = e := by
  induction n generalizing d e with
  | zero => exact ⟨[],u,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨ds,h,k,all⟩ := ih v u ne.symm
    exact ⟨e :: ds,⟨u,ne,h⟩,by simp [k],fun t ht =>
      (List.mem_cons.mp ht).elim Or.inr fun r => (all t r).symm⟩

theorem from_path [Finite W] (sub : H ≤ G) (hp : Vertex.Proper H p) (u : d ≠ 0)
    (h : Path H (cut d p) b) (ok : Viable G b) :
    ∃ r, Vertex.Route H p r ∧ Vertex.Proper G r := by
  obtain ⟨n,w⟩ := path_to_walk h ok
  obtain ⟨e,v,ne⟩ := (show ∀ d : Ink, ∃ e : Ink, e ≠ 0 ∧ d ≠ e by decide +kernel) d
  obtain ⟨ds,s,rfl,_⟩ := alternating u v ne n
  exact ((run_iff sub hp s).mpr w).finish

theorem route_iff [Finite W] (sub : H ≤ G) (hp : Vertex.Proper H p) (u : d ≠ 0) :
    (∃ r, Vertex.Route H p r ∧ Vertex.Proper G r) ↔
      ∃ b, Path H (cut d p) b ∧ Viable G b := by
  constructor
  · rintro ⟨r,k,h⟩
    exact ⟨_,of_route hp u u k,cut_viable h u⟩
  rintro ⟨_,k,h⟩
  exact from_path sub hp u k h

end Batch
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
