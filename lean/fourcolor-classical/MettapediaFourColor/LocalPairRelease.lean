import MettapediaFourColor.LocalPairComplement

/-!
# Paying for shared edges in a one-pair repair

Select a perfect matching B, allowing edges of the old matching M.
Every such overlap must be released. Its two endpoints become additional
demands. On the graph left after removing B, a second perfect matching
exists within the prescribed edit region exactly when each component of
the editable edges has even demand. Both the releases and the subsequent
edits count against the same region.
-/
namespace FourColor.Augment.Local.Route
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G M B A K : SimpleGraph V} {p : V → F2} {x y : V}

def releasedEnds (M B : SimpleGraph V) (i : V) : F2 :=
  if ∃ j, M.Adj i j ∧ B.Adj i j then 1 else 0

theorem need_release (s : State G M p) :
    need (M \ B) = need M + releasedEnds M B := by
  funext i
  simp only [Pi.add_apply, need, releasedEnds]
  by_cases h : ∃ j, M.Adj i j
  · obtain ⟨j,e⟩ := h
    have old : ∃ k, M.Adj i k := ⟨j,e⟩
    by_cases b : B.Adj i j
    · have off : ¬∃ k, (M \ B).Adj i k := by
        rintro ⟨k,a,n⟩
        exact n (s.unique e a ▸ b)
      rw [ite_eq_right off,ite_eq_left old,
        ite_eq_left (show ∃ k, M.Adj i k ∧ B.Adj i k from ⟨j,e,b⟩),zero_add]
    have off : ¬∃ k, M.Adj i k ∧ B.Adj i k := by
      rintro ⟨k,a,f⟩
      exact b (s.unique a e ▸ f)
    rw [ite_eq_left (show ∃ k, (M \ B).Adj i k from ⟨j,e,b⟩),
      ite_eq_left old,ite_eq_right off,zero_add]
  have no : ∀ j, ¬M.Adj i j := not_exists.mp h
  simp [no,sdiff_adj]

theorem fixes_release (k : Full (G \ B) K) :
    fixes A M K ↔ M ⊓ B ≤ A ∧ fixes (A \ B) (M \ B) K := by
  constructor
  · intro f
    refine ⟨fun i j e => Classical.byContradiction fun n =>
      (k.sub ((f n).mpr e.1)).2 e.2,?_⟩
    intro i j n
    exact ⟨fun e => ⟨(f (fun a => n ⟨a,(k.sub e).2⟩)).mp e,(k.sub e).2⟩,
      fun e => (f (fun a => n ⟨a,e.2⟩)).mpr e.1⟩
  rintro ⟨paid,f⟩ i j n
  have t := f (i := i) (j := j) (fun e => n e.1)
  exact ⟨fun e => (t.mp e).1,fun e => t.mpr ⟨e,fun b => n (paid ⟨e,b⟩)⟩⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem release_iff (g : Geometry G) (s : State G M p) (b : Full G B) (sub : A ≤ G) :
    (∃ K, Full (G \ B) K ∧ fixes A M K) ↔
      M ⊓ B ≤ A ∧ evenOn (A \ B) (need M + releasedEnds M B) := by
  have m : PairingChange (G \ B) (M \ B) :=
    ⟨fun _ _ e => ⟨s.sub e.1,e.2⟩,fun _ _ _ a c => s.unique a.1 c.1⟩
  have r : A \ B ≤ G \ B := fun _ _ e => ⟨sub e.1,e.2⟩
  rw [← need_release s, ← repair_iff
    (fun i => (degree_instance_independent i _ _).trans (b.two g i)) m r]
  constructor
  · rintro ⟨K,k,f⟩
    obtain ⟨pay,fix⟩ := (fixes_release k).mp f
    exact ⟨pay,K,k,fix⟩
  rintro ⟨pay,K,k,fix⟩
  exact ⟨K,k,(fixes_release k).mpr ⟨pay,fix⟩⟩

theorem finish_release (g : Geometry G) (s : State G M p) (b : Full G B)
    (sub : A ≤ G) (paid : M ⊓ B ≤ A)
    (ok : evenOn (A \ B) (need M + releasedEnds M B)) :
    ∃ K q, Full (G \ B) K ∧ fixes A M K ∧ State G B q ∧ ∀ i, ¬Free B i := by
  obtain ⟨K,k,f⟩ := (release_iff g s b sub).mpr ⟨paid,ok⟩
  have v : Full G K := ⟨⟨k.sub.trans sdiff_le,k.unique⟩,k.hit⟩
  obtain ⟨q,h⟩ := state_of_disjoint g b v fun _ _ e z => (k.sub z).2 e
  exact ⟨K,q,k,f,h⟩

end
end FourColor.Augment.Local.Route
