import MettapediaFourColor.LocalCollar
import MettapediaFourColor.LocalOrbit

/-!
# Reading a staggered layer on the original graph

All rungs are taken at once. The sockets keep their names and the
rails cross. The two caps can have quite different internal geometry.
-/
namespace FourColor.Augment.Local.Rails
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I V : Type} {G : SimpleGraph V} {f k : Sym2 V → Ink}
  {C D : Frame G I} {w u : Word I} {P Q : Equiv.Perm I}

structure Sheet (C D : Frame G I) (P : Equiv.Perm I) : Prop where
  separate : Function.Injective C.dst
  grows : ∀ i, D.side i ↔ C.side i ∨ ∃ t, C.dst t = i
  line : ∀ i, D.src i = C.dst i
  rung : ∀ i, G.Adj (C.dst (true,i)) (C.dst (false,P i))

theorem Sheet.inside (a : Sheet C D P) (t) : D.side (C.dst t) :=
  (a.grows _).mpr (.inr ⟨_,rfl⟩)

def thread (C : Frame G I) (P : Equiv.Perm I) (i : I) :=
  s(C.dst (true,i),C.dst (false,P i))

theorem Sheet.distinct (a : Sheet C D P) : Function.Injective (thread C P) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with e|e
  · exact (Prod.mk.inj (a.separate e.1)).2
  exact Bool.noConfusion (Prod.mk.inj (a.separate e.1)).1

def hem (D : Frame G I) (i : Port I) := s(D.src i,D.dst i)

theorem Sheet.off (a : Sheet C D P) (i t) : thread C P i ≠ hem D t := by
  intro h
  rcases Sym2.eq_iff.mp h with e|e
  · exact D.far t (e.2 ▸ a.inside _)
  exact D.far t (e.1 ▸ a.inside _)

theorem Sheet.extend (a : Sheet C D P) (f : Sym2 V → Ink) (u : Word I) (z : I → Dye) :
    ∃ k, (∀ i, C.side i → ∀ j, k s(i, j) = f s(i, j)) ∧ Shows D k u ∧
      ∀ i, k (thread C P i) = shade (z i) := by
  let k := Function.extend (hem D) (shade ∘ u) (Function.extend (thread C P) (shade ∘ z) f)
  refine ⟨k,?_,?_,?_⟩
  · intro i b j
    have d : ¬ ∃ t, hem D t = s(i,j) := by
      rintro ⟨t,e⟩
      rcases Sym2.eq_iff.mp e with h|h
      · exact C.far t ((a.line t) ▸ h.1.symm ▸ b)
      exact D.far t ((a.grows _).mpr (.inl (h.2.symm ▸ b)))
    have r : ¬ ∃ t, thread C P t = s(i,j) := by
      rintro ⟨t,e⟩
      rcases Sym2.eq_iff.mp e with h|h
      · exact C.far _ (h.1.symm ▸ b)
      exact C.far _ (h.2.symm ▸ b)
    exact (Function.extend_apply' _ _ _ d).trans (Function.extend_apply' _ _ _ r)
  · have inj : Function.Injective (hem D) := fun i j h => (D.inj i j).mp h
    intro i
    exact inj.extend_apply _ _ _
  intro i
  have n : ¬ ∃ t, hem D t = thread C P i := by
    rintro ⟨t,e⟩
    exact a.off i t e.symm
  exact (Function.extend_apply' _ _ _ n).trans (a.distinct.extend_apply _ _ _)

variable [Fintype V] [DecidableRel G.Adj]

theorem Sheet.advance (a : Sheet C D P) (g : Geometry G)
    (s : Supplies C w) (m : Layer P w u) : Supplies D u := by
  obtain ⟨f,h,r⟩ := s
  choose z hz using fun i => (junction ..).mp (m i)
  obtain ⟨k,b,d,p⟩ := a.extend f u z
  have arm {i j : Port I} {c : Dye} (e : G.Adj (C.dst i) (C.dst j))
      (col : k s(C.dst i,C.dst j) = shade c) (tri : triple (w i) (u i) c) :
      sound G k (C.dst i) := by
    have line := D.edge i
    rw [a.line] at line
    refine sound_three g (C.edge i).symm line e ?_ ?_ ?_ ?_ ?_ col tri
    · intro l
      exact D.far i ((a.grows _).mpr (.inl (l ▸ C.near i)))
    · intro l
      exact C.far j (l ▸ C.near i)
    · intro l
      exact D.far i (l.symm ▸ a.inside j)
    · rw [Sym2.eq_swap,b _ (C.near _),r]
    rw [← a.line,d]
  have at_port (i : Port I) : sound G k (C.dst i) := by
    rcases i with ⟨_|_,i⟩
    · obtain ⟨j,rfl⟩ := P.surjective i
      exact arm (a.rung j).symm (by rw [Sym2.eq_swap]; exact p j) (hz j).2
    exact arm (a.rung i) (p i) (hz i).1
  have good (i) (t : D.side i) : sound G k i := by
    rcases (a.grows i).mp t with y|⟨j,rfl⟩
    · exact h.preserve y b
    exact at_port j
  exact ⟨k,⟨fun i e => (good i e).1,fun i e => (good i e).2⟩,d⟩

end
end FourColor.Augment.Local.Rails
