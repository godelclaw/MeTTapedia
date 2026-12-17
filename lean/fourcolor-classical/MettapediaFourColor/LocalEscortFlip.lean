import MettapediaFourColor.LocalEscortRim

/-!
# Reversing an interval, then restoring legality

The ends are on distinct wrong edges. Indeed current and target
signs have constant relative phase on a path, but the relative
phase changes across every wrong edge. The raw reversal can create
conflicts. Cooling is performed before the next legal state and
never increases either of the two error counts.
-/
namespace FourColor.Augment.Local.Escort
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G M N A B D H : SimpleGraph V} {p q : V → F2} {x y : V}

theorem phase (a : State G M p) (t : State G N q) {i j : V}
    (path : ((G \ N) \ (M \ N)).Reachable i j) :
    p i + q i = p j + q j := by
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl => rfl
  | @tail x y _ e h =>
    have ex := a.signs e.1.1 fun m => e.2 ⟨m,e.1.2⟩
    have ey := t.signs e.1.1 e.1.2
    exact h.trans ((show ∀ u v x y : F2, u ≠ x → v ≠ y → u+v = x+y by decide)
      _ _ _ _ ex ey)

theorem cuts (a : State G M p) (t : State G N q) (must : M \ N ≤ req G p)
    (c : ((G \ N) \ (M \ N)).ConnectedComponent) :
    ∀ i j, (M \ N).Adj i j → i ∈ c.supp → j ∉ c.supp := by
  intro i j e r s
  have h := phase a t (c.reachable_of_mem_supp r s)
  rw [(must e).2] at h
  exact t.signs (a.sub e.1) e.2 (add_left_cancel h)

def flip (c : H.ConnectedComponent) (p : V → F2) (i : V) : F2 :=
  if i ∈ c.supp then p i + 1 else p i

variable [Fintype V] {c : ((G \ N) \ (M \ N)).ConnectedComponent}

theorem reverse_wrong (a : State G M p) (t : State G N q) (must : M \ N ≤ req G p) :
    Exceptions N ((M \ N).edgeFinset \ rim c (M \ N)) G (flip c p) := by
  intro i j e
  refine or_iff_not_imp_left.mpr fun n => ?_
  have h : (M \ N).Adj i j := by
    by_contra no
    have eq := c.mem_supp_congr_adj (show ((G \ N) \ (M \ N)).Adj i j from ⟨⟨e.1,n⟩,no⟩)
    have eg := e.2
    simp only [flip,eq] at eg
    split at eg
    · exact no ⟨forced a ⟨e.1,add_right_cancel eg⟩,n⟩
    exact no ⟨forced a ⟨e.1,eg⟩,n⟩
  have eq := e.2
  simp only [flip,(must h).2] at eq
  refine Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr h,fun k => ?_⟩
  have u := cuts a t must c
  rcases (rim_mem.mp k).2 with x | y
  · rw [ite_eq_left x,ite_eq_right (u _ _ h x)] at eq
    exact (show ∀ i : F2, i+1 ≠ i by decide) _ eq
  rw [ite_eq_right (u _ _ h.symm y),ite_eq_left y] at eq
  exact (show ∀ i : F2, i+1 ≠ i by decide) _ eq.symm

theorem reverse_old (a : State G M p) :
    Exceptions M (rim c (N \ M)) G (flip c p) := by
  intro i j e
  refine or_iff_not_imp_left.mpr fun n => rim_mem.mpr ?_
  have apart := a.signs e.1 n
  have diff : ¬ (i ∈ c.supp ↔ j ∈ c.supp) := by
    intro r
    have eq := e.2
    simp only [flip,r] at eq
    split at eq
    · exact apart (add_right_cancel eq)
    exact apart eq
  refine ⟨⟨?_,n⟩,by tauto⟩
  by_contra k
  exact diff (c.mem_supp_congr_adj
    (show ((G \ N) \ (M \ N)).Adj i j from ⟨⟨e.1,k⟩,fun h => n h.1⟩))

end
end FourColor.Augment.Local.Escort
