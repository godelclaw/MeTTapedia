import MettapediaFourColor.LocalPortRibbonFan

/-!
# An unfrozen neighbour permits a repair in two switches
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Ribbon
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore Blink
variable {W : Type} {G : SimpleGraph W} {x y i j u v r s t : W} {p q l : W → Ink}
  {a b c d k : Ink} {z : Fin 5 → W} {n : ℕ}


open Port.Dual.Moment

def CompleteRim (G : SimpleGraph W) (x : W) (p : W → Ink) :=
  ∀ i, G.Adj x i → ∀ k, k ≠ p i → ∃ t, (holeAt G x).Adj i t ∧ p t = k

theorem shift (h : Disk G x z) (j : Fin 5) : Disk G x (start z j) := by
  refine ⟨h.toRing.start j,?_,cuts_start h.cuts j⟩
  intro i l hi
  rcases h.cycle (j+i) (j+l) hi with g|g
  · rw [add_assoc] at g
    exact .inl (add_left_cancel g)
  rw [add_assoc] at g
  exact .inr (add_left_cancel g)

theorem required [G.LocallyFinite] [Finite W] {R : Data G}
    (geo : WheelGeometricDomain.Data R) (h : Disk G x z)
    (ok : Vertex.Proper (holeAt G x) p)
    (no : ¬ Finish G x 2 p) : CompleteRim G x p := by
  intro i e t diff
  have present : ¬ avoid G x p t := fun v => no (.ready v)
  unfold avoid at present
  push Not at present
  obtain ⟨v,f,rfl⟩ := present
  obtain ⟨j,rfl⟩ := h.full _ f
  let w := start z j
  have hj : Disk G x w := shift h j
  have eq : w 0 = z j := by simp [w,start]
  rw [← eq] at diff ⊢
  obtain ⟨l,rfl⟩ := hj.full _ e
  by_contra miss
  have excl (a : Fin 5) (m : p (w a) = p (w 0)) :
      a = l + 2 ∨ l = a + 2 := by
    have ne : a ≠ l := fun e => diff (m.symm.trans (congrArg (p ∘ w) e))
    have noEdge : ¬ G.Adj (w l) (w a) := fun r =>
      miss ⟨_,⟨(hj.center _).ne.symm,(hj.center _).ne.symm,r⟩,m⟩
    have notNext : a ≠ l+1 := by rintro rfl; exact noEdge (hj.rim _)
    have notPrev : l ≠ a+1 := by rintro rfl; exact noEdge (hj.rim _).symm
    exact (show ∀ i j : Fin 5, i ≠ j → i ≠ j+1 → j ≠ i+1 → i = j+2 ∨ j = i+2 by
      decide) _ _ ne notNext notPrev
  have cen := (show ∀ i : Fin 5, 0 = i+2 ∨ i = 0+2 → i = 2 ∨ i = 3 by decide) l (excl 0 rfl)
  have one (a : Fin 5) (g : p (w a) = p (w 0)) : a = 0 := by
    have o := (show ∀ i a : Fin 5, i = 2 ∨ i = 3 → a = i+2 ∨ i = a+2 →
      a = 0 ∨ a = 1 ∨ a = 4 by decide) _ _ cen (excl a g)
    have ed (k) : p (w k) ≠ p (w (k+1)) :=
      ok ⟨(hj.center _).ne.symm,(hj.center _).ne.symm,hj.rim k⟩
    rcases o with o|rfl|rfl
    · exact o
    · exact (ed 0 g.symm).elim
    exact (ed 4 g).elim
  exact miss (need geo hj.toRing one (fun r => no (finish hj ok one r)) _ cen)

theorem recolour [G.LocallyFinite] [Finite W] {R : Data G}
    (geo : WheelGeometricDomain.Data R) (h : Disk G x z)
    (ok : Vertex.Proper (holeAt G x) p) (e : G.Adj x i)
    (diff : k ≠ p i) (free : ∀ t, (holeAt G x).Adj i t → p t ≠ k) : Finish G x 2 p := by
  by_contra no
  obtain ⟨_,a,b⟩ := required geo h ok no i e k diff
  exact free _ a b

end
end FourColor.Augment.Local.Port.Vertex.Tally.Ribbon
