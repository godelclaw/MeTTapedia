import MettapediaFourColor.LocalPortHeightBudget

/-!
# An exact directed cut criterion for completion at prescribed signs
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Fence
open Dual.Moment.Phase.Region.Splice.Barrier
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : V → F2} {a : F2}
  {i j : V} {S R : Finset V}

theorem pin_iff : i ∈ pins G p a ↔ p i = a ∧ i ∉ loose G p := by simp [pins]

variable [DecidableEq V] [DecidableRel G.Adj]

def Wide (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → F2) :=
  ∀ a R, Wall G p a R → 2 * (pins G p a).card ≤ cost G R

theorem blocked (g : Geometry G) (h : Good G p) (bad : ¬ Budget G p 0) :
    ∃ a R, Wall G p a R ∧ cost G R + 3 ≤ 2 * (pins G p a).card := by
  obtain ⟨a,R,t,l⟩ := separator h bad
  have b := t.width g h
  exact ⟨a,R,t,by omega⟩

theorem wide_iff (g : Geometry G) (h : Good G p) : Wide G p ↔ Budget G p 0 := by
  constructor
  · intro l
    by_contra b
    obtain ⟨a,R,w,k⟩ := blocked g h b
    have := l a R w
    omega
  intro b a R t
  have n := b.2 _ t.free
  have l := t.available
  have u := t.width g h
  omega

theorem completion (g : Geometry G) (h : Good G p) :
    Wide G p ↔ ∃ M, State G M p ∧ Full G M := by
  rw [wide_iff g h]
  constructor
  · intro b
    obtain ⟨M,s,c⟩ := sufficient b
    refine ⟨M,s,⟨⟨s.sub,s.unique⟩,?_⟩⟩
    intro i
    by_contra! n
    exact c.not_gt (Finset.card_pos.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩⟩)
  rintro ⟨M,s,m⟩
  have r : rank M = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
    intro i f
    obtain ⟨j,e⟩ := m.hit i
    exact (Finset.mem_filter.mp f).2 j e
  exact r ▸ Augment.necessary s

theorem colour (g : Geometry G) (h : Good G p) (w : Wide G p) : TaitColorable G := by
  obtain ⟨M,s,m⟩ := (completion g h).mp w
  apply terminal g.triples s
  intro i f
  obtain ⟨j,e⟩ := m.hit i
  exact f j e

theorem six_or_nine (g : Geometry G) (h : Good G p)
    (internal : CubicDualInternallySixConnected G)
    (six : ∀ a, (pins G p a).card = 6) (bad : ¬ Wide G p) :
    ∃ a R, Wall G p a R ∧ (cost G R = 6 ∨ cost G R = 9) := by
  obtain ⟨a,R,t,b⟩ := blocked g h (mt (wide_iff g h).mpr bad)
  have z : pins G p a ⊆ R := by
    intro i v
    obtain ⟨k,l⟩ := pin_iff.mp v
    exact (t.fixed i l).mpr k
  have r : pins G p (a+1) ⊆ Rᶜ := by
    intro i v
    obtain ⟨k,l⟩ := pin_iff.mp v
    exact Finset.mem_compl.mpr fun y =>
      (show ∀ x : F2, x+1 ≠ x by decide +kernel) a (k.symm.trans ((t.fixed i l).mp y))
  have u := (six a).symm.trans_le (Finset.card_le_card z)
  have v := (six (a+1)).symm.trans_le (Finset.card_le_card r)
  have small := large g internal u v
  have w := t.width g h
  rw [six] at w b
  exact ⟨a,R,t,by omega⟩

end Fence

end
end FourColor.Augment.Local.Port.Height
