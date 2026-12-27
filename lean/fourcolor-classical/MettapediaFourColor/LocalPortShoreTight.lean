import MettapediaFourColor.LocalPortShoreBalance

/-!
# At deficiency two every narrowest shore separates the two defects
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Shore
open Fence Dual.Moment.Phase.Region.Splice.Barrier
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G M B H : SimpleGraph V} [DecidableRel G.Adj]
  {p : V → F2} {a : F2} {R S D : Finset V} {x y : V}

omit [DecidableEq V] in
theorem pin_total (g : Geometry G) (s : State G M p) (r : rank M = 2) (a : F2) :
    (pins G p a).card = size (req G p) := by
  have v := (two_sides g s r a).2
  have t := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => p i = a
  rw [Finset.card_univ] at t
  have b := balance g (base (good s)) a
  have l := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (Free (req G p)))
    fun i => p i = a
  have k := Local.count (good s)
  unfold rank at k
  have c := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun i => p i = a)
    (Free (req G p))
  have eq : ((Finset.univ.filter fun i => p i = a).filter (Free (req G p))) =
      ((Finset.univ.filter (Free (req G p))).filter fun i => p i = a) := by
    ext; simp [and_comm]
  have z : ((Finset.univ.filter fun i => p i = a).filter fun i => ¬Free (req G p) i) =
      pins G p a := by
    ext; simp [pin_iff,avail]
  rw [eq,z] at c
  simp only [ne_eq] at b
  omega

def Tight (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → F2) (a : F2) (R : Finset V) :=
  Wall G p a R ∧ cost G R + 3 = 2 * size (req G p)

theorem identity (g : Geometry G) (s : State G M p) (r : rank M = 2)
    (w : Wall G p a R) :
    cost G R + 3 * ((minus p a R).filter (Free M)).card =
    2 * size (req G p) + 3 * ports M R + 3 * ((plus p a R).filter (Free M)).card := by
  have t := w.width g (good s)
  have l := matching_count w (whole _ _) s
  have b : ((plus p a R).filter fun i => i ∉ loose G p) = pins G p a := by
    ext i
    simp only [plus,Finset.mem_filter,pin_iff]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨(w.fixed _ h.2).mpr h.1,h.1⟩,h.2⟩⟩
  rw [b] at l
  have z := pin_total g s r a
  omega

omit [DecidableEq V] in
theorem free_cap (g : Geometry G) (s : State G M p) (r : rank M = 2)
    (a : F2) (R : Finset V) : ((minus p a R).filter (Free M)).card ≤ 1 := by
  refine le_trans (Finset.card_le_card ?_) (two_sides g s r (a+1)).1.le
  intro i h
  obtain ⟨v,f⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,f⟩,
    (show ∀ x y : F2, x ≠ y → x = y+1 by decide +kernel) _ _ (Finset.mem_filter.mp v).2⟩

theorem lower (g : Geometry G) (s : State G M p) (r : rank M = 2)
    (w : Wall G p a R) : 2 * size (req G p) ≤ cost G R + 3 := by
  have := identity g s r w
  have := free_cap g s r a R
  omega

theorem find (g : Geometry G) (h : Good G p) (two : deficit G p = 2) :
    ∃ a R, Tight G p a R := by
  have b : ¬Budget G p 0 := by
    intro ok
    obtain ⟨M,s,u⟩ := sufficient ok
    have := minimum s
    omega
  obtain ⟨a,R,w,k⟩ := blocked g h b
  have s := best_legal h
  rw [pin_total g s two] at k
  exact ⟨a,R,w,k.antisymm (lower g s two w)⟩

theorem Tight.forced_split (t : Tight G p a R) (g : Geometry G) (s : State G M p)
    (r : rank M = 2) :
    ports M R = 0 ∧ ((minus p a R).filter (Free M)).card = 1 ∧
      ((plus p a R).filter (Free M)).card = 0 := by
  have := identity g s r t.1
  have := free_cap g s r a R
  have := t.2
  omega

end Shore

end
end FourColor.Augment.Local.Port.Height
