import MettapediaFourColor.LocalPortShoreSites

/-!
# One surplus mark locates the defect in every sealed piece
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
theorem two (g : Geometry G) (b : Full G B) (S : Finset V) :
    incident (G \ B) S = 2 * S.card := by
  rw [incident,mul_comm,← smul_eq_mul,← Finset.sum_const]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [card_neighborFinset_eq_degree]
  exact (degree_instance_independent i _ _).trans (b.two g i)

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem keeps (s : State G M p) (b : Full (G \ M) B) : M ≤ G \ B :=
  fun _ _ e => ⟨s.sub e,fun v => (b.sub v).2 e⟩

omit [DecidableRel G.Adj] [DecidableEq V] in
theorem holds (w : Wall G p a R) : touches G p a R = (pins G p a).card := by
  unfold touches
  apply congrArg Finset.card
  ext i
  simp only [plus,Finset.mem_filter,pin_iff,avail]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨(w.fixed _ (fun k => h.2 (avail.mp k))).mpr h.1,h.1⟩,h.2⟩⟩

theorem Tight.piece (t : Tight G p a R) (g : Geometry G) (s : State G M p)
    (r : rank M = 2) (b : Full (G \ M) B) (u : Sealed (G \ B) R S) :
    touches G p a S = ports (G \ B) S + 2 * (S.filter (Free M)).card := by
  have v := restrict u (keeps s b)
  have no : ports M S = 0 := (no_ports _ _).mpr fun _ _ e i =>
    v.2 e i ((t.closed g s r e).mp (v.1 i))
  have neg : (minus p a S).filter (Free M) = S.filter (Free M) := by
    ext i
    simp only [minus,Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,t.sign g s r h.2 (v.1 h.1)⟩,h.2⟩⟩
  have pos : ((plus p a S).filter (Free M)).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i h
    obtain ⟨z,f⟩ := Finset.mem_filter.mp h
    obtain ⟨iS,k⟩ := Finset.mem_filter.mp z
    exact t.sign g s r f (v.1 iS) k
  have m := matching_count t.1 v s
  rw [no,neg,pos] at m
  have k : G \ B ≤ G := sdiff_le
  have l := count t.1 u k (good s)
  rw [two g (lift_full b),two g (lift_full b),
    compulsory k ((forced s).trans (keeps s b))] at l
  rw [compulsory le_rfl (good s).sub]
  omega

theorem Tight.remaining (t : Tight G p a R) (g : Geometry G) (s : State G M p)
    (r : rank M = 2) (b : Full (G \ M) B) :
    ports (G \ B) R + 2 = size (req G p) := by
  have k := count t.1 (whole (G \ B) R) (show G \ B ≤ G from sdiff_le) (good s)
  have z : touches (G \ B) p a R = touches G p a R := by
    rw [compulsory sdiff_le ((forced s).trans (keeps s b)),compulsory le_rfl (good s).sub]
  rw [two g (lift_full b),two g (lift_full b),z,holds t.1,pin_total g s r] at k
  have := t.surplus g s r
  omega

theorem Tight.four (t : Tight G p a R) (g : Geometry G) (s : State G M p)
    (r : rank M = 2) (b : Full (G \ M) B) (six : size (req G p) = 6) :
    cost G R = 9 ∧ ports B R = 5 ∧ ports (G \ B) R = 4 := by
  have := t.2
  have := t.disjoint_count g s r b
  have := t.remaining g s r b
  omega

end Shore

end
end FourColor.Augment.Local.Port.Height
