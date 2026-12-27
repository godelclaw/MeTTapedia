import MettapediaFourColor.LocalPortSpreadZone

/-!
# An edge must leave every layer of a single covered end
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Spread
open Fence FourColor.Augment.Local.Port.Dual
open Dual.Moment.Chamber.LowFaces Dual.Moment.Chamber.SideBit
open SimpleGraphDartRotation GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G M : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry G)
  {p q : V → F2} {m d e : G.Dart} {n i j : ℕ} {u v : Face D}
  {A : Face D → Prop}

theorem zone.mono (h : zone D A d i u) (k : i ≤ j) : zone D A d j u :=
  ⟨h.1,h.2.1,h.2.2.trans k⟩

include sphere

theorem crossing (far : Apart D p n) (mir : Junction.Mirrors D A M)
    (a : d ∈ marked G (req G p)) (q : V → F2) (l : i ≤ radius M n d) :
    ∃ t ∈ marked G (req G q), zone D A d i (left D t) ∧ ¬zone D A d i (left D t.symm) := by
  apply leaves q (centre D A d i) _ a
  intro t b
  exact ⟨fun h => exclusive sphere far mir b a (Nat.zero_le _) l (centre D A t 0) h,
    fun eq => eq.symm ▸ centre D A d i⟩

theorem next (s : State G M q) (mir : Junction.Mirrors D A M)
    (b : e ∈ marked G (req G q)) (h : zone D A d i (left D e)) :
    zone D A d (i+1) (left D e.symm) := by
  have t := Dual.Moment.Chamber.SideBit.link sphere e
  have c := t.reachable.dist_triangle_right (left D d)
  rw [dist_eq_one_iff_adj.mpr t] at c
  have a : M.Adj e.fst e.snd := forced s ⟨e.adj,(ticks _).mp b⟩
  exact ⟨h.1.trans ((mir e).mpr a),h.2.1.trans t.reachable,c.trans
    (Nat.add_le_add_right h.2.2 _)⟩

def bunch (D : Data G) (q : V → F2) (A : Face D → Prop) (d : G.Dart) (i : ℕ) :=
  (marked G (req G q)).filter fun e => zone D A d i (left D e)

theorem load (far : Apart D p n) (mir : Junction.Mirrors D A M)
    (a : d ∈ marked G (req G p)) (s : State G M q) (l : i ≤ radius M n d) :
    2*i+1 ≤ (bunch D q A d i).card := by
  induction i with
  | zero =>
    obtain ⟨t,b,h,_⟩ := crossing sphere far mir a q l
    exact Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨b,h⟩⟩
  | succ i ih =>
    have k : i ≤ radius M n d := le_trans (Nat.le_succ _) l
    obtain ⟨r,b,u,v⟩ := crossing sphere far mir a q k
    obtain ⟨t,c,w,z⟩ := crossing sphere far mir a q l
    have rb : r.symm ∈ marked G (req G q) := (ticks _).mpr ((ticks r).mp b).symm
    have rw : zone D A d (i+1) (left D r.symm) := next sphere s mir b u
    have tn : ¬zone D A d i (left D t) := fun h => z (next sphere s mir c h)
    have ne : t ≠ r.symm := by
      intro eq
      apply z
      rw [eq,Dart.symm_symm]
      exact u.mono (Nat.le_succ _)
    have sub : insert t (insert r.symm (bunch D q A d i)) ⊆ bunch D q A d (i+1) := by
      intro e e₀
      rcases Finset.mem_insert.mp e₀ with rfl|e₀
      · exact Finset.mem_filter.mpr ⟨c,w⟩
      rcases Finset.mem_insert.mp e₀ with rfl|e₀
      · exact Finset.mem_filter.mpr ⟨rb,rw⟩
      obtain ⟨old,h⟩ := Finset.mem_filter.mp e₀
      exact Finset.mem_filter.mpr ⟨old,h.mono (Nat.le_succ _)⟩
    have bound := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem (by simp [ne,bunch,tn]),
      Finset.card_insert_of_notMem (by simp [bunch,v])] at bound
    have := ih k
    omega

end Spread

end
end FourColor.Augment.Local.Port.Height
