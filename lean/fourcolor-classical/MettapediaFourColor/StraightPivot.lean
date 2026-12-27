import MettapediaFourColor.StraightDecision
import MettapediaFourColor.StraightSchedule

/-!
# Opening one side of the paired rim
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {H : SimpleGraph V} {p q : V → Ink} {d : Ink}

namespace Window
variable {s : Window H}

/-- Exchange along the edge vk. On a separated start the opposite
edge uj stays put, so the two equalities change partners. -/
def pivot (s : Window H) (p : V → Ink) := Vertex.flip H p (p s.u + p s.w) s.v

def Crossed (s : Window H) (p : V → Ink) :=
  p s.u = p s.k ∧ p s.j = p s.v ∧ p s.b = p s.z ∧ p s.j = p s.w

def Apart (s : Window H) (p : V → Ink) :=
  ¬ (Vertex.chains H p (p s.u + p s.w)).Reachable s.u s.v

theorem pivot_step (ok : Vertex.Proper H p) (s : Window H) :
    Vertex.Step H p (s.pivot p) :=
  ⟨_,(ink_zero _ _).not.mpr (ok s.wu).symm,s.v,rfl⟩

theorem pivot_values (ok : Vertex.Proper H p) (e : s.Paired p) (a : s.Aligned p)
    (apart : s.Apart p) :
    let r := s.pivot p
    s.Crossed r ∧ r s.u = p s.u ∧ r s.z = p s.z ∧ r s.w = p s.w := by
  let d := p s.u + p s.w
  let K := Vertex.chains H p d
  have vu : ¬K.Reachable s.v s.u := fun h => apart h.symm
  have uj : K.Adj s.u s.j := ⟨s.uj, by rw [a.2]⟩
  have vk : K.Adj s.v s.k := ⟨s.kv.symm, by rw [← e.1,← e.2,a.2]⟩
  have uw : K.Adj s.u s.w := ⟨s.wu.symm,rfl⟩
  have vj : ¬K.Reachable s.v s.j := fun h => vu (h.trans uj.symm.reachable)
  have vw : ¬K.Reachable s.v s.w := fun h => vu (h.trans uw.symm.reachable)
  have vz : ¬K.Reachable s.v s.z :=
    separated (ok s.vz) (by unfold d; rw [← e.1]; exact fun h => ok s.zw (add_left_cancel h.symm))
  have vb : ¬K.Reachable s.v s.b := by
    refine separated (by rw [a.1]; exact ok s.vz) ?_
    unfold d
    rw [← e.1,a.1]
    exact fun h => ok s.zw (add_left_cancel h.symm)
  have wk : p s.k + d = p s.u := by
    unfold d
    rw [← e.2,a.2,add_comm (p s.u),←add_assoc,ink_twice,zero_add]
  have wv : p s.v + d = p s.w := by rw [← e.1,←add_assoc,ink_twice,zero_add]
  have hit := vk.reachable
  unfold K d at vu vj vw vz vb hit
  unfold d at wk wv
  simp [Crossed,pivot,Vertex.flip,vu,vj,vw,vz,vb,hit,wk,wv,a.1,a.2]

end Window

end
end FourColor.Augment.Local.Straight
