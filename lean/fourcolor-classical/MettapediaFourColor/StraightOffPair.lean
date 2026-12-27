import MettapediaFourColor.StraightWindow

/-!
# Exchanges preserving both identifications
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

def Clear (s : Window H) (p : V → Ink) (d : Ink) (t : V) :=
  ¬ (Vertex.chains H p d).Reachable t s.u ∧
  ¬ (Vertex.chains H p d).Reachable t s.v ∧
  ¬ (Vertex.chains H p d).Reachable t s.j ∧
  ¬ (Vertex.chains H p d).Reachable t s.k

/-- Either fill at once or make one swap off the four paired sites. -/
def Quick (s : Window H) (p : V → Ink) :=
  s.Fill p ∨ ∃ d : Ink, d ≠ 0 ∧ ∃ t, s.Clear p d t ∧ s.Fill (Vertex.flip H p d t)

theorem mirror_paired (e : s.Paired p) : s.mirror.Paired p := ⟨e.1.symm,e.2.symm⟩

theorem mirror_quick (h : s.mirror.Quick p) : s.Quick p := by
  rcases h with l | ⟨d,n,t,⟨a,b,c,e⟩,f⟩
  · exact .inl (s.flip_fill.mp l)
  exact .inr ⟨d,n,t,⟨b,a,e,c⟩,s.flip_fill.mp f⟩

theorem Clear.paired {t : V} (u : s.Clear p d t) (e : s.Paired p) :
    s.Paired (Vertex.flip H p d t) := by
  rcases u with ⟨l,r,a,b⟩
  simp only [Paired,Vertex.flip,l,r,a,b,ite_false]
  exact e

theorem Quick.result (h : s.Quick p) (e : s.Paired p) :
    ∃ r, (r = p ∨ Vertex.Step H p r) ∧ s.Paired r ∧ s.Fill r := by
  rcases h with f | ⟨d,n,t,away,f⟩
  · exact ⟨p,.inl rfl,e,f⟩
  exact ⟨_,.inr ⟨d,n,t,rfl⟩,away.paired e,f⟩

theorem separated {x y : V} (other : p x ≠ p y) (cross : d ≠ p x + p y) :
    ¬ (Vertex.chains H p d).Reachable x y := by
  intro l
  rcases Vertex.two_colours l with e|e
  · exact other e.symm
  exact cross (by rw [e,← add_assoc,ink_twice,zero_add])

variable (ok : Vertex.Proper H p) (e : s.Paired p) (a : s.Aligned p)
  (stuck : ¬ s.Quick p)
include ok e a stuck

theorem front (nz : d ≠ 0) (cross : d ≠ p s.b + p s.w)
    (miss : s.Clear p d s.b) : (Vertex.chains H p d).Reachable s.b s.z := by
  let r := Vertex.flip H p d s.b
  have x : r s.b = p s.b + d := by simp [r,Vertex.flip]
  have n : p s.b ≠ p s.w := a.1.symm ▸ ok s.zw
  have f := obstruction (Vertex.flip_proper ok) (miss.paired e)
    (fun h => stuck (.inr ⟨d,nz,s.b,miss,h⟩))
  by_contra sep
  rcases f with f|f
  · have u : r s.b = r s.z := f.1
    rw [x,show r s.z = p s.z by simp [r,Vertex.flip,sep],← a.1] at u
    exact nz (add_left_cancel (u.trans (add_zero _).symm))
  · have u : r s.b = r s.w := f.1
    rw [x,show r s.w = p s.w by simp [r,Vertex.flip,separated (H := H) n cross]] at u
    exact cross (by rw [← u,← add_assoc,ink_twice,zero_add])

theorem rear (nz : d ≠ 0) (cross : d ≠ p s.b + p s.w) :
    ¬s.Clear p d s.w := by
  intro miss
  let r := Vertex.flip H p d s.w
  have x : r s.w = p s.w + d := by simp [r,Vertex.flip]
  have n : p s.b ≠ p s.w := a.1.symm ▸ ok s.zw
  have no := (separated n cross : ¬ (Vertex.chains H p d).Reachable s.b s.w)
  have f := obstruction (Vertex.flip_proper ok) (miss.paired e)
    (fun h => stuck (.inr ⟨d,nz,s.w,miss,h⟩))
  rcases f with f|f
  · have u : r s.j = r s.w := f.2
    rw [x,show r s.j = p s.j by simp [r,Vertex.flip,miss.2.2.1],a.2] at u
    exact nz (add_left_cancel (u.symm.trans (add_zero _).symm))
  · have u : r s.b = r s.w := f.1
    have away : ¬ (Vertex.chains H p d).Reachable s.w s.b := fun h => no h.symm
    rw [x,show r s.b = p s.b by simp [r,Vertex.flip,away]] at u
    exact cross (by rw [add_comm (p s.b),u,← add_assoc,ink_twice,zero_add])

end Window

end
end FourColor.Augment.Local.Straight
