import MettapediaFourColor.StraightClosePairs

/-!
# A five-switch alternative for every paired start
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

variable {c : Names}
open Names

inductive Travel (H : SimpleGraph V) (p : V → Ink) : ℕ → (V → Ink) → Prop
  | start : Travel H p 0 p
  | tail {q r n} : Travel H p n q → Vertex.Step H q r → Travel H p (n+1) r

theorem Travel.route {n} (h : Travel H p n q) : Vertex.Route H p q := by
  induction h with
  | start => exact .refl
  | tail _ step ih => exact ih.tail step

def Short (s : Window H) (p : V → Ink) :=
  ∃ (n : ℕ) (f : V → Ink), n ≤ 5 ∧ Travel H p n f ∧ s.Fill f

theorem Short.mirror_iff : s.mirror.Short p ↔ s.Short p := by
  simp only [Short,flip_fill]

/-- The order is v,w,b,z,v. Each switch computes the component
in the field produced by all earlier switches. -/
def pass (s : Window H) (c : Names) (p : V → Ink) :=
  let q := Vertex.flip H p (c 0+c 2) s.v
  let f := Vertex.flip H q (c 2+c 3) s.w
  let g := Vertex.flip H f (c 1+c 3) s.b
  let h := Vertex.flip H g (c 1+c 0) s.z
  Vertex.flip H h (c 0+c 2) s.v

theorem five_moves (disk : s.Disk) (ok : Vertex.Proper H p)
    (r : s.Row p c 0 2 1 2 0 1 2) (no : ¬s.Short p) :
    Travel H p 5 (s.pass c p) ∧ s.Row (s.pass c p) c 0 2 3 2 0 2 3 := by
  have e : s.Paired p := ⟨r.left.trans r.right.symm,r.front.trans r.next.symm⟩
  have a : s.Aligned p := ⟨r.back.trans r.base.symm,r.front.trans r.top.symm⟩
  have blocks : ¬s.Quick p := by
    intro yes
    obtain ⟨q,h,_,fill⟩ := yes.result e
    rcases h with rfl|h
    · exact no ⟨0,_,by decide,.start,fill⟩
    exact no ⟨1,q,by decide,.tail .start h,fill⟩
  have back : s.Back p := (links ok e a blocks).across
  obtain ⟨q,x,f,y,good,step⟩ := second disk ok r back
  have t : Travel H p 2 f := .tail (.tail .start x) y
  obtain ⟨eq,ef,rf⟩ := step.resolve_left fun l => no ⟨2,_,by decide,t,l⟩
  obtain ⟨g,i,valid,w⟩ := third disk good rf
  obtain ⟨eg,rg⟩ := w.resolve_left fun l => no ⟨3,_,by decide,t.tail i,l⟩
  obtain ⟨h,j,well,v⟩ := fourth disk valid rg
  obtain ⟨eh,rh⟩ := v.resolve_left fun l => no ⟨4,_,by decide,(t.tail i).tail j,l⟩
  obtain ⟨u,k,_,z⟩ := fifth disk well rh
  have last : Travel H p 5 u := ((t.tail i).tail j).tail k
  obtain ⟨eu,ru⟩ := z.resolve_left fun l => no ⟨5,_,by decide,last,l⟩
  have endpt : s.pass c p = u := by
    rw [eu,eh,eg,ef,eq,pivot,r.left,r.top]
    rfl
  rwa [endpt, and_iff_right last]

end Window

end
end FourColor.Augment.Local.Straight
