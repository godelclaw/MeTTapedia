import MettapediaFourColor.LocalLadderInk

/-! The two rails and the tube share one colouring on the actual graph. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

theorem match_tip (b : Bool) (j : I k) :
    paint (cap b j) (slot (foldAt (localAt b j))) =
      paint (bar (endAt k b) j) (endSlot b) := by
  obtain ⟨q,i,rfl⟩ := every b j
  rw [cap_col,local_col,place,socket_ink,cap_ink,caps_flip]

theorem match_bar (t : Row k) (j : I k) (i : T) :
    paint (port (bar t j) i) (back (bar t j) i) = paint (bar t j) i := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue]
  · by_cases e : t.val = 0
    · have a : t = endAt k false := Fin.ext e
      subst t
      exact match_tip false j
    let u : Row k := ⟨t.val-1,by omega⟩
    have d : u.val+1 = t.val := by simp only [u]; omega
    rw [port_up d]
    change paint (bar u j) (if t.val = 0 then _ else 2) = _
    rw [ite_eq_right e]
    exact congrArg (fun z => tint k z (at6 j.val)) d
  · exact (rung_ink t j).symm
  by_cases e : t.val = h k
  · have a : t = endAt k true := Fin.ext e
    subst t
    change paint (down _ _) (if h k = h k then _ else 0) = _
    rw [ite_eq_left rfl,show down (endAt k true) j = cap true j by simp [down,endAt]]
    exact match_tip true j
  let u : Row k := ⟨t.val+1,by omega⟩
  have d : t.val+1 = u.val := rfl
  rw [port_down d]
  change paint (bar u j) (if t.val = h k then _ else 0) = _
  rw [ite_eq_right e]
  rfl

theorem match_post (b q : Bool) (x : X k) (i : T) :
    paint (port (post b q x) i) (back (post b q x) i) = paint (post b q x) i := by
  have w := wide k
  have s (a : J k) : paint (foot b q a) (endSlot b) = caps b (at6 a.val) :=
    (cap_ink b _).trans (caps_flip b q a)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue]
  · by_cases z : x.val = 0
    · have d : socket (first k) = x := Fin.ext (by simp only [first,socket]; omega)
      have v := socket_ink b q (first k)
      rw [d] at v
      simpa [port,post,back,z,-Fin.val_eq_zero_iff,slot,first] using
        (s (first k)).trans v.symm
    let y : Y k := ⟨x.val-1,by omega⟩
    have r : x = hi y := Fin.ext (by simp only [hi,y]; omega)
    rw [r,tie_right]
    simp [back,post,hi,tie,paint,left,right]
  · exact (s (mid x)).trans (post_rule b x).2.symm
  by_cases z : x.val + 3 = m k
  · have d : socket (last k) = x := Fin.ext (by simp only [last,socket]; omega)
    have v := socket_ink b q (last k)
    rw [d,show slot (last k) = 2 by simp only [last,slot]; split_ifs <;> first | rfl | omega] at v
    simpa [port,post,back,z] using (s (last k)).trans v.symm
  let y : Y k := ⟨x.val,by omega⟩
  have r : x = lo y := rfl
  rw [r,tie_left]
  simp [back,post,lo,tie,paint,left,right,show y.val + 3 ≠ m k by omega]

theorem agree (v : V k) (i : T) : paint (port v i) (back v i) = paint v i := by
  rcases v with ⟨t,j⟩|⟨b,q,x⟩|⟨b,q,y⟩
  · exact match_bar _ _ _
  · exact match_post _ _ _ _
  fin_cases i <;> rfl

def inkGraph (k : ℕ) (u : T) : SimpleGraph (V k) where
  Adj v w := ∃ i, port v i = w ∧ paint v i = u
  symm := by
    constructor
    rintro v _ ⟨i,rfl,rfl⟩
    exact ⟨_,rev v i,agree v i⟩
  loopless := ⟨fun _ ⟨i,z,_⟩ => no_self _ _ z⟩

theorem painted (k : ℕ) (u : T) : Full (graph k) (inkGraph k u) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro i j ⟨l,s,_⟩
    exact ⟨l,s⟩
  · rintro i _ _ ⟨l,rfl,h⟩ ⟨j,rfl,a⟩
    exact congrArg (port i) ((perm i).1 (h.trans a.symm))
  intro i
  obtain ⟨l,r⟩ := (perm i).2 u
  exact ⟨_,l,rfl,r⟩

end
end FourColor.Augment.Local.Ladder
