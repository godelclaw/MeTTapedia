import MettapediaFourColor.LocalLadderPeakAudit

/-! # A different cut on the folded ladders

Alternate on the rows and along each rail. Exactly the even slots on each
rail join equal signs. These are the only edges we must keep. -/
namespace FourColor.Augment.Local.Ladder.Best
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

def signs : V k → F2
  | .inl (t,j) => if east t j then 1 else 0
  | .inr (.inl (b,q,_)) => if b = q then 0 else 1
  | .inr (.inr (b,q,_)) => if b = q then 1 else 0

def spoke (b q : Bool) (i : J k) := s(foot b q i,post b q (socket i))

def EvenSpoke (e : Sym2 (V k)) :=
  ∃ (b q : Bool) (i : J k), i.val % 2 = 0 ∧ e = spoke b q i

theorem same (b q : Bool) (i : J k) :
    signs (foot b q i) = signs (post b q (socket i)) ↔ i.val % 2 = 0 := by
  cases b <;> cases q <;>
    simp [foot,bar,post,signs,col,localAt,endAt,east_swap] <;>
    simp only [east,h,ray,ite_false,ite_true,Bool.false_eq_true] <;> omega

theorem at_end (b : Bool) (j : I k)
    (a : signs (bar (endAt k b) j) = signs (cap b j)) :
    EvenSpoke s(bar (endAt k b) j,cap b j) := by
  obtain ⟨q,i,rfl⟩ := every b j
  rw [cap_col] at a ⊢
  exact ⟨b,q,i,(same b q i).mp a,rfl⟩

theorem from_bar (t : Row k) (j : I k) (i : T)
    (a : signs (bar t j) = signs (port (bar t j) i)) :
    EvenSpoke s(bar t j,port (bar t j) i) := by
  fin_cases i
  · by_cases e : t.val = 0
    · have h : t = endAt k false := Fin.ext e
      subst t
      change signs _ = signs (port _ (endSlot false)) at a
      change EvenSpoke s(_,port _ (endSlot false))
      rw [tip] at a ⊢
      exact at_end _ _ a
    simp [bar,port,up,e,signs,east,-Fin.val_eq_zero_iff] at a
    split_ifs at a <;> first | omega | contradiction
  · change signs _ = signs (bar t (mate t j)) at a
    simp only [bar,signs,east_mate] at a
    split_ifs at a <;> contradiction
  by_cases e : t.val = h k
  · have u : t = endAt k true := Fin.ext e
    subst t
    change signs _ = signs (port _ (endSlot true)) at a
    change EvenSpoke s(_,port _ (endSlot true))
    rw [tip] at a ⊢
    exact at_end _ _ a
  simp [bar,port,down,e,signs,east] at a
  split_ifs at a <;> first | omega | contradiction

theorem from_tie (b q : Bool) (y : Y k) (i : T) :
    signs (tie b q y) ≠ signs (port (tie b q y) i) := by
  cases b <;> cases q <;> fin_cases i <;> simp [port,tie,signs,post]

theorem mandatory {u v : V k} (a : (req (graph k) signs).Adj u v) :
    EvenSpoke s(u,v) := by
  obtain ⟨⟨i,rfl⟩,e⟩ := a
  rcases u with ⟨t,j⟩|⟨b,q,x⟩|⟨b,q,y⟩
  · exact from_bar _ _ _ e
  · rw [Sym2.eq_swap]
    let v := post b q x
    have r := rev v i
    have d : signs (port v i) = signs (port (port v i) (back v i)) :=
      e.symm.trans (congrArg signs r.symm)
    suffices EvenSpoke s(port v i,port (port v i) (back v i)) by
      rw [r] at this
      exact this
    generalize z : port v i = w at d ⊢
    rcases w with ⟨t,j⟩|⟨c,q',x'⟩|⟨c,p,y⟩
    · exact from_bar _ _ _ d
    · simp only [v,post,port] at z
      split_ifs at z <;> simp [foot,bar,tie] at z
    exact (from_tie _ _ _ _ d).elim
  exact (from_tie _ _ _ _ e).elim

end
end FourColor.Augment.Local.Ladder.Best
