import MettapediaFourColor.LocalLadderPorts

/-! Reversing the three ports gives a simple cubic graph. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

theorem rev_bar (t : Row k) (j : I k) (i : T) :
    port (port (bar t j) i) (back (bar t j) i) = bar t j := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue]
  · by_cases e : t.val = 0
    · have a : t = endAt k false := Fin.ext e
      subst t
      exact at_cap false j
    let u : Row k := ⟨t.val-1,by omega⟩
    have d : u.val+1 = t.val := by simp only [u]; omega
    rw [port_up d]
    change port (bar u j) (if t.val = 0 then _ else 2) = _
    rw [ite_eq_right e,port_down d]
  · exact congrArg (bar t) (mate_mate t j)
  by_cases e : t.val = h k
  · have a : t = endAt k true := Fin.ext e
    subst t
    simpa [port,bar,endAt,back,down] using at_cap true j
  let u : Row k := ⟨t.val+1,by omega⟩
  have d : t.val+1 = u.val := rfl
  rw [port_down d]
  change port (bar u j) (if t.val = h k then _ else 0) = _
  rw [ite_eq_right e,port_up d]

theorem rev_post (b q : Bool) (x : X k) (i : T) :
    port (port (post b q x) i) (back (post b q x) i) = post b q x := by
  have := wide k
  have u (v : J k) : port (foot b q v) (endSlot b) = post b q (socket v) := by
    rw [foot,tip,cap_col]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue]
  · by_cases z : x.val = 0
    · have s : socket (first k) = x := Fin.ext (by simp only [socket,first]; omega)
      simpa [port,post,back,z,-Fin.val_eq_zero_iff] using (u _).trans (congrArg (post b q) s)
    simp [post,port,back,z,tie,hi,Fin.ext_iff,-Fin.val_eq_zero_iff]
    omega
  · exact (u _).trans (congrArg (post b q) (socket_mid x))
  by_cases e : x.val+3 = m k
  · have s : socket (last k) = x := Fin.ext (by simp only [socket,last]; omega)
    simpa [post,port,back,e] using (u _).trans (congrArg (post b q) s)
  simp [post,port,back,e,tie,lo]

theorem rev (v : V k) (i : T) : port (port v i) (back v i) = v := by
  rcases v with ⟨t,j⟩|⟨b,q,x⟩|⟨b,q,y⟩
  · exact rev_bar t j i
  · exact rev_post b q x i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue]
  · exact tie_left b q y
  · exact congrArg (fun r => tie b r y) (Bool.not_not q)
  exact tie_right b q y

theorem no_self (v : V k) (i : T) : port v i ≠ v := by
  rcases v with ⟨t,j⟩|⟨b,q,x⟩|⟨b,q,y⟩
  · fin_cases i
    · simp [port,up,-Fin.val_eq_zero_iff]
      split <;> simp [cap,post,bar,Fin.ext_iff]
      omega
    · simp [port,bar,mate_ne]
    simp [port,down]
    split <;> simp [cap,post,bar,Fin.ext_iff]
  · fin_cases i <;> simp [port,foot,bar,tie] <;> split <;> simp
  fin_cases i <;> simp [port,post,tie]

theorem col_inj (b q : Bool) : Function.Injective (col (k := k) b q) := by
  intro i j e
  simpa using congrArg (fun v => foldAt (localAt b v)) e

theorem foot_inj (b q : Bool) : Function.Injective (foot (k := k) b q) := by
  intro i j e
  apply col_inj b q
  simpa [foot,bar] using e

theorem distinct (v : V k) :
    port v 0 ≠ port v 1 ∧ port v 0 ≠ port v 2 ∧ port v 1 ≠ port v 2 := by
  have := wide k
  rcases v with ⟨t,j⟩|⟨b,q,x⟩|⟨b,q,y⟩
  · simp [port,up,down,-Fin.val_eq_zero_iff]
    split_ifs <;> simp [cap,post,bar,Fin.ext_iff] <;> try omega
  · simp [port,-Fin.val_eq_zero_iff]
    split_ifs <;> simp [foot,bar,tie,(col_inj b q).eq_iff,Fin.ext_iff,
      first,last,mid] <;> omega
  simp [port,post,tie,lo,hi,Fin.ext_iff]

theorem port_inj (v : V k) : Function.Injective (port v) := by
  have z := distinct v
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] <;> grind

def graph (k : ℕ) : SimpleGraph (V k) where
  Adj u v := ∃ j, port u j = v
  symm := by constructor; rintro u _ ⟨j,rfl⟩; exact ⟨back u j,rev u j⟩
  loopless := ⟨fun _ ⟨j,z⟩ => no_self _ _ z⟩

theorem hit (v : V k) (j : T) : (graph k).Adj v (port v j) := ⟨j,rfl⟩

end
end FourColor.Augment.Local.Ladder
