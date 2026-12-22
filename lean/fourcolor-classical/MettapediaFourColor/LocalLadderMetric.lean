import MettapediaFourColor.LocalLadderRow

/-! Two distance bounds. The folded horizontal coordinate is needed only away from the far cap. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

def pos (b : Bool) : V k → ℕ
  | .inl (_,j) => (foldAt (localAt b j)).val
  | .inr (.inl (_,_,x)) => x.val+1
  | .inr (.inr (_,_,y)) => y.val+1

def Near (x y : ℕ) := x ≤ y+1 ∧ y ≤ x+1

theorem Near.symm {x y : ℕ} (a : Near x y) : Near y x := ⟨a.2,a.1⟩

theorem bend (j : I k) : Near (foldAt j).val (foldAt (next j)).val := by
  simp only [Near,foldAt,next]
  split_ifs <;> omega

theorem fold_mate (b : Bool) (t : ℕ) (j : I k) :
    Near (foldAt (localAt b j)).val (foldAt (localAt b (mate t j))).val := by
  have one (u : I k) : Near (foldAt u).val (foldAt (mate t u)).val := by
    unfold mate
    split
    · exact bend u
    simpa using (bend (prev u)).symm
  cases b
  · exact one j
  simpa only [localAt,ite_true,mate_flip] using one (swap j)

def Step (b : Bool) (v w : V k) :=
  Near (level b v) (level b w) ∧
  (level b v ≤ h k + 1 → level b w ≤ h k + 1 → Near (pos b v) (pos b w))

variable {b : Bool} {v w : V k}

theorem Step.rev (e : Step b v w) : Step b w v :=
  ⟨e.1.symm,fun x y => (e.2 y x).symm⟩

theorem at_foot (b a : Bool) (j : I k) :
    Step b (bar (endAt k a) j) (cap a j) := by
  have l : Near (level b (bar (endAt k a) j)) (level b (cap a j)) := by
    cases b <;> cases a <;> simp [Near,bar,endAt,level,index,cap,post]
  refine ⟨l,fun _ y => ?_⟩
  have e : b = a := by
    simp only [level,cap,post] at y
    split at y <;> first | assumption | omega
  subst a
  simp only [Near,pos,bar,cap,post,socket]
  have z := wide k
  have v := (foldAt (localAt b j)).isLt
  omega

theorem at_down (b : Bool) {t u : Row k} (e : t.val + 1 = u.val) (j : I k) :
    Step b (bar t j) (bar u j) := by
  cases b <;> simp [Step,level,index,Near,pos,bar] <;> omega

theorem at_pin (b a q : Bool) (i : J k) :
    Step b (post a q (socket i)) (foot a q i) := by
  simpa only [cap_col,foot] using (at_foot b a (col a q i)).rev

theorem edge_step (e : (graph k).Adj v w) (b : Bool) : Step b v w := by
  obtain ⟨i,rfl⟩ := (show ∃ i, port v i = w from e)
  rcases v with ⟨t,j⟩|⟨a,q,x⟩|⟨a,q,y⟩
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue]
    · by_cases z : t.val = 0
      · have d : t = endAt k false := Fin.ext z
        subst t
        exact at_foot b false j
      let u : Row k := ⟨t.val-1,by omega⟩
      have d : u.val + 1 = t.val := by simp only [u]; omega
      change Step b (bar t j) (port (bar t j) 0)
      rw [port_up d]
      exact (at_down b d j).rev
    · exact ⟨⟨by simp [bar,level,port],by simp [bar,level,port]⟩,fun _ _ => fold_mate b t j⟩
    by_cases z : t.val = h k
    · have d : t = endAt k true := Fin.ext z
      subst t
      change Step b (bar _ _) (port (bar _ _) (endSlot true))
      rw [tip]
      exact at_foot b true j
    let u : Row k := ⟨t.val+1,by omega⟩
    have d : t.val + 1 = u.val := rfl
    change Step b (bar t j) (port (bar t j) 2)
    rw [port_down d]
    exact at_down b d j
  · have := wide k
    fin_cases i
    · by_cases z : x.val = 0
      · have eq : socket (first k) = x := Fin.ext (by simp only [socket,first]; omega)
        simpa [post,port,z,-Fin.val_eq_zero_iff] using eq ▸ at_pin b a q (first k)
      simp [Step,port,z,tie,level,pos,Near,-Fin.val_eq_zero_iff]
      omega
    · simpa only [socket_mid,post,Fin.mk_one,port,one_ne_zero,ite_false,ite_true] using
        at_pin b a q (mid x)
    by_cases z : x.val + 3 = m k
    · have eq : socket (last k) = x := Fin.ext (by simp only [socket,last]; omega)
      simpa [post,port,z] using eq ▸ at_pin b a q (last k)
    simp [Step,port,z,tie,level,pos,Near]
  fin_cases i <;> simp [Step,port,post,tie,hi,lo,level,pos,Near]

theorem near_ends (c : (graph k).Connected) (start : level b v ≤ k + 7)
    (d : (graph k).dist v w ≤ k) :
    level b w ≤ 2*k+7 ∧ pos b v ≤ pos b w + k ∧ pos b w ≤ pos b v + k := by
  obtain ⟨p,l⟩ := (c w v).exists_walk_length_eq_dist
  rw [dist_comm] at d
  have aux {x} (u : (graph k).Walk x v) (a : u.length ≤ k) :
      level b x ≤ level b v + u.length ∧ pos b v ≤ pos b x + u.length ∧
      pos b x ≤ pos b v + u.length := by
    clear d l p
    induction u with
    | nil => simp
    | cons e _ ih =>
      rw [Walk.length_cons] at *
      obtain ⟨x,y,z⟩ := ih start (by omega)
      obtain ⟨⟨r,s⟩,bnd⟩ := edge_step e b
      unfold h at bnd
      obtain ⟨m,n⟩ := bnd (by omega) (by omega)
      omega
  have := aux p (l.trans_le d)
  omega

end
end FourColor.Augment.Local.Ladder
