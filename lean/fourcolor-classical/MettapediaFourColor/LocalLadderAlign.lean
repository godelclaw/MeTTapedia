import MettapediaFourColor.LocalLadderPanel

/-! The tag stays constant through every facial turn. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

def Aligned (v w : V k) : Prop :=
  ∀ i j, port v i = w → port w j = v → sides v i = (sides w j).swap

theorem Aligned.symm {v w : V k} (a : Aligned v w) : Aligned w v := by
  intro i j e f
  rw [a j i f e,Prod.swap_swap]

theorem pack {v w : V k} {i j : T} (a : port v i = w) (b : port w j = v)
    (e : sides v i = (sides w j).swap) : Aligned v w := by
  intro s t x y
  rwa [port_inj v (x.trans a.symm),port_inj w (y.trans b.symm)]

theorem align_end (b : Bool) (j : I k) : Aligned (bar (endAt k b) j) (cap b j) := by
  apply pack (tip b j) (at_cap b j)
  rw [face_end,cap,face_socket,restore]
  rfl

theorem align_up {t u : Row k} (e : t.val + 1 = u.val) (j : I k) :
    Aligned (bar t j) (bar u j) := by
  apply pack (port_down e j) (port_up e j)
  rw [face_down,face_up,e]
  rfl

theorem align_rung (t : Row k) (j : I k) : Aligned (bar t j) (bar t (mate t j)) := by
  have f (i : I k) (e : east t i) : Aligned (bar t i) (bar t (next i)) := by
    have x : port (bar t i) 1 = bar t (next i) := by simp [bar,port,mate,e]
    have y : port (bar t (next i)) 1 = bar t i := by simp [bar,port,mate,e,east_next]
    apply pack x y
    rw [(face_across t i e).1,(face_across t i e).2]
    rfl
  unfold mate
  split
  · exact f _ ‹_›
  simpa only [next_prev] using (f (prev j) ((east_prev _ _).mpr ‹_›)).symm

theorem align_tie (b q : Bool) (y : Y k) :
    Aligned (tie b q y) (post b q (lo y)) ∧ Aligned (tie b q y) (post b q (hi y)) ∧
    Aligned (tie b q y) (tie b (!q) y) := by
  obtain ⟨a,d,s⟩ := face_tie b q y
  exact ⟨pack rfl (tie_left b q y) a,pack rfl (tie_right b q y) d,
    pack (i := 1) (j := 1) rfl (congrArg (fun r => tie b r y) (Bool.not_not q)) s⟩

theorem align_foot (b q : Bool) (i : J k) :
    Aligned (post b q (socket i)) (foot b q i) := by
  simpa only [cap_col,foot] using (align_end b (col b q i)).symm

theorem align (v : V k) (i : T) : Aligned v (port v i) := by
  have := wide k
  rcases v with ⟨t,j⟩|⟨b,q,x⟩|⟨b,q,y⟩
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue]
    · change Aligned (bar t j) (up t j)
      by_cases z : t.val = 0
      · have d : t = endAt k false := Fin.ext z
        subst t
        exact align_end false j
      rw [up,dite_eq_right z]
      exact (align_up (by change t.val - 1 + 1 = t.val; omega) j).symm
    · exact align_rung _ _
    change Aligned (bar t j) (down t j)
    by_cases z : t.val = h k
    · have d : t = endAt k true := Fin.ext z
      subst t
      rw [down,dite_eq_left (show (endAt k true).val = h k by rfl)]
      exact align_end true j
    rw [down,dite_eq_right z]
    exact align_up rfl j
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue]
    · by_cases z : x.val = 0
      · have d : socket (first k) = x := Fin.ext (by simp only [socket,first]; omega)
        simpa [port,post,d,z,-Fin.val_eq_zero_iff] using align_foot b q (first k)
      let y : Y k := ⟨x.val-1,by omega⟩
      have u : x = hi y := Fin.ext (by simp only [y,hi]; omega)
      change Aligned (post b q x) (port (post b q x) 0)
      rw [u,tie_right]
      exact (align_tie _ _ _).2.1.symm
    · have a := align_foot b q (mid x)
      rw [socket_mid] at a
      exact a
    by_cases z : x.val+3=m k
    · have d : socket (last k) = x := Fin.ext (by simp only [socket,last]; omega)
      simpa [port,post,d,z] using align_foot b q (last k)
    let y : Y k := ⟨x.val,by omega⟩
    change Aligned (post b q (lo y)) (port (post b q (lo y)) 2)
    rw [tie_left]
    exact (align_tie _ _ _).1.symm
  obtain ⟨a,d,s⟩ := align_tie b q y
  fin_cases i
  · exact a
  · exact s
  exact d

def label (d : D k) := mark d.1 d.2

theorem invariant (d : D k) : label (spin k (flip d)) = label d :=
  congrArg Prod.fst (align d.1 d.2 _ _ rfl (rev d.1 d.2)).symm

end
end FourColor.Augment.Local.Ladder
