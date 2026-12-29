import MettapediaFourColor.LocalPortStrideHorizon

/-!
# The first fixed exchange at the left terminal
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride.Tower
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

section

variable {n : ℕ}

def initial (s : Bool) : Mark → Bool
  | .inl i => !s && decide (5 ≤ i)
  | .inr (false,i) => decide (i = 0 ∨ i = 1 ∨ (s = false ∧ (i = 3 ∨ i = 5 ∨ i = 6)))
  | .inr (true,i) => decide (i = 1 ∨ (s = false ∧ (i = 3 ∨ i = 6)))

def middle (s : Bool) (x : Mark) := if initial s x then shade s x + A else shade s x

set_option maxHeartbeats 1300000 in
-- Finite check on the 23 kinds of vertices, independent of depth.
theorem initial_cut : ∀ s x y, join (shade s) A x y → initial s x = initial s y := by
  decide +kernel

theorem initial_paths (s : Bool) (x : Point n) (mem : initial s (mark x) = true) :
    (wire n (shade s) A).Reachable (rim 0) x := by
  let T := wire n (shade s) A
  have one (k : Fin (n + 1)) : T.Reachable (row k 0) (row k 1) :=
    along (show join (shade s) A (atRim 0) (atRim 1) from
      (show ∀ s, join (shade s) A (atRim 0) (atRim 1) by decide +kernel) s) k
  have c1 : join (shade s) A (atRim 1) (atBack 1) :=
    (show ∀ s, join (shade s) A (atRim 1) (atBack 1) by decide +kernel) s
  have front : ∀ k, T.Reachable (rim 0) (row k 1) := fun k =>
    (one 0).trans (channel c1 k).1
  have here : ∀ k, T.Reachable (rim 0) (row k 0) := fun k => (front k).trans (one k).symm
  have outer : ∀ k, T.Reachable (rim 0) (back k 1) := fun k =>
    (one 0).trans (channel c1 k).2
  cases s
  · have pole : T.Reachable (rim 0) (cap 5) :=
      (one 0).trans (anchor c1 (c := 5) (by decide +kernel) (by decide))
    have link : T.Reachable (cap 5) (cap 6) := connect
      (show join (shade false) A (.inl 5) (.inl 6) by decide +kernel)
      (by change 2*n+2 ≤ 2*n+2+1; omega) (by change 2*n+2 ≤ 2*n+2+1; omega)
    have pole' := pole.trans link
    have c3 : join (shade false) A (atRim 3) (atBack 3) := by decide +kernel
    have c6 : join (shade false) A (atRim 6) (atBack 6) := by decide +kernel
    have three : T.Reachable (rim 0) (rim 3) :=
      pole.trans (anchor c3 (c := 5) (by decide +kernel) (by decide)).symm
    have six : T.Reachable (rim 0) (rim 6) :=
      pole'.trans (anchor c6 (c := 6) (by decide +kernel) (by decide)).symm
    rcases x with i|⟨k,b,i⟩
    · have eq : i = 5 ∨ i = 6 := (show ∀ i, initial false (.inl i) = true →
          i = 5 ∨ i = 6 by decide +kernel) _ mem
      rcases eq with rfl|rfl
      exacts [pole,pole']
    cases b
    · simp only [mark,initial,decide_eq_true_eq,true_and] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl
      · exact here k
      · exact front k
      · exact three.trans (channel c3 k).1
      · exact (six.trans (channel c6 k).1).trans
          (along (i := 6) (j := 5) (by decide +kernel) k)
      exact six.trans (channel c6 k).1
    simp only [mark,initial,decide_eq_true_eq,true_and] at mem
    rcases mem with rfl|rfl|rfl
    exacts [outer k,three.trans (channel c3 k).2,six.trans (channel c6 k).2]
  rcases x with i|⟨k,b,i⟩
  · simp [mark,initial] at mem
  cases b
  · simp only [mark,initial,decide_eq_true_eq,Bool.true_eq_false,false_and,or_false] at mem
    rcases mem with rfl|rfl
    exacts [here k,front k]
  simp only [mark,initial,decide_eq_true_eq,Bool.true_eq_false,false_and,or_false] at mem
  subst i
  exact outer k

theorem left_move (n : ℕ) (s) :
    Vertex.flip (outside n) (field s) A (rim 0) = middle s ∘ mark :=
  control (initial_cut s) (by cases s <;> rfl) (initial_paths s)

end

/-!
## The second fixed exchange and the complete colouring

Only the colours at the first rim matter now. A separator bounds the
effect everywhere. Paths prove that the claimed part of the rim is
indeed switched. The same two instructions work for either pole colour
and every number of pairs of octagons.
-/
section

variable {n : ℕ}

def later (s : Bool) : Mark → Bool
  | .inl i => !s && decide (i = 6)
  | .inr (false,i) => if s then decide (6 ≤ i) else decide (i = 0 ∨ i = 6)
  | .inr (true,i) => !s && decide (i = 5 ∨ i = 7)

set_option maxHeartbeats 1600000 in
-- Finite check on the 23 kinds of vertices, independent of depth.
theorem later_cut : ∀ s x y, join (middle s) M x y → later s x = later s y := by
  decide +kernel

theorem reach_later (s : Bool) (x : Point n)
    (e : (wire n (middle s) M).Reachable (rim 6) x) : later s (mark x) = true := by
  rw [reachable_iff_reflTransGen] at e
  induction e with
  | refl => cases s <;> rfl
  | tail _ a ih =>
    exact (later_cut _ _ _ ⟨Bool.eq_false_iff.mpr (mt (deleted _).mpr a.1.1),
      Bool.eq_false_iff.mpr (mt (deleted _).mpr a.1.2.1),a.1.2.2.1,a.2⟩).symm.trans ih

theorem later_rim (n : ℕ) (s) (j) :
    (wire n (middle s) M).Reachable (rim 6) (rim j) ↔ later s (atRim j) = true := by
  refine ⟨reach_later s _,?_⟩
  intro hit
  cases s
  · have eq : j = 0 ∨ j = 6 := by simpa [later,atRim] using hit
    rcases eq with rfl|rfl
    · have a : (wire n (middle false) M).Reachable (rim 6) (cap 6) :=
        anchor (j := 5) (by decide +kernel) (by decide +kernel) (by decide)
      exact a.trans (anchor (i := 0) (j := 7) (c := 6)
        (by decide +kernel) (by decide +kernel) (by decide)).symm
    exact .refl _
  have eq : j = 6 ∨ j = 7 := (show ∀ j, later true (atRim j) = true → j = 6 ∨ j = 7 by
    decide +kernel) _ hit
  rcases eq with rfl|rfl
  · exact .refl _
  exact along (i := 6) (j := 7) (by decide +kernel) 0

def finish (n : ℕ) (s) :=
  Vertex.flip (outside n) (Vertex.flip (outside n) (field s) A (rim 0)) M (rim 6)

def finalWord : Bool → Fin 8 → Ink
  | false => ![X,0,X,0,X,0,X,M]
  | true => ![A,0,X,A,X,A,M,0]

theorem boundary (n : ℕ) (s) (j) : finish n s (rim j) = finalWord s j := by
  have check : ∀ s j, (if later s (atRim j) then middle s (atRim j) + M
      else middle s (atRim j)) = finalWord s j := by decide +kernel
  rw [finish,left_move,Vertex.flip]
  have final := check s j
  split
  · next hit => rw [ite_eq_left ((later_rim n s j).mp hit)] at final; exact final
  next miss => rw [ite_eq_right (mt (later_rim n s j).mpr miss)] at final; exact final

theorem final_fit (n : ℕ) (s) :
    ∃ b v, b ≠ finish n s (rim 0) ∧ b ≠ finish n s (rim 6) ∧ b ≠ finish n s (rim 7) ∧
      Fit b (finish n s (rim 0)) (finish n s (rim 1))
        ([fstCol,sndCol].map (read (finish n s))) (finish n s (rim 6)) v := by
  simp only [List.map_cons,List.map_nil,read,fstCol,sndCol,boundary]
  cases s
  · refine ⟨0,[(A,M),(A,M)],?_,?_,?_,.next ?_ (.next ?_ (.stop ?_))⟩ <;>
      first | decide +kernel | (simp only [Column,Step,Free]; decide +kernel)
  · refine ⟨X,[(M,0),(M,0)],?_,?_,?_,.next ?_ (.next ?_ (.stop ?_))⟩ <;>
      first | decide +kernel | (simp only [Column,Step,Free]; decide +kernel)

theorem two (n : ℕ) (s) :
    Vertex.Route (outside n) (field s) (finish n s) ∧
    ∃ q, Agrees hole (finish n s) q ∧ Vertex.Proper (graph n) q := by
  have a : Vertex.Step (outside n) (field s)
      (Vertex.flip (outside n) (field s) A (rim 0)) := ⟨A,by decide,rim 0,rfl⟩
  have b : Vertex.Step (outside n) (Vertex.flip (outside n) (field s) A (rim 0))
      (finish n s) := ⟨M,by decide,rim 6,rfl⟩
  have route : Vertex.Route (outside n) (field s) (finish n s) := .tail (.single a) b
  obtain ⟨_,_,u,v,w,e⟩ := final_fit n s
  obtain ⟨q,stay,good,_⟩ :=
    (outlets n).lift (Vertex.route_proper (proper n s) route) u v w e
  exact ⟨route,q,stay,good⟩
end

end
end FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride.Tower
