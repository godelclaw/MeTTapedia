import ZeroDifference
import FourToSix

/-!
# Four-site balance and the unconditional six-site floor

When the constant is absent, a double has a free pair of columns
on its own support. Choose outside signs that avoid the two possible
full words agreeing with either member of the pair. Flipping both
inside signs preserves parity, hence the two coefficients agree.
-/

namespace SignedFaces.Cube

open Finset Incidence Five

variable {S : Row} {a : Z → ℚ} {i j : I} {z w : Z}

theorem double_x (e : supp z = {i,j}) (d : i ≠ j) (x : X)
    (u : x i = readAt z i) (v : x j = readAt z j) : value z x = 4 := by
  have t : wt z = 2 := show (supp z).card = 2 by rw [e,card_pair d]
  rw [value_match (z := z) (x := x) (by simp [e,u,v]),t]
  norm_num

variable (h : Zero S a)
include h

theorem Zero.avoid_two (f : Free S {i,j}) (d : i ≠ j) (k : I) (b c : Bool) :
    ∃ r : Bool, ∀ x : X, x i = b → x j = c → x k = r → corner x ∉ top S := by
  have all := h.ask_all d f
  obtain ⟨z,m,e⟩ := mem_image.mp (show (b,c) ∈ (top S).image (ask i j) by rw [all]; simp)
  refine ⟨!readAt z k,fun x u v p t => ?_⟩
  have q := ask_size all h.four.le t m (by rw [pair_bits,u,v,e])
  have w := congrArg (fun y => readAt y k) q
  simp [read_corner,p] at w

theorem Zero.equal (cl : Clean S) (m : z ∈ doubles S) (p : w ∈ doubles S) (n : z ≠ w)
    (r : supp w = supp z) : a w = a z := by
  obtain ⟨i,j,d,e⟩ := card_eq_two.mp (show (supp z).card = 2 from (mem_filter.mp m).2)
  have f := h.free_double cl m e d
  have g := r.trans e
  have zi := low_live (i := i) (double_low m) (by simp [e])
  have zj := low_live (i := j) (double_low m) (by simp [e])
  have wi := low_live (i := i) (double_low p) (by simp [g])
  have wj := low_live (i := j) (double_low p) (by simp [g])
  have ni := h.opposite_bit zi wi n
  have nj := h.opposite_bit zj wj n
  obtain ⟨k,ki,kj⟩ := third i j (by decide)
  obtain ⟨l,li,lj,lk⟩ := fourth i j k
  obtain ⟨b,hb⟩ := h.avoid_two f d k (readAt z i) (readAt z j)
  obtain ⟨c,hc⟩ := h.avoid_two f d l (readAt w i) (readAt w j)
  let x : Point 4 := fun t => if t = k then b else if t = l then c else readAt z t
  let y := flip (flip x i) j
  have xi : x i = readAt z i := by simp [x,ki.symm,li.symm]
  have xj : x j = readAt z j := by simp [x,kj.symm,lj.symm]
  have yi : y i = readAt w i := by unfold y; rw [flip_off _ d,flip_at,xi,bit_flip ni]
  have yj : y j = readAt w j := by unfold y; rw [flip_at,flip_off _ d.symm,xj,bit_flip nj]
  have a₁ := hb x xi xj (by simp [x])
  have a₂ := hc y yi yj (by unfold y; rw [flip_off _ lj,flip_off _ li]; simp [x,lk])
  have q := pair_cancel (a := a) (x := x) (y := y) zi wi n (by
    intro t mt nz nw
    apply same_on_support
    intro o mo
    have oi : o ≠ i := fun e => (mem_supp _ _).mp mo (e.symm ▸ h.absent zi wi n mt nz nw)
    have oj : o ≠ j := fun e => (mem_supp _ _).mp mo (e.symm ▸ h.absent zj wj n mt nz nw)
    unfold y; rw [flip_off _ oj,flip_off _ oi])
  rw [h.compute,h.compute,ite_eq_right a₁,ite_eq_right a₂,
    double_x e d x xi xj, double_x g d y yi yj,avoid z y (mem_live.mp zi).2 (by rw [yi]; exact ni.symm),
    avoid w x (mem_live.mp wi).2 (by rw [xi]; exact ni)] at q
  unfold y at q
  rw [flip_sign,flip_sign] at q
  linarith

theorem Zero.balanced : AtZero S a := by
  refine ⟨h.half,fun _ m => h.gap m,h.have_two,?_,fun _ _ m _ p n e => h.difference m p n e⟩
  intro z m
  obtain ⟨y,p,n,q⟩ := h.paired m
  exact ⟨y,(mem_filter.mp p).1,n.symm,q,fun cl => h.equal cl m p n q⟩

omit h in
theorem balanced : Balanced := fun _ _ size expr four =>
  Zero.balanced ⟨⟨size,by unfold allowed; decide,expr⟩,four⟩

omit h in
theorem floor (c : ℚ) (T : Finset (Words 6)) (hc : allowed c) (hs : Span T c) : 23 ≤ T.card :=
  floor_of_four regular balanced c T hc hs

#print axioms balanced
#print axioms floor

end SignedFaces.Cube
