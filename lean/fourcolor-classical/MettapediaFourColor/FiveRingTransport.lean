import MettapediaFourColor.FiveRingTurns

/-!
# Exact unbounded transport on five columns

Six bands suffice to reach every four-colour target in the same class.
Every target has a four-colour predecessor. This gives the seventh
band and the induction for any greater length.
-/
namespace FourColor.FiveRingReturn
open FiveCylinder FiveBandPalette

inductive Run : ℕ → Word → Word → Prop where
  | start {a} : rim a → Run 0 a a
  | step {n a b c} : Run n a b → joins b c → Run (n+1) a c

variable {a b : Word} {n : ℕ} {k : Key}

theorem Run.ends (h : Run n a b) : rim a ∧ rim b := by
  induction h with
  | start r => exact ⟨r,r⟩
  | step _ edge ih => exact ⟨ih.1,edge.2.1⟩

theorem Run.keeps (h : Run n a b) (p : Mark k a) : Mark k b := by
  induction h with
  | start _ => exact p
  | step _ edge ih => exact conserved edge (ih p)

theorem Run.rotate (h : Run n a b) (j : Column) : Run n (readAt a j) (readAt b j) := by
  induction h with
  | start r =>
    apply Run.start
    intro i
    simpa [readAt,add_assoc] using r (j+i)
  | step _ edge ih => exact ih.step ((read_joins _).mpr edge)

theorem Run.relabel (h : Run n a b) {p : Frame} (g : good p) :
    Run n (paint p ∘ a) (paint p ∘ b) := by
  induction h with
  | start r => exact .start (fun i => (faithful g).ne (r i))
  | step _ edge ih => exact ih.step (repaint_joins g edge)

theorem routing (t : Bool) {v : Position} (mem : v ∈ reach t n) :
    good v.2 ∧ Run (n+1) (shape t base) (out v) := by
  induction n generalizing v with
  | zero =>
    obtain ⟨g,ab⟩ := local_move (t := t) mem
    exact ⟨g,.step (.start ab.1) ab⟩
  | succ n ih =>
    rw [reach,List.mem_eraseDups,List.mem_flatMap] at mem
    obtain ⟨u,seen,move⟩ := mem
    obtain ⟨gu,run⟩ := ih seen
    obtain ⟨gv,edge⟩ := move_sound gu move
    exact ⟨gv,run.step edge⟩

theorem six_to (ha : rim a) (hb : rim b) (ma : Mark k a) (mb : Mark k b)
    {j : Column} {q : Frame} (gq : good q) (vb : readAt b j = shape false q) :
    Run 6 a b := by
  obtain ⟨i,t,p,gp,va⟩ := normal ha
  have mem := orders_complete p q gp gq (names_equal ha hb ma mb va vb)
  have changeNames : (orders base).map (repaint p) = orders p := rfl
  rw [← changeNames,List.mem_map] at mem
  obtain ⟨v,hv,rfl⟩ := mem
  have aim : (j-i,v) ∈ target :=
    List.mem_flatMap.mpr ⟨j-i,List.mem_finRange _,List.mem_map.mpr ⟨v,hv,rfl⟩⟩
  have path := ((routing t (six t aim)).2.relabel gp).rotate (-i)
  rw [repaint_shape,show repaint p base = p from rfl,← va,read_read,add_neg_cancel,read_zero]
    at path
  have endeq : paint p ∘ out (j-i,v) = readAt (shape false (repaint p v)) (-(j-i)) := by
    rw [← repaint_shape]; rfl
  rw [endeq,← vb,read_read,read_read,show j + (-(j-i) + -i) = 0 by abel,read_zero] at path
  exact path

private theorem previous (hb : rim b) (mb : Mark k b) :
    ∃ c j p, good p ∧ readAt c j = shape false p ∧ Mark k c ∧ joins c b := by
  obtain ⟨i,t,p,gp,vb⟩ := normal hb
  let v : Position := (0,3,2,0,1)
  have mem : v ∈ moves t := by cases t <;> decide +kernel
  obtain ⟨gv,edge⟩ := local_move mem
  have next := repaint_joins gp edge
  rw [repaint_shape,show repaint p base = p from rfl,← vb] at next
  let q := repaint p v.2
  have eq : paint p ∘ out v = shape false q := by
    unfold out
    rw [show -v.1 = 0 by simp [v],read_zero,repaint_shape]
  rw [eq] at next
  have marked := conserved next ((read_mark i k b).mpr mb)
  let c := readAt (shape false q) (-(i+1))
  refine ⟨c,i+1,q,good_action gp gv,?_,(read_mark _ _ _).mpr marked,?_⟩
  · simp [c,read_read]
  · have forward : joins (shape false q) (readAt b (i+1)) := by
      convert flipped next using 1
      funext j
      unfold readAt; congr 1; abel
    apply (read_joins (i+1)).mp
    simpa [c,read_read] using forward

theorem transport (size : 7 ≤ n) (ha : rim a) (hb : rim b)
    (ma : Mark k a) (mb : Mark k b) : Run n a b := by
  induction n, size using Nat.le_induction generalizing b with
  | base =>
    obtain ⟨c,j,q,gq,vc,mc,cb⟩ := previous hb mb
    exact (six_to ha cb.1 ma mc gq vc).step cb
  | succ n _ ih =>
    obtain ⟨c,_,_,_,_,mc,cb⟩ := previous hb mb
    exact (ih cb.1 mc).step cb

/-- Only the pairing survives across seven or more bands. -/
theorem classify (size : 7 ≤ n) :
    Run n a b ↔ rim a ∧ rim b ∧ ∃ k, Mark k a ∧ Mark k b := by
  constructor
  · intro h
    obtain ⟨k,ma,_⟩ := unique_key h.ends.1
    exact ⟨h.ends.1,h.ends.2,k,ma,h.keeps ma⟩
  · rintro ⟨ha,hb,k,ma,mb⟩
    exact transport size ha hb ma mb

end FourColor.FiveRingReturn
