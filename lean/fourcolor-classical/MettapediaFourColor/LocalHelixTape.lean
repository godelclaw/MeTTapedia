import MettapediaFourColor.LocalHelixNine

/-! # A periodic colouring on the integer cover

One period changes the names of three colours cyclically. The
boundary tests run in opposite directions from the two pins. -/
namespace FourColor.Augment.Local.Helix
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
variable {n d l r s : ℕ}

theorem spin_inj : Function.Injective spin :=
  show ∀ ⦃i j : Colour⦄, spin i = spin j → i = j by decide +kernel

theorem spin_three (c : Colour) : spin (spin (spin c)) = c :=
  (show ∀ x, spin (spin (spin x)) = x by decide +kernel) c

theorem Step.turn {a b : Pair} (h : Step a b) :
    Step (Helix.turn a) (Helix.turn b) :=
  ⟨spin_inj.ne h.1, congrArg spin h.2.1, spin_inj.ne h.2.2.1, spin_inj.ne h.2.2.2⟩

def unwind (l : ℕ) (u : ℕ → Pair) (i : ℕ) :=
  turn^[i/l] (u (i%l))

variable {u : ℕ → Pair}

theorem unwind_next (h : 0 < l) (u : ℕ → Pair) (i : ℕ) :
    unwind l u (i+l) = turn (unwind l u i) := by
  simp only [unwind, Nat.add_div_right _ h, Nat.add_mod_right, Function.iterate_succ_apply']

theorem unwind_first (a : u l = turn (u 0)) {i : ℕ} (h : i ≤ l) (p : 0 < l) :
    unwind l u i = u i := by
  rcases h.eq_or_lt with rfl|e
  · have z := unwind_next p u 0
    rw [Nat.zero_add] at z
    rw [z,a]
    simp [unwind]
  simp [unwind,Nat.div_eq_of_lt e,Nat.mod_eq_of_lt e]

theorem unwind_step (p : 0 < l) (a : u l = turn (u 0))
    (h : ∀ i, i < l → Step (u i) (u (i + 1))) (i : ℕ) :
    Step (unwind l u i) (unwind l u (i+1)) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases b : i < l
    · rw [unwind_first a b.le p,unwind_first a b p]
      exact h i b
    simpa only [← unwind_next p,show i-l+l = i by omega,
      show i-l+1+l = i+1 by omega] using (ih (i-l) (by omega)).turn

structure Tape (l r : ℕ) (v : ℕ → Colour) : Prop where
  twist : ∀ i, v (i+l) = spin (v i)
  short : ∀ i, v i ≠ v (i+1) ∧ v i ≠ v (i+2)
  first : v 0 = 0
  final : v r ≠ 3
  north : ∀ i, i < l → i%2 = 0 → v i ≠ 1
  south : ∀ i, i < l → i%2 = 1 → v (r+i) ≠ v r

theorem tape (odd : l % 2 = 1) (len : 5 ≤ l) (pos : r < l) :
    ∃ v, Tape l r v := by
  obtain ⟨a,b,ha,hb,⟨v,f⟩,⟨w,g⟩⟩ := nine (r := r) (s := l-r) (by omega) (by omega) (by omega)
  obtain ⟨j,k,z,m,t,e⟩ := f.join g
  let u := splice r v w
  have p : 0 < l := by omega
  rw [show r+(l-r) = l by omega] at z m
  have cy : u l = turn (u 0) := z.trans (congrArg turn j.symm)
  have st := unwind_step p cy m
  have cut := unwind_first cy pos.le p
  have top := unwind_first cy (Nat.zero_le _) p
  refine ⟨fun i => (unwind l u i).1,fun i => congrArg Prod.fst (unwind_next p u i),
    fun i => ?_,(congrArg Prod.fst (top.trans j)).trans ha,
    fun h => hb ((congrArg Prod.fst (cut.trans k)).symm.trans h),?_,?_⟩
  · have x := st i
    have y := st (i+1)
    exact ⟨x.2.1 ▸ x.1, y.2.1 ▸ x.2.2.1⟩
  · intro i hi he
    rw [unwind_first cy hi.le p]
    by_cases a : i < r
    · exact (of_decide_eq_true (t i a)).1 he
    have q := (of_decide_eq_true (e (i-r) (by omega))).1 (by omega)
    rw [show r+(i-r)=i by omega] at q
    exact q
  intro i hi he
  rw [cut, show u r = b from k]
  by_cases a : r+i < l
  · rw [unwind_first cy a.le p]
    exact (of_decide_eq_true (e i (by omega))).2 he
  rw [show r+i=r+i-l+l by omega,unwind_next p,unwind_first cy (by omega) p]
  exact (of_decide_eq_true (t (r+i-l) (by omega))).2 (by omega)

end FourColor.Augment.Local.Helix
