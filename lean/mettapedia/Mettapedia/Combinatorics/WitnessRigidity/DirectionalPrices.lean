import Mettapedia.Combinatorics.WitnessRigidity.FiberIntervals

/-!
# Directional constraints on the two Hamming thresholds

A specified interval of weights can be close to one extreme.
Giving one orientation twice the cost of the other detects this
asymmetry. The two orientations also have separate lower bounds
coming from independently required live subfunctions.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {D E : Diagram} {a b p : Bool}

theorem live_half (t : Formula D) (h : D.Active) (c : 2 ≤ D.c) (p : Bool) :
    D.c ≤ 2*D.live p := by
  induction t with
  | inner s => change 2 ≤ 1 at c; contradiction
  | outer s => change 2 ≤ 0 at c; contradiction
  | @node a D E t u ih ik =>
    change 2 ≤ D.c + E.c at c
    change D.c + E.c ≤ _
    rcases Nat.eq_zero_or_pos D.c with d|d
    · have := h.only_right (u.positive.mpr (by omega)) p
      have := ik h.right (by omega)
      omega
    rcases Nat.eq_zero_or_pos E.c with e|e
    · have := h.only_left (t.positive.mpr d) p
      have := ih h.left (by omega)
      omega
    have l := t.positive.mpr d
    have r := u.positive.mpr e
    obtain ⟨x,y,_⟩ := h.budgets l r p
    have i := budget_pos t h.left d (h.left_forced r) p
    have j := budget_pos u h.right e (h.right_forced l) p
    by_cases v : D.c = 1
    · by_cases w : E.c = 1
      · omega
      have := ik h.right (by omega)
      omega
    have := ih h.left (by omega)
    by_cases w : E.c = 1
    · omega
    have := ik h.right (by omega)
    have := h.both_live l r p
    omega

noncomputable def load (D : Diagram) (p : Bool) := D.n + D.A + D.live p

noncomputable def charge (D : Diagram) (b p : Bool) := D.n + D.U b + D.budget b p

theorem load_le (D : Diagram) (b p : Bool) : D.load p ≤ D.charge b p :=
  Nat.add_le_add (Nat.add_le_add_left (D.live_le b) _) (le_max_left ..)

structure Directional (D : Diagram) (p : Bool) : Prop where
  bound : ∀ b, D.Forced b → 4*D.c ≤ D.charge b p
  mixed : ∀ b, D.Forced b → 8*D.c ≤ D.charge b p + D.load p + 2
  strict : ∀ b, D.Forced b → D.Forced (!b) → D.load p < D.charge b p →
    8*D.c + 1 ≤ D.charge b p + D.load p
  large : 2 ≤ D.c → 4*D.c ≤ D.load p + 2

theorem Directional.rich (h : 4*D.c ≤ D.load p) : D.Directional p := by
  constructor
  · intro b _; have := D.load_le b p; omega
  · intro b _; have := D.load_le b p; omega
  · intro b _ _ _; omega
  · omega

theorem Directional.single (t : Formula D) (h : D.Active) (c : D.c = 1)
    (v : ∀ b, D.Forced b → D.Forced (!b) → 4 ≤ D.n + D.A) : D.Directional p := by
  have guard (b) (e : D.Forced b) : 1 ≤ D.n := by
    have := (balance t h (by omega)).small c b e
    obtain ⟨i⟩ := t.positive.mpr (by omega)
    obtain ⟨w,hw⟩ := h i
    obtain ⟨u,hu⟩ := e
    have := t.cost_sum w
    have := t.cost_sum u
    by_contra! hlt
    rw [t.zero_unique (w := w) (v := u) true (by omega) (by omega),hu] at hw
    contradiction
  have costs (b) (e : D.Forced b) : 4 ≤ D.charge b p ∧ 2 ≤ D.load p := by
    have i := budget_pos t h (by omega) e false
    have j := budget_pos t h (by omega) e true
    have r := budget_pos t h (by omega) e p
    have := (balance t h (by omega)).small c b e
    have := guard b e
    unfold charge load U
    omega
  constructor
  · intro b e; have := costs b e; omega
  · intro b e; have := costs b e; omega
  · intro b e f _
    have := v b e f
    have i := budget_pos t h (by omega) e false
    have j := budget_pos t h (by omega) e true
    unfold charge load U
    unfold A at *
    cases p <;> unfold budget at * <;> omega
  · omega

theorem Directional.branch (h : (node a D E).Active) (d : Nonempty D.Live)
    (e : Nonempty E.Live) (x : D.Directional p) (y : E.Directional p) :
    (node a D E).Directional p := by
  obtain ⟨hx,hy,hz⟩ := h.branch d e
  obtain ⟨lx,ly,lz⟩ := h.budgets d e p
  have i := h.left_forced e
  have j := h.right_forced d
  have xi := x.bound _ i
  have yi := y.bound _ j
  have xm := x.mixed _ i
  have ym := y.mixed _ j
  have nc : (node a D E).c = D.c + E.c := rfl
  have nn : (node a D E).n = D.n + E.n := rfl
  have xx : D.load p + E.charge (!a) p ≤ (node a D E).load p := by
    unfold charge load
    omega
  have yy : D.charge (!a) p + E.load p ≤ (node a D E).load p := by
    unfold charge load
    omega
  have zz : D.charge (!a) p + E.charge (!a) p ≤ (node a D E).charge (!a) p := by
    unfold charge
    omega
  by_cases hit : (node a D E).Forced a
  · apply rich
    rcases hit.absorber with l|r
    · by_cases s : D.load p < D.charge (!a) p
      · have := x.strict _ i (by simpa using l) s
        omega
      omega
    · by_cases s : E.load p < E.charge (!a) p
      · have := y.strict _ j (by simpa using r) s
        omega
      omega
  have only (b) (hb : (node a D E).Forced b) : b = !a := by
    cases a <;> cases b <;> first | rfl | contradiction
  constructor
  · intro b hb
    rw [only b hb]
    omega
  · intro b hb
    rw [only b hb]
    omega
  · intro b hb hk
    have := only b hb
    have := only _ hk
    cases a <;> cases b <;> contradiction
  · omega

theorem Directional.guard (t : Formula D) (h : D.Active) (c : D.c = E.c)
    (u : Formula E) (i : E.Active) (d : 0 < E.c) (k : E.Directional p)
    (v : E.n + E.A + 2 ≤ D.n + D.A) (w : E.live p ≤ D.live p)
    (m : ∀ b, D.Forced b → D.Forced (!b) → ∃ s, E.Forced s) : D.Directional p := by
  by_cases e : E.c = 1
  · apply single t h (c.trans e)
    intro b hb hnb
    obtain ⟨s,hs⟩ := m b hb hnb
    have := (balance u i d).small e s hs
    omega
  have := k.large (by omega)
  apply rich
  unfold load at *
  omega

theorem directional (t : Formula D) (h : D.Active) (c : 0 < D.c) (p : Bool) :
    D.Directional p := by
  induction t with
  | outer => exact False.elim (Nat.lt_irrefl 0 c)
  | inner s =>
    apply Directional.single (.inner s) h rfl
    rintro b ⟨w,e⟩
    simp [inner] at e
  | @node a D E t u ih ik =>
    change 0 < D.c + E.c at c
    have neutral (b) (i : (node a D E).Forced b) (j : (node a D E).Forced (!b)) :
        (node a D E).Forced (!a) := by
      cases a <;> cases b <;> first | exact i | exact j
    rcases Nat.eq_zero_or_pos D.c with d|d
    · have e : 0 < E.c := by omega
      have g := h.guard_left (u.positive.mpr e) t d
      have x := h.only_right (u.positive.mpr e) p
      apply Directional.guard (.node a t u) h (by change D.c + E.c = E.c; omega)
        u h.right e (ik h.right e)
      · change E.n + E.A + 2 ≤ D.n + E.n + _
        omega
      · omega
      · exact fun b i j => ⟨_,(neutral b i j).neutral.2⟩
    rcases Nat.eq_zero_or_pos E.c with e|e
    · have g := h.guard_right (t.positive.mpr d) u e
      have x := h.only_left (t.positive.mpr d) p
      apply Directional.guard (.node a t u) h (by change D.c + E.c = D.c; omega)
        t h.left d (ih h.left d)
      · change D.n + D.A + 2 ≤ D.n + E.n + _
        omega
      · omega
      · exact fun b i j => ⟨_,(neutral b i j).neutral.1⟩
    exact Directional.branch h (t.positive.mpr d) (u.positive.mpr e)
      (ih h.left d) (ik h.right e)

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
