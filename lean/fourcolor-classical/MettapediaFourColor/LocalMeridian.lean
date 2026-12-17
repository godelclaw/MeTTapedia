import MettapediaFourColor.LocalBarrier
import MettapediaFourColor.LocalBarrel

/-!
# A change of quantifiers on the same cylinders

An offset wire matching on the first meridian leaves the two poles of
that meridian free. There is a legal choice of signs for both this
matching and the full wire matching. Slides work, but strict descent
must flip at least the length of the meridian in one step.
-/
namespace FourColor.Augment.Local.Barrel
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {k : ℕ} {x y : V k}

def start (k : ℕ) : V k := (0,0)
def stop (k : ℕ) : V k := (Fin.last (2 * k + 3),0)

theorem conn (k : ℕ) : (graph k).Connected := by
  have cap_path (j : ℕ) (u : j < 6) : (graph k).Reachable (start k) (point k 0 j) := by
    induction j with
    | zero => exact ⟨.nil⟩
    | succ j ih =>
      apply (ih (by omega)).trans
      apply Adj.reachable
      exact (rings k).along 0 j (by omega) (by exact u)
  have path (i j : ℕ) (di : i ≤ 2 * k + 3) (dj : j < 6) :
      (graph k).Reachable (start k) (point k i j) := by
    induction i with
    | zero => exact cap_path j dj
    | succ i ih =>
      have l := at_point (d := i) (k := k) (by omega) dj
      have r := at_point di dj
      exact (ih (by omega)).trans (column (by rw [r.1,l.1]) (l.2.trans r.2.symm)).reachable
  have all (x : V k) : (graph k).Reachable (start k) x := by
    have d : dep x ≤ 2 * k + 3 := Nat.le_of_lt_succ x.1.isLt
    have e := at_point d x.2.isLt
    have a := path _ _ d x.2.isLt
    rwa [coord (y := x) e.1 e.2] at a
  exact ⟨fun x y => (all x).symm.trans (all y)⟩

theorem far (k : ℕ) : 2 * k + 3 ≤ (graph k).dist (start k) (stop k) := by
  have dist {x y : V k} (p : (graph k).Walk x y) : dep y ≤ dep x + p.length := by
    induction p with
    | nil => simp
    | cons h _ ih => rw [Walk.length_cons]; have := step h; omega
  obtain ⟨p,h⟩ := (conn k (start k) (stop k)).exists_walk_length_eq_dist
  rw [← h]
  simpa [dep,start,stop] using dist p

def offset (k : ℕ) : SimpleGraph (V k) where
  Adj x y := col x = col y ∧ dep x ≠ dep y ∧
    ((col x = 0 ∧ ht x = ht y) ∨ (col x ≠ 0 ∧ dep x/2 = dep y/2))
  symm := by
    constructor
    rintro x y ⟨a,b,c⟩
    exact ⟨a.symm,Ne.symm b,c.imp (fun d => ⟨a ▸ d.1,d.2.symm⟩)
      (fun d => ⟨a ▸ d.1,d.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.2.1 rfl⟩

def paint (x : V k) : F2 := (pos x : F2) + if ht x = 0 then 0 else 1

theorem stripe (a : col x = 0) : paint x = (dep x : F2) := by
  unfold paint pos
  rw [a]
  unfold cap ht
  split_ifs <;> simp only [← Nat.cast_one (R := F2),← Nat.cast_zero (R := F2),
    ← Nat.cast_add,ZMod.natCast_eq_natCast_iff,Nat.ModEq] <;> try omega
  all_goals unfold dep at *; omega

theorem opposite (e : strip x y) : paint x ≠ paint y := by
  unfold paint
  rw [e.1,Ne,add_left_inj]
  have z := (len_ok k (ht x)).2.2
  exact e.2.elim (fun d => d.parity z) (fun d => (d.parity z).symm)

theorem ready (k : ℕ) : State (graph k) (vertical (graph k) ht) paint :=
  ⟨fun _ _ h => h.1,fun i _ _ a b => ((rings k).wire i).unique a b,
   fun _ _ h u => opposite (aux_iff.mp ⟨h,Classical.byContradiction fun t => u ⟨h,t⟩⟩)⟩

theorem legal (k : ℕ) : State (graph k) (offset k) paint := by
  constructor
  · rintro x y ⟨a,b,r⟩
    unfold ht at r
    rcases lt_or_gt_of_ne b with d|d
    · exact column (by omega) a
    exact (column (by omega) a.symm).symm
  · rintro x y z ⟨a,b,r⟩ ⟨u,v,s⟩
    unfold ht at r s
    exact coord (by omega) (a.symm.trans u)
  intro x y e out
  rcases e with w|s
  · by_cases d : col x = 0
    · rw [stripe d,stripe (w.1.symm.trans d),Ne,ZMod.natCast_eq_natCast_iff,Nat.ModEq]
      unfold wire at w
      omega
    exact (out ⟨w.1,w.2.2,.inr ⟨d,w.2.1⟩⟩).elim
  exact opposite s

theorem gap (k : ℕ) : Gap (offset k) (start k) (stop k) := by
  constructor
  · intro h
    have z := congrArg dep h
    change 0 = 2 * k + 3 at z
    omega
  intro x
  constructor
  · intro f
    have d : col x = 0 := by
      by_contra u
      obtain ⟨y,e⟩ := ((rings k).wire x).exists
      have w := wire_iff.mp e
      exact f y ⟨w.1,w.2.2,.inr ⟨u,w.2.1⟩⟩
    by_cases a : dep x = 0
    · exact .inl (coord a d)
    by_cases b : dep x = 2 * k + 3
    · exact .inr (coord b d)
    -- The other depth in this row is 2h if this one is odd.
    let j := 2*ht x - (dep x+1)%2
    have u : j ≤ 2 * k + 3 := by unfold j ht dep; unfold dep at a b; omega
    obtain ⟨r,s⟩ := at_point (j := 0) u (by decide)
    apply (f (point k j 0) _).elim
    refine ⟨d.trans s.symm,?_,.inl ⟨d,?_⟩⟩
    · rw [r]; unfold j ht; omega
    unfold ht
    rw [r]
    unfold j ht
    omega
  rintro (rfl|rfl) y ⟨_,u,v⟩ <;> simp only [start,stop,col,dep,ht,Fin.val_zero,
    Fin.val_last] at u v <;> omega

theorem slide_home (k : ℕ) :
    ∃ b, value b = 0 ∧ NeutralPath (Touching (graph k)) (now (legal k)) b := by
  obtain ⟨_,t,h,d⟩ := optimize (legal k)
  have l := minimum (ready k)
  have a : rank (vertical (graph k) ht) = 0 := by simp [rank,(rings k).finished]
  exact ⟨now t,h.trans (Nat.eq_zero_of_le_zero (l.trans_eq a)),d⟩

theorem strict_lower {w r : ℕ} {b : Actual (graph k)} (z : value b = 0) :
    (StrictPath (Width w) (now (legal k)) b → 2 * k + 3 ≤ w) ∧
    (StrictPath (Radius (graph k) r) (now (legal k)) b → 2 * k + 3 ≤ 2 * r) :=
  ⟨fun p => (far k).trans (Gap.width (a := now (legal k)) (gap k) (conn k) p z),
   fun p => (far k).trans (Gap.radius (a := now (legal k)) (gap k) (conn k) p z)⟩

end
end FourColor.Augment.Local.Barrel
