import MettapediaFourColor.LocalPortPalette

/-!
# A forced path uses addition in the Klein group

Use colour zero at the centre. The next petal avoids the
preceding petal and one other nonzero colour. If the preceding
colour is that other colour, two choices become available, and
two choices persist all the way to the end. Consequently a path
blocked by its far endpoint had no choice at any stage.
-/
namespace FourColor.Augment.Local.Port.Wheel.Ribbon
open Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {n : ℕ} {a x y : ℕ → Ink} {u v : Ink}

structure Run (n : ℕ) (a x : ℕ → Ink) : Prop where
  live : ∀ i ≤ n, x i ≠ 0
  next : ∀ i < n, x i ≠ x (i+1)
  clear : ∀ i < n, x (i+1) ≠ a i

def Joins (n : ℕ) (a : ℕ → Ink) (u v : Ink) :=
  ∃ x, Run n a x ∧ x 0 = u ∧ x n ≠ v

structure Forced (n : ℕ) (a x : ℕ → Ink) : Prop extends Run n a x where
  law : ∀ i < n, x (i+1) = x i + a i

theorem agree (p : Forced n a x) (q : Forced n a y) (start : x 0 = y 0) :
    ∀ i ≤ n, x i = y i := by
  intro i
  induction i with
  | zero => exact fun _ => start
  | succ i ih =>
    intro h
    rw [p.law i h,q.law i h,ih (by omega)]

def snoc (x : ℕ → Ink) (n : ℕ) (v : Ink) (i : ℕ) :=
  if i ≤ n then x i else v

theorem Run.extend (p : Run n a x) (live : v ≠ 0) (clear : v ≠ a n) (edge : x n ≠ v) :
    Run (n+1) a (snoc x n v) := by
  constructor
  · intro i hi
    unfold snoc
    split
    · exact p.live i (by omega)
    exact live
  · intro i hi
    rw [snoc,ite_eq_left (by omega),snoc]
    split
    · exact p.next i (by omega)
    have : i = n := by omega
    exact this ▸ edge
  intro i hi
  rw [snoc]
  split
  · exact p.clear i (by omega)
  have : i = n := by omega
  exact this ▸ clear

theorem extend_forced (p : Forced n a x)
    (live : v ≠ 0) (ne : a n ≠ 0) (eq : v = x n + a n) :
    Forced (n+1) a (snoc x n v) := by
  have good : ∀ r s t : Ink, r ≠ 0 → s ≠ 0 → t = r+s → t ≠ s ∧ r ≠ t := by decide +kernel
  obtain ⟨c,e⟩ := good _ _ _ (p.live n le_rfl) ne eq
  refine ⟨p.toRun.extend live c e,?_⟩
  intro i hi
  rw [snoc,snoc,ite_eq_left (show i ≤ n by omega)]
  split
  · exact p.law i (by omega)
  have : i = n := by omega
  exact this ▸ eq

theorem forced (hu : u ≠ 0) (hv : v ≠ 0) (valid : ∀ i < n, a i ≠ 0)
    (block : ¬ Joins n a u v) : ∃ x, Forced n a x ∧ x 0 = u ∧ x n = v := by
  induction n generalizing v with
  | zero =>
    have p : Run 0 a (fun _ => u) := ⟨fun _ _ => hu,fun _ h => by omega,fun _ h => by omega⟩
    exact ⟨_,⟨p,fun _ h => by omega⟩,rfl,Classical.byContradiction fun h => block ⟨_,p,rfl,h⟩⟩
  | succ n ih =>
    have prev (t : Ink) (ht : t ≠ 0) (diff : t ≠ v) (off : t ≠ a n) :
        ∃ x, Forced n a x ∧ x 0 = u ∧ x n = t := by
      apply ih ht (fun i hi => valid i (by omega))
      rintro ⟨x,p,start,last⟩
      exact block ⟨_,p.extend ht off last,by simpa [snoc] using start,by simpa [snoc] using diff⟩
    obtain ⟨t,ht,diff,off⟩ := (show ∀ v b : Ink,
      ∃ t : Ink, t ≠ 0 ∧ t ≠ v ∧ t ≠ b by decide +kernel) v (a n)
    obtain ⟨x,p,start,_⟩ := prev t ht diff off
    have unique (s : Ink) (hs : s ≠ 0) (ds : s ≠ v) (os : s ≠ a n) : x n = s := by
      obtain ⟨y,q,first,finish⟩ := prev s hs ds os
      exact (agree p q (start.trans first.symm) n le_rfl).trans finish
    have law : v = x n + a n := (show ∀ v b c : Ink, v ≠ 0 → b ≠ 0 →
      (∀ s : Ink, s ≠ 0 → s ≠ v → s ≠ b → c = s) → v = c+b by decide +kernel)
        _ _ _ hv (valid n (Nat.lt_succ_self n)) unique
    exact ⟨_,extend_forced p hv (valid n (Nat.lt_succ_self n)) law,
      by simpa [snoc] using start,by simp [snoc]⟩

end
end FourColor.Augment.Local.Port.Wheel.Ribbon
