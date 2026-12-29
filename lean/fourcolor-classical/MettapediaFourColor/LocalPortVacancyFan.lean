import MettapediaFourColor.LocalPortVacancySheet

/-!
# Passing between incident edges inside a region

If a vertex has at most one neighbour outside the region, cut its
cyclic list there. All remaining neighbours form a path, so all
incident edges inside the region belong to the same sheet.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

variable {n : ℕ} [NeZero n] {z : Fin n → W} {i j : Fin n} {v : W}

theorem positions {P : Fin n → Prop} (long : 1 < n) (openAt : ∀ i, i ≠ 0 → P i)
    (hi : P i) (hj : P j) {Q : Fin n → Prop}
    (step : ∀ k, P k → P (k+1) → (Q k ↔ Q (k+1))) : Q i ↔ Q j := by
  let first : Fin n := ⟨1,long⟩
  have cmp (k : ℕ) (l : 0 < k) (r : k < n) : Q ⟨k,r⟩ ↔ Q first := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : k = 0
      · subst k; rfl
      have kn : k < n := by omega
      let a : Fin n := ⟨k,kn⟩
      have add : a + 1 = (⟨k+1,r⟩ : Fin n) := by
        apply Fin.ext
        simp [a,Fin.val_add,Nat.mod_eq_of_lt long,Nat.mod_eq_of_lt r]
      have m := step a (openAt a (fun e => h (congrArg Fin.val e)))
        (openAt _ (by rw [add]; intro e; have := congrArg Fin.val e; simp at this))
      rw [add] at m
      exact m.symm.trans (ih (by omega) kn)
  have link (k : Fin n) (m : P k) : Q k ↔ Q first := by
    by_cases zero : k = 0
    · subst k
      have eq : (0 : Fin n) + 1 = first := by
        apply Fin.ext
        simp [first,Fin.val_add,Nat.mod_eq_of_lt long]
      have free : P first := openAt _ (by intro e; have := congrArg Fin.val e; simp [first] at this)
      have a := step 0 m (by rw [eq]; exact free)
      rwa [eq] at a
    exact cmp k.val (Nat.pos_of_ne_zero (fun e => zero (Fin.ext e))) k.isLt
  exact (link i hi).trans (link j hj).symm

variable [G.LocallyFinite]

theorem fan_from (rim : RimAt R x z) (tri : Triangular R)
    (long : 1 < n) (openAt : ∀ i, i ≠ 0 → z i ∈ s)
    (hi : z i ∈ s) (hj : z j ∈ s) :
    Sheet G s x (z i) x (z j) := by
  have step (k : Fin n) (a : z k ∈ s) (b : z (k + 1) ∈ s) :
      Sheet G s x (z i) x (z k) ↔ Sheet G s x (z i) x (z (k+1)) :=
    ⟨fun h => h.turn b (rim.spoke _) (rim.edge tri k),
     fun h => h.turn a (rim.spoke _) (rim.edge tri k).symm⟩
  exact (positions (P := fun k => z k ∈ s)
    (Q := fun k => Sheet G s x (z i) x (z k)) long openAt hi hj step).mp .start

theorem cross_fan (rim : RimAt R x z) (tri : Triangular R) (long : 1 < n)
    (outside : ∀ i, G.Adj x i → i ∉ s → ∀ j, G.Adj x j → j ∉ s → i = j)
    (my : y ∈ s) (mv : v ∈ s) (e : G.Adj x y) (a : G.Adj x v) :
    Sheet G s x y x v := by
  have atMost : ∃ k, ∀ j, j ≠ k → z j ∈ s := by
    by_cases h : ∃ k, z k ∉ s
    · obtain ⟨k,h⟩ := h
      exact ⟨k,fun j ne => Classical.byContradiction fun m =>
        ne (rim.dist (outside _ (rim.spoke j) m _ (rim.spoke k) h))⟩
    exact ⟨0,fun j _ => Classical.byContradiction fun m => h ⟨j,m⟩⟩
  obtain ⟨k,m⟩ := atMost
  obtain ⟨i,rfl⟩ := (rim.add k).covers e
  obtain ⟨j,rfl⟩ := (rim.add k).covers a
  exact fan_from (i := i) (j := j) (rim.add k) tri long
    (fun u nz => m (u + k) (fun h => nz (add_right_cancel (h.trans (zero_add _).symm)))) my mv

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
