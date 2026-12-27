import MettapediaFourColor.LocalPortHaloUnique

/-!
# An obstruction running around the whole belt

Omitting one of the four colours forces a period of three in the
alternating word along the two rims. Consecutive triples share two
letters, so the two outside letters agree.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces EndPiece
variable {I : Type} {s : Equiv.Perm I} {i j : I}

structure Belt (s : Equiv.Perm I) (a b : I → Ink) : Prop where
  top : ∀ i, a i ≠ a (s i)
  bottom : ∀ i, b i ≠ b (s i)
  straight : ∀ i, a i ≠ b i
  slant : ∀ i, a (s i) ≠ b i

variable {a b : I → Ink} {d : Ink}

theorem third : ∀ h j k v w : Ink, j ≠ k → j ≠ h → k ≠ h →
    v ≠ h → v ≠ j → v ≠ k → w ≠ h → w ≠ j → w ≠ k → v = w := by decide +kernel

theorem Belt.period (f : Belt s a b) (ha : ∀ i, a i ≠ d) (hb : ∀ i, b i ≠ d) (i : I) :
    a (s (s (s i))) = a i := by
  have one (j) : b (s j) = a j :=
    third d (a (s j)) (b j) _ _ (f.slant j) (ha _) (hb _) (hb _)
      (f.straight _).symm (f.bottom _).symm (ha _) (f.top _) (f.straight _)
  have two (j) : a (s (s j)) = b j :=
    third d (a (s j)) (b (s j)) _ _ (f.straight _) (ha _) (hb _) (ha _)
      (f.top _).symm (f.slant _) (hb _) (f.slant _).symm (f.bottom _)
  exact (two (s i)).trans (one i)

theorem Belt.lap (f : Belt s a b) (ha : ∀ i, a i ≠ d) (hb : ∀ i, b i ≠ d)
    (i : I) (k : ℕ) : a ((s ^ (3*k)) i) = a i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 3*(k+1) = 1+(1+(1+3*k)) by omega]
    simp only [pow_add,pow_one,Equiv.Perm.mul_apply,f.period ha hb,ih]

theorem Belt.all {n : ℕ} (f : Belt s a b) (lap : (s ^ n) i = i) (gap : n % 3 ≠ 0)
    (d : Ink) : ∃ j, a j = d ∨ b j = d := by
  by_contra! h
  have q := f.lap (d := d) (fun j => (h j).1) (fun j => (h j).2) i
  apply f.top i
  by_cases r : n % 3 = 1
  · have eq := q (2*(n/3)+1)
    rw [show 3*(2*(n/3)+1) = 1+(n+n) by omega,pow_add,pow_one,pow_add,
      Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,lap,lap] at eq
    exact eq.symm
  have eq := q (n/3+1)
  rw [show 3*(n/3+1) = 1+n by omega,pow_add,pow_one,Equiv.Perm.mul_apply,lap] at eq
  exact eq.symm

theorem full_lap (n : ℕ) :
    ((FiniteAntiprism.cycle n) ^ (n+5)) (0 : Fin (n+5)) = 0 := by
  let s := FiniteAntiprism.cycle n
  have run (k : ℕ) : ((s ^ k) 0).val = k % (n+5) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      have next (j : Fin (n+5)) : (s j).val = (j.val+1) % (n+5) := by
        simp [s,FiniteAntiprism.cycle,finRotate_apply,Fin.val_add]
      rw [next,ih,Nat.mod_add_mod]
  exact Fin.ext ((run (n+5)).trans (Nat.mod_self _))
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
