import MettapediaFourColor.LocalPortFiveSelect
import MettapediaFourColor.LocalPortMomentDistinct

/-!
# Alternating pentagons along an odd rim

On an odd rim remove the vertices in odd positions, assuming each has
degree five. In *every* exterior Kempe class at least one of the removed
vertices can be restored. The proposed repeats tie together all even
positions. The last of these is adjacent to the first.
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
  {h : W} {p : W → Ink} {n : ℕ} {l : Fin (2 * n + 1) → W}

private theorem up (i : Fin (2 * n + 1)) (hi : i.val < 2 * n) :
    (i + 1).val = i.val + 1 := by
  have ne : i ≠ Fin.last (2 * n) := fun e => by rw [e,Fin.val_last] at hi; omega
  rw [Fin.val_add_one,ite_eq_right ne]

variable [DecidableEq W]

def alternate (l : Fin (2 * n + 1) → W) :=
  (Finset.univ.filter fun i : Fin (2 * n + 1) => i.val % 2 = 1).image l

theorem on_rim (a : Function.Injective l) (i) :
    l i ∈ alternate l ↔ i.val % 2 = 1 := by
  simp only [alternate,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,a.eq_iff]
  simp

private theorem next_even {i j : Fin (2 * n + 1)} (a : i.val % 2 = 1) (b : j.val % 2 = 1) :
    i + 1 ≠ j := by
  rintro rfl
  rw [up i (by omega)] at b
  omega

variable [Finite W] [G.LocallyFinite]

theorem odd_trace (d : Triple.Atlas R) (r : RimAt R h l)
    (five : ∀ i : Fin (2 * n + 1), i.val % 2 = 1 → G.degree (l i) = 5) :
    ∃ z, Family R (alternate l) z ∧
      (erase G (· ∈ alternate l)).Adj (l 0) (l (Fin.last (2 * n))) ∧
      Tied (alternate l) z (l 0) (l (Fin.last (2 * n))) := by
  let a := fun x => l (Function.invFun l x + 1)
  have read (i) : a (l i) = l (i+1) := by
    unfold a
    rw [Function.leftInverse_invFun r.dist i]
  refine (family (s := alternate l) d.geo ?_ ?_ a ?_).elim ?_
  rotate_left 3
  · rintro z ⟨f,b⟩
    have eq (i : Fin (2 * n + 1)) (ix : i.val < 2 * n) (even : i.val % 2 = 0) :
        Tied (alternate l) z (l i) (l (i+1+1)) := by
      have m := (on_rim r.dist (i+1)).mpr (by rw [up i ix]; omega)
      have j := f.rim _ m
      have e : z (l (i+1)) 0 = l (i+1+1) := (b _ m).trans (read (i+1))
      have c := Corner.rotate R d.geo.triangular (Corner.rotate R d.geo.triangular (r.order (i+1)))
      have one : z (l (i+1)) 1 = h := by
        have o : Corner R (l (i+1)) (z (l (i+1)) 1) (z (l (i+1)) 0) := j.order 0
        rw [e] at o
        exact corner_left_unique o c
      have two : z (l (i+1)) 2 = l i := by
        have o : Corner R (l (i+1)) (z (l (i+1)) 2) (z (l (i+1)) 1) := j.order 1
        rw [one] at o
        exact corner_left_unique o (Corner.rotate R d.geo.triangular (r.order i))
      exact .symm _ _ (.rel _ _ ⟨_,m,e.symm,two.symm⟩)
    have path (k : ℕ) (hk : k ≤ n) :
        Tied (alternate l) z (l 0) (l ⟨2 * k,by omega⟩) := by
      induction k with
      | zero => exact .refl _
      | succ k ih =>
        let j : Fin (2 * n + 1) := ⟨2 * k,by omega⟩
        have lt : j.val < 2 * n := by dsimp [j]; omega
        have endpt : j+1+1 = (⟨2 * (k+1),by omega⟩ : Fin (2 * n + 1)) := by
          apply Fin.ext
          have a' := up j lt
          rw [up _ (by rw [a']; dsimp [j]; omega),a']
          dsimp [j]
          omega
        have e := eq j lt (by dsimp [j]; omega)
        rw [endpt] at e
        exact .trans _ _ _ (ih (by omega)) e
    have e := r.edge d.geo.triangular (Fin.last (2 * n))
    rw [Fin.last_add_one] at e
    refine ⟨z,f,⟨?_,?_,e.symm⟩,path n le_rfl⟩
    · change l 0 ∉ alternate l
      rw [on_rim r.dist]
      simp
    · change l (Fin.last (2 * n)) ∉ alternate l
      rw [on_rim r.dist,Fin.val_last]
      omega
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact five i (Finset.mem_filter.mp hi).2
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    exact r.no_chord d.geo i j (next_even (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mp hj).2) (next_even (Finset.mem_filter.mp hj).2
      (Finset.mem_filter.mp hi).2)
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rw [read]
    exact r.edge d.geo.triangular i

theorem odd_rim (d : Triple.Atlas R) (r : RimAt R h l)
    (five : ∀ i : Fin (2 * n + 1), i.val % 2 = 1 → G.degree (l i) = 5)
    (ok : Vertex.Proper (erase G (· ∈ alternate l)) p) : Fill G (alternate l) p := by
  obtain ⟨z,f,e,t⟩ := odd_trace d r five
  exact f.close d ok e t

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
