import MettapediaFourColor.LocalPortReverse
import MettapediaFourColor.LocalPortInsertion

/-!
# Projecting oriented interval strategies to shorter rims

Extra positions need only carry colours. In a block with two
opposite turns the interval between them projects to the empty
move. A turn with no opposite in the block comes from a turn on
the old rim. Its return block contains a turn in the correct
direction. Thus even a strategy that reads the orientation can
be run on the original disk, keeping its entire colouring.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {a : Ink}
  {k : ℕ} [NeZero k] {z : Fin k → W} {i j l r : Fin k}


namespace Insertion
variable {n : ℕ} [NeZero n] (b : Insertion k n)

open Fin.NatCast

private theorem from_start (v : Fin n → F2) (x : Fin k) (s t : ℕ)
    (lo : (b.pos x).val ≤ s) (st : s ≤ t) (hi : t ≤ b.finish x)
    (jump : v (s : Fin n) ≠ v (t : Fin n)) :
    ∃ j, b.block j = x ∧ v j = v (s : Fin n) ∧ v j ≠ v (j+1) := by
  by_contra none
  apply jump
  clear jump
  induction t, st using Nat.le_induction with
  | base => rfl
  | succ t st ih =>
    have tl : t < n := lt_of_lt_of_le hi (b.limits x).2.1
    have mem : b.block (t : Fin n) = x := by
      apply (b.bounds _ _).mpr
      rw [Fin.val_natCast,Nat.mod_eq_of_lt tl]
      exact ⟨lo.trans st,hi⟩
    rw [Nat.cast_add,Nat.cast_one]
    have eq := ih (by omega)
    exact eq.trans (by_contra fun ne => none ⟨_,mem,eq.symm,ne⟩)

theorem opposed (v : Fin n → F2) (t : Fin n) (turn : v t ≠ v (t + 1)) :
    (∃ j, b.block j = b.block t ∧ v t ≠ v j ∧ v j ≠ v (j+1)) ∨
    (v (b.pos (b.block t)) = v t ∧ v (b.pos (b.block t + 1)) = v (t + 1)) := by
  obtain ⟨lo,hi⟩ := (b.bounds _ _).mp (rfl : b.block t = _)
  by_cases pre : v (b.pos (b.block t)) = v t
  · by_cases post : v (b.pos (b.block t + 1)) = v (t + 1)
    · exact .inr ⟨pre,post⟩
    obtain ⟨j,e,h,a⟩ := b.from_start v (b.block t) (t.val+1) _
      (by omega) hi le_rfl (by
        rw [Nat.cast_add,Nat.cast_one,Fin.cast_val_eq_self,(b.limits _).2.2]
        exact Ne.symm post)
    rw [Nat.cast_add,Nat.cast_one,Fin.cast_val_eq_self] at h
    exact .inl ⟨j,e,turn.trans_eq h.symm,a⟩
  obtain ⟨j,e,h,a⟩ := b.from_start v (b.block t) _ t.val le_rfl lo hi.le
    (by simpa only [Fin.cast_val_eq_self] using pre)
  rw [Fin.cast_val_eq_self] at h
  exact .inl ⟨j,e,(Ne.symm pre).trans_eq h.symm,a⟩

omit [NeZero k] [NeZero n] in
theorem project_interval (w : Word n) (a : Ink) (t u : Fin n) :
    interval w a t u ∘ b.pos = interval (w ∘ b.pos) a (b.block t) (b.block u) := by
  funext x
  change (if between t u (b.pos x) then _ else _) = (if between _ _ x then _ else _)
  exact if_congr (b.inside t u x) rfl rfl

theorem oriented [Finite W] (d : PlanarCuts H z) (ok : Vertex.Proper H p)
    {w : Word n} (read : w ∘ b.pos = p ∘ z)
    (nz : a ≠ 0) {t : Fin n} (turn : Turn w a t) :
    ∃ u, bit a (w t) ≠ bit a (w u) ∧ Turn w a u ∧
      ∃ q, Vertex.Route H p q ∧ interval w a t u ∘ b.pos = q ∘ z := by
  let v := bit a ∘ w
  have eq (x) : v (b.pos x) = bit a (p (z x)) := congrArg (bit a) (congrFun read x)
  rcases b.opposed v _ turn with ⟨u,e,r,h⟩|⟨h,f⟩
  · refine ⟨u,r,h,_,.refl,?_⟩
    rw [b.project_interval,e,read]
    funext x
    simp [interval]
  rw [eq] at h f
  have old : Turn (p ∘ z) a (b.block t) := fun e => turn (h.symm.trans (e.trans f))
  obtain ⟨j,rev,out,q,path,result⟩ := d.oriented ok nz old
  obtain ⟨u,e,r,s⟩ := b.from_start v j _ _ le_rfl (b.limits _).1.le le_rfl (by
    rw [Fin.cast_val_eq_self,(b.limits _).2.2,eq,eq]
    exact out)
  rw [Fin.cast_val_eq_self,eq] at r
  refine ⟨u,?_,s,q,path,?_⟩
  · change v t ≠ v u
    rwa [← h,r]
  rw [b.project_interval,e,read,result]

end Insertion


end
end FourColor.Augment.Local.Port.Dual
