import MettapediaFourColor.LocalPortJoint

/-!
# Inserting positions in a cyclic boundary

The injection preserves the linear order beginning at position zero.
Each step of the old circle is replaced by a nonempty interval of new
steps. A change of bit in that interval either has a companion there
or is the only change, in which case the old endpoints differ.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {k l : ℕ} [NeZero k] [NeZero l] {W : Type} {H : SimpleGraph W} {z : Fin k → W}

structure Insertion (k l : ℕ) where
  pos : Fin k → Fin l
  block : Fin l → Fin k
  bound : ∀ i j, pos i ≤ j ↔ i ≤ block j
  left : ∀ i, block (pos i) = i

namespace Insertion
variable (I : Insertion k l)
open Fin.NatCast

theorem first : I.pos 0 = 0 := le_antisymm ((I.bound _ _).mpr (Fin.zero_le _)) (Fin.zero_le _)

omit [NeZero k] [NeZero l] in
theorem mono : StrictMono I.pos := by
  intro i j h
  exact lt_of_not_ge (fun e => h.not_ge ((I.left i) ▸ (I.bound j _).mp e))

omit [NeZero k] [NeZero l] in
theorem inside (i j : Fin l) (x : Fin k) :
    between i j (I.pos x) ↔ between (I.block i) (I.block j) x := by
  simp only [between,← not_le,I.bound]

def finish (x : Fin k) : ℕ :=
  if x.val + 1 < k then (I.pos (x + 1)).val else l

theorem limits (x : Fin k) :
    (I.pos x).val < I.finish x ∧ I.finish x ≤ l ∧
    (I.finish x : Fin l) = I.pos (x + 1) := by
  unfold finish
  split
  next h =>
    have u : x < x + 1 := by
      change x.val < (x + 1).val
      rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod,Nat.mod_eq_of_lt h]
      omega
    exact ⟨I.mono u, (I.pos (x + 1)).isLt.le,Fin.cast_val_eq_self _⟩
  next h =>
    have u : x + 1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod,show x.val + 1 = k by omega,
        Nat.mod_self,Fin.val_zero]
    rw [u,I.first]
    exact ⟨(I.pos x).isLt, le_rfl,by simp⟩

omit [NeZero l] in
theorem bounds (x : Fin k) (j : Fin l) : I.block j = x ↔
    (I.pos x).val ≤ j.val ∧ j.val < I.finish x := by
  have left : (I.pos x).val ≤ j.val ↔ x.val ≤ (I.block j).val := I.bound x j
  rw [left]
  unfold finish
  split
  next h =>
    have right : (I.pos (x + 1)).val ≤ j.val ↔ x.val + 1 ≤ (I.block j).val := by
      have t := I.bound (x + 1) j
      change (I.pos (x + 1)).val ≤ j.val ↔ (x + 1).val ≤ (I.block j).val at t
      rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod,Nat.mod_eq_of_lt h] at t
      exact t
    omega
  next => omega

theorem constant (v : Fin l → F2) (x : Fin k) (s t : ℕ)
    (lo : (I.pos x).val ≤ s) (st : s ≤ t) (hi : t ≤ I.finish x)
    (same : ∀ j : Fin l, I.block j = x → s ≤ j.val → j.val < t → v j = v (j + 1)) :
    v (s : Fin l) = v (t : Fin l) := by
  induction t, st using Nat.le_induction with
  | base => rfl
  | succ t st ih =>
    have tl : t < l := lt_of_lt_of_le hi (I.limits x).2.1
    have e := same ⟨t,tl⟩ ((I.bounds _ _).mpr ⟨lo.trans st,hi⟩) st (Nat.lt_succ_self _)
    rw [Nat.cast_add,Nat.cast_one]
    refine (ih (by omega) (fun j h a b => same j h a (by omega))).trans ?_
    have eq : (t : Fin l) = ⟨t,tl⟩ := Fin.ext (Nat.mod_eq_of_lt tl)
    rw [eq]
    exact e

theorem find_jump (v : Fin l → F2) (x : Fin k)
    (jump : v (I.pos x) ≠ v (I.pos (x + 1))) :
    ∃ j, I.block j = x ∧ v j ≠ v (j + 1) := by
  by_contra! same
  have e := I.constant v x _ _ le_rfl (I.limits x).1.le le_rfl
    (fun j h _ _ => same j h)
  rw [Fin.cast_val_eq_self,(I.limits x).2.2] at e
  exact jump e

theorem only_jump (v : Fin l → F2) (i : Fin l)
    (jump : v i ≠ v (i + 1))
    (alone : ∀ j, I.block j = I.block i → v j ≠ v (j + 1) → j = i) :
    v (I.pos (I.block i)) ≠ v (I.pos (I.block i + 1)) := by
  obtain ⟨lo,hi⟩ := (I.bounds (I.block i) i).mp rfl
  have pre := I.constant v (I.block i) _ _ le_rfl lo hi.le
    (fun j e _ h => by_contra fun ne => h.ne (congrArg Fin.val (alone j e ne)))
  have post := I.constant v (I.block i) _ _ (by omega : _ ≤ i.val + 1) hi le_rfl
    (fun j e h _ => by_contra fun ne => (show i.val < j.val from h).ne
      (congrArg Fin.val (alone j e ne).symm))
  rw [Fin.cast_val_eq_self, Fin.cast_val_eq_self] at pre
  rw [Nat.cast_add,Nat.cast_one,Fin.cast_val_eq_self,(I.limits _).2.2] at post
  exact fun h => jump ((pre.symm.trans h).trans post.symm)

end Insertion
end
end FourColor.Augment.Local.Port.Dual
