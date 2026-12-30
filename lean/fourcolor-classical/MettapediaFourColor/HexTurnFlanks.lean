import MettapediaFourColor.HexTurnBranch

/-!
# The parity of unequal flanks at an arbitrary marked vertex
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open FourColor.Augment.Local.Port.Wheel.Parallel
open FourColor.Augment.Local.Port.Dual.Moment
open FourColor.Augment.Local.Port.Dual
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {l r p q : V → F2} {x y u v : V} {z : Fin 5 → V} {c : F2}

variable {n : ℕ} [NeZero n] {a : Fin n → V}

theorem flanks (o : RimAt R x a) (i : Fin n) :
    EqualSides R r x (a i) ↔ r (a (i - 1)) = r (a (i + 1)) := by
  have b : ExceptionalCoreOrientation.Corner R x (a i) (a (i - 1)) := by
    simpa only [sub_add_cancel] using o.order (i - 1)
  refine ⟨?_,fun e => ⟨_,_,b,o.order i,e⟩⟩
  rintro ⟨u,v,c,d,h⟩
  rw [Plate.distinct_next R b c,corner_left_unique (o.order i) d,h]

def DifferentFlanks (R : Data G) (l r : V → F2) (x y : V) :=
  Mark l r y ∧ ¬ EqualSides R r x y

theorem turn_parity (b : Fin n → F2) (m : Fin n → Prop)
    (apart : ∀ i, m i → m (i + 1) → False)
    (steady : ∀ i, ¬ m i → ¬ m (i + 1) → b i ≠ b (i + 1)) :
    ∑ i, (if m i ∧ b (i - 1) ≠ b (i + 1) then (1 : F2) else 0) = (n : F2) := by
  let d (i : Fin n) := b i + b (i + 1) + 1
  let left (i : Fin n) := if m i then d (i - 1) else 0
  let right (i : Fin n) := if m i then d i else 0
  have vertex (i) : (if m i ∧ b (i - 1) ≠ b (i + 1) then (1 : F2) else 0) =
      left i + right i := by
    by_cases h : m i
    · simp only [left,right,h,ite_true,true_and,d,sub_add_cancel]
      have cancel : ∀ u v w : F2, u + v + 1 + (v + w + 1) = u + w := by decide +kernel
      rw [cancel]
      split
      · exact ((f2_add_eq_one_iff_ne _ _).mpr ‹_›).symm
      next eq => rw [not_not.mp eq,zmod2_add_self]
    simp [h,left,right]
  have arc (i) : right i + left (i + 1) = d i := by
    by_cases h : m i
    · simp [right,left,h,show ¬ m (i + 1) from apart i h]
    by_cases k : m (i + 1)
    · simp [right,left,h,k]
    simp only [right,left,h,k,ite_false,d,(f2_add_eq_one_iff_ne _ _).mpr (steady i h k),
      zmod2_add_self,add_zero]
  have shift (f : Fin n → F2) : ∑ i, f (i + 1) = ∑ i, f i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin n)) f
  simp_rw [vertex]
  rw [Finset.sum_add_distrib,add_comm,← shift left,← Finset.sum_add_distrib]
  simp_rw [arc,d]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,shift,zmod2_add_self,zero_add]
  simp

/-- Count unequal pairs of flanks. Every unmarked arc alternates and
every complete circuit has even parity. -/
theorem Web.turns [G.LocallyFinite] (h : Web G l r) (tri : Triangular R) (dx : Mark l r x)
    (o : RimAt R x a) :
    ∑ i, (if DifferentFlanks R l r x (a i) then (1 : F2) else 0) = (n : F2) := by
  simp only [DifferentFlanks,flanks o]
  refine turn_parity (fun i => r (a i)) (fun i => Mark l r (a i)) ?_ ?_
  · exact fun i u v => h.thin dx u v (o.spoke i) (o.edge tri i) (o.spoke _).symm
  exact fun i u v => h.edge dx (o.spoke i) (o.edge tri i) (o.spoke _)
    (Classical.byContradiction u) (Classical.byContradiction v)

omit [NeZero n] in
/-- At odd degree, two unequal pairs of flanks force a third. -/
theorem third_turn {f : Fin n → Prop} {i j : Fin n} (odd : Odd n)
    (sum : ∑ k, (if f k then (1 : F2) else 0) = (n : F2))
    (fi : f i) (fj : f j) (ne : i ≠ j) : ∃ k, f k ∧ k ≠ i ∧ k ≠ j := by
  by_contra! no
  have two (k : Fin n) : (if f k then (1 : F2) else 0) =
      (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
    by_cases first : k = i
    · subst k
      simp [fi,ne]
    by_cases second : k = j
    · subst k
      simp [fj,ne.symm]
    have h : ¬ f k := fun d => second (no k d first)
    simp [first,second,h]
  simp_rw [two] at sum
  have e : (n : F2) = 0 := by
    rw [← sum,Finset.sum_add_distrib]
    simp [zmod2_add_self]
  rw [ZMod.natCast_eq_zero_iff] at e
  exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr e)

end
end FourColor.HexTurn
