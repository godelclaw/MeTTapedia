import MettapediaFourColor.LocalPortArcRule

/-!
# Keeping any selection of petals in one exterior
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n k s : ℕ} [NeZero k] [NeZero s]
namespace MultiArc

/-- A retained petal is a single vertex of the smaller boundary.
When its predecessor is removed an outside corner precedes that vertex. -/
def offset (keep : Index n → Bool) (i : Index n) : ℕ :=
  if keep (i-1) then 0 else 1

structure Plan (keep : Index n → Bool) (O : Layout n s) : Prop where
  order : O.Ordered
  fixed : ∀ i, keep i → O.width i = offset keep i + 1

structure Align (keep : Index n → Bool) (O : Layout n s) (L : Layout n k) : Prop
    extends Plan keep O where
  full : L.Ordered
  same : ∀ i, keep i = false → L.width i = O.width i

theorem Plan.fit {keep : Index n → Bool} {O : Layout n s}
    (plan : Plan keep O) (u : Index n → ℕ) (pos : ∀ i, 0 < u i)
    (same : ∀ i, keep i = false → u i = O.width i) :
    ∃ k : ℕ, ∃ _nz : NeZero k, ∃ L : Layout n k, L.width = u ∧ Align keep O L := by
  let k := ∑ i, u i
  have large : 0 < k := Finset.sum_pos (fun i _ => pos i) Finset.univ_nonempty
  have _ : NeZero k := ⟨large.ne'⟩
  have fits : Row.Fits u k := ⟨pos,rfl⟩
  exact ⟨k,inferInstance,Row.shell u k,rfl,plan,Row.ordered fits,same⟩

/-- A boundary step is named by its starting slot. -/
theorem owner {O : Layout n s} (ord : O.Ordered) {i j : Index n} {u t : ℕ}
    (hu : u < O.width i) (ht : t < O.width j) (eq : O.slot i u = O.slot j t) :
    i = j ∧ u = t := by
  have h : (⟨i,⟨u,hu⟩⟩ : O.Owner) = ⟨j,⟨t,ht⟩⟩ := by
    apply ord.exact_order.injective
    change O.slot i (u+1) = O.slot j (t+1)
    rw [Layout.step,Layout.step,eq]
  exact ⟨congrArg Sigma.fst h,congrArg (fun w : O.Owner => w.2.val) h⟩

variable {keep : Index n → Bool} {O : Layout n s} {L : Layout n k}

def pin (keep : Index n → Bool) (O : Layout n s) (i : Index n) :=
  O.slot i (offset keep i)

def address (keep : Index n → Bool) (L : Layout n k)
    (i : Index n) (r : ℕ) : Index n ⊕ Fin k :=
  if keep i ∧ r = offset keep i then .inl i else .inr (L.slot i r)

theorem read_bound (al : Align keep O L) {i : Index n} {r : ℕ} (h : r < O.width i)
    (outside : ¬ (keep i ∧ r = offset keep i)) : r < L.width i := by
  cases t : keep i
  · rwa [al.same i t]
  have lt := al.full.positive i
  have k := al.fixed i t
  have ne : r ≠ offset keep i := fun m => outside ⟨t,m⟩
  unfold offset at k ne
  split_ifs at k ne <;> omega

end MultiArc
end
end FourColor.Augment.Local.Port.Wheel
