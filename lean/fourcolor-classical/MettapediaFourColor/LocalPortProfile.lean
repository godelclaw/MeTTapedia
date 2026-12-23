import MettapediaFourColor.LocalPortRow

/-!
# Comparing wheels with different petal degrees

Align the start of each petal and the initial part of its sector.
The next seam occurs at the end of both sectors. Thus every colour
used by the shorter boundary is also seen in the longer one. The
same hub colour and petal colours work on restriction.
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
variable {n k : ℕ} [NeZero k]
variable {l : ℕ} [NeZero l]

namespace Row
variable {u v : Index n → ℕ} (f : Fits u k) (g : Fits v l) (d : ∀ i, u i ≤ v i)

theorem blocks (p : Fin k → Fin l) (zero : p 0 = 0) (mono : StrictMono p) :
    ∃ I : Insertion k l, I.pos = p := by
  let pre := fun j => Finset.univ.filter fun i => p i ≤ j
  have some (j) : (pre j).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,zero ▸ Fin.zero_le _⟩⟩
  let back := fun j => (pre j).max' (some j)
  have bound (i j) : p i ≤ j ↔ i ≤ back j := by
    constructor
    · exact fun h => Finset.le_max' (pre j) i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    exact fun h => (mono.monotone h).trans
      (Finset.mem_filter.mp (Finset.max'_mem (pre j) (some j))).2
  have left (i) : back (p i) = i :=
    le_antisymm (mono.le_iff_le.mp ((bound _ _).mpr le_rfl)) ((bound _ _).mp le_rfl)
  exact ⟨⟨p,back,bound,left⟩,rfl⟩

def longer (x : Cell u) : Cell v := ⟨x.1, ⟨x.2.val, x.2.isLt.trans_le (d _)⟩⟩
def atSlot (i : Fin k) := place g (longer d ((Equiv.ofBijective _ (bij f)).symm i))

omit [NeZero k] [NeZero l] in
theorem onCell (x : Cell u) : atSlot f g d (place f x) = place g (longer d x) := by
  unfold atSlot
  rw [show (Equiv.ofBijective _ (bij f)).symm (place f x) = x from
    (Equiv.ofBijective _ (bij f)).symm_apply_apply x]

omit [NeZero k] [NeZero l] in
theorem strict : StrictMono (atSlot f g d) := by
  intro i j lt
  obtain ⟨⟨i,x⟩,rfl⟩ := (bij f).surjective i
  obtain ⟨⟨j,y⟩,rfl⟩ := (bij f).surjective j
  rw [onCell,onCell]
  rcases lt_trichotomy i j with h|h|h
  · exact left_of g h
  · subst j
    change count u i.val + x.val < count u i.val + y.val at lt
    change count v i.val + x.val < count v i.val + y.val
    omega
  exact False.elim ((left_of f (x := ⟨j,y⟩) (y := ⟨i,x⟩) h).not_ge lt.le)

theorem aligned (i : Index n) (r : ℕ) (lt : r < u i) :
    atSlot f g d ((shell u k).slot i r) = (shell v l).slot i r := by
  exact ((congrArg (atSlot f g d) (read f ⟨i,⟨r,lt⟩⟩)).trans
    (onCell f g d _)).trans (read g _).symm

theorem seams (i : Index n) :
    atSlot f g d ((shell u k).start i) = (shell v l).start i := by
  simpa only [Layout.first] using aligned f g d i 0 (f.pos i)

theorem insertion : ∃ I : Insertion k l, I.pos = atSlot f g d := by
  refine blocks _ ?_ (strict f g d)
  simpa [shell,first] using seams f g d 0

theorem sector {i : Index n} {j : Fin k} (at_ : (shell u k).Joined i j) :
    (shell v l).Joined i (atSlot f g d j) := by
  obtain ⟨r,rfl⟩ := at_
  by_cases h : r.val < u i
  · exact ⟨⟨r.val,Nat.lt_succ_of_lt (h.trans_le (d _))⟩,(aligned f g d i _ h).symm⟩
  have e : r.val = u i := le_antisymm (Nat.le_of_lt_succ r.isLt) (le_of_not_gt h)
  refine ⟨⟨v i,Nat.lt_succ_self _⟩,?_⟩
  rw [e]
  exact ((ordered g).meet i).trans ((seams f g d (i+1)).symm.trans
    (congrArg (atSlot f g d) ((ordered f).meet i).symm))

theorem erase {w : Word l} (ok : (shell v l).Ready w) :
    (shell u k).Ready (w ∘ atSlot f g d) := by
  obtain ⟨c,x,h⟩ := ok
  refine ⟨c,x,fun i => ⟨(h i).1,(h i).2.1,fun t => ?_⟩⟩
  obtain ⟨r,e⟩ := sector f g d (i := i) (j := (shell u k).slot i t.val) ⟨t,rfl⟩
  exact fun bad => (h i).2.2 r (bad.trans (congrArg w e.symm))

def Repair (L : Layout n k) : Prop := ∀ w, Proper w → Reaches L.Ready w

include f g d in
/-- A repair valid at every proper boundary descends pointwise in the
degree profile. The hub degree and cyclic order stay fixed. -/
theorem descend (ok : Repair (shell v l)) : Repair (shell u k) := by
  obtain ⟨I,h⟩ := insertion f g d
  refine I.shorter (Q := (shell v l).Ready) ?_ ok
  rw [h]
  exact fun _ => erase f g d

include f g d in
/-- The selected seams still carry exactly the designated colour.
New boundary positions avoid it. Only the smaller shell needs a
geometric justification for the chosen contraction. -/
theorem solves_descend {T : Set (Index n)} (ok : (shell v l).Solves T) :
    (shell u k).Solves T := by
  intro w proper a chosen
  obtain ⟨I,h⟩ := insertion f g d
  obtain ⟨y,legal,eq,names⟩ := I.prolong_avoiding a w proper
  have preserve (i) : I.pos ((shell u k).start i) = (shell v l).start i := by
    rw [h,seams f g d]
  have entry : (shell v l).Entry T y a := by
    intro j
    rw [names]
    constructor
    · rintro ⟨r,old,rfl⟩
      obtain ⟨i,t,rfl⟩ := (chosen r).mp old
      exact ⟨i,t,(preserve i).symm⟩
    rintro ⟨i,t,rfl⟩
    exact ⟨_,(chosen _).mpr ⟨i,t,rfl⟩,preserve i⟩
  rw [← eq]
  have drop : ∀ t, (shell v l).Ready t → (shell u k).Ready (t ∘ I.pos) := by
    rw [h]
    exact fun _ => erase f g d
  intro W finite H z cut p valid read
  exact I.reach (P := (shell u k).Ready) (Q := (shell v l).Ready)
    drop legal (fun {_} [_] {_ _} => ok _ legal _ entry) cut p valid read

end Row
end
end FourColor.Augment.Local.Port.Wheel
