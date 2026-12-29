import MettapediaFourColor.LocalPortFreezePath

/-!
# One long exchange or a shorter exchange followed by a singleton
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Circle
variable {I : Type} [Fintype I] [DecidableEq I] {c : Circle I} {h : ℕ}
open Node
local notation "V" => Node c h

namespace Plan
variable (a : Plan c) {i : I}

omit [Fintype I] [DecidableEq I] in
theorem ext {b : Plan c} (l : ∀ s j, a.swap s j = b.swap s j)
    (r : ∀ j, a.lift j = b.lift j) : a = b := by
  cases a
  cases b
  simp only [Plan.mk.injEq]
  exact ⟨funext (fun s => funext (l s)),funext r⟩

theorem upper (m : i ∈ c.marked) (f : a.swap false i = false) (h : ℕ) :
    Pick (c.opened h) (h + 2) (a.paint h) ((a.start false i m).paint h) := by
  let S := Finset.univ.image (fun j => (ring false j (i,true) : Node c h))
  refine ⟨a.first m f h,(a.start false i m).prepared h,insert (centre false i m) S,?_,?_⟩
  · have t : S.card ≤ h + 1 := Finset.card_image_le.trans (by simp)
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ t)
  intro x diff
  rcases a.which m x diff with ⟨j,rfl⟩|⟨_,rfl⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  exact Finset.mem_insert_self _ _

theorem lower (m : i ∈ c.marked) (f : a.swap true i = false) (h : ℕ) :
    Pick (c.opened h) (h + 1) (a.paint h) ((a.start true i m).paint h) := by
  let S := Finset.univ.image (fun j => (ring true j (i,true) : Node c h))
  refine ⟨a.first m f h,(a.start true i m).prepared h,S,Finset.card_image_le.trans
      (by simp),?_⟩
  intro x diff
  rcases a.which m x diff with ⟨j,rfl⟩|⟨z,_⟩
  · exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  contradiction

theorem finish_one (m : i ∈ c.marked) (b : a.swap true i = true)
    (t : a.lift i = false) (h : ℕ) :
    Pick (c.opened h) 1 (a.paint h) ((a.finish i b).paint h) := by
  refine single ((a.finish i b).prepared h) (x := centre true i m) ?_ ?_
  · change endInk (a.lift i) ≠ endInk ((a.finish i b).lift i)
    rw [t,finish]
    simp only [ite_true]
    decide +kernel
  intro j diff
  cases j with
  | pole _ => exact (diff rfl).elim
  | ring _ _ _ => exact (diff rfl).elim
  | centre s k e =>
    cases s
    · exact (diff rfl).elim
    by_cases q : i = k
    · subst k
      rfl
    exact (diff (by simp only [paint,settled,finish,ite_eq_right q])).elim

omit [Fintype I] in
theorem started (m : i ∈ c.marked) : (a.start true i m).swap true i = true := by
  simp [start]

def play (s : Bool) (i : I) (m : i ∈ c.marked) : Plan c :=
  if s then (a.start true i m).finish i (a.started m) else a.start false i m

theorem play_steps (s : Bool) (m : i ∈ c.marked) (f : a.swap s i = false) (h : ℕ)
    (n : ℕ) (fits : (if s then h + 1 else h + 2) ≤ n) :
    ReflTransGen (Pick (c.opened h) n) (a.paint h) ((a.play s i m).paint h) := by
  cases s
  · exact .single (widen (a.upper m f h) fits)
  have old : (a.start true i m).lift i = false := by
    change a.lift i = false
    cases z : a.lift i
    · rfl
    exact (Bool.noConfusion (f.symm.trans (a.ready i z)))
  have final := (a.start true i m).finish_one m (a.started m) old h
  exact (ReflTransGen.single (widen (a.lower m f h) fits)).tail
    (widen final ((Nat.le_add_left _ _).trans fits))

end Plan

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
