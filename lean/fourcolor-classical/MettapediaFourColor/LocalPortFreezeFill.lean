import MettapediaFourColor.LocalPortFreezeRound

/-!
# A short repair after reversing the whole ring
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Circle
variable {I : Type} [Fintype I] [DecidableEq I] {c : Circle I} {h : ℕ}
open Node
local notation "V" => Node c h

def spun (c : Circle I) (h : ℕ) :=
  flip (c.opened h) (c.initial.paint h) line (top false c.root)

theorem spin_ok (c : Circle I) (h : ℕ) : Proper (c.opened h) (c.spun h) :=
  flip_proper (c.initial.prepared h)

variable (all : ∀ i, i ∈ c.marked)
include all

theorem untouched (x : V) (n : ¬rim x) : c.spun h x = c.initial.paint h x := by
  rw [spun,flip,ite_eq_right (mt (round_iff all x).mp n)]

theorem moved (i : I) : c.spun h (top false i) = 0 := by
  rw [spun,flip,ite_eq_left ((round_iff all _).mpr ⟨_,rfl⟩)]
  change ((0,1) : Ink) + line = 0
  decide +kernel

theorem spin_once (h : ℕ) :
    Pick (c.opened h) (Fintype.card I * 2) (c.initial.paint h) (c.spun h) := by
  let S := Finset.univ.image (ring (c := c) (h := h) false 0)
  refine ⟨⟨line,by decide +kernel,top false c.root,rfl⟩,spin_ok c h,S,
    Finset.card_image_le.trans (by simp),?_⟩
  intro x diff
  by_cases e : rim x
  · obtain ⟨i,rfl⟩ := e
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  exact (diff (untouched all x e).symm).elim

theorem still (s : Bool) (i : I) (m : i ∈ c.marked) : c.spun h (centre s i m) = (1,1) := by
  rw [untouched all _ (by simp [rim])]
  cases s <;> rfl

theorem free (i : I) (m : i ∈ c.marked) {u : V} (e : (c.mesh h).Adj (centre true i m) u) :
    c.spun h u ≠ line ∧ ∀ j, ∀ b : j ∈ c.marked, u ≠ centre true j b := by
  simp only [adj,star,List.mem_cons,List.not_mem_nil,or_false] at e
  have high (j : I) : c.spun h (top true j) ≠ line := by
    rw [untouched all _ (by simp [top,rim])]
    change ((1,0) : Ink) ≠ line
    decide +kernel
  rcases e with rfl|rfl|rfl|rfl|rfl
  · refine ⟨?_,by simp [tip]⟩
    rw [untouched all _ (by simp [tip,rim])]
    change (0 : Ink) ≠ line
    decide +kernel
  · exact ⟨high _,by simp [top]⟩
  · exact ⟨by rw [still all]; decide +kernel,by simp⟩
  · exact ⟨by rw [show (!true) = false by rfl,moved all]; decide +kernel,by simp [top]⟩
  exact ⟨high _,by simp [top]⟩

def paintMore (t : Finset I) : V → Ink
  | centre true i m => if i ∈ t then line else c.spun h (centre true i m)
  | x => c.spun h x

omit all in
theorem off (t : Finset I) (u : V) (diff : paintMore t u ≠ c.spun h u) :
    ∃ i ∈ t, ∃ m : i ∈ c.marked, u = centre true i m := by
  cases u with
  | pole _ => exact (diff rfl).elim
  | ring _ _ _ => exact (diff rfl).elim
  | centre s i m =>
    cases s
    · exact (diff rfl).elim
    by_cases q : i ∈ t
    · exact ⟨i,q,m,rfl⟩
    exact (diff (ite_eq_right q)).elim

theorem fill_at (t : Finset I) (i : I) (m : i ∈ c.marked) (s : i ∈ t) {u : V}
    (e : (c.mesh h).Adj (centre true i m) u) :
    paintMore (h := h) t (centre true i m) ≠ paintMore t u := by
  have ne := free all i m e
  have eq : paintMore t u = c.spun h u := by
    by_contra n
    obtain ⟨j,_,b,f⟩ := off t u n
    exact ne.2 j b f
  rw [paintMore,ite_eq_left s,eq]
  exact ne.1.symm

theorem raise_ok (t : Finset I) (h : ℕ) : Proper (c.opened h) (paintMore t) := by
  intro u v e
  by_cases d : paintMore t u = c.spun h u
  · by_cases f : paintMore t v = c.spun h v
    · rw [d,f]; exact spin_ok c h e
    obtain ⟨i,p,b,rfl⟩ := off t v f
    exact (fill_at all t i b p e.1.symm).symm
  obtain ⟨i,p,b,rfl⟩ := off t u d
  exact fill_at all t i b p e.1

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
