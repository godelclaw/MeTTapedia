import Mettapedia.Combinatorics.WitnessRigidity.PercentCornerLaw

/-!
# A sound local relation after freezing all other transcripts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace
open scoped Classical

noncomputable section


variable {I B : Type*} {G : I → I → Prop} {x y z p q r : Bits I} {i j : I}
variable {d : B → Block I} {a c : B} {U : Finset I} {P R : Bits I → Prop}
variable {w : Bits I → ℝ}

theorem same_record {b : Block I} (hx : Agrees z x U) (hp : Agrees z p U)
    (he : recordOf b U z p = recordOf b U z x) :
    Agrees x p (b.reads x) := by
  have hh := self_fits b U z p
  rw [he] at hh
  simpa only [restore_eq hp] using agree_view hx hh

variable [Fintype B] {D : I → I → Prop}

theorem varies (h : Cell D d a c U z w)
    (hx : w x ≠ 0) (hp : w p ≠ 0) (he : recordOf (d c) U z p = recordOf (d c) U z x) :
    Varies d a x p := by
  intro k hk
  by_cases hv : k = c
  · subst k
    exact same_record (h.frozen _ hx) (h.frozen _ hp) he
  intro i hi
  have hh := h.others x hx (mem_out hi hk hv)
  exact (h.frozen _ hp i hh).trans (h.frozen _ hx i hh).symm

theorem swap (h : Cell D d a c U z w) : Cell D d c a U z w := by
  refine ⟨h.valid,h.pos,h.win,h.frozen,?_⟩
  intro x hx i hi
  obtain ⟨k,hk,hg⟩ := mem_biUnion.mp hi
  obtain ⟨_,hc,ha⟩ := mem_filter.mp hk
  exact h.others x hx (mem_out hg ha hc)

theorem Corners.sound (he : Corners G d P) (h : Cell D d a c U z w) (hn : a ≠ c)
    (hw : ∀ y, w y ≠ 0 → P y) (hx : w x ≠ 0) :
    Sound (residual (tested G d a c x) U) (view I) (view I)
      (around (used d a c U z w) (recordOf (d a) U z x) (recordOf (d c) U z x)) := by
  refine ⟨fun _ _ h' => h.slice.realizable h'.1,?_⟩
  rintro l r y ⟨_,_,_,p,hp,rfl,hc⟩ ⟨_,_,⟨q,hq,ha,rfl⟩,_⟩ hl hr i j hij hi hj
  apply he.mix a c hn x p q (hw _ hx) (hw _ hp) (hw _ hq)
    (h.win _ hx) (h.win _ hp) (h.win _ hq) (varies h hx hp hc) (varies (swap h) hx hq ha)
    (restore U z y) (agree_view (h.frozen _ hp) hl) (agree_view (h.frozen _ hq) hr)
    _ hij.1
  · simp [restore,hij.2.1,hi]
  · simp [restore,hij.2.2,hj]
  intro k hk hk' i hi
  have hu := h.others x hx (mem_out hi hk hk')
  simp [restore,hu,h.frozen x hx i hu]

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
