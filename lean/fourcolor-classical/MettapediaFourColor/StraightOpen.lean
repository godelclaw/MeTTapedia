import MettapediaFourColor.StraightDecision

/-!
# Opening the two centres without losing the seven boundary sites
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation
open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

namespace Strip
variable (s : Strip G 1)

structure Seat : Prop where
  middle : G.Adj (s.c 0) (s.c 1)
  az : G.Adj (s.c 0) s.z
  aw : G.Adj (s.c 0) s.w
  yu : G.Adj (s.c 1) (s.l 0)
  yv : G.Adj (s.c 1) (s.r 0)
  yb : G.Adj (s.c 1) s.last
  uj : G.Adj (s.l 0) (s.l 1)
  jb : G.Adj (s.l 1) s.last
  bk : G.Adj s.last (s.r 1)
  kv : G.Adj (s.r 1) (s.r 0)
  vz : G.Adj (s.r 0) s.z
  zw : G.Adj s.z s.w
  wu : G.Adj s.w (s.l 0)

/-- Keep the vertex type. The two isolated coordinates will be
overwritten when restoring the centres. -/
def opened : SimpleGraph V where
  Adj i j := G.Adj i j ∧ s.Off i ∧ s.Off j
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem back_off : s.Off s.z ∧ s.Off s.w ∧ s.Off s.last :=
  ⟨fun i a => (s.outer i a).1,fun i a => (s.outer i a).2.1,fun i a => (s.outer i a).2.2⟩

def window (t : s.Seat) : Window s.opened where
  u := s.l 0
  j := s.l 1
  b := s.last
  k := s.r 1
  v := s.r 0
  z := s.z
  w := s.w
  uj := ⟨t.uj,(s.side 0 (by decide)).1,(s.side 1 le_rfl).1⟩
  jb := ⟨t.jb,(s.side 1 le_rfl).1,s.back_off.2.2⟩
  bk := ⟨t.bk,s.back_off.2.2,(s.side 1 le_rfl).2⟩
  kv := ⟨t.kv,(s.side 1 le_rfl).2,(s.side 0 (by decide)).2⟩
  vz := ⟨t.vz,(s.side 0 (by decide)).2,s.back_off.1⟩
  zw := ⟨t.zw,s.back_off.1,s.back_off.2.1⟩
  wu := ⟨t.wu,s.back_off.2.1,(s.side 0 (by decide)).1⟩

variable {s} {p : V → Ink} (t : s.Seat)

theorem exposed (law : Region.Paints G s.cell p) :
    Vertex.Proper s.opened p ∧ (s.window t).Paired p :=
  ⟨fun _ _ e => s.off_diff law e.1 e.2.1 e.2.2,
    s.equal law (Nat.zero_le _),s.equal law le_rfl⟩

theorem fit_of_complete (g : G.Coloring Ink) :
    (s.window t).Fit g (g (s.c 0)) (g (s.c 1)) :=
  ⟨g.valid t.middle,g.valid (s.left 0 (by decide)),g.valid (s.right 0 (by decide)),
    g.valid t.az,g.valid t.aw,g.valid t.yu,g.valid (s.left 1 le_rfl),g.valid t.yb,
    g.valid (s.right 1 le_rfl),g.valid t.yv⟩

theorem recover (ok : Vertex.Proper s.opened p) (h : (s.window t).Fill p) :
    ∃ g : G.Coloring Ink, ∀ v, s.Off v → g v = p v := by
  obtain ⟨a,y,ne,au,av,az,aw,yu,yj,yb,yk,yv⟩ := h
  let f : ℕ → Ink := fun i => if i = 0 then a else y
  have one := s.set p f 0 (by decide)
  have two := s.set p f 1 le_rfl
  change s.install p f (s.c 0) = a at one
  change s.install p f (s.c 1) = y at two
  have u := s.side 0 (by decide)
  have v := s.side 1 le_rfl
  have start (x) (edge : G.Adj (s.c 0) x) : a ≠ s.install p f x := by
    rcases s.back x edge with rfl|rfl|rfl|rfl|rfl
    · rwa [two]
    · rw [s.keep _ _ u.1]; exact au
    · rw [s.keep _ _ u.2]; exact av
    · rw [s.keep _ _ s.back_off.1]; exact az
    rw [s.keep _ _ s.back_off.2.1]; exact aw
  have finish (x) (edge : G.Adj (s.c 1) x) : y ≠ s.install p f x := by
    rcases s.step 0 (by decide) x edge with rfl|rfl|rfl|rfl|rfl|⟨j,_⟩|⟨_,rfl⟩
    · rw [one]; exact ne.symm
    · rw [s.keep _ _ u.1]; exact yu
    · rw [s.keep _ _ u.2]; exact yv
    · rw [s.keep _ _ v.1]; exact yj
    · rw [s.keep _ _ v.2]; exact yk
    · omega
    rw [s.keep _ _ s.back_off.2.2]; exact yb
  have valid (x z) (edge : G.Adj x z) : s.install p f x ≠ s.install p f z ∨ s.Off x := by
    by_cases h : s.Off x
    · exact .inr h
    unfold Off at h
    push Not at h
    obtain ⟨i,l,rfl⟩ := h
    left
    interval_cases i
    · rw [one]; exact start _ edge
    rw [two]; exact finish _ edge
  refine ⟨SimpleGraph.Coloring.mk (s.install p f) ?_,fun _ m => s.keep p f m⟩
  intro i j ij
  rcases valid i j ij with a|a
  · exact a
  rcases valid j i ij.symm with b|b
  · exact b.symm
  rw [s.keep _ _ a,s.keep _ _ b]
  exact ok (show s.opened.Adj i j from ⟨ij,a,b⟩)

end Strip

end
end FourColor.Augment.Local.Straight
