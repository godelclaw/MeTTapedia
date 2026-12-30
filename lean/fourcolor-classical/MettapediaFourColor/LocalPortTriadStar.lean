import MettapediaFourColor.LocalPortTriadBridge

/-!
# The eight triangles on which the joint direction is nonzero
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Triad
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
namespace Gram
variable {W : Type} {G : SimpleGraph W} {x y u v l : W} {z : Fin 5 → W}
  {p : W → Ink} {P Q : Fin 5 → W → Ink} {t : Fin 5}
variable {a b : W → Trit} {r : Fin 5 → W}

def hit (x u v l : W) : Prop := u = x ∨ v = x ∨ l = x

theorem roll (x u v l : W) : hit x u v l ↔ hit x v l u := by unfold hit; tauto

theorem turn_value : ∀ i j k : Trit, i + j + k = 0 →
    j - k = i - j ∧ k - i = i - j := by decide +kernel

theorem Bridge.spoke (h : Bridge G x y a b) {i : W} (_e : G.Adj x i) :
    joint x y a b x i = a i := by
  by_cases k : i = y
  · subst i
    simp [joint,link,h.edge.ne,h.second.zero]
  simp [joint,link,h.edge.ne,k]

theorem Bridge.here (h : Bridge G x y a b) (e : G.Adj x v) (f : G.Adj v l) (g : G.Adj l x) :
    let d := joint x y a b
    d x v + d v l + d l x = 0 ∧ d x v - d v l ≠ 0 := by
  dsimp only
  rw [h.spoke e,joint_sym x y a b l x,h.spoke g.symm]
  by_cases hv : v = y
  · subst v
    rw [h.first.zero,zero_add,zero_sub,neg_ne_zero, joint_rev x y a b, h.symm.spoke f]
    exact ⟨add_comm _ _ |>.trans (h.compatible g.symm f),h.second.nz f g.ne⟩
  by_cases hl : l = y
  · subst l
    rw [h.first.zero,add_zero,joint_sym x y a b v y,joint_rev x y a b,h.symm.spoke f.symm]
    have eq := h.compatible e f.symm
    exact ⟨eq,(show ∀ j k : Trit, j + k = 0 → j ≠ 0 → j - k ≠ 0 by decide +kernel)
      _ _ eq (h.first.nz e hv)⟩
  have blank : joint x y a b v l = 0 := by simp [joint,link,hv,hl,e.ne.symm,g.ne]
  rw [blank,add_zero,sub_zero]
  exact ⟨h.first.path e f g hv hl,h.first.nz e hv⟩

theorem Bridge.active (h : Bridge G x y a b) (e : G.Adj u v) (f : G.Adj v l) (g : G.Adj l u)
    (m : hit x u v l) :
    let d := joint x y a b
    d u v + d v l + d l u = 0 ∧ d u v - d v l ≠ 0 := by
  rcases m with rfl|rfl|rfl
  · exact h.here e f g
  · obtain ⟨p,q⟩ := h.here f g e
    dsimp only
    rw [add_assoc,add_comm, (turn_value _ _ _ p).2]
    exact ⟨p,q⟩
  · obtain ⟨p,q⟩ := h.here g e f
    dsimp only
    rw [add_comm,← add_assoc, (turn_value _ _ _ p).1]
    exact ⟨p,q⟩

theorem Bridge.read (h : Bridge G x y a b) (e : G.Adj u v) (f : G.Adj v l) (g : G.Adj l u) :
    let d := joint x y a b
    d u v + d v l + d l u = 0 ∧
      (orientation d u v l ≠ 0 ↔ hit x u v l ∨ hit y u v l) := by
  dsimp only
  by_cases m : hit x u v l ∨ hit y u v l
  · rw [iff_true_intro m,iff_true]
    rcases m with s|s
    · exact h.active e f g s
    rw [joint_rev x y a b]
    exact h.symm.active e f g s
  rw [iff_false_intro m,iff_false,not_not]
  unfold hit at m
  push Not at m
  rcases m with ⟨⟨t,r,w⟩,s,j,k⟩
  simp [orientation,joint,link,t,r,w,s,j,k]

theorem Bridge.sums (h : Bridge G x y a b) : Conserves G (joint x y a b) :=
  fun _ _ _ e f g => (h.read e f g).1

end Gram

end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
