import MettapediaFourColor.LocalPortLoomTwo

/-!
# A test for confining all switches that touch one rim site
-/
namespace FourColor.Augment.Local.Port.Vertex.Spin
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Cube Loom

variable {V : Type} {H : SimpleGraph V} {p q r u : V → Ink} {B : V → Prop} {x y : V}

/-- A switch on a whole component that changes exactly one named site.
There is no bound on its size away from the boundary. -/
def Solitary (H : SimpleGraph V) (B : V → Prop) (p q : V → Ink) :=
  Vertex.Step H p q ∧ ∃! i, B i ∧ p i ≠ q i

def Full (B : V → Prop) (p : V → Ink) := ∀ c, ∃ i, B i ∧ p i = c

/-- If the new colour at i is neither of the displayed choices, a second
site j must move with i. -/
def Guard (H : SimpleGraph V) (B : V → Prop) (p q r : V → Ink) :=
  ∀ i c, B i → p i ≠ c → q i = c ∨ r i = c ∨
    ∃ j, B j ∧ p j = c ∧ (Vertex.chains H p (p i + c)).Reachable i j

theorem reroot (e : Vertex.Step H p q) (ne : p x ≠ q x) :
    q = Vertex.flip H p (p x + q x) x := by
  obtain ⟨s,_,j,rfl⟩ := e
  have a : (Vertex.chains H p s).Reachable j x := by
    by_contra h
    exact ne (by simp [Vertex.flip,h])
  have k : p x + Vertex.flip H p s j x = s := by
    rw [Vertex.flip,ite_eq_left a]
    exact (show ∀ u v : Ink, u + (u + v) = v by decide +kernel) _ _
  rw [k]
  funext y
  have d : (Vertex.chains H p s).Reachable j y ↔
      (Vertex.chains H p s).Reachable x y :=
    ⟨fun b => a.symm.trans b,fun b => a.trans b⟩
  unfold Vertex.flip
  split_ifs with h k k
  · rfl
  · exact (k (d.mp h)).elim
  · exact (h (d.mpr k)).elim
  · rfl

theorem same (e : Vertex.Step H p q) (f : Vertex.Step H p r)
    (ne : p x ≠ q x) (eq : q x = r x) : q = r := by
  have h : p x ≠ r x := ne.trans_eq eq
  exact (reroot e ne).trans ((congrArg (fun c => Vertex.flip H p (p x + c) x) eq).trans
    (reroot f h).symm)

theorem reverse (h : Vertex.Proper H p) (e : Vertex.Step H p q) :
    Vertex.Step H q p := by
  obtain ⟨s,d,j,rfl⟩ := e
  refine ⟨s,d,j,?_⟩
  have C : Vertex.chains H (Vertex.flip H p s j) s = Vertex.chains H p s := by
    ext x y
    exact and_congr_right (fun k => (Vertex.flip_at h k).2.symm)
  funext i
  rw [Vertex.flip,C]
  unfold Vertex.flip
  split_ifs
  · exact (show ∀ u v : Ink, u = u + v + v by decide +kernel) _ _
  · rfl

theorem Guard.only (guard : Guard H B p q r) (a : Vertex.Step H p q)
    (b : Vertex.Step H p r) (e : Solitary H B p u) :
    u = q ∨ u = r := by
  obtain ⟨h,i,⟨bi,ne⟩,uniq⟩ := e
  rcases guard i (u i) bi ne with l|l|⟨j,bj,c,l⟩
  · exact .inl (same h a ne l.symm)
  · exact .inr (same h b ne l.symm)
  · have ij : p i ≠ p j := ne.trans_eq c.symm
    have w : u j = p i := by
      have m := reroot h ne
      rw [← c] at m l
      rw [m,Vertex.flip,ite_eq_left l]
      exact (show ∀ a b : Ink, b + (a+b) = a by decide +kernel) _ _
    have ji := uniq _ ⟨bj,ij.symm.trans_eq w.symm⟩
    exact (ij (congrArg p ji.symm)).elim

end
end FourColor.Augment.Local.Port.Vertex.Spin
