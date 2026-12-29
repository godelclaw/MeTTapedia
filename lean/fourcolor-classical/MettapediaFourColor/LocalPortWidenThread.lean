import MettapediaFourColor.LocalPortWidenPanel
import MettapediaFourColor.WheelColouring

/-!
# Colour pairs between two different pins
-/
namespace FourColor.Augment.Local.Port.Vertex.Widen
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {V U : Type} {K : SimpleGraph V} {J : SimpleGraph U}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

/-- A new pair misses its two outside colours as well as avoiding
the left pin on its left and the right pin on its right. -/
def Pair (h x d e u v : Ink) : Prop :=
  u ≠ h ∧ v ≠ h ∧ u ≠ x ∧ v ≠ x ∧ u ≠ v ∧ u ≠ d ∧ v ≠ e

/-- Order a pair of available colours. If the first order fails,
the reverse order succeeds, since the pins differ. -/
theorem order_pair {h x d e : Ink} (ne : d ≠ e) :
    ∃ u v, Pair h x d e u v := by
  obtain ⟨u,v,uh,vh,ux,vx,uv⟩ :=
    (show ∀ h x : Ink, ∃ u v : Ink, u ≠ h ∧ v ≠ h ∧ u ≠ x ∧ v ≠ x ∧ u ≠ v by
      decide +kernel) h x
  by_cases g : u ≠ d ∧ v ≠ e
  · exact ⟨u,v,uh,vh,ux,vx,uv,g⟩
  refine ⟨v,u,vh,uh,vx,ux,uv.symm,?_,?_⟩
  · intro j
    exact g ⟨uv.trans_eq j, j.symm ▸ ne⟩
  intro j
  exact g ⟨j.symm ▸ ne.symm,uv.symm.trans_eq j⟩

/-- The right endpoint of each pair becomes the left pin for
the next pair. The final pin stays available for any length. -/
theorem thread (h : Ink) (x : ℕ → Ink) {d e : Ink} (ne : d ≠ e) (n : ℕ) :
    ∃ u v : ℕ → Ink, v 0 = d ∧ v n ≠ e ∧
        ∀ i, i < n → Pair h (x i) (v i) e (u i) (v (i+1)) := by
  induction n generalizing x d with
  | zero => exact ⟨fun _ => d,fun _ => d,rfl,ne,fun _ i => (Nat.not_lt_zero _ i).elim⟩
  | succ n ih =>
    obtain ⟨a,b,t⟩ := order_pair (h := h) (x := x 0) ne
    obtain ⟨u,v,start,last,whole⟩ := ih (fun i => x (i+1)) t.2.2.2.2.2.2
    let l : ℕ → Ink | 0 => a | i+1 => u i
    let r : ℕ → Ink | 0 => d | i+1 => v i
    refine ⟨l,r,rfl,last,?_⟩
    rintro (_|i) bound
    · change Pair h (x 0) d e a (v 0)
      rwa [start]
    exact whole i (Nat.lt_of_succ_lt_succ bound)

/-- The three positions after the pairs are forced by the hub
and the two distinct endpoints of the gap. -/
theorem third_ink {d e h : Ink} (hd : h ≠ d) (he : h ≠ e) (ne : d ≠ e) :
    ∃ c : Ink, c ≠ d ∧ c ≠ e ∧ c ≠ h :=
  (show ∀ d e h : Ink, h ≠ d → h ≠ e → d ≠ e → ∃ c : Ink, c ≠ d ∧ c ≠ e ∧ c ≠ h by
    decide +kernel) _ _ _ hd he ne

end
end FourColor.Augment.Local.Port.Vertex.Widen
