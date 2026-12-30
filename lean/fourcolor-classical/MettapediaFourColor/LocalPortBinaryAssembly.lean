import MettapediaFourColor.LocalPortBinaryInventory
import MettapediaFourColor.LocalPortBinaryReversible
import MettapediaFourColor.LocalPortBinaryEdge

/-!
# Local access to an overlapping set of holes
-/
namespace FourColor.Augment.Local.Port.Vertex.Binary
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

namespace Restore
variable {K G : SimpleGraph W} {S T : Finset (W → Ink)} {z : Fin 6 → W} {w : Word 6}
  {x y t : W} {I : W → Prop}

open Wheel Wheel.Parallel Vertex.Exchange Vertex.Exchange.Star.Double
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast

variable [G.LocallyFinite] {R : Data G} [Finite W] (geo : WheelGeometricDomain.Data R)

def Coupled (S : Finset (W → Ink)) (K : SimpleGraph W) :=
  Moment.Closed K (keep K S)

theorem Coupled.smaller (a : Coupled S H) (sm : H ≤ K) : Coupled S K := by
  have t := closed sm a
  rwa [twice sm] at t

omit [G.LocallyFinite] [Finite W] in
/-- Only fields proper on the indicated opening participate in its
moves. This allows other, overlapping openings in the same family. -/
theorem adapt (e : Passage G (keep (away2 G x y) S) x y) :
    Nonempty (Passage G S x y) := by
  have h (u : W) (s : away2 G x y ≤ holeAt G u) :
      ∃ b : Pocket G S u ≃ Pocket G (keep (away2 G x y) S) u, ∀ p, (b p).val = p.val := by
    refine ⟨Equiv.subtypeEquivProp ?_,fun _ => rfl⟩
    exact (by rw [twice s])
  obtain ⟨l,hl⟩ := h x (by rw [away2,swap]; exact sub _ _)
  obtain ⟨r,hr⟩ := h y (sub _ _)
  have back (q) : (r.symm q).val = q.val := by
    have := hr (r.symm q)
    rwa [Equiv.apply_symm_apply,eq_comm] at this
  refine ⟨l.trans (e.send.trans r.symm),?_,?_⟩
  · intro p
    have t := e.path (l p)
    rw [hl] at t
    simpa only [Equiv.trans_apply,back] using t
  intro p hp
  simp only [Equiv.trans_apply,back,e.fixed _ (show Vertex.Proper (holeAt G y) (l p).val by
    rwa [hl]),hl]

omit [G.LocallyFinite] [Finite W] in
theorem trim (sm : H ≤ away2 G x y) {k : ℤ} (b : Balance G x y (keep H S) k) :
    Balance G x y S k := by
  have a : away2 G x y ≤ holeAt G x := by rw [away2,swap]; exact sub _ _
  have j : joint G x y (keep H S) = joint G x y S := by
    unfold joint
    rw [twice (sm.trans (sub _ _))]
  obtain ⟨l,r,p,q⟩ := b
  simp only [volume, twice (sm.trans a), twice (sm.trans (sub _ _)), twice sm,j] at l r p q
  exact ⟨l,r,p,q⟩

variable (cuts : Cuts R)
include geo cuts

theorem through (a : G.Adj x y) (l : G.degree x = 5) (r : G.degree y = 5)
    (h : Coupled S (away2 G x y)) (miss : ∀ q ∈ S, ¬ Vertex.Proper G q) :
    Nonempty (Passage G S x y) ∧ ∃ k : ℤ, Balance G x y S k := by
  obtain ⟨v,f,rfl,rfl⟩ := Star.Double.read geo a l r
  have no : ∀ p ∈ keep (away2 G (v 0) (v 1)) S, ¬ Vertex.Proper G p :=
    fun p hp => miss p (mem.mp hp).1
  obtain ⟨k,b⟩ := balance geo cuts a l r h le_rfl no
  exact ⟨adapt (Classical.choice ((chart_window geo f (cuts v f)).move h no)),
    k,trim le_rfl b⟩

theorem across (a : G.Adj x y) (l : G.degree x = 5) (r : G.degree y = 5)
    (b : G.Adj x t) (e : G.Adj y t) (s : G.degree t = 5)
    (h : Coupled S (holeAt (away2 G x y) t)) (miss : ∀ q ∈ S, ¬ Vertex.Proper G q) :
    ∃ k : ℤ, Balance G x y S k ∧ volume S (holeAt (away2 G x y) t) = 464 * k := by
  obtain ⟨k,B,d⟩ := triangle geo cuts a l r b e s h le_rfl (fun p hp => miss p (mem.mp hp).1)
  unfold volume at d
  rw [twice le_rfl] at d
  exact ⟨k,trim (sub _ _) B,d⟩

end Restore

end
end FourColor.Augment.Local.Port.Vertex.Binary
