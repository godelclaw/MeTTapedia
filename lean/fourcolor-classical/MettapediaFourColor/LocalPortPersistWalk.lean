import MettapediaFourColor.LocalPortPersistFinish

/-!
# Keeping an opening fixed through saturated states
-/
namespace FourColor.Augment.Local.Port.Dual.Persist
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Moment.Chamber.Layer.Batch
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {W : Type} {G : SimpleGraph W} {p q r : W → Ink} {d m : Ink} {x y : W} {N : Finset W}

/-- Only the exterior is prescribed. Each step changes an arbitrary
union of whole components of one nonzero difference. -/
inductive Walk (G : SimpleGraph W) (x : W) (N : Finset W) (p : W → Ink) :
    ℕ → (W → Ink) → Prop
  | start (proper : Vertex.Proper (Hole G x) p) (h : Saturated N p) : Walk G x N p 0 p
  | next {k : ℕ} {u v : W → Ink} {d : Ink} (w : Walk G x N p k u)
      (step : Round (Hole G x) u v d) (h : Saturated N v) : Walk G x N p (k+1) v

variable {k : ℕ}

theorem source (w : Walk G x N p k q) :
    Vertex.Proper (Hole G x) p ∧ Saturated N p := by
  induction w with
  | start hp a => exact ⟨hp,a⟩
  | next _ _ _ ih => exact ih

theorem target (w : Walk G x N p k q) :
    Vertex.Proper (Hole G x) q ∧ Saturated N q := by
  cases w with
  | start hp a => exact ⟨hp,a⟩
  | next _ step a => exact ⟨step.last,a⟩

def Keeps (G : SimpleGraph W) (x : W) (p q : W → Ink) (y : W) :=
  Vertex.Route (Spoke G x y) (put x p (p y)) (put x q (q y))

theorem retain [Finite W] (ring : Ring G x N) (five : N.card = 5)
    (w : Walk G x N p k q) :
    ∃ T : Finset W, 3 ≤ T.card + k ∧ T ⊆ choices N p ∧ T ⊆ choices N q ∧
      ∀ y ∈ T, Keeps G x p q y := by
  induction w with
  | start _ h =>
    exact ⟨choices N p,supply five h,Finset.Subset.refl _,Finset.Subset.refl _,
      fun _ _ => Relation.ReflTransGen.refl⟩
  | @next k u v d w step h ih =>
    obtain ⟨T,sz,a,b,keep⟩ := ih
    refine ⟨T ∩ choices N v,?_,(Finset.inter_subset_left.trans a),Finset.inter_subset_right,?_⟩
    · have lt := loss five (target w).2 h step
      have sub : T \ choices N v ⊆ choices N u \ choices N v := by
        intro z hz
        exact Finset.mem_sdiff.mpr ⟨b (Finset.mem_sdiff.mp hz).1,(Finset.mem_sdiff.mp hz).2⟩
      have small := (Finset.card_le_card sub).trans lt
      have add := Finset.card_sdiff_add_card_inter T (choices N v)
      omega
    intro y hy
    obtain ⟨l,r⟩ := Finset.mem_inter.mp hy
    exact (keep y l).trans (lift_round ring step (Finset.mem_filter.mp (b l)).2
      (Finset.mem_filter.mp r).2).route

end
end FourColor.Augment.Local.Port.Dual.Persist
