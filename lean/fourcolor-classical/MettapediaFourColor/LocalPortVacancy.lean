import MettapediaFourColor.LocalPortSixMove

/-!
# Geometric reachability with one choice at a five and two at a six

The input records only degrees, edges and sets. At a six the actual
field decides which of two neighbours receives the vacancy. Supply
continuations for both so that either choice reaches the target.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

variable [G.LocallyFinite] {a : Finset W} {v : W}

inductive Pull (G : SimpleGraph W) [G.LocallyFinite] (s a : Finset W) : W → Prop
  | root {x : W} : x ∈ a → Pull G s a x
  | five {x y : W} : G.degree x = 5 → G.Adj x y → y ∈ s →
      Pull G s a y → Pull G s a x
  | six {x y z : W} : G.degree x = 6 → G.Adj x y → G.Adj x z → y ≠ z →
      y ∈ s → z ∈ s → Pull G s a y → Pull G s a z → Pull G s a x

theorem Pull.bind (f : Pull G s a x) {c : Finset W} (k : ∀ i ∈ a, Pull G s c i) :
    Pull G s c x := by
  induction f with
  | root m => exact k _ m
  | five d e m _ next => exact .five d e m next
  | six d e g n m l _ _ left right => exact .six d e g n m l left right

variable [Finite W] [DecidableEq W]

theorem Best.either (b : Best G s p (insert x u) q) (out : x ∉ u)
    (d : Triple.Atlas R) (six : G.degree x = 6)
    (e : G.Adj x y) (a : G.Adj x v) (ne : y ≠ v) (my : y ∈ s) (mv : v ∈ s) :
    ∃ h, (h = y ∨ h = v) ∧ h ∉ u ∧ ∃ r, Vertex.Route (erase G (· ∈ s)) q r ∧
      Best G s p (insert h u) r := by
  obtain ⟨h,hh,w,l,ok⟩ := six_send d six e a ne (Finset.mem_insert_self _ _) b.ok
  have adj : G.Adj x h := hh.elim (fun k => k.symm ▸ e) (fun k => k.symm ▸ a)
  have inside : h ∈ s := hh.elim (fun k => k.symm ▸ my) (fun k => k.symm ▸ mv)
  rw [Finset.insert_comm,Finset.erase_insert (by simp [adj.ne,out])] at ok
  have inc : insert h u ⊆ s := Finset.insert_subset inside ((Finset.subset_insert _ _).trans b.sub)
  have least := b.least _ inc _ (b.keep l) ok
  rw [Finset.card_insert_of_notMem out] at least
  have hy : h ∉ u := by
    intro m
    rw [Finset.insert_eq_of_mem m] at least
    omega
  exact ⟨h,hh,hy,w,reopen_route b.sub b.ok l,inc,b.keep l,ok,fun v mv z vz good => by
    rw [Finset.card_insert_of_notMem hy,← Finset.card_insert_of_notMem out]
    exact b.least _ mv z vz good⟩

theorem Best.pull (b : Best G s p (insert x u) q) (out : x ∉ u)
    (d : Triple.Atlas R) (plan : Pull G s a x) :
    ∃ h ∈ a, h ∉ u ∧ ∃ r, Vertex.Route (erase G (· ∈ s)) q r ∧
      Best G s p (insert h u) r := by
  induction plan generalizing q with
  | root m => exact ⟨_,m,out,q,.refl,b⟩
  | five deg e m _ next =>
    obtain ⟨n,w,l,c⟩ := b.forward out d deg e m
    obtain ⟨h,ah,hu,r,v,rh⟩ := next c n
    exact ⟨h,ah,hu,r,l.trans v,rh⟩
  | six deg e g n m k _ _ left right =>
    obtain ⟨h,rfl|rfl,hu,w,l,c⟩ := b.either out d deg e g n m k
    · obtain ⟨i,ai,iu,r,v,rh⟩ := left c hu
      exact ⟨i,ai,iu,r,l.trans v,rh⟩
    obtain ⟨i,ai,iu,r,v,rh⟩ := right c hu
    exact ⟨i,ai,iu,r,l.trans v,rh⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
