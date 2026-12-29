import MettapediaFourColor.LocalPortPinnedContact
import MettapediaFourColor.LocalPortDiameterBond

/-!
# A connected separating cut leaves a single interval on any rim
-/
namespace FourColor.Augment.Local.Port.Vertex.Trail
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {k : ℕ} [NeZero k] {z : Fin k → W}

variable {i j : Fin k} {b u v : W → F2}

theorem around {P : Fin k → Prop} (start : P 0) (step : ∀ i, P i → P (i + 1)) :
    ∀ i, P i := by
  rintro ⟨i,h⟩
  induction i with
  | zero => exact start
  | succ i ih =>
    have prev : i < k := by omega
    have e : (⟨i+1,h⟩ : Fin k) = ⟨i,prev⟩ + 1 := by
      exact Fin.ext (Fin.val_add_one_of_lt' (i := ⟨i,prev⟩) h).symm
    rw [e]
    exact step _ (ih prev)

theorem connected (ring : ∀ i, H.Adj (z i) (z (i + 1))) (i j) :
    H.Reachable (z i) (z j) := by
  have con : ∀ i, H.Reachable (z 0) (z i) :=
    around .rfl fun k path => path.trans (ring k).reachable
  exact (con i).symm.trans (con j)

theorem change (d : u (z i) ≠ u (z j)) : ∃ t, u (z t) ≠ u (z (t+1)) := by
  by_contra! same
  have flat : ∀ i, u (z 0) = u (z i) := around rfl fun t e => e.trans (same t)
  exact d ((flat i).symm.trans (flat j))

theorem along_bit {x y : W} (path : (graph H u).Reachable x y)
    (flat : ∀ ⦃r s⦄, H.Adj r s → u r = u s → v r = v s) : v x = v y := by
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl => rfl
  | tail _ e ih => exact ih.trans (flat e.1 e.2)

/-- A dividing bit need not be a viable colouring layer. -/
theorem shore (disk : Divides H z) (d : u (z i) ≠ u (z j)) :
    ∃ l r, l ≠ r ∧ u (z l) ≠ u (z (l+1)) ∧ ∃ v : W → F2, Barrier.respects H u v ∧
      ∀ a, v (z a) ≠ 0 ↔ between l r a := by
  obtain ⟨l,cross⟩ := change d
  let f (x) : Ink := (u x,0)
  have read (x) : bit (ink 1) (f x) = u x :=
    (show ∀ x : F2, bit (ink 1) (x,0) = x by decide +kernel) _
  have t : Turn (f ∘ z) (ink 1) l := by
    simp only [Turn,Function.comp_apply,read]
    exact cross
  obtain ⟨r,n,_,a,v,w⟩ := disk _ _ _ t
  exact ⟨l,r,n.symm,cross,a,
    fun r s g eq => v g ((read r).trans (eq.trans (read s).symm)),w⟩

theorem interval (disk : Divides H z) (ring : ∀ i, H.Adj (z i) (z (i + 1)))
    (bond : Barrier.Bond H (z i) (z j) u) (same : Barrier.respects H b u) :
    ∃ l r, l ≠ r ∧ b (z l) ≠ b (z (l+1)) ∧
      ¬ (between l r i ↔ between l r j) ∧ ∃ v : W → F2,
        Barrier.respects H b v ∧ ∀ a, v (z a) ≠ 0 ↔ between l r a := by
  obtain ⟨l,r,n,m,f,ok,key⟩ := shore disk bond.split
  refine ⟨l,r,n,mt (same (ring l)) m,?_,f,fun _ _ h e => ok h (same h e),key⟩
  have cut : f (z l) ≠ f (z (l+1)) :=
    (shore_jumps (t := f ∘ z) n key l).mpr (.inl rfl)
  have lr (a) : f (z i) = f (z a) ∨ f (z j) = f (z a) :=
    (bond.sides _ (connected ring i a)).imp (fun s => along_bit s ok) (fun s => along_bit s ok)
  rw [← key,← key,← (show ∀ x y : F2, x = y ↔ (x ≠ 0 ↔ y ≠ 0) by decide +kernel)]
  rcases lr l with s|s <;> rcases lr (l+1) with t|t <;> grind

end
end FourColor.Augment.Local.Port.Vertex.Trail
