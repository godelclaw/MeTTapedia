import MettapediaFourColor.LocalPortMixedFanChoose

/-!
# Geometric supply of every disk in the mixed fan
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride.Mixed
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {W : Type} {G E : SimpleGraph W} {p q : W → Ink}
  {l a r m h : W} {s : List (Tile W)} {t : Tile W}

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast Pentads.Curvature.Seam

variable {R : Data G} {n u : ℕ} {f z : ℕ → W} [G.LocallyFinite]
  (geo : WheelGeometricDomain.Data R)

def FiveDisks (R : Data G) :=
  ∀ (u) (r : Fin 5 → W), RimAt R u r → Divides (erase G (· = u)) r

include geo in
theorem corridor (b : Petals R h f z u n) (disks : FiveDisks R) :
    Lane G h (f u) (z u) (columns f z u n) ∧
      ∀ i ∈ columns f z u n, G.Adj i.x i.h ∧ G.Adj i.v i.x := by
  induction n generalizing u with
  | zero => exact ⟨.stop,by simp [columns]⟩
  | succ n ih =>
    have left := b u le_rfl (by omega)
    have right := b (u+1) (by omega) (by omega)
    obtain ⟨later,edges⟩ := ih b.next
    rw [columns]
    refine ⟨.next (left.spoke 1).symm (right.spoke 1).symm
      (left.edge geo.triangular 2) ?_ later,?_⟩
    · have eq : (fun i => (![h, f u, z u, z (u+1), f (u+2)] : Fin 5 → W) (i+2)) =
          ![z u, z (u+1), f (u+2), h, f u] := by funext i; fin_cases i <;> rfl
      exact eq ▸ disks _ _ (left.add 2)
    intro i mi
    rcases List.mem_cons.mp mi with rfl|e
    · exact ⟨right.edge geo.triangular 2,right.spoke 2⟩
    exact edges i e

variable [Finite W] {v w : Fin (2 * n + 3) → W}

include geo in
theorem anchored (hub : RimAt R h v) (op : Opposite R v w)
    (five : ∀ i, 0 < i → i ≤ 2 * n → G.degree (index v i) = 5)
    (shape : columns (index v) (index w) 0 n = t::s)
    (disks : FiveDisks R) :
    Cap G h (index v 0) (index w 0) t s (index v (2*n+1)) (index v (2*n+2)) ∧
      Lane G h t.v t.h s := by
  have b := petals geo hub op five
  have pos : 0 < n := by
    cases n
    · simp [columns] at shape
    omega
  have first : RimAt R t.u ![h, index v 0, index w 0, t.x, t.v] := by
    have e := b 0 le_rfl (by omega)
    cases n with
    | zero => omega
    | succ k =>
      rw [columns] at shape
      rw [← (List.cons.inj shape).1]
      exact e
  have o := outline hub
  have lay := layout geo o b pos
  have even := b.even
  obtain ⟨lan,edges⟩ := corridor geo b disks
  simp only [shape] at lay even lan edges
  have mid : G.Adj (index v 0) (index v (2*n+2)) := by
    have e := (hub.edge geo.triangular (↑(2*n+2))).symm
    rw [← Nat.cast_add_one,show (↑(2*n+2+1) : Fin (2*n+3)) = 0 from Fin.natCast_self (2*n+3)] at e
    simpa only [index,Nat.cast_zero] using e
  cases lan with
  | next _ _ _ _ tail =>
    refine ⟨⟨lay,o.adj _,o.adj _,o.adj _,mid,first.edge geo.triangular 1,?_,even,
      fun i mi => (edges i mi).1,fun i mi => (edges i mi).2⟩,tail⟩
    have eq : (fun i => (![h, index v 0, index w 0, t.x, t.v] : Fin 5 → W) (i+1)) =
      ![index v 0, index w 0, t.x, t.v, h] := by funext i; fin_cases i <;> rfl
    exact eq ▸ disks _ _ (first.add 1)

end
end FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride.Mixed
