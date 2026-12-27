import MettapediaFourColor.StraightPoleRunSize

/-!
# Supply an oriented seven-star without choosing a favourable opening
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

structure SevenRow (R : Data G) (v w : W) (u : Fin 7 → W) : Prop where
  size : G.degree v = 7
  zero : u 0 = w
  turn : ∀ i, Corner R v (u i) (u (i+1))
  right : G.degree (u 1) = 6 ∧ G.degree (u 2) = 6
  left : G.degree (u 6) = 6 ∧ G.degree (u 5) = 6
  pair : G.degree (u 3) = 5 ∧ G.degree (u 4) = 5

include geo in
theorem seven_row (cov : Covered G) (apart : ApartAt G v) (no : ¬Fan G v)
    (vw : G.Adj v w) (large : 7 ≤ G.degree w)
    (hot : G.degree v < (rim_fives G v).card + 6)
    (m : ℕ) (big : 7 ≤ m) (deg : G.degree v = m) : ∃ u, SevenRow R v w u := by
  let d : G.Dart := ⟨(v,w),vw⟩
  let u : Fin m → W := WheelNeighborhood.neighbor R d
  have pos : 0 < m := by omega
  have inj := WheelNeighborhood.neighbor_injective R d geo.cyclic (n := m) deg pos
  have near (i) : G.Adj v (u i) := WheelNeighborhood.adjacent R d i
  have step (i : Fin m) : G.Adj (u i) (u (WheelNeighborhood.next pos i)) :=
    (Corner.rotate R geo.triangular (WheelNeighborhood.corner R d geo.cyclic deg pos i)).1
  have edge (i j : Fin m) (e : j.val = i.val + 1) : G.Adj (u i) (u j) := by
    have eq : j = WheelNeighborhood.next pos i :=
      Fin.ext (e.trans (Nat.mod_eq_of_lt (by omega : i.val + 1 < m)).symm)
    exact eq.symm ▸ step i
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  let c : Fin m := ⟨2,by omega⟩
  let l : Fin m := ⟨m-2,by omega⟩
  let r : Fin m := ⟨m-1,by omega⟩
  have close : G.Adj (u r) (u a) := by
    have eq : WheelNeighborhood.next pos r = a := by
      apply Fin.ext
      change ((m - 1) + 1) % m = 0
      rw [Nat.sub_add_cancel pos,Nat.mod_self]
    rw [← eq]
    exact step r
  have right := two_six geo cov apart vw large (near c) (near b)
    (edge b c rfl).symm (edge a b rfl)
    (fun e => (by decide : (0:ℕ) ≠ 2) (congrArg Fin.val (inj (show u a = u c from e))))
  have left := two_six geo cov apart vw large (near l) (near r)
    (edge l r (by change m-1=m-2+1; omega)) close.symm
    (fun e => (by omega : 0 ≠ m-2) (congrArg Fin.val (inj (show u a = u l from e))))
  have pair := inner_run big deg u inj near hot large right.1 right.2 left.2 left.1
  have size := run_size big deg u inj near hot edge no large right.1 right.2 left.2 left.1
  cases size
  exact ⟨u,deg,rfl,fun i => WheelNeighborhood.corner R d geo.cyclic deg pos i,
    right,left,pair 3 (by decide) (by decide),pair 4 (by decide) (by decide)⟩

end
end FourColor.Augment.Local.Straight.Surround
