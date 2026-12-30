import MettapediaFourColor.LocalPortRibbonLink
import MettapediaFourColor.LocalPortBlinkOuter

/-!
# Colour forced into both adjacent outer fans
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Ribbon
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore Blink
variable {W : Type} {G : SimpleGraph W} {x y i j u v r s t : W} {p q l : W → Ink}
  {a b c d k : Ink} {z : Fin 5 → W} {n : ℕ}


open Port.Dual.Moment Fin.NatCast

variable {M : W → Prop}

/-- Settling any noncentral spoke settles the whole open fan when
the missing colour is absent from it. The degree is arbitrary. -/
theorem fan [G.LocallyFinite] [Finite W] {R : Data G}
    (geo : WheelGeometricDomain.Data R) (adj : G.Adj x t)
    (hi : G.Adj t i) (hj : G.Adj t j) (ix : i ≠ x) (jx : j ≠ x)
    (clear : ¬ M t) (bare : ∀ w, G.Adj t w → w ≠ x → ¬ M w)
    (ht : Fixed (holeAt G x) M u v t) (hs : Fixed (holeAt G x) M u v i) :
    Fixed (holeAt G x) M u v j := by
  let k := G.degree t
  have pos : 0 < (G.neighborFinset t).card :=
    Finset.card_pos.mpr ⟨i,(G.mem_neighborFinset _ _).mpr hi⟩
  rw [card_neighborFinset_eq_degree] at pos
  have : NeZero k := ⟨pos.ne'⟩
  obtain ⟨b,row,z0⟩ := RimAt.around (k := k) geo (x := t) rfl adj.symm
  obtain ⟨l,rfl⟩ := row.covers hi
  obtain ⟨r,rfl⟩ := row.covers hj
  let P (w : Fin k) := Fixed (holeAt G x) M u v (b w)
  have miss (w : Fin k) (pos : w.val ≠ 0) : b w ≠ x :=
    fun e => pos (congrArg Fin.val (row.dist (e.trans z0.symm)))
  have step (a b' : Fin k) (sa : a.val ≠ 0) (sb : b'.val ≠ 0)
      (e : G.Adj (b a) (b b')) : P a → P b' := fun o =>
    .join ht o ⟨adj.ne.symm,miss _ sa,row.spoke _⟩ ⟨miss _ sa,miss _ sb,e⟩
      ⟨miss _ sb,adj.ne.symm,(row.spoke _).symm⟩ clear
      (bare _ (row.spoke _) (miss _ sa)) (bare _ (row.spoke _) (miss _ sb))
  have same (a : ℕ) (nz : a ≠ 0) (lt : a < k) : P (a : Fin k) ↔ P 1 := by
    induction a with
    | zero => contradiction
    | succ a ih =>
      by_cases h : a = 0
      · simp [h]
      have ma : (a : Fin k).val ≠ 0 := by
        change a % k ≠ 0
        rw [Nat.mod_eq_of_lt (by omega)]
        exact h
      have mb : ((a+1 : ℕ) : Fin k).val ≠ 0 := by
        change (a+1) % k ≠ 0
        rw [Nat.mod_eq_of_lt lt]
        exact nz
      have e : G.Adj (b (a : Fin k)) (b ((a+1 : ℕ) : Fin k)) := by
        rw [Nat.cast_add,Nat.cast_one]
        exact row.edge geo.triangular _
      exact (Iff.intro (step _ _ mb ma e.symm) (step _ _ ma mb e)).trans (ih h (by omega))
  have all (w : Fin k) (ne : b w ≠ x) : P w ↔ P 1 := by
    have nonz : w.val ≠ 0 := fun h =>
      ne ((congrArg b (Fin.ext h : w = 0)).trans z0)
    have a := same w.val nonz w.isLt
    rwa [show (w.val : Fin k) = w from Fin.ext (Nat.mod_eq_of_lt w.isLt)] at a
  exact (all r jx).mpr ((all l ix).mp hs)

theorem need [G.LocallyFinite] [Finite W] {R : Data G}
    (geo : WheelGeometricDomain.Data R) (h : Ring G x z)
    (one : ∀ i : Fin 5, p (z i) = p (z 0) → i = 0)
    (split : ¬ Fused (holeAt G x) (fun u => p u = p (z 0)) z)
    (j : Fin 5) (center : j = 2 ∨ j = 3) :
    ∃ t, (holeAt G x).Adj (z j) t ∧ p t = p (z 0) := by
  by_contra no
  have bare (w) (e : G.Adj (z j) w) (a : w ≠ x) : p w ≠ p (z 0) :=
    fun g => no ⟨w,⟨(h.center _).ne.symm,a,e⟩,g⟩
  have miss : p (z j) ≠ p (z 0) := fun e => by
    have := one _ e
    rcases center with rfl|rfl <;> contradiction
  apply split
  rcases center with rfl|rfl
  · exact .inr (.inl (fan geo (h.center 2) (h.rim 2) (h.rim 1).symm
      (h.center _).ne.symm (h.center _).ne.symm miss bare .left .right))
  exact .inr (.inr (.inl (fan geo (h.center 3) (h.rim 2).symm (h.rim 3)
    (h.center _).ne.symm (h.center _).ne.symm miss bare .right .left)))

end
end FourColor.Augment.Local.Port.Vertex.Tally.Ribbon
