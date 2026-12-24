import MettapediaFourColor.LocalPortRegionWindow

/-!
# Choosing one complete matching against several earlier failures

Any nine demands can be met in each ten-term window of a protected
walk. For a different use of the same walk, specify four arbitrary
old perfect matchings and one extra demand. One new matching meets
that demand and every demand missed by any of the four.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
namespace Five
variable {w : Fin 5 → V} {a b : Fin 5} {N : SimpleGraph V}

variable {X : ℕ → Stage K w} {z : V → F2} {U : Finset V}

include sphere g in
theorem Run.nine (r : Facial D w) (h : Run D X) (n : ℕ)
    (P : Fin 9 → Face D → Ink) (tests : ∀ i, Demand D (P i)) :
    ∃ j : Fin 10, ∀ i, Hits D (X (n + j.val)).now (P i) := by
  by_contra fail
  simp only [hits_iff] at fail
  push Not at fail
  choose f miss using fail
  have inj : Function.Injective f := by
    intro i j e
    apply Fin.ext
    apply h.sparse sphere g r (tests (f j)) n _ _ i.isLt j.isLt _ (miss j)
    rw [← e]
    exact miss i
  exact (by decide : ¬ Fintype.card (Fin 10) ≤ Fintype.card (Fin 9))
    (Fintype.card_le_of_injective f inj)

omit [Fintype V] [DecidableEq V] in
theorem Run.reaches (h : Run D X) (n : ℕ) (a : Fin 5) :
    ∃ i : Fin 5, (X (n + i.val)).pos = a := by
  obtain ⟨i,u⟩ := (show ∀ x a : Fin 5, ∃ i : Fin 5, x + shift i.val = a
    by decide +kernel) (X n).pos a
  exact ⟨i,(h.position _ _).trans u⟩

include sphere g in
theorem Run.shield (r : Facial D w) (h : Run D X) (n : ℕ) (a : Fin 5) (d : Demand D p) :
    ∃ j : Fin 10, (X (n + j.val)).pos = a ∧ Hits D (X (n + j.val)).now p ∧
      ∀ M, Local.Full K M → ¬ Occupies M w a → Clears D M (X (n + j.val)).now := by
  obtain ⟨i,u⟩ := h.reaches n a
  have pick : ∃ j : Fin 10, (X (n + j.val)).pos = a ∧ Hits D (X (n + j.val)).now p := by
    by_cases v : Hits D (X (n + i.val)).now p
    · exact ⟨⟨i.val,by omega⟩,u,v⟩
    have old : Flat D (X (n + i.val)).now p := not_not.mp (fun no => v (hits_iff.mpr no))
    refine ⟨⟨i.val + 5,by omega⟩,?_,?_⟩
    · change (X (n + (i.val + 5))).pos = a
      rw [← Nat.add_assoc,h.position (n+i.val),show shift 5 = 0 by decide,add_zero,u]
    change Hits D (X (n + (i.val + 5))).now p
    rw [← Nat.add_assoc]
    exact h.lap sphere g r _ p d old
  obtain ⟨j,f,b⟩ := pick
  refine ⟨j,f,b,?_⟩
  intro M v off q demand miss
  apply hits_iff.mpr
  intro s
  apply off
  rw [← f]
  exact (X _).active.pin sphere g demand s v miss

include sphere g in
theorem Run.four (r : Facial D w) (h : Run D X) (n : ℕ)
    (L : Fin 4 → SimpleGraph V) (m : ∀ i, Local.Full K (L i)) (d : Demand D p) :
    ∃ j : Fin 10, Hits D (X (n + j.val)).now p ∧ ∀ i, Clears D (L i) (X (n + j.val)).now := by
  have free : ∃ a : Fin 5, ∀ i, ¬ Occupies (L i) w a := by
    by_contra! busy
    choose f occ using busy
    have inj : Function.Injective f := by
      intro i j e
      exact (r.cycle sphere g).exclusive (m (f j)) (e ▸ occ i) (occ j)
    exact (by decide : ¬ Fintype.card (Fin 5) ≤ Fintype.card (Fin 4))
      (Fintype.card_le_of_injective f inj)
  obtain ⟨a,u⟩ := free
  obtain ⟨j,_,b,f⟩ := h.shield sphere g r n a d
  exact ⟨j,b,fun i => f _ (m i) (u i)⟩

include sphere g in
theorem supplied (state : Residual K (around D) z U) :
    ∃ w : Fin 5 → V, Facial D w ∧ ∃ X : ℕ → Stage K w, Run D X ∧
      ∀ n (L : Fin 4 → SimpleGraph V), (∀ i, Local.Full K (L i)) →
      ∀ p, Demand D p → ∃ j : Fin 10, Hits D (X (n + j.val)).now p ∧
        ∀ i, Clears D (L i) (X (n + j.val)).now := by
  obtain ⟨_,_,_,_,_,u⟩ := state.pentagon
  have r := facial u
  obtain ⟨X,h,_⟩ := start sphere g r state 0
  exact ⟨_,r,X,h,fun n L m _ => h.four sphere g r n L m⟩

end Five

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
