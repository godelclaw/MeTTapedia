import MettapediaFourColor.LocalPortTallyTrade

/-!
# Forced connections at the three single colours
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x i j : W} {p q : W → Ink}
  {a b c d e : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}

variable [Fintype W]


structure Locked (G : SimpleGraph W) (x : W) (z : Fin 5 → W) (S : Finset (W → Ink)) : Prop where
  ring : Ring G x z
  closed : Moment.Closed (holeAt G x) S
  full : ∀ p ∈ S, ∀ a, ∃ i, p (z i) = a

theorem upper (r : Ring G x z) {X : W → Prop} {T : Finset (Set W)}
    (cover : ∀ i, X (z i) → piece G X (z i) ∈ T) :
    ((pieces G X).filter (near G x)).card ≤ T.card := by
  apply Finset.card_le_card
  intro C h
  obtain ⟨a,i,b,c⟩ := Finset.mem_filter.mp h
  obtain ⟨l,rfl⟩ := r.full i c
  obtain ⟨g,f⟩ := locate a b
  rw [← f]
  exact cover _ g

theorem joined (r : Ring G x z) (m : Readout p z a b c d) :
    exposed G x p a b ≤ 1 := by
  let X := sites x p a b
  have i : X (z 0) := ⟨(r.center _).ne.symm,.inl m.first⟩
  have j : X (z 1) := ⟨(r.center _).ne.symm,.inr m.gap⟩
  have l : X (z 2) := ⟨(r.center _).ne.symm,.inl m.second⟩
  have f : piece G X (z 0) = piece G X (z 1) := same (r.rim 0) i j
  have g : piece G X (z 1) = piece G X (z 2) := same (r.rim 1) j l
  apply le_trans (upper (X := X) (T := {piece G X (z 1)}) r _)
  · simp
  intro k hk
  suffices v : piece G X (z k) = piece G X (z 1) from Finset.mem_singleton.mpr v
  have w := hk.2
  fin_cases k
  · exact f
  · rfl
  · exact g.symm
  · change p (z 3) = a ∨ p (z 3) = b at w
    rw [m.left] at w
    exact (w.elim m.ac.symm m.bc.symm).elim
  · change p (z 4) = a ∨ p (z 4) = b at w
    rw [m.right] at w
    exact (w.elim m.ad.symm m.bd.symm).elim

theorem alone (lock : Locked G x z S) (hp : p ∈ S)
    (ne : a ≠ b) (l k : Fin 5) (hl : p (z l) = a)
    (u : ∀ i, p (z i) = a → i = l) (v : ∀ i, p (z i) = b → i = k) :
    exposed G x p a b ≤ 1 := by
  let X := sites x p a b
  have a0 : X (z l) := ⟨(lock.ring.center _).ne.symm,.inl hl⟩
  let C := piece G X (z l)
  have both : z k ∈ C := by
    have path := trading (lock.closed.good _ hp) (present G a0) ne
    obtain ⟨i,t⟩ := lock.full _ (along lock.closed hp path) a
    change trade p a b C (z i) = a at t
    rw [trade] at t
    split at t
    next h =>
      rw [Equiv.swap_apply_eq_iff,Equiv.swap_apply_left] at t
      exact v i t ▸ h
    next h => exact (h (show z i ∈ C by rw [u i t]; exact self G a0)).elim
  apply le_trans (upper (X := X) (T := {C}) lock.ring _)
  · simp
  intro i h
  rw [Finset.mem_singleton]
  rcases h.2 with m|m
  · rw [u i m]
  rw [v i m]; exact ((member a0).mp both).2

end
end FourColor.Augment.Local.Port.Vertex.Tally
