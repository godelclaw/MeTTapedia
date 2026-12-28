import MettapediaFourColor.LocalPortPersistSupply

/-!
# A round can cost at most one available spoke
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

theorem partner (step : Round G p q d) (single : Alone N p y) {z : W}
    (mem : z ∈ N) (ne : z ≠ y) (same : q z = q y ∨ q z = q y + d) : p z = p y + d :=
  (show ∀ u v a b s : Ink, (u = a ∨ u+s = a) → (v = b ∨ v+s = b) →
    v ≠ u → (b = a ∨ b = a+s) → v = u+s by decide +kernel)
    _ _ _ _ _ (step.step y) (step.step z) (single z mem ne) same

/-- Two other sites in the pair of the disappearing singleton must have
shared the repeated colour before the round. -/
theorem lost (step : Round G p q d) (sat : Saturated N q)
    (single : Alone N p y) (gone : ¬ Alone N q y) : count N p (p y + d) ≠ 1 := by
  unfold Alone at gone
  push Not at gone
  obtain ⟨z,hz,nz,h⟩ := gone
  obtain ⟨t,ht,e⟩ := sat (q y + d)
  have miss : q t ≠ q y := by
    rw [e]
    exact (show ∀ x d : Ink, d ≠ 0 → x + d ≠ x by decide +kernel) _ _ step.nz
  have a := partner step single hz nz (.inl h)
  have b := partner step single ht (fun h => miss (congrArg q h)) (.inr e)
  intro one
  rw [← a] at one
  exact solo hz one t ht (fun s => miss ((congrArg q s).trans h)) (b.trans a.symm)

theorem loss (h : N.card = 5) (src : Saturated N p) (dst : Saturated N q)
    (step : Round G p q d) :
    (choices N p \ choices N q).card ≤ 1 := by
  obtain ⟨b,_,one⟩ := repeated h src
  have fixed (v) (hv : v ∈ choices N p \ choices N q) : p v + d = b := by
    obtain ⟨hv,off⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨mem,single⟩ := Finset.mem_filter.mp hv
    have bad := lost step dst single (fun g => off (Finset.mem_filter.mpr ⟨mem,g⟩))
    exact Classical.byContradiction fun ne => bad (one _ ne)
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have s := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
  exact Classical.byContradiction fun ne =>
    s i (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1 ne
      (add_right_cancel ((fixed i hi).trans (fixed j hj).symm))

end
end FourColor.Augment.Local.Port.Dual.Persist
