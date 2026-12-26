import MettapediaFourColor.LocalPortChamberBalance

/-!
# Frequency identities at a pair of centres

Elimination uses the same sixteen four-point probes as for one
centre. Only the frequency of 010123 and one common scale remain.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Six (signature PairAt cuts cuts_valid fixed_pair)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p : W → Ink} {z : Fin 6 → W} {w : Word 6}
  {S : Finset (W → Ink)}

def counts (r t : ℤ) : Fin 18 → ℤ :=
  ![r,t+r,t,t,t,t,t+r,t,t+r,t,t,t,t,r,2*t-r,t,2*t,t]

theorem solve (m : Fin 18 → ℤ) (h : ∀ i, relation m i = 0) :
    m = counts (m 0) (m 17) := by
  have e0 := h 0
  have e1 := h 1
  have e2 := h 2
  have e3 := h 3
  have e4 := h 4
  have e5 := h 5
  have e6 := h 6
  have e7 := h 7
  have e8 := h 8
  have e9 := h 9
  have e10 := h 10
  have e11 := h 11
  have e12 := h 12
  have e13 := h 13
  have e14 := h 14
  have e15 := h 15
  simp [relation] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  funext i
  fin_cases i <;> simp [counts] <;> omega

private theorem unique_small :
    ∀ x y z t : Ink, let w : Word 6 := ![0,(0,1),x,y,z,t]
    Proper w → ¬ Fill w → ∃ i, signature w = signatures i := by
  decide +kernel

theorem entry_sum (ok : Proper w) (all : ¬ Fill w) : ∑ i, entry w i = 1 := by
  have some : ∃ i, signature w = signatures i := by
    refine reduce (fun v => ∃ i, signature v = signatures i) ?_ unique_small ok all
    intro x y v h
    obtain ⟨i,e⟩ := h
    refine ⟨i,?_⟩
    by_contra bad
    have r := fixed_entry (w := v) x y i
    simp [entry,e,bad] at r
  obtain ⟨i,h⟩ := some
  rw [Finset.sum_eq_single i]
  · exact ite_eq_left h
  · intro j _ ne
    have inj : ∀ i j, signatures i = signatures j → i = j := by decide +kernel
    exact ite_eq_right (fun t => ne (inj _ _ (t.symm.trans h)))
  · simp

theorem total (rim : ∀ p ∈ S, Proper (p ∘ z)) (all : ∀ p ∈ S, ¬ Fill (p ∘ z)) :
    ∑ i, frequency S z i = (S.card : ℤ) := by
  unfold frequency
  rw [Finset.sum_comm,Finset.sum_congr rfl (fun p h => entry_sum (rim p h) (all p h))]
  simp

theorem distribution (disk : Divides H z) (cl : Closed H S)
    (rim : ∀ p ∈ S, Proper (p ∘ z)) (all : ∀ p ∈ S, ¬ Fill (p ∘ z)) :
    ∃ r t : ℤ, 0 ≤ r ∧ r ≤ 2*t ∧ (S.card : ℤ) = 4*r + 18*t ∧
      frequency S z = counts r t := by
  have eq := solve _ (balance disk cl rim all)
  refine ⟨_,_,frequency_nonneg _ _ _,?_,?_,eq⟩
  · have h := frequency_nonneg S z 14
    rw [eq] at h
    simp [counts] at h
    omega
  · rw [← total rim all,eq]
    simp [Fin.sum_univ_succ,counts]
    omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber
