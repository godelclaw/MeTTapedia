import MettapediaFourColor.LocalPortSixProbes

/-!
# An exact distribution in one class

Three nonnegative integers a,b,c count the three possible groups
of four exit pairs. Two others d,e count the words with a repeated
triple of corner colours. Their sums coincide. The twenty frequencies
add up to ten times that common sum.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Six
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p : W → Ink} {z : Fin 6 → W} {w : Word 6}
  {S : Finset (W → Ink)}

def counts (a b c d e : ℤ) : Fin 20 → ℤ :=
  ![a,a+b,b,d,d,b,b+c,c,a,d,b+c,e,a+c,c,e,e,a+c,a+b,e,d]

theorem solve (m : Fin 20 → ℤ) (h : ∀ i, relation m i = 0) :
    m 0 + m 2 + m 7 = m 3 + m 15 ∧ m = counts (m 0) (m 2) (m 7) (m 3) (m 15) := by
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
  refine ⟨by omega,?_⟩
  funext i
  fin_cases i <;> simp [counts] <;> omega

private theorem unique_small :
    ∀ x y z t : Ink, let w : Word 6 := ![0,(0,1),x,y,z,t]
    Proper w → Full w → ∃ i, signature w = signatures i := by
  decide +kernel

theorem entry_sum (ok : Proper w) (all : Full w) : ∑ i, entry w i = 1 := by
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

theorem total (rim : ∀ p ∈ S, Proper (p ∘ z)) (all : ∀ p ∈ S, Full (p ∘ z)) :
    ∑ i, frequency S z i = (S.card : ℤ) := by
  unfold frequency
  rw [Finset.sum_comm,Finset.sum_congr rfl (fun p h => entry_sum (rim p h) (all p h))]
  simp

theorem counts_sum {a b c d e : ℤ} (h : a + b + c = d + e) :
    ∑ i, counts a b c d e i = 10*(a+b+c) := by
  simp [Fin.sum_univ_succ,counts]
  omega

theorem distribution (disk : Divides H z) (cl : Closed H S)
    (rim : ∀ p ∈ S, Proper (p ∘ z)) (all : ∀ p ∈ S, Full (p ∘ z)) :
    ∃ a b c d e : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧
      a + b + c = d + e ∧ (S.card : ℤ) = 10*(a+b+c) ∧ frequency S z = counts a b c d e := by
  obtain ⟨h,eq⟩ := solve _ (balance disk cl rim all)
  refine ⟨_,_,_,_,_,frequency_nonneg _ _ _,frequency_nonneg _ _ _,frequency_nonneg _ _ _,
    frequency_nonneg _ _ _,frequency_nonneg _ _ _,h,?_,eq⟩
  rw [← total rim all]
  exact (congrArg (fun m : Fin 20 → ℤ => ∑ i, m i) eq).trans (counts_sum h)

end
end FourColor.Augment.Local.Port.Dual.Moment.Six
