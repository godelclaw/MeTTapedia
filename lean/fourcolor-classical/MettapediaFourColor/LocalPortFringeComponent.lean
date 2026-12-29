import MettapediaFourColor.LocalPortFringeSeparator

/-!
# Summing an inequality over all components of an arbitrary erased set
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Fringe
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

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

open FourColor.Augment.Local.Port.Height.Flood (Fives)

variable [Fintype W] [G.LocallyFinite] [DecidableEq W] (geo : WheelGeometricDomain.Data R)

omit [Fintype W] [G.LocallyFinite] [DecidableEq W] in
def Sealed (G : SimpleGraph W) (s t : Finset W) :=
  t ⊆ s ∧ ∀ ⦃i j⦄, i ∈ t → j ∈ s → G.Adj i j → j ∈ t

omit [Fintype W] [G.LocallyFinite] [DecidableEq W] in
theorem component_sum (f : W → ℤ)
    (bound : ∀ t, Sealed G s t → t.Nonempty → Together G t → ∑ i ∈ t, f i ≤ 0) :
    ∑ i ∈ s, f i ≤ 0 := by
  classical
  suffices claim : ∀ t, Sealed G s t → ∑ i ∈ t, f i ≤ 0 from
    claim s ⟨Finset.Subset.refl _,fun _ _ _ a _ => a⟩
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro h
    rcases t.eq_empty_or_nonempty with rfl|n
    · simp
    by_cases k : Together G t
    · exact bound t h n k
    unfold Together at k
    push Not at k
    obtain ⟨b,⟨x,mx,bx⟩,cl,no⟩ := k
    have left := ih (t ∩ b) ⟨Finset.inter_subset_left,fun sub =>
      no (sub.trans Finset.inter_subset_right)⟩
      ⟨Finset.inter_subset_left.trans h.1,by
        intro i j mi sj e
        have mj := h.2 (Finset.mem_inter.mp mi).1 sj e
        exact Finset.mem_inter.mpr ⟨mj,cl _ (Finset.mem_inter.mp mi).2 _ mj e⟩⟩
    have right := ih (t \ b) ⟨Finset.sdiff_subset,fun sub => (Finset.mem_sdiff.mp (sub mx)).2 bx⟩
      ⟨Finset.sdiff_subset.trans h.1,by
        intro i j mi sj e
        obtain ⟨a,d⟩ := Finset.mem_sdiff.mp mi
        exact Finset.mem_sdiff.mpr ⟨h.2 a sj e,fun bj => d (cl j bj i a e.symm)⟩⟩
    rw [← Finset.sum_inter_add_sum_sdiff t b f]
    omega

omit [G.LocallyFinite] in
theorem Sealed.boundary (a : Sealed G s t) : edge G t ⊆ sᶜ := by
  intro x mx
  obtain ⟨out,y,my⟩ := mem.mp mx
  obtain ⟨m,e⟩ := mem_spokesIn.mp my
  exact Finset.mem_compl.mpr (fun k => out (a.2 m k e.symm))

include geo

omit [Fintype W] [DecidableEq W] in
theorem Sealed.first (a : Sealed G s t) (m : y ∈ starts R t x) :
    y ∈ starts R s x := by
  obtain ⟨i,z,c,f⟩ := mem_starts.mp m
  exact mem_starts.mpr ⟨a.1 i,z,c,fun k => f (a.2 i k (Corner.rotate R geo.triangular c).1)⟩

omit [Fintype W] [DecidableEq W] in
theorem Sealed.agree [Finite W] (a : Sealed G s t) (m : x ∈ t) :
    weight G s x = weight G t x := by
  have e : spokesIn G s x = spokesIn G t x := by
    ext y
    simp only [mem_spokesIn]
    exact ⟨fun h => ⟨a.2 m h.1 h.2,h.2⟩,fun h => ⟨a.1 h.1,h.2⟩⟩
  have k : starts R s x = starts R t x := by
    ext y
    refine ⟨fun h => ?_,a.first geo⟩
    obtain ⟨i,z,c,f⟩ := mem_starts.mp h
    exact mem_starts.mpr ⟨a.2 m i c.1,z,c,fun j => f (a.1 j)⟩
  rw [measure geo,measure geo,e,k]

theorem Sealed.support (a : Sealed G s t)
    (large : ∀ i ∈ sᶜ, (spokesIn G sᶜ i).Nonempty) :
    ((edge G t).card : ℤ) ≤ ∑ y ∈ t, ∑ x ∈ sᶜ, if y ∈ starts R s x then (1 : ℤ) else 0 := by
  have step (x) (mx : x ∈ sᶜ) : (if x ∈ edge G t then (1 : ℤ) else 0) ≤
      ∑ y ∈ t, if y ∈ starts R s x then (1 : ℤ) else 0 := by
    split
    · next mt =>
      have nz : (spokesIn G tᶜ x).Nonempty := by
        obtain ⟨y,my⟩ := large x mx
        obtain ⟨h,e⟩ := mem_spokesIn.mp my
        exact ⟨y,mem_spokesIn.mpr ⟨Finset.mem_compl.mpr (fun k =>
          Finset.mem_compl.mp h (a.1 k)),e⟩⟩
      obtain ⟨y,m⟩ := Finset.card_pos.mp (positive_runs geo (mem.mp mt).2 nz)
      simp only [Finset.sum_ite_mem, Finset.sum_const, Int.nsmul_eq_mul, mul_one,
        Nat.one_le_cast, Finset.one_le_card]
      exact ⟨y,Finset.mem_inter.mpr ⟨(mem_starts.mp m).1,a.first geo m⟩⟩
    · simp
  rw [Finset.sum_comm]
  simpa [Finset.inter_eq_right.mpr a.boundary] using Finset.sum_le_sum step

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Fringe
