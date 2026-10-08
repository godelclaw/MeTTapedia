import Mettapedia.GraphTheory.FourColor.CappedCorridorConstruction

/-! # Structural geometry of the closed capped corridor

Small cuts restrict to small cuts of both caps and the corridor cycle.
Each restriction is constant; multiple seam edges force all constants to
agree. This establishes connectedness and bridge-freedom without a table
of vertex subsets. -/

namespace Mettapedia.GraphTheory.FourColor.CappedCorridor

open GoertzelV24OpenTangleComposition GoertzelV24CompositeSeamMultigraph
open GoertzelV24BoundaryEssentialGluing Multigraph BoundarySmallCutProfile
open SmallCutConnectedBridgeless SmallCutReplacementCore OpenTangleCutDartSum
open SerialTangleSmallCutTransfer ZigzagRing OpenTangleSmallCutReplacement
open GoertzelV24TwoEdgeCutMinimality
open GoertzelV24CompositeSeamCubic GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable tubeVertexFintype tubeInteriorFintype
set_option backward.isDefEq.respectTransparency false
variable (k : ℕ) [NeZero k] (hk : 2 ≤ k)

theorem caps_cutSize (s : CapVertex k → Bool) :
    cutSize (sideMultigraph (caps k hk)) s =
      cutSize (sideMultigraph (CycleCap.openCap k hk)) (s ∘ Sum.inl) +
      cutSize (sideMultigraph (CycleCap.openCap k hk)) (s ∘ Sum.inr) := by
  have h := twice_cutSize (caps k hk) s
  have hl := twice_cutSize (CycleCap.openCap k hk) (s ∘ Sum.inl)
  have hr := twice_cutSize (CycleCap.openCap k hk) (s ∘ Sum.inr)
  conv at h =>
    rhs
    simp only [caps, capInteriorVert, Fintype.sum_sum_type,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply]
  conv at hl =>
    rhs
    simp only [CycleCap.openCap, asOpen, CycleCap.cap, Function.comp_apply]
  conv at hr =>
    rhs
    simp only [CycleCap.openCap, asOpen, CycleCap.cap, Function.comp_apply]
  omega

theorem base_connected_bridgeless :
    (GoertzelV24FaceDualConnectedness.rotationPrimalGraph
      ((caps k hk).composeRotationSystem (asOpen (ring k)) (Equiv.refl _))).Connected ∧
      GoertzelV24RotationEdgeBridge.EdgeBridgeFree
        ((caps k hk).composeRotationSystem (asOpen (ring k)) (Equiv.refl _)) := by
  apply (composite_structural_iff _ _ _).mpr
  apply (no_small_cut_iff _).mp
  rintro ⟨s, ⟨u, hu⟩, ⟨v, hv⟩, hs⟩
  let l : CapVertex k → Bool := s ∘ Sum.inl
  let t : Vtx k → Bool := s ∘ Sum.inr
  have he : Sum.elim l t = s := by funext w; cases w <;> rfl
  have hsum := cutSize_glue (sideMultigraph (caps k hk)) (sideMultigraph (asOpen (ring k)))
    (caps k hk).boundaryVert (asOpen (ring k)).boundaryVert l t
  rw [he, caps_cutSize] at hsum
  change cutSize
    (glue (sideMultigraph (caps k hk)) (sideMultigraph (asOpen (ring k)))
      (caps k hk).boundaryVert (asOpen (ring k)).boundaryVert) s ≤ 1 at hs
  have hc := CycleCap.cap_connected_bridgeless k hk
  have hcap := (no_small_cut_iff _).mpr hc
  have hring := (no_small_cut_iff _).mpr (ring_connected_bridgeless k)
  obtain ⟨a, ha⟩ := constant_of_small _ hcap (l ∘ Sum.inl) (by omega)
  obtain ⟨b, hb⟩ := constant_of_small _ hcap (l ∘ Sum.inr) (by omega)
  obtain ⟨c, hc⟩ := constant_of_small _ hring t (by
    change cutSize (sideMultigraph (asOpen (ring k))) t ≤ 1
    omega)
  change ∀ i, l (.inl i) = a at ha
  change ∀ i, l (.inr i) = b at hb
  have hseam :
      (∑ p : Fin k ⊕ Fin k,
        if l ((caps k hk).boundaryVert p) = t ((asOpen (ring k)).boundaryVert p)
        then 0 else 1) =
      k * (if a = c then 0 else 1) + k * (if b = c then 0 else 1) := by
    simp [caps, asOpen, ring, Fintype.sum_sum_type, ha, hb, hc]
  rw [hseam] at hsum
  have hac : a = c := by by_contra h; simp only [ite_eq_right h, mul_one] at hsum; omega
  have hbc : b = c := by by_contra h; simp only [ite_eq_right h, mul_one] at hsum; omega
  have hall (w : CapVertex k ⊕ Vtx k) : s w = c := by
    rcases w with (i | i) | w
    · exact (ha i).trans hac
    · exact (hb i).trans hbc
    · exact hc w
  have impossible := (hall u).trans (hall v).symm
  simp only [hu, hv, Bool.true_eq_false] at impossible

theorem caps_dartsAt (v : CapVertex k) : openDartsAt (caps k hk) v =
    match v with
    | .inl i => {.inr (.inl i), .inl (.inl (i, false)), .inl (.inl (i + 1, true))}
    | .inr i => {.inr (.inr i), .inl (.inr (i, false)), .inl (.inr (i + 1, true))} := by
  cases v with
  | inl i =>
    ext d
    rcases d with ((⟨j, _ | _⟩ | ⟨j, _ | _⟩) | (j | j)) <;>
      simp [openDartsAt, caps, capInteriorVert,
        CycleCap.interiorVert, sub_eq_iff_eq_add]
  | inr i =>
    ext d
    rcases d with ((⟨j, _ | _⟩ | ⟨j, _ | _⟩) | (j | j)) <;>
      simp [openDartsAt, caps, capInteriorVert,
        CycleCap.interiorVert, sub_eq_iff_eq_add]

theorem caps_isCubic : OpenIsCubic (caps k hk) := by
  intro v
  rw [caps_dartsAt]
  cases v <;> simp

private theorem caps_sameCycle_port (d : CapDart k) :
    (capRho k).SameCycle (.inr ((caps k hk).vertOf d)) d := by
  rcases d with ((⟨i, _ | _⟩ | ⟨i, _ | _⟩) | (i | i))
  · exact (Equiv.Perm.SameCycle.refl (capRho k) (.inr (.inl i))).apply_right
  · simpa [capRho, capRhoFun, caps, openTangleVertOf, capInteriorVert,
      CycleCap.interiorVert] using
      (Equiv.Perm.SameCycle.refl (capRho k) (.inr (.inl (i - 1)))).apply_right.apply_right
  · simpa [capRho, capRhoFun, caps, openTangleVertOf, capInteriorVert,
      CycleCap.interiorVert] using
      (Equiv.Perm.SameCycle.refl (capRho k) (.inr (.inr i))).apply_right.apply_right
  · simpa [capRho, capRhoFun, caps, openTangleVertOf, capInteriorVert,
      CycleCap.interiorVert] using
      (Equiv.Perm.SameCycle.refl (capRho k) (.inr (.inr (i - 1)))).apply_right
  · exact .rfl
  · exact .rfl

theorem caps_rotationCyclic : OpenRotationCyclic (caps k hk) := by
  intro d e hv
  have h := caps_sameCycle_port k hk d
  rw [hv] at h
  exact h.symm.trans (caps_sameCycle_port k hk e)

theorem base_isCubic :
    ((caps k hk).composeRotationSystem (asOpen (ring k)) (Equiv.refl _)).IsCubic :=
  isCubic_composeRotationSystem _ _ _ (caps_isCubic k hk) (ring_isCubic k)

theorem base_rotationCyclic :
    VertexRotationCyclic
      ((caps k hk).composeRotationSystem (asOpen (ring k)) (Equiv.refl _)) :=
  vertexRotationCyclic_composeRotationSystem _ _ _
    (caps_rotationCyclic k hk) (ring_rotationCyclic k)

end
end Mettapedia.GraphTheory.FourColor.CappedCorridor
