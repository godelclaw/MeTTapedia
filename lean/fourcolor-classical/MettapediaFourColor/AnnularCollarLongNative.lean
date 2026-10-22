import MettapediaFourColor.AnnularCollarInduction
import MettapediaFourColor.QuotientDartFieldLift

/-!
# Collar contraction on the original long annulus

The connected fibre is transported geometrically. The actual carrier is
then constructed from the long annulus's original rotation and its own
retained darts. Complete native colourings reconstruct through the exact
simple quotient. No replacement embedding or noncolourability is used.
-/

namespace FourColor.AnnularCollar

open SimpleGraph CappedAnnulus Mettapedia.GraphTheory.FourColor
set_option backward.isDefEq.respectTransparency false

noncomputable section

def longCluster (A : CapData) (n : ℕ) : Set (Long A n) :=
  {v | fromLong A n v ∈ clusterData.rightCluster A n}

private theorem transport_connected (A : CapData) (n : ℕ) (K : Set (Short A n))
    (connected : ((source A n).induce K).Connected) :
    ((Band A (n+2)).induce {v | fromLong A n v ∈ K}).Connected := by
  let f : (source A n).induce K →g
      (Band A (n+2)).induce {v | fromLong A n v ∈ K} := {
    toFun := fun v => ⟨toLong A n v.val,by
      change fromLong A n (toLong A n v.val) ∈ K
      rw [short_roundtrip]
      exact v.property⟩
    map_rel' := fun edge => (reassociation A n).toHom.map_adj edge }
  apply connected.map f
  intro v
  exact ⟨⟨fromLong A n v.val,v.property⟩,Subtype.ext (long_roundtrip A n v.val)⟩

theorem long_cluster_connected (A : CapData) (n : ℕ) :
    ((Band A (n+2)).induce (longCluster A n)).Connected :=
  transport_connected A n _ (clusterData.right_cluster_connected A n)

theorem long_exterior_connected (A : CapData) (n : ℕ) :
    ((Band A (n+2)).induce (longCluster A n)ᶜ).Connected :=
  transport_connected A n _ (clusterData.right_exterior_connected A n)

theorem long_crosses (A : CapData) (n : ℕ) :
    ∃ v ∈ longCluster A n, ∃ w ∉ longCluster A n, (Band A (n+2)).Adj v w := by
  obtain ⟨v,inside,w,outside,edge⟩ := clusterData.right_crosses A n
  refine ⟨toLong A n v,?_,toLong A n w,?_,(reassociation A n).toHom.map_adj edge⟩
  · change fromLong A n (toLong A n v) ∈ clusterData.rightCluster A n
    rw [short_roundtrip]; exact inside
  · change fromLong A n (toLong A n w) ∉ clusterData.rightCluster A n
    rw [short_roundtrip]; exact outside

theorem long_fibres (A : CapData) (n : ℕ) (u v : Long A n) :
    waveProject A n u = waveProject A n v ↔
      u = v ∨ u ∈ longCluster A n ∧ v ∈ longCluster A n := by
  change rightProject projection A n (fromLong A n u) =
    rightProject projection A n (fromLong A n v) ↔ _
  rw [clusterData.right_fibres]
  exact or_congr (reassociation A n).symm.injective.eq_iff Iff.rfl

def longRoot (A : CapData) (n : ℕ) : Long A n :=
  toLong A n (.inl (.inr certified.gate))

theorem long_root_inside (A : CapData) (n : ℕ) : longRoot A n ∈ longCluster A n := by
  change fromLong A n (toLong A n (.inl (.inr certified.gate))) ∈
    clusterData.rightCluster A n
  rw [short_roundtrip]
  exact clusterData.gate_inside

theorem wave_surjective (A : CapData) (n : ℕ) : Function.Surjective (waveProject A n) :=
  (CappedAnnulus.right_surjective projection A n).comp (reassociation A n).symm.surjective

def longQuotientIso (A : CapData) (n : ℕ) :
    SingleClusterQuotient.source (longCluster A n) (Band A (n+2)) ≃g Band A n :=
  SingleClusterProjection.iso (longCluster A n) (longRoot A n) (long_root_inside A n)
    (waveProject A n) (long_fibres A n) (wave_surjective A n) _ _ (wave_map A n)

theorem long_quotient_observation (A : CapData) (n : ℕ) (v : Long A n) :
    longQuotientIso A n (SingleClusterQuotient.quotient (longCluster A n) v) =
      waveProject A n v :=
  SingleClusterProjection.value_quotient (longCluster A n) (longRoot A n)
    (long_root_inside A n) (waveProject A n) (long_fibres A n) v

abbrev LongDart (A : CapData) (n : ℕ) :=
  SingleClusterCarrier.Dart (G := Band A (n+2)) (longCluster A n)
abbrev longCarrier (A : CapData) (n : ℕ) :=
  SingleClusterCarrier.carrier
    (CappedAnnulus.rotation A CoupledCapTemplates.collapsed (n+2))
    (CappedAnnulus.triangular A CoupledCapTemplates.collapsed (n+2)) (longCluster A n)

theorem long_planar (A : CapData) (n : ℕ) :
    (longCarrier A n).Planar ∧ ∀ a b : LongDart A n,
      (longCarrier A n).CNode a b ↔
        SingleClusterQuotient.quotient (longCluster A n) a.val.fst =
          SingleClusterQuotient.quotient (longCluster A n) b.val.fst :=
  SingleClusterCarrier.planar_and_faithful
    (CappedAnnulus.rotation A CoupledCapTemplates.collapsed (n+2))
    (CappedAnnulus.triangular A CoupledCapTemplates.collapsed (n+2))
    (CappedAnnulus.sphere A CoupledCapTemplates.collapsed (n+2)) (longCluster A n)
    (long_cluster_connected A n) (long_exterior_connected A n) (long_crosses A n)

theorem long_admissible (A : CapData) (n : ℕ) :
    Hypermap.PlanarBridgelessPlainPrecubic (longCarrier A n).dual := by
  let R := CappedAnnulus.rotation A CoupledCapTemplates.collapsed (n+2)
  let tri := CappedAnnulus.triangular A CoupledCapTemplates.collapsed (n+2)
  let q := SingleClusterQuotient.quotient (longCluster A n)
  exact ⟨⟨⟨(Hypermap.planar_dual _).mpr (long_planar A n).1,
    (Hypermap.bridgeless_dual _).mpr (QuotientDartGeometry.loopless R tri q)⟩,
    (Hypermap.plain_dual _).mpr (QuotientDartGeometry.plain R tri q)⟩,
    QuotientDartGeometry.dual_precubic R tri q⟩

theorem long_strict_darts (A : CapData) (n : ℕ) :
    Nat.card (LongDart A n) < Nat.card (Band A (n+2)).Dart := by
  let u : Short A n := .inl (.inr 0)
  let v : Short A n := .inl (.inr (tip 0))
  have edge : (source A n).Adj u v := by
    change graph.Adj 0 (tip 0)
    decide +kernel
  let d : (Band A (n+2)).Dart :=
    ⟨(toLong A n u,toLong A n v),(reassociation A n).toHom.map_adj edge⟩
  apply QuotientDartGeometry.strict_darts
    (SingleClusterQuotient.quotient (longCluster A n)) d
  have inside_u : toLong A n u ∈ longCluster A n := by
    change fromLong A n (toLong A n u) ∈ clusterData.rightCluster A n
    rw [short_roundtrip]
    change (0 : Cap) ∈ cluster
    decide +kernel
  have inside_v : toLong A n v ∈ longCluster A n := by
    change fromLong A n (toLong A n v) ∈ clusterData.rightCluster A n
    rw [short_roundtrip]
    change tip 0 ∈ cluster
    decide +kernel
  exact (SingleClusterQuotient.quotient_inside (longCluster A n) inside_u).trans
    (SingleClusterQuotient.quotient_inside (longCluster A n) inside_v).symm

def longNativeField (A : CapData) (n : ℕ) (C : (Band A n).Coloring Color) :
    LongDart A n → Color := fun d => C (waveProject A n d.val.fst)

theorem longNativeField_proper (A : CapData) (n : ℕ) (C : (Band A n).Coloring Color) :
    (longCarrier A n).GraphColoring (longNativeField A n C) :=
  QuotientDartFieldLift.through_iso
    (CappedAnnulus.rotation A CoupledCapTemplates.collapsed (n+2))
    (CappedAnnulus.triangular A CoupledCapTemplates.collapsed (n+2))
    (SingleClusterQuotient.quotient (longCluster A n)) (longQuotientIso A n)
    (waveProject A n) (long_quotient_observation A n) C

/-- Every complete colouring of this original retained-dart carrier
reconstructs the long annulus, retaining its actual outside observations. -/
theorem long_native_reconstruction (A : CapData) (n : ℕ) (k : LongDart A n → Color)
    (proper : (longCarrier A n).GraphColoring k) :
    ∃ field : (Band A n).Coloring Color,
    ∃ full : (Band A (n+2)).Coloring Color,
      (∀ d, field (waveProject A n d.val.fst) = k d) ∧
      (∀ v : Short A n, v ∉ rightActive active A n →
        full (toLong A n v) = field (rightProject projection A n v)) := by
  let R := CappedAnnulus.rotation A CoupledCapTemplates.collapsed (n+2)
  let tri := CappedAnnulus.triangular A CoupledCapTemplates.collapsed (n+2)
  let q := SingleClusterQuotient.quotient (longCluster A n)
  let C := QuotientDartColoring.coloring R tri q
    (SingleClusterCarrier.label_surjective R
      (CappedAnnulus.sphere A CoupledCapTemplates.collapsed (n+2))
      (longCluster A n) (long_crosses A n))
    (fun a b same => ((long_planar A n).2 a b).mpr same) k proper
  let field := C.comp (longQuotientIso A n).symm.toHom
  have observed (v : Long A n) : field (waveProject A n v) = C (q v) := by
    change C ((longQuotientIso A n).symm (waveProject A n v)) = _
    rw [← long_quotient_observation A n v]
    simp only [RelIso.symm_apply_apply,q]
  obtain ⟨short,fixed⟩ := normalization A n field
  let full := short.comp (reassociation A n).symm.toHom
  refine ⟨field,full,?_,?_⟩
  · intro d
    exact (observed d.val.fst).trans
      (QuotientDartColoring.coloring_dart R tri q _ _ k proper d)
  · intro v outside
    change short (fromLong A n (toLong A n v)) = _
    rw [short_roundtrip]
    exact fixed v outside

end
end FourColor.AnnularCollar
