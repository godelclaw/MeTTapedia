import MettapediaFourColor.R019WheelRecognition
import MettapediaFourColor.SkeletonCatalogueResidual
import MettapediaFourColor.SkeletonRectangleRepair
import MettapediaFourColor.ClassicalAssembly

/-!
# The occurrence checker consumes wheel and contraction-descent repairs

A fitted R019 quiz is excluded by the native matched-wheel reduction.
R080 shares R095's repair by boundary-triangle descent. R405, R415 and
R421 share R448's contraction through two independent boundary ears.
The remaining fitted entries use the retained classical reconstruction.
Thus the existing quiz tree and discharging presentations remain sound
with 624 original repair certificates.
-/

namespace FourColor.SkeletonCatalogueSound

open Hypermap

set_option maxRecDepth 32768

variable {D : Type} [Finite D] {G : Hypermap D}

theorem no_fitted_configuration (minimal : G.MinimalCounterExample) (x : D) :
    ¬ G.Fit x theQuizTree := by
  intro fit
  obtain ⟨cf, member, right, occurrence⟩ := fit_theQuizTree minimal.plain minimal.cubic x fit
  obtain ⟨i, bound, rfl⟩ := List.getElem_of_mem member
  by_cases wheel : i = 18
  · subst i
    rcases occurrence with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact R019WheelRecognition.not_fit G minimal y hy
    · exact R019WheelRecognition.not_fit G.mirror minimal.mirror y hy
  · obtain ⟨root, valid⟩ := valid_cfquiz right
    have embedded := embeddable_cfquiz right
    have plain : (cfmap (theConfigs[i]'bound)).map.Plain := embedded.base.base.base.base.plain
    have quasicubic : (cfmap (theConfigs[i]'bound)).map.Quasicubic
        (cfring (theConfigs[i]'bound)) := embedded.base.base.base.base.quasicubic
    have reducible : ∃ cc : List (cfmap (theConfigs[i]'bound)).Dart,
        (cfmap (theConfigs[i]'bound)).map.CReducible (cfring (theConfigs[i]'bound)) cc := by
      by_cases first : i = 404
      · subst i
        refine ⟨cfcontract SkeletonRectangleInputs.selected405, ?_⟩
        exact SkeletonRectangleRepair.reducible405
      by_cases second : i = 414
      · subst i
        refine ⟨cfcontract SkeletonRectangleInputs.selected415, ?_⟩
        exact SkeletonRectangleRepair.reducible415
      by_cases third : i = 420
      · subst i
        refine ⟨cfcontract SkeletonRectangleInputs.selected421, ?_⟩
        exact SkeletonRectangleRepair.reducible421
      have hi : i < 633 := by simpa only [SkeletonCatalogueResidual.length] using bound
      refine ⟨cfcontract (theConfigs[i]'bound), ?_⟩
      change CfReducible (theConfigs[i]'bound)
      simpa only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem bound,
        Option.getD_some] using SkeletonCatalogueResidual.reducible i hi wheel
          first second third
    obtain ⟨cc, repair⟩ := reducible
    rcases occurrence with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact ClassicalAssembly.no_embedded_reduction embedded minimal
        (quiz_preembedding minimal.plain minimal.cubic plain quasicubic valid hy) repair
    · exact ClassicalAssembly.no_embedded_reduction embedded minimal.mirror
        (quiz_preembedding ((plain_mirror G).mpr minimal.plain)
          ((cubic_mirror G).mpr minimal.cubic) plain quasicubic valid hy) repair

/-- The existing part checker is sound with the wheel exclusion in the
R019 slot. Its tests and all configuration-recognition data are unchanged. -/
theorem redpart_sound : RedpartSound theRedpart := by
  intro D _ G minimal y q hq
  exact no_fit_redpart minimal.plainCubicPentagonal
    (no_fitted_configuration minimal) hq y

end FourColor.SkeletonCatalogueSound
