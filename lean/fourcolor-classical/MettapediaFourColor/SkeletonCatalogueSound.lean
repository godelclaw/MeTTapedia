import MettapediaFourColor.R019WheelRecognition
import MettapediaFourColor.SkeletonCatalogueResidual
import MettapediaFourColor.SkeletonRectangleRepair
import MettapediaFourColor.SkeletonGeneratorRepair
import MettapediaFourColor.ClassicalAssembly

/-!
# The occurrence checker consumes wheel and contraction-descent repairs

A fitted R019 quiz is excluded by the native matched-wheel reduction.
R080 shares R095's repair by boundary-triangle descent. R405, R415 and
R421 share R448's contraction through two independent boundary ears.
Nine more members share retained native contractions by the same operation.
The remaining fitted entries use the retained classical reconstruction.
Thus the existing quiz tree and discharging presentations remain sound
with 615 original repair certificates.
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
      by_cases c022 : i = 21
      · subst i
        refine ⟨cfcontract SkeletonGeneratorInputs.selected022, ?_⟩
        exact SkeletonGeneratorRepair.reducible022
      by_cases c081 : i = 80
      · subst i
        refine ⟨cfcontract SkeletonGeneratorInputs.selected081, ?_⟩
        exact SkeletonGeneratorRepair.reducible081
      by_cases c147 : i = 146
      · subst i
        refine ⟨cfcontract SkeletonGeneratorInputs.selected147, ?_⟩
        exact SkeletonGeneratorRepair.reducible147
      by_cases c149 : i = 148
      · subst i
        refine ⟨cfcontract SkeletonGeneratorInputs.selected149, ?_⟩
        exact SkeletonGeneratorRepair.reducible149
      by_cases c244 : i = 243
      · subst i
        refine ⟨cfcontract SkeletonGeneratorInputs.selected244, ?_⟩
        exact SkeletonGeneratorRepair.reducible244
      by_cases c361 : i = 360
      · subst i
        refine ⟨cfcontract SkeletonGeneratorInputs.selected361, ?_⟩
        exact SkeletonGeneratorRepair.reducible361
      by_cases c405 : i = 404
      · subst i
        refine ⟨cfcontract SkeletonRectangleInputs.selected405, ?_⟩
        exact SkeletonRectangleRepair.reducible405
      by_cases c414 : i = 413
      · subst i
        refine ⟨cfcontract SkeletonGeneratorInputs.selected414, ?_⟩
        exact SkeletonGeneratorRepair.reducible414
      by_cases c415 : i = 414
      · subst i
        refine ⟨cfcontract SkeletonRectangleInputs.selected415, ?_⟩
        exact SkeletonRectangleRepair.reducible415
      by_cases c416 : i = 415
      · subst i
        refine ⟨cfcontract SkeletonGeneratorInputs.selected416, ?_⟩
        exact SkeletonGeneratorRepair.reducible416
      by_cases c421 : i = 420
      · subst i
        refine ⟨cfcontract SkeletonRectangleInputs.selected421, ?_⟩
        exact SkeletonRectangleRepair.reducible421
      by_cases c430 : i = 429
      · subst i
        refine ⟨cfcontract SkeletonGeneratorInputs.selected430, ?_⟩
        exact SkeletonGeneratorRepair.reducible430
      have hi : i < 633 := by simpa only [SkeletonCatalogueResidual.length] using bound
      have alternate : i ∉ SkeletonCatalogueResidual.alternateSlots := by
        simp [SkeletonCatalogueResidual.alternateSlots, c022, c081, c147, c149, c244,
          c361, c405, c414, c415, c416, c421, c430]
      refine ⟨cfcontract (theConfigs[i]'bound), ?_⟩
      change CfReducible (theConfigs[i]'bound)
      simpa only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem bound,
        Option.getD_some] using SkeletonCatalogueResidual.reducible i hi wheel alternate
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
