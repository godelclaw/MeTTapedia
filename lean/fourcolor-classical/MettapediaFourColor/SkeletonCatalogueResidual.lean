import MettapediaFourColor.WheelCatalogueResidual
import MettapediaFourColor.SkeletonDegreeRepair

/-!
# Residual certificates with shared wheel and degree-descent repairs

R019 uses the existing uniform wheel exclusion. R080 inherits R095's
contraction proof through an actual boundary-triangle descent.
The two skeleton classes use shared native alternate contracts in the
occurrence consumer. All other residual certificates and the four existing
diamond replacements remain.
The classical reference mathematics is due to Robertson, Sanders, Seymour
and Thomas, Gonthier and Werner, and Chris Emery.
-/

namespace FourColor.SkeletonCatalogueResidual

theorem length : theConfigs.length = 633 := WheelCatalogueResidual.length

theorem before : ReducibleInRange 0 18 theConfigs := WheelCatalogueResidual.before

theorem configuration80 : ReducibleInRange 79 80 theConfigs := by
  apply reducible_range_one
  exact SkeletonDegreeRepair.reducible080


/-- Native alternate contracts occupy these unchanged catalogue slots. -/
def alternateSlots : List ℕ :=
  [21, 51, 53, 56, 57, 80, 120, 121, 125, 146, 148, 243,
   328, 335, 336, 341, 360, 401, 404, 413, 414, 415, 420, 429]

/-- Retained independent repairs in this interval. -/
theorem retained_19_21 : ReducibleInRange 19 21 theConfigs :=
  (cat_reducible_range
    Bulk.Cfg019.reducible
    Bulk.Cfg020.reducible)

/-- Retained independent repairs in this interval. -/
theorem retained_22_51 : ReducibleInRange 22 51 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg022.reducible
          (cat_reducible_range
            Bulk.Cfg023.reducible
            Bulk.Cfg024.reducible))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg025.reducible
            Bulk.Cfg026.reducible)
          (cat_reducible_range
            Bulk.Cfg027.reducible
            Bulk.Cfg028.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg029.reducible
          (cat_reducible_range
            Bulk.Cfg030.reducible
            Bulk.Cfg031.reducible))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg032.reducible
            Bulk.Hyb033.reducible)
          (cat_reducible_range
            Bulk.Cfg034.reducible
            Bulk.Cfg035.reducible))))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg036.reducible
          (cat_reducible_range
            Bulk.Cfg037.reducible
            Bulk.Cfg038.reducible))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg039.reducible
            Bulk.Cfg040.reducible)
          (cat_reducible_range
            Bulk.Cfg041.reducible
            Bulk.Cfg042.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg043.reducible
            Bulk.Cfg044.reducible)
          (cat_reducible_range
            Bulk.Cfg045.reducible
            Bulk.Cfg046.reducible))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg047.reducible
            Bulk.Cfg048.reducible)
          (cat_reducible_range
            Bulk.Cfg049.reducible
            Bulk.Cfg050.reducible)))))

/-- Retained independent repairs in this interval. -/
theorem retained_52_53 : ReducibleInRange 52 53 theConfigs :=
  Bulk.Cfg052.reducible

/-- Retained independent repairs in this interval. -/
theorem retained_54_56 : ReducibleInRange 54 56 theConfigs :=
  (cat_reducible_range
    Bulk.Cfg054.reducible
    Bulk.Cfg055.reducible)

/-- Retained independent repairs in this interval. -/
theorem retained_58_80 : ReducibleInRange 58 80 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg058.reducible
          Bulk.Hyb059.reducible)
        (cat_reducible_range
          Bulk.Cfg060.reducible
          (cat_reducible_range
            Bulk.Cfg061.reducible
            Bulk.Cfg062.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg063.reducible
          (cat_reducible_range
            Bulk.Cfg064.reducible
            Bulk.Cfg065.reducible))
        (cat_reducible_range
          Bulk.Cfg066.reducible
          (cat_reducible_range
            Bulk.Cfg067.reducible
            Bulk.Cfg068.reducible))))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg069.reducible
          Bulk.Cfg070.reducible)
        (cat_reducible_range
          Bulk.Cfg071.reducible
          (cat_reducible_range
            Bulk.Hyb072.reducible
            Bulk.Hyb073.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg074.reducible
          (cat_reducible_range
            Bulk.Cfg075.reducible
            Bulk.Cfg076.reducible))
        (cat_reducible_range
          Bulk.Cfg077.reducible
          (cat_reducible_range
            Bulk.Cfg078.reducible
            configuration80)))))

/-- Retained independent repairs in this interval. -/
theorem retained_81_120 : ReducibleInRange 81 120 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg081.reducible
            Bulk.Hyb082.reducible)
          (cat_reducible_range
            Bulk.Cfg083.reducible
            Bulk.Cfg084.reducible))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg085.reducible
            Bulk.Cfg086.reducible)
          (cat_reducible_range
            Bulk.Cfg087.reducible
            (cat_reducible_range
              Bulk.Cfg088.reducible
              Bulk.Cfg089.reducible))))
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg090.reducible
            Bulk.Cfg091.reducible)
          (cat_reducible_range
            Bulk.Cfg092.reducible
            (cat_reducible_range
              Bulk.Cfg093.reducible
              Bulk.Hyb094.reducible)))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg095.reducible
            Bulk.Cfg096.reducible)
          (cat_reducible_range
            Bulk.Cfg097.reducible
            (cat_reducible_range
              Bulk.Cfg098.reducible
              Bulk.Cfg099.reducible)))))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg100.reducible
            Bulk.Cfg101.reducible)
          (cat_reducible_range
            Bulk.Cfg102.reducible
            (cat_reducible_range
              Bulk.Cfg103.reducible
              Bulk.Cfg104.reducible)))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg105.reducible
            Bulk.Cfg106.reducible)
          (cat_reducible_range
            Bulk.Cfg107.reducible
            (cat_reducible_range
              Bulk.Cfg108.reducible
              Bulk.Cfg109.reducible))))
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg110.reducible
            Bulk.Cfg111.reducible)
          (cat_reducible_range
            Bulk.Cfg112.reducible
            (cat_reducible_range
              Bulk.Cfg113.reducible
              Bulk.Cfg114.reducible)))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg115.reducible
            Bulk.Cfg116.reducible)
          (cat_reducible_range
            Bulk.Cfg117.reducible
            (cat_reducible_range
              Bulk.Cfg118.reducible
              Bulk.Cfg119.reducible))))))

/-- Retained independent repairs in this interval. -/
theorem retained_122_125 : ReducibleInRange 122 125 theConfigs :=
  (cat_reducible_range
    Bulk.Cfg122.reducible
    (cat_reducible_range
      Bulk.Cfg123.reducible
      Bulk.Cfg124.reducible))

/-- Retained independent repairs in this interval. -/
theorem retained_126_146 : ReducibleInRange 126 146 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg126.reducible
          Bulk.Cfg127.reducible)
        (cat_reducible_range
          Bulk.Cfg128.reducible
          (cat_reducible_range
            Bulk.Cfg129.reducible
            Bulk.Cfg130.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg131.reducible
          Bulk.Cfg132.reducible)
        (cat_reducible_range
          Bulk.Cfg133.reducible
          (cat_reducible_range
            Bulk.Cfg134.reducible
            Bulk.Cfg135.reducible))))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg136.reducible
          Bulk.Cfg137.reducible)
        (cat_reducible_range
          Bulk.Hyb138.reducible
          (cat_reducible_range
            Bulk.Cfg139.reducible
            Bulk.Hyb140.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Hyb141.reducible
          Bulk.Cfg142.reducible)
        (cat_reducible_range
          Bulk.Hyb143.reducible
          (cat_reducible_range
            Bulk.Hyb144.reducible
            Bulk.Hyb145.reducible)))))

/-- Retained independent repairs in this interval. -/
theorem retained_147_148 : ReducibleInRange 147 148 theConfigs :=
  Bulk.Cfg147.reducible

/-- Retained independent repairs in this interval. -/
theorem retained_149_243 : ReducibleInRange 149 243 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg149.reducible
          Bulk.Cfg150.reducible)
        (cat_reducible_range
          Bulk.Hyb151.reducible
          Bulk.Cfg152.reducible))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg153.reducible
          Bulk.Cfg154.reducible)
        (cat_reducible_range
          Bulk.Cfg155.reducible
          Bulk.Cfg156.reducible)))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg157.reducible
          Bulk.Cfg158.reducible)
        (cat_reducible_range
          Bulk.Cfg159.reducible
          reducible_block_4))
      (cat_reducible_range
        (cat_reducible_range
          reducible_block_5
          Bulk.Cfg240.reducible)
        (cat_reducible_range
          Bulk.Cfg241.reducible
          Bulk.Cfg242.reducible))))

/-- Retained independent repairs in this interval. -/
theorem retained_244_328 : ReducibleInRange 244 328 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg244.reducible
            Bulk.Cfg245.reducible)
          (cat_reducible_range
            Bulk.Cfg246.reducible
            (cat_reducible_range
              Bulk.Cfg247.reducible
              Bulk.Cfg248.reducible)))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg249.reducible
            (cat_reducible_range
              Bulk.Cfg250.reducible
              Bulk.Cfg251.reducible))
          (cat_reducible_range
            Bulk.Hyb252.reducible
            (cat_reducible_range
              Bulk.Cfg253.reducible
              Bulk.Hyb254.reducible))))
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg255.reducible
            Bulk.Hyb256.reducible)
          (cat_reducible_range
            Bulk.Cfg257.reducible
            (cat_reducible_range
              Bulk.Cfg258.reducible
              Bulk.Hyb259.reducible)))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg260.reducible
            (cat_reducible_range
              Bulk.Hyb261.reducible
              Bulk.Cfg262.reducible))
          (cat_reducible_range
            Bulk.Cfg263.reducible
            (cat_reducible_range
              Bulk.Cfg264.reducible
              Bulk.Cfg265.reducible)))))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg266.reducible
            Bulk.Cfg267.reducible)
          (cat_reducible_range
            Bulk.Cfg268.reducible
            (cat_reducible_range
              Bulk.Cfg269.reducible
              Bulk.Cfg270.reducible)))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg271.reducible
            (cat_reducible_range
              Bulk.Cfg272.reducible
              Bulk.Cfg273.reducible))
          (cat_reducible_range
            Bulk.Cfg274.reducible
            (cat_reducible_range
              Bulk.Cfg275.reducible
              Bulk.Cfg276.reducible))))
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg277.reducible
            (cat_reducible_range
              Bulk.Cfg278.reducible
              Bulk.Cfg279.reducible))
          (cat_reducible_range
            reducible_block_7
            (cat_reducible_range
              Bulk.Cfg320.reducible
              Bulk.Cfg321.reducible)))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg322.reducible
            (cat_reducible_range
              Bulk.Cfg323.reducible
              Bulk.Cfg324.reducible))
          (cat_reducible_range
            Bulk.Cfg325.reducible
            (cat_reducible_range
              Bulk.Cfg326.reducible
              Bulk.Cfg327.reducible))))))

/-- Retained independent repairs in this interval. -/
theorem retained_329_335 : ReducibleInRange 329 335 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Cfg329.reducible
      (cat_reducible_range
        Bulk.Cfg330.reducible
        Bulk.Cfg331.reducible))
    (cat_reducible_range
      Bulk.Cfg332.reducible
      (cat_reducible_range
        Bulk.Cfg333.reducible
        Bulk.Cfg334.reducible)))

/-- Retained independent repairs in this interval. -/
theorem retained_337_341 : ReducibleInRange 337 341 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Cfg337.reducible
      Bulk.Hyb338.reducible)
    (cat_reducible_range
      Bulk.Cfg339.reducible
      Bulk.Cfg340.reducible))

/-- Retained independent repairs in this interval. -/
theorem retained_342_360 : ReducibleInRange 342 360 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg342.reducible
          Bulk.Cfg343.reducible)
        (cat_reducible_range
          Bulk.Cfg344.reducible
          Bulk.Cfg345.reducible))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg346.reducible
          Bulk.Cfg347.reducible)
        (cat_reducible_range
          Bulk.Cfg348.reducible
          (cat_reducible_range
            Bulk.Cfg349.reducible
            Bulk.Cfg350.reducible))))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg351.reducible
          Bulk.Cfg352.reducible)
        (cat_reducible_range
          Bulk.Hyb353.reducible
          Bulk.Cfg354.reducible))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Hyb355.reducible
          Bulk.Cfg356.reducible)
        (cat_reducible_range
          Bulk.Cfg357.reducible
          (cat_reducible_range
            Bulk.Hyb358.reducible
            Bulk.Cfg359.reducible)))))

/-- Retained independent repairs in this interval. -/
theorem retained_361_401 : ReducibleInRange 361 401 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Hyb361.reducible
            Bulk.Cfg362.reducible)
          (cat_reducible_range
            Bulk.Cfg363.reducible
            (cat_reducible_range
              Bulk.Hyb364.reducible
              Bulk.Cfg365.reducible)))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg366.reducible
            Bulk.Cfg367.reducible)
          (cat_reducible_range
            Bulk.Cfg368.reducible
            (cat_reducible_range
              Bulk.Cfg369.reducible
              Bulk.Cfg370.reducible))))
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg371.reducible
            Bulk.Cfg372.reducible)
          (cat_reducible_range
            Bulk.Cfg373.reducible
            (cat_reducible_range
              Bulk.Cfg374.reducible
              Bulk.Cfg375.reducible)))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Hyb376.reducible
            Bulk.Hyb377.reducible)
          (cat_reducible_range
            Bulk.Hyb378.reducible
            (cat_reducible_range
              Bulk.Hyb379.reducible
              Bulk.Hyb380.reducible)))))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Hyb381.reducible
            Bulk.Cfg382.reducible)
          (cat_reducible_range
            Bulk.Cfg383.reducible
            (cat_reducible_range
              Bulk.Cfg384.reducible
              Bulk.Cfg385.reducible)))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg386.reducible
            Bulk.Cfg387.reducible)
          (cat_reducible_range
            Bulk.Cfg388.reducible
            (cat_reducible_range
              Bulk.Cfg389.reducible
              Bulk.Cfg390.reducible))))
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg391.reducible
            Bulk.Cfg392.reducible)
          (cat_reducible_range
            Bulk.Hyb393.reducible
            (cat_reducible_range
              Bulk.Cfg394.reducible
              Bulk.Cfg395.reducible)))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg396.reducible
            Bulk.Cfg397.reducible)
          (cat_reducible_range
            Bulk.Hyb398.reducible
            (cat_reducible_range
              Bulk.Cfg399.reducible
              Bulk.Cfg400.reducible))))))

/-- Retained independent repairs in this interval. -/
theorem retained_402_404 : ReducibleInRange 402 404 theConfigs :=
  (cat_reducible_range
    Bulk.Cfg402.reducible
    Bulk.Cfg403.reducible)

/-- Retained independent repairs in this interval. -/
theorem retained_405_413 : ReducibleInRange 405 413 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg405.reducible
        Bulk.Cfg406.reducible)
      (cat_reducible_range
        Bulk.Cfg407.reducible
        Bulk.Cfg408.reducible))
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg409.reducible
        Bulk.Hyb410.reducible)
      (cat_reducible_range
        Bulk.Hyb411.reducible
        Bulk.Cfg412.reducible)))

/-- Retained independent repairs in this interval. -/
theorem retained_416_420 : ReducibleInRange 416 420 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Cfg416.reducible
      Bulk.Cfg417.reducible)
    (cat_reducible_range
      Bulk.Cfg418.reducible
      Bulk.Cfg419.reducible))

/-- Retained independent repairs in this interval. -/
theorem retained_421_429 : ReducibleInRange 421 429 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg421.reducible
        Bulk.Cfg422.reducible)
      (cat_reducible_range
        Bulk.Cfg423.reducible
        Bulk.Cfg424.reducible))
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg425.reducible
        Bulk.Cfg426.reducible)
      (cat_reducible_range
        Bulk.Hyb427.reducible
        Bulk.Cfg428.reducible)))

/-- Retained independent repairs in this interval. -/
theorem retained_430_633 : ReducibleInRange 430 633 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg430.reducible
        (cat_reducible_range
          Bulk.Cfg431.reducible
          Bulk.Cfg432.reducible))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg433.reducible
          Bulk.Cfg434.reducible)
        (cat_reducible_range
          Bulk.Cfg435.reducible
          Bulk.Cfg436.reducible)))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg437.reducible
          Bulk.Cfg438.reducible)
        (cat_reducible_range
          Bulk.Cfg439.reducible
          reducible_block_11))
      (cat_reducible_range
        (cat_reducible_range
          reducible_block_12
          reducible_block_13)
        (cat_reducible_range
          reducible_block_14
          reducible_block_15))))

/-- All native shared-repair slots are supplied by the occurrence consumer. -/
theorem reducible (i : ℕ) (bound : i < 633) (wheel : i ≠ 18)
    (alternate : i ∉ alternateSlots) : CfReducible (getElem! theConfigs i) := by
  have excluded : i ≠ 21 ∧ i ≠ 51 ∧ i ≠ 53 ∧ i ≠ 56 ∧ i ≠ 57 ∧ i ≠ 80 ∧
      i ≠ 120 ∧ i ≠ 121 ∧ i ≠ 125 ∧ i ≠ 146 ∧ i ≠ 148 ∧ i ≠ 243 ∧
      i ≠ 328 ∧ i ≠ 335 ∧ i ≠ 336 ∧ i ≠ 341 ∧ i ≠ 360 ∧ i ≠ 401 ∧
      i ≠ 404 ∧ i ≠ 413 ∧ i ≠ 414 ∧ i ≠ 415 ∧ i ≠ 420 ∧ i ≠ 429 := by
    simpa [alternateSlots] using alternate
  by_cases h0 : i < 18
  · exact before i (by omega) h0
  by_cases h1 : i < 21
  · exact retained_19_21 i (by omega) h1
  by_cases h2 : i < 51
  · exact retained_22_51 i (by omega) h2
  by_cases h3 : i < 53
  · exact retained_52_53 i (by omega) h3
  by_cases h4 : i < 56
  · exact retained_54_56 i (by omega) h4
  by_cases h5 : i < 80
  · exact retained_58_80 i (by omega) h5
  by_cases h6 : i < 120
  · exact retained_81_120 i (by omega) h6
  by_cases h7 : i < 125
  · exact retained_122_125 i (by omega) h7
  by_cases h8 : i < 146
  · exact retained_126_146 i (by omega) h8
  by_cases h9 : i < 148
  · exact retained_147_148 i (by omega) h9
  by_cases h10 : i < 243
  · exact retained_149_243 i (by omega) h10
  by_cases h11 : i < 328
  · exact retained_244_328 i (by omega) h11
  by_cases h12 : i < 335
  · exact retained_329_335 i (by omega) h12
  by_cases h13 : i < 341
  · exact retained_337_341 i (by omega) h13
  by_cases h14 : i < 360
  · exact retained_342_360 i (by omega) h14
  by_cases h15 : i < 401
  · exact retained_361_401 i (by omega) h15
  by_cases h16 : i < 404
  · exact retained_402_404 i (by omega) h16
  by_cases h17 : i < 413
  · exact retained_405_413 i (by omega) h17
  by_cases h18 : i < 420
  · exact retained_416_420 i (by omega) h18
  by_cases h19 : i < 429
  · exact retained_421_429 i (by omega) h19
  exact retained_430_633 i (by omega) bound

end FourColor.SkeletonCatalogueResidual
