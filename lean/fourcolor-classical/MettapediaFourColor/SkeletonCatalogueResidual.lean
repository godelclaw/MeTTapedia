import MettapediaFourColor.WheelCatalogueResidual
import MettapediaFourColor.SkeletonDegreeRepair
import MettapediaFourColor.SkeletonAlignedRepair

/-!
# Residual certificates with shared wheel and degree-descent repairs

R019 uses the existing uniform wheel exclusion. R080 inherits R095's
contraction proof through an actual boundary-triangle descent.
The seven skeleton classes use shared native alternate contracts in the
occurrence consumer. All other residual certificates and the four existing
diamond replacements remain.
The classical reference mathematics is due to Robertson, Sanders, Seymour
and Thomas, Gonthier and Werner, and Chris Emery.
-/

namespace FourColor.SkeletonCatalogueResidual

theorem length : theConfigs.length = 633 := WheelCatalogueResidual.length

/-- R017 and R018 are supplied separately by shared repairs. -/
theorem before : ReducibleInRange 0 16 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          DiamondFamilyReducibility.configuration1
          DiamondFamilyReducibility.configuration2)
        (cat_reducible_range
          DiamondFamilyReducibility.configuration3
          DiamondFamilyReducibility.configuration4))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg004.reducible
          Bulk.Cfg005.reducible)
        (cat_reducible_range
          Bulk.Cfg006.reducible
          Bulk.Cfg007.reducible)))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg008.reducible
          Bulk.Cfg009.reducible)
        (cat_reducible_range
          Bulk.Cfg010.reducible
          Bulk.Cfg011.reducible))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg012.reducible
          Bulk.Cfg013.reducible)
        (cat_reducible_range
          Bulk.Cfg014.reducible
          Bulk.Cfg015.reducible))))

theorem configuration80 : ReducibleInRange 79 80 theConfigs := by
  apply reducible_range_one
  exact SkeletonDegreeRepair.reducible080




/-- R246 retains its exact reference contract and shares R261's repair. -/
theorem configuration246 : ReducibleInRange 245 246 theConfigs := by
  apply reducible_range_one
  change CfReducible cf246
  exact SkeletonAlignedRepair.reducible246





/-- Native alternate contracts occupy these unchanged catalogue slots. -/
def alternateSlots : List ℕ :=
  [16, 17, 21, 50, 51, 52, 53, 55, 56, 57, 60, 80,
   83, 85, 100, 102, 112, 117, 118, 119, 120, 121, 123, 125,
   146, 147, 148, 150, 152, 153, 156, 157, 177, 181, 190, 191,
   243, 244, 246, 251, 328, 334, 335, 336, 341, 360, 361, 365,
   369, 376, 401, 404, 412, 413, 414, 415, 417, 419, 420, 429,
   430, 431, 433, 555, 571, 576, 577, 581, 597]

/-- Retained independent repairs in this interval. -/
theorem retained_19_21 : ReducibleInRange 19 21 theConfigs :=
  (cat_reducible_range
    Bulk.Cfg019.reducible
    Bulk.Cfg020.reducible)

/-- Retained independent repairs in this interval. -/
theorem retained_22_50 : ReducibleInRange 22 50 theConfigs :=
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
          Bulk.Cfg043.reducible
          (cat_reducible_range
            Bulk.Cfg044.reducible
            Bulk.Cfg045.reducible))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg046.reducible
            Bulk.Cfg047.reducible)
          (cat_reducible_range
            Bulk.Cfg048.reducible
            Bulk.Cfg049.reducible)))))

/-- Retained independent repairs in this interval. -/
theorem retained_54_55 : ReducibleInRange 54 55 theConfigs :=
  Bulk.Cfg054.reducible

/-- Retained independent repairs in this interval. -/
theorem retained_58_60 : ReducibleInRange 58 60 theConfigs :=
  (cat_reducible_range
    Bulk.Cfg058.reducible
    Bulk.Hyb059.reducible)

/-- Retained independent repairs in this interval. -/
theorem retained_61_80 : ReducibleInRange 61 80 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg061.reducible
          Bulk.Cfg062.reducible)
        (cat_reducible_range
          Bulk.Cfg063.reducible
          Bulk.Cfg064.reducible))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg065.reducible
          Bulk.Cfg066.reducible)
        (cat_reducible_range
          Bulk.Cfg067.reducible
          (cat_reducible_range
            Bulk.Cfg068.reducible
            Bulk.Cfg069.reducible))))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg070.reducible
          Bulk.Cfg071.reducible)
        (cat_reducible_range
          Bulk.Hyb072.reducible
          (cat_reducible_range
            Bulk.Hyb073.reducible
            Bulk.Cfg074.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg075.reducible
          Bulk.Cfg076.reducible)
        (cat_reducible_range
          Bulk.Cfg077.reducible
          (cat_reducible_range
            Bulk.Cfg078.reducible
            configuration80)))))

/-- Retained independent repairs in this interval. -/
theorem retained_81_83 : ReducibleInRange 81 83 theConfigs :=
  (cat_reducible_range
    Bulk.Cfg081.reducible
    Bulk.Hyb082.reducible)

/-- Retained independent repairs in this interval. -/
theorem retained_84_85 : ReducibleInRange 84 85 theConfigs :=
  Bulk.Cfg084.reducible

/-- Retained independent repairs in this interval. -/
theorem retained_86_100 : ReducibleInRange 86 100 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg086.reducible
        (cat_reducible_range
          Bulk.Cfg087.reducible
          Bulk.Cfg088.reducible))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg089.reducible
          Bulk.Cfg090.reducible)
        (cat_reducible_range
          Bulk.Cfg091.reducible
          Bulk.Cfg092.reducible)))
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg093.reducible
        (cat_reducible_range
          Bulk.Hyb094.reducible
          Bulk.Cfg095.reducible))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg096.reducible
          Bulk.Cfg097.reducible)
        (cat_reducible_range
          Bulk.Cfg098.reducible
          Bulk.Cfg099.reducible))))

/-- Retained independent repairs in this interval. -/
theorem retained_101_102 : ReducibleInRange 101 102 theConfigs :=
  Bulk.Cfg101.reducible

/-- Retained independent repairs in this interval. -/
theorem retained_103_112 : ReducibleInRange 103 112 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg103.reducible
        Bulk.Cfg104.reducible)
      (cat_reducible_range
        Bulk.Cfg105.reducible
        Bulk.Cfg106.reducible))
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg107.reducible
        Bulk.Cfg108.reducible)
      (cat_reducible_range
        Bulk.Cfg109.reducible
        (cat_reducible_range
          Bulk.Cfg110.reducible
          Bulk.Cfg111.reducible))))

/-- Retained independent repairs in this interval. -/
theorem retained_113_117 : ReducibleInRange 113 117 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Cfg113.reducible
      Bulk.Cfg114.reducible)
    (cat_reducible_range
      Bulk.Cfg115.reducible
      Bulk.Cfg116.reducible))

/-- Retained independent repairs in this interval. -/
theorem retained_122_123 : ReducibleInRange 122 123 theConfigs :=
  Bulk.Cfg122.reducible

/-- Retained independent repairs in this interval. -/
theorem retained_124_125 : ReducibleInRange 124 125 theConfigs :=
  Bulk.Cfg124.reducible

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
theorem retained_149_150 : ReducibleInRange 149 150 theConfigs :=
  Bulk.Cfg149.reducible

/-- Retained independent repairs in this interval. -/
theorem retained_151_152 : ReducibleInRange 151 152 theConfigs :=
  Bulk.Hyb151.reducible

/-- Retained independent repairs in this interval. -/
theorem retained_154_156 : ReducibleInRange 154 156 theConfigs :=
  (cat_reducible_range
    Bulk.Cfg154.reducible
    Bulk.Cfg155.reducible)

/-- Retained independent repairs in this interval. -/
theorem retained_158_177 : ReducibleInRange 158 177 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg158.reducible
          Bulk.Cfg159.reducible)
        (cat_reducible_range
          Bulk.Cfg160.reducible
          Bulk.Cfg161.reducible))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg162.reducible
          Bulk.Cfg163.reducible)
        (cat_reducible_range
          Bulk.Cfg164.reducible
          (cat_reducible_range
            Bulk.Cfg165.reducible
            Bulk.Cfg166.reducible))))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg167.reducible
          Bulk.Cfg168.reducible)
        (cat_reducible_range
          Bulk.Cfg169.reducible
          (cat_reducible_range
            Bulk.Cfg170.reducible
            Bulk.Hyb171.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg172.reducible
          Bulk.Cfg173.reducible)
        (cat_reducible_range
          Bulk.Cfg174.reducible
          (cat_reducible_range
            Bulk.Cfg175.reducible
            Bulk.Cfg176.reducible)))))

/-- Retained independent repairs in this interval. -/
theorem retained_178_181 : ReducibleInRange 178 181 theConfigs :=
  (cat_reducible_range
    Bulk.Cfg178.reducible
    (cat_reducible_range
      Bulk.Hyb179.reducible
      Bulk.Cfg180.reducible))

/-- Retained independent repairs in this interval. -/
theorem retained_182_190 : ReducibleInRange 182 190 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg182.reducible
        Bulk.Cfg183.reducible)
      (cat_reducible_range
        Bulk.Cfg184.reducible
        Bulk.Cfg185.reducible))
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg186.reducible
        Bulk.Cfg187.reducible)
      (cat_reducible_range
        Bulk.Cfg188.reducible
        Bulk.Cfg189.reducible)))

/-- Retained independent repairs in this interval. -/
theorem retained_192_243 : ReducibleInRange 192 243 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Hyb192.reducible
        (cat_reducible_range
          Bulk.Cfg193.reducible
          Bulk.Hyb194.reducible))
      (cat_reducible_range
        Bulk.Cfg195.reducible
        (cat_reducible_range
          Bulk.Hyb196.reducible
          Bulk.Hyb197.reducible)))
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg198.reducible
        (cat_reducible_range
          Bulk.Cfg199.reducible
          reducible_block_5))
      (cat_reducible_range
        Bulk.Cfg240.reducible
        (cat_reducible_range
          Bulk.Cfg241.reducible
          Bulk.Cfg242.reducible))))

/-- Retained independent repairs in this interval. -/
theorem retained_245_246 : ReducibleInRange 245 246 theConfigs :=
  configuration246

/-- Retained independent repairs in this interval. -/
theorem retained_247_251 : ReducibleInRange 247 251 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Cfg247.reducible
      Bulk.Cfg248.reducible)
    (cat_reducible_range
      Bulk.Cfg249.reducible
      Bulk.Cfg250.reducible))

/-- Retained independent repairs in this interval. -/
theorem retained_252_328 : ReducibleInRange 252 328 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Hyb252.reducible
            Bulk.Cfg253.reducible)
          (cat_reducible_range
            Bulk.Hyb254.reducible
            Bulk.Cfg255.reducible))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Hyb256.reducible
            Bulk.Cfg257.reducible)
          (cat_reducible_range
            Bulk.Cfg258.reducible
            (cat_reducible_range
              Bulk.Hyb259.reducible
              Bulk.Cfg260.reducible))))
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Hyb261.reducible
            Bulk.Cfg262.reducible)
          (cat_reducible_range
            Bulk.Cfg263.reducible
            Bulk.Cfg264.reducible))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg265.reducible
            Bulk.Cfg266.reducible)
          (cat_reducible_range
            Bulk.Cfg267.reducible
            (cat_reducible_range
              Bulk.Cfg268.reducible
              Bulk.Cfg269.reducible)))))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg270.reducible
            Bulk.Cfg271.reducible)
          (cat_reducible_range
            Bulk.Cfg272.reducible
            Bulk.Cfg273.reducible))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg274.reducible
            Bulk.Cfg275.reducible)
          (cat_reducible_range
            Bulk.Cfg276.reducible
            (cat_reducible_range
              Bulk.Cfg277.reducible
              Bulk.Cfg278.reducible))))
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg279.reducible
            reducible_block_7)
          (cat_reducible_range
            Bulk.Cfg320.reducible
            (cat_reducible_range
              Bulk.Cfg321.reducible
              Bulk.Cfg322.reducible)))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg323.reducible
            Bulk.Cfg324.reducible)
          (cat_reducible_range
            Bulk.Cfg325.reducible
            (cat_reducible_range
              Bulk.Cfg326.reducible
              Bulk.Cfg327.reducible))))))

/-- Retained independent repairs in this interval. -/
theorem retained_329_334 : ReducibleInRange 329 334 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Cfg329.reducible
      Bulk.Cfg330.reducible)
    (cat_reducible_range
      Bulk.Cfg331.reducible
      (cat_reducible_range
        Bulk.Cfg332.reducible
        Bulk.Cfg333.reducible)))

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
theorem retained_362_365 : ReducibleInRange 362 365 theConfigs :=
  (cat_reducible_range
    Bulk.Cfg362.reducible
    (cat_reducible_range
      Bulk.Cfg363.reducible
      Bulk.Hyb364.reducible))

/-- Retained independent repairs in this interval. -/
theorem retained_366_369 : ReducibleInRange 366 369 theConfigs :=
  (cat_reducible_range
    Bulk.Cfg366.reducible
    (cat_reducible_range
      Bulk.Cfg367.reducible
      Bulk.Cfg368.reducible))

/-- Retained independent repairs in this interval. -/
theorem retained_370_376 : ReducibleInRange 370 376 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Cfg370.reducible
      (cat_reducible_range
        Bulk.Cfg371.reducible
        Bulk.Cfg372.reducible))
    (cat_reducible_range
      Bulk.Cfg373.reducible
      (cat_reducible_range
        Bulk.Cfg374.reducible
        Bulk.Cfg375.reducible)))

/-- Retained independent repairs in this interval. -/
theorem retained_377_401 : ReducibleInRange 377 401 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Hyb377.reducible
          (cat_reducible_range
            Bulk.Hyb378.reducible
            Bulk.Hyb379.reducible))
        (cat_reducible_range
          Bulk.Hyb380.reducible
          (cat_reducible_range
            Bulk.Hyb381.reducible
            Bulk.Cfg382.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg383.reducible
          (cat_reducible_range
            Bulk.Cfg384.reducible
            Bulk.Cfg385.reducible))
        (cat_reducible_range
          Bulk.Cfg386.reducible
          (cat_reducible_range
            Bulk.Cfg387.reducible
            Bulk.Cfg388.reducible))))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg389.reducible
          (cat_reducible_range
            Bulk.Cfg390.reducible
            Bulk.Cfg391.reducible))
        (cat_reducible_range
          Bulk.Cfg392.reducible
          (cat_reducible_range
            Bulk.Hyb393.reducible
            Bulk.Cfg394.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg395.reducible
          (cat_reducible_range
            Bulk.Cfg396.reducible
            Bulk.Cfg397.reducible))
        (cat_reducible_range
          Bulk.Hyb398.reducible
          (cat_reducible_range
            Bulk.Cfg399.reducible
            Bulk.Cfg400.reducible)))))

/-- Retained independent repairs in this interval. -/
theorem retained_402_404 : ReducibleInRange 402 404 theConfigs :=
  (cat_reducible_range
    Bulk.Cfg402.reducible
    Bulk.Cfg403.reducible)

/-- Retained independent repairs in this interval. -/
theorem retained_405_412 : ReducibleInRange 405 412 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Cfg405.reducible
      (cat_reducible_range
        Bulk.Cfg406.reducible
        Bulk.Cfg407.reducible))
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg408.reducible
        Bulk.Cfg409.reducible)
      (cat_reducible_range
        Bulk.Hyb410.reducible
        Bulk.Hyb411.reducible)))

/-- Retained independent repairs in this interval. -/
theorem retained_416_417 : ReducibleInRange 416 417 theConfigs :=
  Bulk.Cfg416.reducible

/-- Retained independent repairs in this interval. -/
theorem retained_418_419 : ReducibleInRange 418 419 theConfigs :=
  Bulk.Cfg418.reducible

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
theorem retained_432_433 : ReducibleInRange 432 433 theConfigs :=
  Bulk.Cfg432.reducible

/-- Retained independent repairs in this interval. -/
theorem retained_434_555 : ReducibleInRange 434 555 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg434.reducible
            Bulk.Cfg435.reducible)
          (cat_reducible_range
            Bulk.Cfg436.reducible
            (cat_reducible_range
              Bulk.Cfg437.reducible
              Bulk.Cfg438.reducible)))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg439.reducible
            reducible_block_11)
          (cat_reducible_range
            reducible_block_12
            (cat_reducible_range
              Bulk.Cfg520.reducible
              Bulk.Hyb521.reducible))))
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg522.reducible
            Bulk.Cfg523.reducible)
          (cat_reducible_range
            Bulk.Cfg524.reducible
            (cat_reducible_range
              Bulk.Cfg525.reducible
              Bulk.Cfg526.reducible)))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg527.reducible
            (cat_reducible_range
              Bulk.Cfg528.reducible
              Bulk.Cfg529.reducible))
          (cat_reducible_range
            Bulk.Hyb530.reducible
            (cat_reducible_range
              Bulk.Cfg531.reducible
              Bulk.Cfg532.reducible)))))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg533.reducible
            Bulk.Hyb534.reducible)
          (cat_reducible_range
            Bulk.Cfg535.reducible
            (cat_reducible_range
              Bulk.Cfg536.reducible
              Bulk.Cfg537.reducible)))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg538.reducible
            (cat_reducible_range
              Bulk.Hyb539.reducible
              Bulk.Cfg540.reducible))
          (cat_reducible_range
            Bulk.Hyb541.reducible
            (cat_reducible_range
              Bulk.Hyb542.reducible
              Bulk.Cfg543.reducible))))
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg544.reducible
            Bulk.Cfg545.reducible)
          (cat_reducible_range
            Bulk.Cfg546.reducible
            (cat_reducible_range
              Bulk.Cfg547.reducible
              Bulk.Cfg548.reducible)))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Hyb549.reducible
            (cat_reducible_range
              Bulk.Cfg550.reducible
              Bulk.Cfg551.reducible))
          (cat_reducible_range
            Bulk.Cfg552.reducible
            (cat_reducible_range
              Bulk.Cfg553.reducible
              Bulk.Cfg554.reducible))))))

/-- Retained independent repairs in this interval. -/
theorem retained_556_571 : ReducibleInRange 556 571 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg556.reducible
        (cat_reducible_range
          Bulk.Cfg557.reducible
          Bulk.Hyb558.reducible))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg559.reducible
          Bulk.Cfg560.reducible)
        (cat_reducible_range
          Bulk.Hyb561.reducible
          Bulk.Hyb562.reducible)))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg563.reducible
          Bulk.Cfg564.reducible)
        (cat_reducible_range
          Bulk.Cfg565.reducible
          Bulk.Cfg566.reducible))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg567.reducible
          Bulk.Cfg568.reducible)
        (cat_reducible_range
          Bulk.Cfg569.reducible
          Bulk.Cfg570.reducible))))

/-- Retained independent repairs in this interval. -/
theorem retained_572_576 : ReducibleInRange 572 576 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Cfg572.reducible
      Bulk.Cfg573.reducible)
    (cat_reducible_range
      Bulk.Hyb574.reducible
      Bulk.Hyb575.reducible))

/-- Retained independent repairs in this interval. -/
theorem retained_578_581 : ReducibleInRange 578 581 theConfigs :=
  (cat_reducible_range
    Bulk.Cfg578.reducible
    (cat_reducible_range
      Bulk.Cfg579.reducible
      Bulk.Cfg580.reducible))

/-- Retained independent repairs in this interval. -/
theorem retained_582_597 : ReducibleInRange 582 597 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg582.reducible
        (cat_reducible_range
          Bulk.Hyb583.reducible
          Bulk.Hyb584.reducible))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg585.reducible
          Bulk.Cfg586.reducible)
        (cat_reducible_range
          Bulk.Hyb587.reducible
          Bulk.Cfg588.reducible)))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg589.reducible
          Bulk.Cfg590.reducible)
        (cat_reducible_range
          Bulk.Cfg591.reducible
          Bulk.Hyb592.reducible))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg593.reducible
          Bulk.Cfg594.reducible)
        (cat_reducible_range
          Bulk.Cfg595.reducible
          Bulk.Cfg596.reducible))))

/-- Retained independent repairs in this interval. -/
theorem retained_598_633 : ReducibleInRange 598 633 theConfigs :=
  (cat_reducible_range
    Bulk.Cfg598.reducible
    (cat_reducible_range
      Bulk.Cfg599.reducible
      reducible_block_15))

/-- Native shared-repair slots are supplied by the occurrence consumer. -/
theorem reducible (i : ℕ) (bound : i < 633) (wheel : i ≠ 18)
    (alternate : i ∉ alternateSlots) : CfReducible (getElem! theConfigs i) := by
  have excluded : i ≠ 16 ∧ i ≠ 17 ∧ i ≠ 21 ∧ i ≠ 50 ∧ i ≠ 51 ∧ i ≠ 52 ∧
      i ≠ 53 ∧ i ≠ 55 ∧ i ≠ 56 ∧ i ≠ 57 ∧ i ≠ 60 ∧ i ≠ 80 ∧
      i ≠ 83 ∧ i ≠ 85 ∧ i ≠ 100 ∧ i ≠ 102 ∧ i ≠ 112 ∧ i ≠ 117 ∧
      i ≠ 118 ∧ i ≠ 119 ∧ i ≠ 120 ∧ i ≠ 121 ∧ i ≠ 123 ∧ i ≠ 125 ∧
      i ≠ 146 ∧ i ≠ 147 ∧ i ≠ 148 ∧ i ≠ 150 ∧ i ≠ 152 ∧ i ≠ 153 ∧
      i ≠ 156 ∧ i ≠ 157 ∧ i ≠ 177 ∧ i ≠ 181 ∧ i ≠ 190 ∧ i ≠ 191 ∧
      i ≠ 243 ∧ i ≠ 244 ∧ i ≠ 246 ∧ i ≠ 251 ∧ i ≠ 328 ∧ i ≠ 334 ∧
      i ≠ 335 ∧ i ≠ 336 ∧ i ≠ 341 ∧ i ≠ 360 ∧ i ≠ 361 ∧ i ≠ 365 ∧
      i ≠ 369 ∧ i ≠ 376 ∧ i ≠ 401 ∧ i ≠ 404 ∧ i ≠ 412 ∧ i ≠ 413 ∧
      i ≠ 414 ∧ i ≠ 415 ∧ i ≠ 417 ∧ i ≠ 419 ∧ i ≠ 420 ∧ i ≠ 429 ∧
      i ≠ 430 ∧ i ≠ 431 ∧ i ≠ 433 ∧ i ≠ 555 ∧ i ≠ 571 ∧ i ≠ 576 ∧
      i ≠ 577 ∧ i ≠ 581 ∧ i ≠ 597 := by
    simpa [alternateSlots] using alternate
  by_cases h0 : i < 18
  · exact before i (by omega) (by omega)
  by_cases h1 : i < 21
  · exact retained_19_21 i (by omega) h1
  by_cases h2 : i < 50
  · exact retained_22_50 i (by omega) h2
  by_cases h3 : i < 55
  · exact retained_54_55 i (by omega) h3
  by_cases h4 : i < 60
  · exact retained_58_60 i (by omega) h4
  by_cases h5 : i < 80
  · exact retained_61_80 i (by omega) h5
  by_cases h6 : i < 83
  · exact retained_81_83 i (by omega) h6
  by_cases h7 : i < 85
  · exact retained_84_85 i (by omega) h7
  by_cases h8 : i < 100
  · exact retained_86_100 i (by omega) h8
  by_cases h9 : i < 102
  · exact retained_101_102 i (by omega) h9
  by_cases h10 : i < 112
  · exact retained_103_112 i (by omega) h10
  by_cases h11 : i < 117
  · exact retained_113_117 i (by omega) h11
  by_cases h12 : i < 123
  · exact retained_122_123 i (by omega) h12
  by_cases h13 : i < 125
  · exact retained_124_125 i (by omega) h13
  by_cases h14 : i < 146
  · exact retained_126_146 i (by omega) h14
  by_cases h15 : i < 150
  · exact retained_149_150 i (by omega) h15
  by_cases h16 : i < 152
  · exact retained_151_152 i (by omega) h16
  by_cases h17 : i < 156
  · exact retained_154_156 i (by omega) h17
  by_cases h18 : i < 177
  · exact retained_158_177 i (by omega) h18
  by_cases h19 : i < 181
  · exact retained_178_181 i (by omega) h19
  by_cases h20 : i < 190
  · exact retained_182_190 i (by omega) h20
  by_cases h21 : i < 243
  · exact retained_192_243 i (by omega) h21
  by_cases h22 : i < 246
  · exact retained_245_246 i (by omega) h22
  by_cases h23 : i < 251
  · exact retained_247_251 i (by omega) h23
  by_cases h24 : i < 328
  · exact retained_252_328 i (by omega) h24
  by_cases h25 : i < 334
  · exact retained_329_334 i (by omega) h25
  by_cases h26 : i < 341
  · exact retained_337_341 i (by omega) h26
  by_cases h27 : i < 360
  · exact retained_342_360 i (by omega) h27
  by_cases h28 : i < 365
  · exact retained_362_365 i (by omega) h28
  by_cases h29 : i < 369
  · exact retained_366_369 i (by omega) h29
  by_cases h30 : i < 376
  · exact retained_370_376 i (by omega) h30
  by_cases h31 : i < 401
  · exact retained_377_401 i (by omega) h31
  by_cases h32 : i < 404
  · exact retained_402_404 i (by omega) h32
  by_cases h33 : i < 412
  · exact retained_405_412 i (by omega) h33
  by_cases h34 : i < 417
  · exact retained_416_417 i (by omega) h34
  by_cases h35 : i < 419
  · exact retained_418_419 i (by omega) h35
  by_cases h36 : i < 429
  · exact retained_421_429 i (by omega) h36
  by_cases h37 : i < 433
  · exact retained_432_433 i (by omega) h37
  by_cases h38 : i < 555
  · exact retained_434_555 i (by omega) h38
  by_cases h39 : i < 571
  · exact retained_556_571 i (by omega) h39
  by_cases h40 : i < 576
  · exact retained_572_576 i (by omega) h40
  by_cases h41 : i < 581
  · exact retained_578_581 i (by omega) h41
  by_cases h42 : i < 597
  · exact retained_582_597 i (by omega) h42
  exact retained_598_633 i (by omega) bound

end FourColor.SkeletonCatalogueResidual
