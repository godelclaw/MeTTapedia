import MettapediaFourColor.WheelCatalogueResidual
import MettapediaFourColor.SkeletonDegreeRepair
import MettapediaFourColor.SkeletonAlignedRepair

/-!
# Residual certificates with shared wheel and degree-descent repairs

R019 uses the existing uniform wheel exclusion. R080 inherits R095's
contraction proof through an actual boundary-triangle descent.
The five skeleton classes use shared native alternate contracts in the
occurrence consumer. All other residual certificates and the four existing
diamond replacements remain.
The classical reference mathematics is due to Robertson, Sanders, Seymour
and Thomas, Gonthier and Werner, and Chris Emery.
-/

namespace FourColor.SkeletonCatalogueResidual

theorem length : theConfigs.length = 633 := WheelCatalogueResidual.length

/-- R018 is supplied separately by its reflected shared repair. -/
theorem before : ReducibleInRange 0 17 theConfigs :=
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
          (cat_reducible_range
            Bulk.Cfg015.reducible
            Bulk.Cfg016.reducible)))))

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
  [17, 21, 50, 51, 53, 56, 57, 80, 83, 85, 102, 120,
   121, 125, 146, 147, 148, 150, 152, 153, 156, 157, 177, 181,
   190, 191, 243, 244, 246, 251, 328, 334, 335, 336, 341, 360,
   365, 369, 401, 404, 413, 414, 415, 417, 420, 429, 430, 431,
   433, 571, 576, 577, 581, 597]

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
theorem retained_81_83 : ReducibleInRange 81 83 theConfigs :=
  (cat_reducible_range
    Bulk.Cfg081.reducible
    Bulk.Hyb082.reducible)

/-- Retained independent repairs in this interval. -/
theorem retained_84_85 : ReducibleInRange 84 85 theConfigs :=
  Bulk.Cfg084.reducible

/-- Retained independent repairs in this interval. -/
theorem retained_86_102 : ReducibleInRange 86 102 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg086.reducible
          Bulk.Cfg087.reducible)
        (cat_reducible_range
          Bulk.Cfg088.reducible
          Bulk.Cfg089.reducible))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg090.reducible
          Bulk.Cfg091.reducible)
        (cat_reducible_range
          Bulk.Cfg092.reducible
          Bulk.Cfg093.reducible)))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Hyb094.reducible
          Bulk.Cfg095.reducible)
        (cat_reducible_range
          Bulk.Cfg096.reducible
          Bulk.Cfg097.reducible))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg098.reducible
          Bulk.Cfg099.reducible)
        (cat_reducible_range
          Bulk.Cfg100.reducible
          Bulk.Cfg101.reducible))))

/-- Retained independent repairs in this interval. -/
theorem retained_103_120 : ReducibleInRange 103 120 theConfigs :=
  (cat_reducible_range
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
          Bulk.Cfg110.reducible)))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg111.reducible
          Bulk.Cfg112.reducible)
        (cat_reducible_range
          Bulk.Cfg113.reducible
          Bulk.Cfg114.reducible))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg115.reducible
          Bulk.Cfg116.reducible)
        (cat_reducible_range
          Bulk.Cfg117.reducible
          (cat_reducible_range
            Bulk.Cfg118.reducible
            Bulk.Cfg119.reducible)))))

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
theorem retained_361_365 : ReducibleInRange 361 365 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Hyb361.reducible
      Bulk.Cfg362.reducible)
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
theorem retained_370_401 : ReducibleInRange 370 401 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg370.reducible
          (cat_reducible_range
            Bulk.Cfg371.reducible
            Bulk.Cfg372.reducible))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg373.reducible
            Bulk.Cfg374.reducible)
          (cat_reducible_range
            Bulk.Cfg375.reducible
            Bulk.Hyb376.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Hyb377.reducible
            Bulk.Hyb378.reducible)
          (cat_reducible_range
            Bulk.Hyb379.reducible
            Bulk.Hyb380.reducible))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Hyb381.reducible
            Bulk.Cfg382.reducible)
          (cat_reducible_range
            Bulk.Cfg383.reducible
            Bulk.Cfg384.reducible))))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg385.reducible
            Bulk.Cfg386.reducible)
          (cat_reducible_range
            Bulk.Cfg387.reducible
            Bulk.Cfg388.reducible))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg389.reducible
            Bulk.Cfg390.reducible)
          (cat_reducible_range
            Bulk.Cfg391.reducible
            Bulk.Cfg392.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Hyb393.reducible
            Bulk.Cfg394.reducible)
          (cat_reducible_range
            Bulk.Cfg395.reducible
            Bulk.Cfg396.reducible))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg397.reducible
            Bulk.Hyb398.reducible)
          (cat_reducible_range
            Bulk.Cfg399.reducible
            Bulk.Cfg400.reducible)))))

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
theorem retained_416_417 : ReducibleInRange 416 417 theConfigs :=
  Bulk.Cfg416.reducible

/-- Retained independent repairs in this interval. -/
theorem retained_418_420 : ReducibleInRange 418 420 theConfigs :=
  (cat_reducible_range
    Bulk.Cfg418.reducible
    Bulk.Cfg419.reducible)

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
theorem retained_434_571 : ReducibleInRange 434 571 theConfigs :=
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
            reducible_block_13
            Bulk.Cfg560.reducible))))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Hyb561.reducible
          Bulk.Hyb562.reducible)
        (cat_reducible_range
          Bulk.Cfg563.reducible
          (cat_reducible_range
            Bulk.Cfg564.reducible
            Bulk.Cfg565.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg566.reducible
          Bulk.Cfg567.reducible)
        (cat_reducible_range
          Bulk.Cfg568.reducible
          (cat_reducible_range
            Bulk.Cfg569.reducible
            Bulk.Cfg570.reducible)))))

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
  have excluded : i ≠ 17 ∧ i ≠ 21 ∧ i ≠ 50 ∧ i ≠ 51 ∧ i ≠ 53 ∧ i ≠ 56 ∧
      i ≠ 57 ∧ i ≠ 80 ∧ i ≠ 83 ∧ i ≠ 85 ∧ i ≠ 102 ∧ i ≠ 120 ∧
      i ≠ 121 ∧ i ≠ 125 ∧ i ≠ 146 ∧ i ≠ 147 ∧ i ≠ 148 ∧ i ≠ 150 ∧
      i ≠ 152 ∧ i ≠ 153 ∧ i ≠ 156 ∧ i ≠ 157 ∧ i ≠ 177 ∧ i ≠ 181 ∧
      i ≠ 190 ∧ i ≠ 191 ∧ i ≠ 243 ∧ i ≠ 244 ∧ i ≠ 246 ∧ i ≠ 251 ∧
      i ≠ 328 ∧ i ≠ 334 ∧ i ≠ 335 ∧ i ≠ 336 ∧ i ≠ 341 ∧ i ≠ 360 ∧
      i ≠ 365 ∧ i ≠ 369 ∧ i ≠ 401 ∧ i ≠ 404 ∧ i ≠ 413 ∧ i ≠ 414 ∧
      i ≠ 415 ∧ i ≠ 417 ∧ i ≠ 420 ∧ i ≠ 429 ∧ i ≠ 430 ∧ i ≠ 431 ∧
      i ≠ 433 ∧ i ≠ 571 ∧ i ≠ 576 ∧ i ≠ 577 ∧ i ≠ 581 ∧ i ≠ 597 := by
    simpa [alternateSlots] using alternate
  by_cases h0 : i < 18
  · exact before i (by omega) (by omega)
  by_cases h1 : i < 21
  · exact retained_19_21 i (by omega) h1
  by_cases h2 : i < 50
  · exact retained_22_50 i (by omega) h2
  by_cases h3 : i < 53
  · exact retained_52_53 i (by omega) h3
  by_cases h4 : i < 56
  · exact retained_54_56 i (by omega) h4
  by_cases h5 : i < 80
  · exact retained_58_80 i (by omega) h5
  by_cases h6 : i < 83
  · exact retained_81_83 i (by omega) h6
  by_cases h7 : i < 85
  · exact retained_84_85 i (by omega) h7
  by_cases h8 : i < 102
  · exact retained_86_102 i (by omega) h8
  by_cases h9 : i < 120
  · exact retained_103_120 i (by omega) h9
  by_cases h10 : i < 125
  · exact retained_122_125 i (by omega) h10
  by_cases h11 : i < 146
  · exact retained_126_146 i (by omega) h11
  by_cases h12 : i < 150
  · exact retained_149_150 i (by omega) h12
  by_cases h13 : i < 152
  · exact retained_151_152 i (by omega) h13
  by_cases h14 : i < 156
  · exact retained_154_156 i (by omega) h14
  by_cases h15 : i < 177
  · exact retained_158_177 i (by omega) h15
  by_cases h16 : i < 181
  · exact retained_178_181 i (by omega) h16
  by_cases h17 : i < 190
  · exact retained_182_190 i (by omega) h17
  by_cases h18 : i < 243
  · exact retained_192_243 i (by omega) h18
  by_cases h19 : i < 246
  · exact retained_245_246 i (by omega) h19
  by_cases h20 : i < 251
  · exact retained_247_251 i (by omega) h20
  by_cases h21 : i < 328
  · exact retained_252_328 i (by omega) h21
  by_cases h22 : i < 334
  · exact retained_329_334 i (by omega) h22
  by_cases h23 : i < 341
  · exact retained_337_341 i (by omega) h23
  by_cases h24 : i < 360
  · exact retained_342_360 i (by omega) h24
  by_cases h25 : i < 365
  · exact retained_361_365 i (by omega) h25
  by_cases h26 : i < 369
  · exact retained_366_369 i (by omega) h26
  by_cases h27 : i < 401
  · exact retained_370_401 i (by omega) h27
  by_cases h28 : i < 404
  · exact retained_402_404 i (by omega) h28
  by_cases h29 : i < 413
  · exact retained_405_413 i (by omega) h29
  by_cases h30 : i < 417
  · exact retained_416_417 i (by omega) h30
  by_cases h31 : i < 420
  · exact retained_418_420 i (by omega) h31
  by_cases h32 : i < 429
  · exact retained_421_429 i (by omega) h32
  by_cases h33 : i < 433
  · exact retained_432_433 i (by omega) h33
  by_cases h34 : i < 571
  · exact retained_434_571 i (by omega) h34
  by_cases h35 : i < 576
  · exact retained_572_576 i (by omega) h35
  by_cases h36 : i < 581
  · exact retained_578_581 i (by omega) h36
  by_cases h37 : i < 597
  · exact retained_582_597 i (by omega) h37
  exact retained_598_633 i (by omega) bound

end FourColor.SkeletonCatalogueResidual
