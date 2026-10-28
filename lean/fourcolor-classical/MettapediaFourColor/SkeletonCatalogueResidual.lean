import MettapediaFourColor.WheelCatalogueResidual
import MettapediaFourColor.SkeletonDegreeRepair

/-!
# Residual certificates with shared wheel and degree-descent repairs

R019 uses the existing uniform wheel exclusion. R080 inherits R095's
contraction proof through an actual boundary-triangle descent.
The R448 descendants and nine further members use alternate contracts in the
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

/-- Rebuild this range without the replaced original R080 certificate. -/
theorem shared_block_1 : ReducibleInRange 40 80 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg040.reducible
          Bulk.Cfg041.reducible)
        (cat_reducible_range
          Bulk.Cfg042.reducible
          (cat_reducible_range
            Bulk.Cfg043.reducible
            Bulk.Cfg044.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg045.reducible
          Bulk.Cfg046.reducible)
        (cat_reducible_range
          Bulk.Cfg047.reducible
          (cat_reducible_range
            Bulk.Cfg048.reducible
            Bulk.Cfg049.reducible))))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg050.reducible
          Bulk.Hyb051.reducible)
        (cat_reducible_range
          Bulk.Cfg052.reducible
          (cat_reducible_range
            Bulk.Cfg053.reducible
            Bulk.Cfg054.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg055.reducible
          Bulk.Cfg056.reducible)
        (cat_reducible_range
          Bulk.Cfg057.reducible
          (cat_reducible_range
            Bulk.Cfg058.reducible
            Bulk.Hyb059.reducible)))))
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg060.reducible
          Bulk.Cfg061.reducible)
        (cat_reducible_range
          Bulk.Cfg062.reducible
          (cat_reducible_range
            Bulk.Cfg063.reducible
            Bulk.Cfg064.reducible)))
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
            configuration80))))))



/-- Native alternate contracts occupy these unchanged catalogue slots. -/
def alternateSlots : List ℕ := [21, 80, 146, 148, 243, 360, 404, 413, 414, 415, 420, 429]

/-- All independent certificates in this retained interval. -/
theorem retained_19_21 : ReducibleInRange 19 21 theConfigs :=
  (cat_reducible_range
    Bulk.Cfg019.reducible
    Bulk.Cfg020.reducible)

/-- All independent certificates in this retained interval. -/
theorem retained_22_80 : ReducibleInRange 22 80 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg022.reducible
          Bulk.Cfg023.reducible)
        (cat_reducible_range
          Bulk.Cfg024.reducible
          Bulk.Cfg025.reducible))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg026.reducible
          Bulk.Cfg027.reducible)
        (cat_reducible_range
          Bulk.Cfg028.reducible
          (cat_reducible_range
            Bulk.Cfg029.reducible
            Bulk.Cfg030.reducible))))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg031.reducible
          Bulk.Cfg032.reducible)
        (cat_reducible_range
          Bulk.Hyb033.reducible
          (cat_reducible_range
            Bulk.Cfg034.reducible
            Bulk.Cfg035.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg036.reducible
          Bulk.Cfg037.reducible)
        (cat_reducible_range
          Bulk.Cfg038.reducible
          (cat_reducible_range
            Bulk.Cfg039.reducible
            shared_block_1)))))

/-- All independent certificates in this retained interval. -/
theorem retained_81_146 : ReducibleInRange 81 146 theConfigs :=
  (cat_reducible_range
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
              Bulk.Cfg088.reducible)))
        (cat_reducible_range
          (cat_reducible_range
            (cat_reducible_range
              Bulk.Cfg089.reducible
              Bulk.Cfg090.reducible)
            (cat_reducible_range
              Bulk.Cfg091.reducible
              Bulk.Cfg092.reducible))
          (cat_reducible_range
            (cat_reducible_range
              Bulk.Cfg093.reducible
              Bulk.Hyb094.reducible)
            (cat_reducible_range
              Bulk.Cfg095.reducible
              Bulk.Cfg096.reducible))))
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            (cat_reducible_range
              Bulk.Cfg097.reducible
              Bulk.Cfg098.reducible)
            (cat_reducible_range
              Bulk.Cfg099.reducible
              Bulk.Cfg100.reducible))
          (cat_reducible_range
            (cat_reducible_range
              Bulk.Cfg101.reducible
              Bulk.Cfg102.reducible)
            (cat_reducible_range
              Bulk.Cfg103.reducible
              Bulk.Cfg104.reducible)))
        (cat_reducible_range
          (cat_reducible_range
            (cat_reducible_range
              Bulk.Cfg105.reducible
              Bulk.Cfg106.reducible)
            (cat_reducible_range
              Bulk.Cfg107.reducible
              Bulk.Cfg108.reducible))
          (cat_reducible_range
            (cat_reducible_range
              Bulk.Cfg109.reducible
              Bulk.Cfg110.reducible)
            (cat_reducible_range
              Bulk.Cfg111.reducible
              Bulk.Cfg112.reducible)))))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            (cat_reducible_range
              Bulk.Cfg113.reducible
              Bulk.Cfg114.reducible)
            (cat_reducible_range
              Bulk.Cfg115.reducible
              Bulk.Cfg116.reducible))
          (cat_reducible_range
            (cat_reducible_range
              Bulk.Cfg117.reducible
              Bulk.Cfg118.reducible)
            (cat_reducible_range
              Bulk.Cfg119.reducible
              Bulk.Cfg120.reducible)))
        (cat_reducible_range
          (cat_reducible_range
            (cat_reducible_range
              Bulk.Cfg121.reducible
              Bulk.Cfg122.reducible)
            (cat_reducible_range
              Bulk.Cfg123.reducible
              Bulk.Cfg124.reducible))
          (cat_reducible_range
            (cat_reducible_range
              Bulk.Cfg125.reducible
              Bulk.Cfg126.reducible)
            (cat_reducible_range
              Bulk.Cfg127.reducible
              Bulk.Cfg128.reducible))))
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            (cat_reducible_range
              Bulk.Cfg129.reducible
              Bulk.Cfg130.reducible)
            (cat_reducible_range
              Bulk.Cfg131.reducible
              Bulk.Cfg132.reducible))
          (cat_reducible_range
            (cat_reducible_range
              Bulk.Cfg133.reducible
              Bulk.Cfg134.reducible)
            (cat_reducible_range
              Bulk.Cfg135.reducible
              Bulk.Cfg136.reducible)))
        (cat_reducible_range
          (cat_reducible_range
            (cat_reducible_range
              Bulk.Cfg137.reducible
              Bulk.Hyb138.reducible)
            (cat_reducible_range
              Bulk.Cfg139.reducible
              Bulk.Hyb140.reducible))
          (cat_reducible_range
            (cat_reducible_range
              Bulk.Hyb141.reducible
              Bulk.Cfg142.reducible)
            (cat_reducible_range
              Bulk.Hyb143.reducible
              (cat_reducible_range
                Bulk.Hyb144.reducible
                Bulk.Hyb145.reducible)))))))

/-- All independent certificates in this retained interval. -/
theorem retained_147_148 : ReducibleInRange 147 148 theConfigs :=
  Bulk.Cfg147.reducible

/-- All independent certificates in this retained interval. -/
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

/-- All independent certificates in this retained interval. -/
theorem retained_244_360 : ReducibleInRange 244 360 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg244.reducible
            Bulk.Cfg245.reducible)
          (cat_reducible_range
            Bulk.Cfg246.reducible
            Bulk.Cfg247.reducible))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg248.reducible
            Bulk.Cfg249.reducible)
          (cat_reducible_range
            Bulk.Cfg250.reducible
            (cat_reducible_range
              Bulk.Cfg251.reducible
              Bulk.Hyb252.reducible))))
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg253.reducible
            Bulk.Hyb254.reducible)
          (cat_reducible_range
            Bulk.Cfg255.reducible
            (cat_reducible_range
              Bulk.Hyb256.reducible
              Bulk.Cfg257.reducible)))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg258.reducible
            Bulk.Hyb259.reducible)
          (cat_reducible_range
            Bulk.Cfg260.reducible
            (cat_reducible_range
              Bulk.Hyb261.reducible
              Bulk.Cfg262.reducible)))))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg263.reducible
            Bulk.Cfg264.reducible)
          (cat_reducible_range
            Bulk.Cfg265.reducible
            Bulk.Cfg266.reducible))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg267.reducible
            Bulk.Cfg268.reducible)
          (cat_reducible_range
            Bulk.Cfg269.reducible
            (cat_reducible_range
              Bulk.Cfg270.reducible
              Bulk.Cfg271.reducible))))
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg272.reducible
            Bulk.Cfg273.reducible)
          (cat_reducible_range
            Bulk.Cfg274.reducible
            (cat_reducible_range
              Bulk.Cfg275.reducible
              Bulk.Cfg276.reducible)))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg277.reducible
            Bulk.Cfg278.reducible)
          (cat_reducible_range
            Bulk.Cfg279.reducible
            (cat_reducible_range
              reducible_block_7
              reducible_block_8))))))

/-- All independent certificates in this retained interval. -/
theorem retained_361_404 : ReducibleInRange 361 404 theConfigs :=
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
            (cat_reducible_range
              Bulk.Hyb377.reducible
              Bulk.Hyb378.reducible))
          (cat_reducible_range
            Bulk.Hyb379.reducible
            (cat_reducible_range
              Bulk.Hyb380.reducible
              Bulk.Hyb381.reducible)))))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg382.reducible
            Bulk.Cfg383.reducible)
          (cat_reducible_range
            Bulk.Cfg384.reducible
            (cat_reducible_range
              Bulk.Cfg385.reducible
              Bulk.Cfg386.reducible)))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg387.reducible
            (cat_reducible_range
              Bulk.Cfg388.reducible
              Bulk.Cfg389.reducible))
          (cat_reducible_range
            Bulk.Cfg390.reducible
            (cat_reducible_range
              Bulk.Cfg391.reducible
              Bulk.Cfg392.reducible))))
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Hyb393.reducible
            Bulk.Cfg394.reducible)
          (cat_reducible_range
            Bulk.Cfg395.reducible
            (cat_reducible_range
              Bulk.Cfg396.reducible
              Bulk.Cfg397.reducible)))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Hyb398.reducible
            (cat_reducible_range
              Bulk.Cfg399.reducible
              Bulk.Cfg400.reducible))
          (cat_reducible_range
            Bulk.Cfg401.reducible
            (cat_reducible_range
              Bulk.Cfg402.reducible
              Bulk.Cfg403.reducible))))))

/-- All independent certificates in this retained interval. -/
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

/-- All independent certificates in this retained interval. -/
theorem retained_416_420 : ReducibleInRange 416 420 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Cfg416.reducible
      Bulk.Cfg417.reducible)
    (cat_reducible_range
      Bulk.Cfg418.reducible
      Bulk.Cfg419.reducible))

/-- All independent certificates in this retained interval. -/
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

/-- All independent certificates in this retained interval. -/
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

/-- Wheel and alternate-contract slots use the native occurrence consumer. -/
theorem reducible (i : ℕ) (bound : i < 633) (wheel : i ≠ 18)
    (alternate : i ∉ alternateSlots) : CfReducible (getElem! theConfigs i) := by
  have excluded : i ≠ 21 ∧ i ≠ 80 ∧ i ≠ 146 ∧ i ≠ 148 ∧ i ≠ 243 ∧ i ≠ 360 ∧
      i ≠ 404 ∧ i ≠ 413 ∧ i ≠ 414 ∧ i ≠ 415 ∧ i ≠ 420 ∧ i ≠ 429 := by
    simpa [alternateSlots] using alternate
  by_cases h0 : i < 18
  · exact before i (by omega) h0
  by_cases h1 : i < 21
  · exact retained_19_21 i (by omega) h1
  by_cases h2 : i < 80
  · exact retained_22_80 i (by omega) h2
  by_cases h3 : i < 146
  · exact retained_81_146 i (by omega) h3
  by_cases h4 : i < 148
  · exact retained_147_148 i (by omega) h4
  by_cases h5 : i < 243
  · exact retained_149_243 i (by omega) h5
  by_cases h6 : i < 360
  · exact retained_244_360 i (by omega) h6
  by_cases h7 : i < 404
  · exact retained_361_404 i (by omega) h7
  by_cases h8 : i < 413
  · exact retained_405_413 i (by omega) h8
  by_cases h9 : i < 420
  · exact retained_416_420 i (by omega) h9
  by_cases h10 : i < 429
  · exact retained_421_429 i (by omega) h10
  exact retained_430_633 i (by omega) bound

end FourColor.SkeletonCatalogueResidual
