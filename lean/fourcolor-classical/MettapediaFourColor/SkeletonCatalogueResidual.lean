import MettapediaFourColor.WheelCatalogueResidual
import MettapediaFourColor.SkeletonDegreeRepair

/-!
# Residual certificates with shared wheel and degree-descent repairs

R019 uses the existing uniform wheel exclusion. R080 inherits R095's
contraction proof through an actual boundary-triangle descent.
The three R448 descendants use alternate native contractions in the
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


/-- Retained certificates outside the alternate-contraction slots. -/
theorem before_replacements : ReducibleInRange 19 400 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg019.reducible
        (cat_reducible_range
          Bulk.Cfg020.reducible
          Bulk.Cfg021.reducible))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg022.reducible
          Bulk.Cfg023.reducible)
        (cat_reducible_range
          Bulk.Cfg024.reducible
          Bulk.Cfg025.reducible)))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg026.reducible
          Bulk.Cfg027.reducible)
        (cat_reducible_range
          Bulk.Cfg028.reducible
          Bulk.Cfg029.reducible))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg030.reducible
          Bulk.Cfg031.reducible)
        (cat_reducible_range
          Bulk.Cfg032.reducible
          Bulk.Hyb033.reducible))))
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg034.reducible
        (cat_reducible_range
          Bulk.Cfg035.reducible
          Bulk.Cfg036.reducible))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg037.reducible
          Bulk.Cfg038.reducible)
        (cat_reducible_range
          Bulk.Cfg039.reducible
          shared_block_1)))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          reducible_block_2
          reducible_block_3)
        (cat_reducible_range
          reducible_block_4
          reducible_block_5))
      (cat_reducible_range
        (cat_reducible_range
          reducible_block_6
          reducible_block_7)
        (cat_reducible_range
          reducible_block_8
          reducible_block_9)))))

/-- Retained certificates outside the alternate-contraction slots. -/
theorem after_replacements : ReducibleInRange 440 633 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    reducible_block_11
    reducible_block_12)
  (cat_reducible_range
    reducible_block_13
    (cat_reducible_range
      reducible_block_14
      reducible_block_15)))

/-- Retained certificates outside the alternate-contraction slots. -/
theorem retained_400_404 : ReducibleInRange 400 404 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    Bulk.Cfg400.reducible
    Bulk.Cfg401.reducible)
  (cat_reducible_range
    Bulk.Cfg402.reducible
    Bulk.Cfg403.reducible))

/-- Retained certificates outside the alternate-contraction slots. -/
theorem retained_405_414 : ReducibleInRange 405 414 theConfigs :=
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
      (cat_reducible_range
        Bulk.Cfg412.reducible
        Bulk.Cfg413.reducible))))

/-- Retained certificates outside the alternate-contraction slots. -/
theorem retained_415_420 : ReducibleInRange 415 420 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    Bulk.Cfg415.reducible
    Bulk.Cfg416.reducible)
  (cat_reducible_range
    Bulk.Cfg417.reducible
    (cat_reducible_range
      Bulk.Cfg418.reducible
      Bulk.Cfg419.reducible)))

/-- Retained certificates outside the alternate-contraction slots. -/
theorem retained_421_440 : ReducibleInRange 421 440 theConfigs :=
  (cat_reducible_range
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
        (cat_reducible_range
          Bulk.Cfg428.reducible
          Bulk.Cfg429.reducible))))
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg430.reducible
        Bulk.Cfg431.reducible)
      (cat_reducible_range
        Bulk.Cfg432.reducible
        (cat_reducible_range
          Bulk.Cfg433.reducible
          Bulk.Cfg434.reducible)))
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg435.reducible
        Bulk.Cfg436.reducible)
      (cat_reducible_range
        Bulk.Cfg437.reducible
        (cat_reducible_range
          Bulk.Cfg438.reducible
          Bulk.Cfg439.reducible)))))

/-- The three alternate-contraction slots and the wheel slot are supplied
by native exclusion, rather than these residual certificates. -/
theorem reducible (i : ℕ) (bound : i < 633) (wheel : i ≠ 18)
    (first : i ≠ 404) (second : i ≠ 414) (third : i ≠ 420) :
    CfReducible (getElem! theConfigs i) := by
  by_cases h0 : i < 18
  · exact before i (by omega) h0
  by_cases h1 : i < 400
  · exact before_replacements i (by omega) h1
  by_cases h2 : i < 404
  · exact retained_400_404 i (by omega) h2
  by_cases h3 : i < 414
  · exact retained_405_414 i (by omega) h3
  by_cases h4 : i < 420
  · exact retained_415_420 i (by omega) h4
  by_cases h5 : i < 440
  · exact retained_421_440 i (by omega) h5
  exact after_replacements i (by omega) bound

end FourColor.SkeletonCatalogueResidual
