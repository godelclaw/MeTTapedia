import MettapediaFourColor.WheelCatalogueResidual
import MettapediaFourColor.SkeletonDegreeRepair

/-!
# Residual certificates with shared wheel and degree-descent repairs

R019 uses the existing uniform wheel exclusion. R080 inherits R095's
contraction proof through an actual boundary-triangle descent. All other
residual certificates and the four existing diamond replacements remain.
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

theorem after : ReducibleInRange 19 633 theConfigs :=
  (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            (cat_reducible_range
              Bulk.Cfg019.reducible
              Bulk.Cfg020.reducible)
            (cat_reducible_range
              Bulk.Cfg021.reducible
              Bulk.Cfg022.reducible))
          (cat_reducible_range
            (cat_reducible_range
              Bulk.Cfg023.reducible
              Bulk.Cfg024.reducible)
            (cat_reducible_range
              Bulk.Cfg025.reducible
              (cat_reducible_range
                Bulk.Cfg026.reducible
                Bulk.Cfg027.reducible))))
        (cat_reducible_range
          (cat_reducible_range
            (cat_reducible_range
              Bulk.Cfg028.reducible
              Bulk.Cfg029.reducible)
            (cat_reducible_range
              Bulk.Cfg030.reducible
              Bulk.Cfg031.reducible))
          (cat_reducible_range
            (cat_reducible_range
              Bulk.Cfg032.reducible
              Bulk.Hyb033.reducible)
            (cat_reducible_range
              Bulk.Cfg034.reducible
              (cat_reducible_range
                Bulk.Cfg035.reducible
                Bulk.Cfg036.reducible)))))
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            (cat_reducible_range
              Bulk.Cfg037.reducible
              Bulk.Cfg038.reducible)
            (cat_reducible_range
              Bulk.Cfg039.reducible
              shared_block_1))
          (cat_reducible_range
            (cat_reducible_range
              reducible_block_2
              reducible_block_3)
            (cat_reducible_range
              reducible_block_4
              (cat_reducible_range
                reducible_block_5
                reducible_block_6))))
        (cat_reducible_range
          (cat_reducible_range
            (cat_reducible_range
              reducible_block_7
              reducible_block_8)
            (cat_reducible_range
              reducible_block_9
              reducible_block_10))
          (cat_reducible_range
            (cat_reducible_range
              reducible_block_11
              reducible_block_12)
            (cat_reducible_range
              reducible_block_13
              (cat_reducible_range
                reducible_block_14
                reducible_block_15))))))

/-- The residual input never supplies R019's reducibility certificate. -/
theorem reducible (i : ℕ) (bound : i < 633) (other : i ≠ 18) :
    CfReducible (getElem! theConfigs i) := by
  by_cases low : i < 18
  · exact before i (by omega) low
  · exact after i (by omega) bound


end FourColor.SkeletonCatalogueResidual
