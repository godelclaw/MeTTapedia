import MettapediaFourColor.DiamondFamilyReducibility

/-!
# Classical residual certificates outside R019

Configurations one through four retain the existing shared diamond and
boundary-split proofs. R019 is omitted. Every other classical certificate
is retained, independently of the new wheel reduction. The first original
forty-entry block cannot be reused because it contains R019.

The reference reducibility mathematics is due to Robertson, Sanders,
Seymour and Thomas, Gonthier and Werner, and Chris Emery's Lean port.
-/

namespace FourColor.WheelCatalogueResidual

theorem length : theConfigs.length = 633 := by decide +kernel

/-- The first eighteen entries use four shared repairs and fourteen
original certificates. -/
theorem before : ReducibleInRange 0 18 theConfigs :=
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
            (cat_reducible_range
              Bulk.Cfg007.reducible
              Bulk.Cfg008.reducible))))
      (cat_reducible_range
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg009.reducible
            Bulk.Cfg010.reducible)
          (cat_reducible_range
            Bulk.Cfg011.reducible
            Bulk.Cfg012.reducible))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg013.reducible
            Bulk.Cfg014.reducible)
          (cat_reducible_range
            Bulk.Cfg015.reducible
            (cat_reducible_range
              Bulk.Cfg016.reducible
              Bulk.Cfg017.reducible)))))

/-- All entries after R019 retain their existing certificates. -/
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
              reducible_block_1))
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

end FourColor.WheelCatalogueResidual
