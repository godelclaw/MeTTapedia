import MettapediaFourColor.FanDegreeCatalogueResidual

/-!
# Residual repairs after further boundary-triangle extensions

Only intervals containing R011, R027, R327, R570 and R623 are split.
All earlier native and shared repairs remain; no removed certificate is
hidden inside a reused interval.
-/

namespace FourColor.BoundaryTriangleExtensionResidual
set_option maxRecDepth 32768

theorem part_0_10 : ReducibleInRange 0 10 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    (cat_reducible_range
      DiamondFamilyReducibility.configuration1
      DiamondFamilyReducibility.configuration2)
    (cat_reducible_range
      DiamondFamilyReducibility.configuration3
      (cat_reducible_range
        DiamondFamilyReducibility.configuration4
        Bulk.Cfg004.reducible)))
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Cfg005.reducible
      Bulk.Cfg006.reducible)
    (cat_reducible_range
      Bulk.Cfg007.reducible
      (cat_reducible_range
        Bulk.Cfg008.reducible
        Bulk.Cfg009.reducible))))

theorem part_11_16 : ReducibleInRange 11 16 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    Bulk.Cfg011.reducible
    Bulk.Cfg012.reducible)
  (cat_reducible_range
    Bulk.Cfg013.reducible
    (cat_reducible_range
      Bulk.Cfg014.reducible
      Bulk.Cfg015.reducible)))

theorem part_24_26 : ReducibleInRange 24 26 theConfigs :=
  (cat_reducible_range
  Bulk.Cfg024.reducible
  Bulk.Cfg025.reducible)

theorem part_27_48 : ReducibleInRange 27 48 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg027.reducible
        Bulk.Cfg028.reducible)
      (cat_reducible_range
        Bulk.Cfg029.reducible
        (cat_reducible_range
          Bulk.Cfg030.reducible
          Bulk.Cfg031.reducible)))
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg032.reducible
        Bulk.Hyb033.reducible)
      (cat_reducible_range
        Bulk.Cfg034.reducible
        (cat_reducible_range
          Bulk.Cfg035.reducible
          Bulk.Cfg036.reducible))))
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg037.reducible
        Bulk.Cfg038.reducible)
      (cat_reducible_range
        Bulk.Cfg039.reducible
        (cat_reducible_range
          Bulk.Cfg040.reducible
          Bulk.Cfg041.reducible)))
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg042.reducible
        (cat_reducible_range
          Bulk.Cfg043.reducible
          Bulk.Cfg044.reducible))
      (cat_reducible_range
        Bulk.Cfg045.reducible
        (cat_reducible_range
          Bulk.Cfg046.reducible
          Bulk.Cfg047.reducible)))))

theorem part_324_326 : ReducibleInRange 324 326 theConfigs :=
  (cat_reducible_range
  Bulk.Cfg324.reducible
  Bulk.Cfg325.reducible)

theorem part_327_328 : ReducibleInRange 327 328 theConfigs :=
  Bulk.Cfg327.reducible

theorem part_567_569 : ReducibleInRange 567 569 theConfigs :=
  (cat_reducible_range
  Bulk.Cfg567.reducible
  Bulk.Cfg568.reducible)

theorem part_570_571 : ReducibleInRange 570 571 theConfigs :=
  Bulk.Cfg570.reducible

theorem part_623_633 : ReducibleInRange 623 633 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Cfg623.reducible
      Bulk.Cfg624.reducible)
    (cat_reducible_range
      Bulk.Hyb625.reducible
      (cat_reducible_range
        Bulk.Cfg626.reducible
        Bulk.Cfg627.reducible)))
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Cfg628.reducible
      Bulk.Hyb629.reducible)
    (cat_reducible_range
      Bulk.Cfg630.reducible
      (cat_reducible_range
        Bulk.Cfg631.reducible
        Bulk.Cfg632.reducible))))

def intervals : List (ℕ × ℕ) := [
   (0,10), (11,16), (19,21), (22,23), (24,26), (27,48), (54,55),
   (58,60), (61,80), (81,83), (84,85), (86,100), (101,102), (103,112),
   (113,117), (122,123), (126,146), (149,150), (151,152), (158,177), (178,181),
   (182,190), (192,209), (211,242), (245,246), (248,251), (252,271), (273,323),
   (324,326), (327,328), (329,334), (338,341), (342,343), (344,360), (363,365),
   (366,369), (370,376), (377,401), (403,404), (405,412), (416,417), (418,419),
   (422,423), (425,429), (432,433), (435,471), (472,479), (480,525), (526,555),
   (556,566), (567,569), (570,571), (572,576), (578,581), (582,588), (589,597),
   (599,621), (623,633)]
def excluded : List ℕ := FanDegreeCatalogueResidual.excluded ++ [10,26,326,569,622]

private theorem covered : ∀ i : Fin 633,
    i.val ∈ excluded ∨
      intervals.any (fun p => decide (p.1 ≤ i.val ∧ i.val < p.2)) = true := by
  decide +kernel

private theorem interval_repair (p : ℕ × ℕ) (member : p ∈ intervals) :
    ReducibleInRange p.1 p.2 theConfigs := by
  simp only [intervals, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact part_0_10
  · exact part_11_16
  · exact SkeletonCatalogueResidual.retained_19_21
  · exact FanCatalogueResidual.retained_22_23
  · exact part_24_26
  · exact part_27_48
  · exact SkeletonCatalogueResidual.retained_54_55
  · exact SkeletonCatalogueResidual.retained_58_60
  · exact SkeletonCatalogueResidual.retained_61_80
  · exact SkeletonCatalogueResidual.retained_81_83
  · exact SkeletonCatalogueResidual.retained_84_85
  · exact SkeletonCatalogueResidual.retained_86_100
  · exact SkeletonCatalogueResidual.retained_101_102
  · exact SkeletonCatalogueResidual.retained_103_112
  · exact SkeletonCatalogueResidual.retained_113_117
  · exact SkeletonCatalogueResidual.retained_122_123
  · exact SkeletonCatalogueResidual.retained_126_146
  · exact SkeletonCatalogueResidual.retained_149_150
  · exact SkeletonCatalogueResidual.retained_151_152
  · exact SkeletonCatalogueResidual.retained_158_177
  · exact SkeletonCatalogueResidual.retained_178_181
  · exact SkeletonCatalogueResidual.retained_182_190
  · exact SkeletonCatalogueResidual.retained_192_209
  · exact SkeletonCatalogueResidual.retained_211_242
  · exact SkeletonCatalogueResidual.configuration246
  · exact SkeletonCatalogueResidual.retained_248_251
  · exact SkeletonCatalogueResidual.retained_252_271
  · exact FanDegreeCatalogueResidual.part_273_323
  · exact part_324_326
  · exact part_327_328
  · exact SkeletonCatalogueResidual.retained_329_334
  · exact SkeletonCatalogueResidual.retained_338_341
  · exact SkeletonCatalogueResidual.retained_342_343
  · exact SkeletonCatalogueResidual.retained_344_360
  · exact SkeletonCatalogueResidual.retained_363_365
  · exact SkeletonCatalogueResidual.retained_366_369
  · exact SkeletonCatalogueResidual.retained_370_376
  · exact SkeletonCatalogueResidual.retained_377_401
  · exact SkeletonCatalogueResidual.retained_403_404
  · exact SkeletonCatalogueResidual.retained_405_412
  · exact SkeletonCatalogueResidual.retained_416_417
  · exact SkeletonCatalogueResidual.retained_418_419
  · exact SkeletonCatalogueResidual.retained_422_423
  · exact SkeletonCatalogueResidual.retained_425_429
  · exact SkeletonCatalogueResidual.retained_432_433
  · exact SkeletonCatalogueResidual.retained_435_471
  · exact SkeletonCatalogueResidual.retained_472_479
  · exact SkeletonCatalogueResidual.retained_480_525
  · exact SkeletonCatalogueResidual.retained_526_555
  · exact FanDegreeCatalogueResidual.part_556_566
  · exact part_567_569
  · exact part_570_571
  · exact SkeletonCatalogueResidual.retained_572_576
  · exact SkeletonCatalogueResidual.retained_578_581
  · exact SkeletonCatalogueResidual.retained_582_588
  · exact SkeletonCatalogueResidual.retained_589_597
  · exact FanDegreeCatalogueResidual.part_599_621
  · exact part_623_633

theorem reducible (i : ℕ) (bound : i < 633)
    (wheel : i ≠ 18) (fan : i ≠ 23)
    (alternate : i ∉ SkeletonCatalogueResidual.alternateSlots)
    (degree : i ≠ 323 ∧ i ≠ 566 ∧ i ≠ 621)
    (extension : i ≠ 10 ∧ i ≠ 26 ∧ i ≠ 326 ∧ i ≠ 569 ∧ i ≠ 622) :
    CfReducible (getElem! theConfigs i) := by
  have absent : i ∉ excluded := by
    simp [excluded,FanDegreeCatalogueResidual.excluded,wheel,fan,alternate,
      degree.1,degree.2.1,degree.2.2,extension.1,extension.2.1,
      extension.2.2.1,extension.2.2.2.1,extension.2.2.2.2]
  have hit := (covered ⟨i,bound⟩).resolve_left absent
  obtain ⟨p,member,inside⟩ := List.any_eq_true.mp hit
  have limits := of_decide_eq_true inside
  exact interval_repair p member i limits.1 limits.2

end FourColor.BoundaryTriangleExtensionResidual
