import MettapediaFourColor.FanCatalogueResidual

/-!
# Residual original repairs outside the shared bounded fan degree step

The existing safe intervals are reused. Only the three intervals containing
R324, R567 and R622 are split, preserving every other retained original
repair and the existing diamond replacements. Those three configurations
are consumed separately with their shared inherited contractions.
-/

namespace FourColor.FanDegreeCatalogueResidual

set_option maxRecDepth 32768

theorem part_273_323 : ReducibleInRange 273 323 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg273.reducible
          (cat_reducible_range
            Bulk.Cfg274.reducible
            Bulk.Cfg275.reducible))
        (cat_reducible_range
          Bulk.Cfg276.reducible
          (cat_reducible_range
            Bulk.Cfg277.reducible
            Bulk.Cfg278.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg279.reducible
          (cat_reducible_range
            Bulk.Hyb280.reducible
            Bulk.Cfg281.reducible))
        (cat_reducible_range
          Bulk.Hyb282.reducible
          (cat_reducible_range
            Bulk.Cfg283.reducible
            Bulk.Cfg284.reducible))))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Hyb285.reducible
          (cat_reducible_range
            Bulk.Cfg286.reducible
            Bulk.Cfg287.reducible))
        (cat_reducible_range
          Bulk.Cfg288.reducible
          (cat_reducible_range
            Bulk.Hyb289.reducible
            Bulk.Hyb290.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg291.reducible
          (cat_reducible_range
            Bulk.Hyb292.reducible
            Bulk.Cfg293.reducible))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg294.reducible
            Bulk.Hyb295.reducible)
          (cat_reducible_range
            Bulk.Cfg296.reducible
            Bulk.Cfg297.reducible)))))
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg298.reducible
          (cat_reducible_range
            Bulk.Cfg299.reducible
            Bulk.Hyb300.reducible))
        (cat_reducible_range
          Bulk.Cfg301.reducible
          (cat_reducible_range
            Bulk.Cfg302.reducible
            Bulk.Hyb303.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg304.reducible
          (cat_reducible_range
            Bulk.Cfg305.reducible
            Bulk.Cfg306.reducible))
        (cat_reducible_range
          Bulk.Cfg307.reducible
          (cat_reducible_range
            Bulk.Hyb308.reducible
            Bulk.Cfg309.reducible))))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Hyb310.reducible
          (cat_reducible_range
            Bulk.Hyb311.reducible
            Bulk.Cfg312.reducible))
        (cat_reducible_range
          Bulk.Cfg313.reducible
          (cat_reducible_range
            Bulk.Cfg314.reducible
            Bulk.Cfg315.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg316.reducible
          (cat_reducible_range
            Bulk.Hyb317.reducible
            Bulk.Cfg318.reducible))
        (cat_reducible_range
          (cat_reducible_range
            Bulk.Cfg319.reducible
            Bulk.Cfg320.reducible)
          (cat_reducible_range
            Bulk.Cfg321.reducible
            Bulk.Cfg322.reducible))))))

theorem part_324_328 : ReducibleInRange 324 328 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    Bulk.Cfg324.reducible
    Bulk.Cfg325.reducible)
  (cat_reducible_range
    Bulk.Cfg326.reducible
    Bulk.Cfg327.reducible))

theorem part_556_566 : ReducibleInRange 556 566 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Cfg556.reducible
      Bulk.Cfg557.reducible)
    (cat_reducible_range
      Bulk.Hyb558.reducible
      (cat_reducible_range
        Bulk.Cfg559.reducible
        Bulk.Cfg560.reducible)))
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Hyb561.reducible
      Bulk.Hyb562.reducible)
    (cat_reducible_range
      Bulk.Cfg563.reducible
      (cat_reducible_range
        Bulk.Cfg564.reducible
        Bulk.Cfg565.reducible))))

theorem part_567_571 : ReducibleInRange 567 571 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    Bulk.Cfg567.reducible
    Bulk.Cfg568.reducible)
  (cat_reducible_range
    Bulk.Cfg569.reducible
    Bulk.Cfg570.reducible))

theorem part_599_621 : ReducibleInRange 599 621 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg599.reducible
        Bulk.Cfg600.reducible)
      (cat_reducible_range
        Bulk.Cfg601.reducible
        (cat_reducible_range
          Bulk.Hyb602.reducible
          Bulk.Cfg603.reducible)))
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg604.reducible
        (cat_reducible_range
          Bulk.Cfg605.reducible
          Bulk.Cfg606.reducible))
      (cat_reducible_range
        Bulk.Cfg607.reducible
        (cat_reducible_range
          Bulk.Cfg608.reducible
          Bulk.Cfg609.reducible))))
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg610.reducible
        Bulk.Cfg611.reducible)
      (cat_reducible_range
        Bulk.Hyb612.reducible
        (cat_reducible_range
          Bulk.Cfg613.reducible
          Bulk.Cfg614.reducible)))
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg615.reducible
        (cat_reducible_range
          Bulk.Cfg616.reducible
          Bulk.Hyb617.reducible))
      (cat_reducible_range
        Bulk.Cfg618.reducible
        (cat_reducible_range
          Bulk.Hyb619.reducible
          Bulk.Hyb620.reducible)))))

theorem part_622_633 : ReducibleInRange 622 633 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Cfg622.reducible
      Bulk.Cfg623.reducible)
    (cat_reducible_range
      Bulk.Cfg624.reducible
      (cat_reducible_range
        Bulk.Hyb625.reducible
        Bulk.Cfg626.reducible)))
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Cfg627.reducible
      (cat_reducible_range
        Bulk.Cfg628.reducible
        Bulk.Hyb629.reducible))
    (cat_reducible_range
      Bulk.Cfg630.reducible
      (cat_reducible_range
        Bulk.Cfg631.reducible
        Bulk.Cfg632.reducible))))

def intervals : List (ℕ × ℕ) :=
  [(0,16), (19,21), (22,23), (24,48), (54,55), (58,60), (61,80), (81,83),
   (84,85), (86,100), (101,102), (103,112), (113,117), (122,123), (126,146), (149,150),
   (151,152), (158,177), (178,181), (182,190), (192,209), (211,242), (245,246), (248,251),
   (252,271), (273,323), (324,328), (329,334), (338,341), (342,343), (344,360), (363,365),
   (366,369), (370,376), (377,401), (403,404), (405,412), (416,417), (418,419), (422,423),
   (425,429), (432,433), (435,471), (472,479), (480,525), (526,555), (556,566), (567,571),
   (572,576), (578,581), (582,588), (589,597), (599,621), (622,633)]


def excluded : List ℕ :=
  18 :: 23 :: (SkeletonCatalogueResidual.alternateSlots ++ [323,566,621])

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
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact SkeletonCatalogueResidual.before
  · exact SkeletonCatalogueResidual.retained_19_21
  · exact FanCatalogueResidual.retained_22_23
  · exact FanCatalogueResidual.retained_24_48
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
  · exact part_273_323
  · exact part_324_328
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
  · exact part_556_566
  · exact part_567_571
  · exact SkeletonCatalogueResidual.retained_572_576
  · exact SkeletonCatalogueResidual.retained_578_581
  · exact SkeletonCatalogueResidual.retained_582_588
  · exact SkeletonCatalogueResidual.retained_589_597
  · exact part_599_621
  · exact part_622_633


theorem reducible (i : ℕ) (bound : i < 633)
    (wheel : i ≠ 18) (fan : i ≠ 23)
    (alternate : i ∉ SkeletonCatalogueResidual.alternateSlots)
    (degree : i ≠ 323 ∧ i ≠ 566 ∧ i ≠ 621) :
    CfReducible (getElem! theConfigs i) := by
  have absent : i ∉ excluded := by
    simp [excluded,wheel,fan,alternate,degree.1,degree.2.1,degree.2.2]
  have hit := (covered ⟨i,bound⟩).resolve_left absent
  obtain ⟨p,member,inside⟩ := List.any_eq_true.mp hit
  have limits := of_decide_eq_true inside
  exact interval_repair p member i limits.1 limits.2

end FourColor.FanDegreeCatalogueResidual
