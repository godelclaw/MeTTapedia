import MettapediaFourColor.SkeletonCatalogueResidual

/-!
# Residual certificates outside the wheel and degree-seven fan

All earlier skeleton repairs remain. R024 is omitted because the native
fan exclusion consumes its occurrence. Only the original interval that
contained R024 is split; the other retained intervals are reused exactly.
The reference mathematics is due to Robertson, Sanders, Seymour and
Thomas, Gonthier and Werner, and Chris Emery's Lean port.
-/

namespace FourColor.FanCatalogueResidual

theorem retained_22_23 : ReducibleInRange 22 23 theConfigs := Bulk.Cfg022.reducible

theorem retained_24_48 : ReducibleInRange 24 48 theConfigs :=
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg024.reducible
          (cat_reducible_range
            Bulk.Cfg025.reducible
            Bulk.Cfg026.reducible))
        (cat_reducible_range
          Bulk.Cfg027.reducible
          (cat_reducible_range
            Bulk.Cfg028.reducible
            Bulk.Cfg029.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg030.reducible
          (cat_reducible_range
            Bulk.Cfg031.reducible
            Bulk.Cfg032.reducible))
        (cat_reducible_range
          Bulk.Hyb033.reducible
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

theorem reducible (i : ℕ) (bound : i < 633)
    (wheel : i ≠ 18) (fan : i ≠ 23)
    (alternate : i ∉ SkeletonCatalogueResidual.alternateSlots) :
    CfReducible (getElem! theConfigs i) := by
  have lower0 : 0 ≤ i := Nat.zero_le _
  by_cases h0 : i < 16
  · exact SkeletonCatalogueResidual.before i lower0 h0
  have lower1 : 16 ≤ i := Nat.le_of_not_gt h0
  clear lower0 h0
  by_cases h1 : i < 21
  ·
    have skip16 : i ≠ 16 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        16 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip17 : i ≠ 17 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        17 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 19 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_19_21 i start h1
  have lower2 : 21 ≤ i := Nat.le_of_not_gt h1
  clear lower1 h1
  by_cases h2 : i < 23
  ·
    have skip21 : i ≠ 21 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        21 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 22 ≤ i := by omega
    exact retained_22_23 i start h2
  have lower3 : 23 ≤ i := Nat.le_of_not_gt h2
  clear lower2 h2
  by_cases h3 : i < 48
  ·
    have start : 24 ≤ i := by omega
    exact retained_24_48 i start h3
  have lower4 : 48 ≤ i := Nat.le_of_not_gt h3
  clear lower3 h3
  by_cases h4 : i < 55
  ·
    have skip48 : i ≠ 48 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        48 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip49 : i ≠ 49 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        49 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip50 : i ≠ 50 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        50 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip51 : i ≠ 51 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        51 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip52 : i ≠ 52 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        52 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip53 : i ≠ 53 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        53 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 54 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_54_55 i start h4
  have lower5 : 55 ≤ i := Nat.le_of_not_gt h4
  clear lower4 h4
  by_cases h5 : i < 60
  ·
    have skip55 : i ≠ 55 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        55 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip56 : i ≠ 56 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        56 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip57 : i ≠ 57 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        57 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 58 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_58_60 i start h5
  have lower6 : 60 ≤ i := Nat.le_of_not_gt h5
  clear lower5 h5
  by_cases h6 : i < 80
  ·
    have skip60 : i ≠ 60 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        60 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 61 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_61_80 i start h6
  have lower7 : 80 ≤ i := Nat.le_of_not_gt h6
  clear lower6 h6
  by_cases h7 : i < 83
  ·
    have skip80 : i ≠ 80 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        80 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 81 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_81_83 i start h7
  have lower8 : 83 ≤ i := Nat.le_of_not_gt h7
  clear lower7 h7
  by_cases h8 : i < 85
  ·
    have skip83 : i ≠ 83 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        83 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 84 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_84_85 i start h8
  have lower9 : 85 ≤ i := Nat.le_of_not_gt h8
  clear lower8 h8
  by_cases h9 : i < 100
  ·
    have skip85 : i ≠ 85 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        85 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 86 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_86_100 i start h9
  have lower10 : 100 ≤ i := Nat.le_of_not_gt h9
  clear lower9 h9
  by_cases h10 : i < 102
  ·
    have skip100 : i ≠ 100 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        100 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 101 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_101_102 i start h10
  have lower11 : 102 ≤ i := Nat.le_of_not_gt h10
  clear lower10 h10
  by_cases h11 : i < 112
  ·
    have skip102 : i ≠ 102 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        102 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 103 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_103_112 i start h11
  have lower12 : 112 ≤ i := Nat.le_of_not_gt h11
  clear lower11 h11
  by_cases h12 : i < 117
  ·
    have skip112 : i ≠ 112 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        112 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 113 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_113_117 i start h12
  have lower13 : 117 ≤ i := Nat.le_of_not_gt h12
  clear lower12 h12
  by_cases h13 : i < 123
  ·
    have skip117 : i ≠ 117 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        117 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip118 : i ≠ 118 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        118 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip119 : i ≠ 119 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        119 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip120 : i ≠ 120 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        120 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip121 : i ≠ 121 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        121 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 122 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_122_123 i start h13
  have lower14 : 123 ≤ i := Nat.le_of_not_gt h13
  clear lower13 h13
  by_cases h14 : i < 146
  ·
    have skip123 : i ≠ 123 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        123 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip124 : i ≠ 124 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        124 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip125 : i ≠ 125 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        125 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 126 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_126_146 i start h14
  have lower15 : 146 ≤ i := Nat.le_of_not_gt h14
  clear lower14 h14
  by_cases h15 : i < 150
  ·
    have skip146 : i ≠ 146 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        146 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip147 : i ≠ 147 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        147 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip148 : i ≠ 148 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        148 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 149 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_149_150 i start h15
  have lower16 : 150 ≤ i := Nat.le_of_not_gt h15
  clear lower15 h15
  by_cases h16 : i < 152
  ·
    have skip150 : i ≠ 150 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        150 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 151 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_151_152 i start h16
  have lower17 : 152 ≤ i := Nat.le_of_not_gt h16
  clear lower16 h16
  by_cases h17 : i < 177
  ·
    have skip152 : i ≠ 152 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        152 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip153 : i ≠ 153 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        153 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip154 : i ≠ 154 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        154 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip155 : i ≠ 155 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        155 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip156 : i ≠ 156 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        156 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip157 : i ≠ 157 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        157 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 158 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_158_177 i start h17
  have lower18 : 177 ≤ i := Nat.le_of_not_gt h17
  clear lower17 h17
  by_cases h18 : i < 181
  ·
    have skip177 : i ≠ 177 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        177 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 178 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_178_181 i start h18
  have lower19 : 181 ≤ i := Nat.le_of_not_gt h18
  clear lower18 h18
  by_cases h19 : i < 190
  ·
    have skip181 : i ≠ 181 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        181 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 182 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_182_190 i start h19
  have lower20 : 190 ≤ i := Nat.le_of_not_gt h19
  clear lower19 h19
  by_cases h20 : i < 209
  ·
    have skip190 : i ≠ 190 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        190 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip191 : i ≠ 191 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        191 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 192 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_192_209 i start h20
  have lower21 : 209 ≤ i := Nat.le_of_not_gt h20
  clear lower20 h20
  by_cases h21 : i < 242
  ·
    have skip209 : i ≠ 209 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        209 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip210 : i ≠ 210 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        210 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 211 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_211_242 i start h21
  have lower22 : 242 ≤ i := Nat.le_of_not_gt h21
  clear lower21 h21
  by_cases h22 : i < 246
  ·
    have skip242 : i ≠ 242 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        242 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip243 : i ≠ 243 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        243 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip244 : i ≠ 244 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        244 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 245 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_245_246 i start h22
  have lower23 : 246 ≤ i := Nat.le_of_not_gt h22
  clear lower22 h22
  by_cases h23 : i < 251
  ·
    have skip246 : i ≠ 246 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        246 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip247 : i ≠ 247 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        247 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 248 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_248_251 i start h23
  have lower24 : 251 ≤ i := Nat.le_of_not_gt h23
  clear lower23 h23
  by_cases h24 : i < 271
  ·
    have skip251 : i ≠ 251 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        251 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 252 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_252_271 i start h24
  have lower25 : 271 ≤ i := Nat.le_of_not_gt h24
  clear lower24 h24
  by_cases h25 : i < 328
  ·
    have skip271 : i ≠ 271 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        271 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip272 : i ≠ 272 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        272 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 273 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_273_328 i start h25
  have lower26 : 328 ≤ i := Nat.le_of_not_gt h25
  clear lower25 h25
  by_cases h26 : i < 334
  ·
    have skip328 : i ≠ 328 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        328 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 329 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_329_334 i start h26
  have lower27 : 334 ≤ i := Nat.le_of_not_gt h26
  clear lower26 h26
  by_cases h27 : i < 341
  ·
    have skip334 : i ≠ 334 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        334 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip335 : i ≠ 335 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        335 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip336 : i ≠ 336 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        336 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip337 : i ≠ 337 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        337 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 338 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_338_341 i start h27
  have lower28 : 341 ≤ i := Nat.le_of_not_gt h27
  clear lower27 h27
  by_cases h28 : i < 343
  ·
    have skip341 : i ≠ 341 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        341 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 342 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_342_343 i start h28
  have lower29 : 343 ≤ i := Nat.le_of_not_gt h28
  clear lower28 h28
  by_cases h29 : i < 360
  ·
    have skip343 : i ≠ 343 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        343 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 344 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_344_360 i start h29
  have lower30 : 360 ≤ i := Nat.le_of_not_gt h29
  clear lower29 h29
  by_cases h30 : i < 365
  ·
    have skip360 : i ≠ 360 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        360 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip361 : i ≠ 361 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        361 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip362 : i ≠ 362 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        362 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 363 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_363_365 i start h30
  have lower31 : 365 ≤ i := Nat.le_of_not_gt h30
  clear lower30 h30
  by_cases h31 : i < 369
  ·
    have skip365 : i ≠ 365 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        365 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 366 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_366_369 i start h31
  have lower32 : 369 ≤ i := Nat.le_of_not_gt h31
  clear lower31 h31
  by_cases h32 : i < 376
  ·
    have skip369 : i ≠ 369 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        369 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 370 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_370_376 i start h32
  have lower33 : 376 ≤ i := Nat.le_of_not_gt h32
  clear lower32 h32
  by_cases h33 : i < 401
  ·
    have skip376 : i ≠ 376 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        376 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 377 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_377_401 i start h33
  have lower34 : 401 ≤ i := Nat.le_of_not_gt h33
  clear lower33 h33
  by_cases h34 : i < 404
  ·
    have skip401 : i ≠ 401 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        401 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip402 : i ≠ 402 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        402 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 403 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_403_404 i start h34
  have lower35 : 404 ≤ i := Nat.le_of_not_gt h34
  clear lower34 h34
  by_cases h35 : i < 412
  ·
    have skip404 : i ≠ 404 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        404 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 405 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_405_412 i start h35
  have lower36 : 412 ≤ i := Nat.le_of_not_gt h35
  clear lower35 h35
  by_cases h36 : i < 417
  ·
    have skip412 : i ≠ 412 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        412 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip413 : i ≠ 413 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        413 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip414 : i ≠ 414 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        414 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip415 : i ≠ 415 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        415 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 416 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_416_417 i start h36
  have lower37 : 417 ≤ i := Nat.le_of_not_gt h36
  clear lower36 h36
  by_cases h37 : i < 419
  ·
    have skip417 : i ≠ 417 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        417 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 418 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_418_419 i start h37
  have lower38 : 419 ≤ i := Nat.le_of_not_gt h37
  clear lower37 h37
  by_cases h38 : i < 423
  ·
    have skip419 : i ≠ 419 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        419 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip420 : i ≠ 420 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        420 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip421 : i ≠ 421 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        421 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 422 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_422_423 i start h38
  have lower39 : 423 ≤ i := Nat.le_of_not_gt h38
  clear lower38 h38
  by_cases h39 : i < 429
  ·
    have skip423 : i ≠ 423 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        423 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip424 : i ≠ 424 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        424 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 425 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_425_429 i start h39
  have lower40 : 429 ≤ i := Nat.le_of_not_gt h39
  clear lower39 h39
  by_cases h40 : i < 433
  ·
    have skip429 : i ≠ 429 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        429 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip430 : i ≠ 430 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        430 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip431 : i ≠ 431 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        431 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 432 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_432_433 i start h40
  have lower41 : 433 ≤ i := Nat.le_of_not_gt h40
  clear lower40 h40
  by_cases h41 : i < 471
  ·
    have skip433 : i ≠ 433 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        433 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip434 : i ≠ 434 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        434 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 435 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_435_471 i start h41
  have lower42 : 471 ≤ i := Nat.le_of_not_gt h41
  clear lower41 h41
  by_cases h42 : i < 479
  ·
    have skip471 : i ≠ 471 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        471 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 472 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_472_479 i start h42
  have lower43 : 479 ≤ i := Nat.le_of_not_gt h42
  clear lower42 h42
  by_cases h43 : i < 525
  ·
    have skip479 : i ≠ 479 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        479 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 480 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_480_525 i start h43
  have lower44 : 525 ≤ i := Nat.le_of_not_gt h43
  clear lower43 h43
  by_cases h44 : i < 555
  ·
    have skip525 : i ≠ 525 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        525 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 526 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_526_555 i start h44
  have lower45 : 555 ≤ i := Nat.le_of_not_gt h44
  clear lower44 h44
  by_cases h45 : i < 571
  ·
    have skip555 : i ≠ 555 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        555 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 556 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_556_571 i start h45
  have lower46 : 571 ≤ i := Nat.le_of_not_gt h45
  clear lower45 h45
  by_cases h46 : i < 576
  ·
    have skip571 : i ≠ 571 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        571 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 572 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_572_576 i start h46
  have lower47 : 576 ≤ i := Nat.le_of_not_gt h46
  clear lower46 h46
  by_cases h47 : i < 581
  ·
    have skip576 : i ≠ 576 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        576 ∈ SkeletonCatalogueResidual.alternateSlots))
    have skip577 : i ≠ 577 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        577 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 578 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_578_581 i start h47
  have lower48 : 581 ≤ i := Nat.le_of_not_gt h47
  clear lower47 h47
  by_cases h48 : i < 588
  ·
    have skip581 : i ≠ 581 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        581 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 582 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_582_588 i start h48
  have lower49 : 588 ≤ i := Nat.le_of_not_gt h48
  clear lower48 h48
  by_cases h49 : i < 597
  ·
    have skip588 : i ≠ 588 := by
      intro same
      exact alternate (same.symm ▸ (by decide +kernel :
        588 ∈ SkeletonCatalogueResidual.alternateSlots))
    have start : 589 ≤ i := by omega
    exact SkeletonCatalogueResidual.retained_589_597 i start h49
  have lower50 : 597 ≤ i := Nat.le_of_not_gt h49
  clear lower49 h49
  have skip597 : i ≠ 597 := by
    intro same
    exact alternate (same.symm ▸ (by decide +kernel :
      597 ∈ SkeletonCatalogueResidual.alternateSlots))
  have skip598 : i ≠ 598 := by
    intro same
    exact alternate (same.symm ▸ (by decide +kernel :
      598 ∈ SkeletonCatalogueResidual.alternateSlots))
  have start : 599 ≤ i := by omega
  exact SkeletonCatalogueResidual.retained_599_633 i start bound

end FourColor.FanCatalogueResidual
