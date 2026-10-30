import MettapediaFourColor.BoundaryTriangleExtensionResidual

/-!
# Residual certificates after compatible boundary-triangle chains

The coverage catalogue is unchanged. Intervals are split at the 51 new
repairs so no replaced certificate is retained inside a range proof.
-/

namespace FourColor.TriangleChainResidual
set_option maxRecDepth 32768

theorem part_20_21 : ReducibleInRange 20 21 theConfigs :=
  Bulk.Cfg020.reducible

theorem part_27_28 : ReducibleInRange 27 28 theConfigs :=
  Bulk.Cfg027.reducible

theorem part_30_32 : ReducibleInRange 30 32 theConfigs :=
  (cat_reducible_range
  Bulk.Cfg030.reducible
  Bulk.Cfg031.reducible)

theorem part_33_35 : ReducibleInRange 33 35 theConfigs :=
  (cat_reducible_range
  Bulk.Hyb033.reducible
  Bulk.Cfg034.reducible)

theorem part_37_40 : ReducibleInRange 37 40 theConfigs :=
  (cat_reducible_range
  Bulk.Cfg037.reducible
  (cat_reducible_range
    Bulk.Cfg038.reducible
    Bulk.Cfg039.reducible))

theorem part_41_42 : ReducibleInRange 41 42 theConfigs :=
  Bulk.Cfg041.reducible

theorem part_43_47 : ReducibleInRange 43 47 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    Bulk.Cfg043.reducible
    Bulk.Cfg044.reducible)
  (cat_reducible_range
    Bulk.Cfg045.reducible
    Bulk.Cfg046.reducible))

theorem part_86_96 : ReducibleInRange 86 96 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Cfg086.reducible
      Bulk.Cfg087.reducible)
    (cat_reducible_range
      Bulk.Cfg088.reducible
      (cat_reducible_range
        Bulk.Cfg089.reducible
        Bulk.Cfg090.reducible)))
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Cfg091.reducible
      Bulk.Cfg092.reducible)
    (cat_reducible_range
      Bulk.Cfg093.reducible
      (cat_reducible_range
        Bulk.Hyb094.reducible
        Bulk.Cfg095.reducible))))

theorem part_98_100 : ReducibleInRange 98 100 theConfigs :=
  (cat_reducible_range
  Bulk.Cfg098.reducible
  Bulk.Cfg099.reducible)

theorem part_115_116 : ReducibleInRange 115 116 theConfigs :=
  Bulk.Cfg115.reducible

theorem part_126_127 : ReducibleInRange 126 127 theConfigs :=
  Bulk.Cfg126.reducible

theorem part_128_130 : ReducibleInRange 128 130 theConfigs :=
  (cat_reducible_range
  Bulk.Cfg128.reducible
  Bulk.Cfg129.reducible)

theorem part_132_146 : ReducibleInRange 132 146 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Cfg132.reducible
      (cat_reducible_range
        Bulk.Cfg133.reducible
        Bulk.Cfg134.reducible))
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg135.reducible
        Bulk.Cfg136.reducible)
      (cat_reducible_range
        Bulk.Cfg137.reducible
        Bulk.Hyb138.reducible)))
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Cfg139.reducible
      (cat_reducible_range
        Bulk.Hyb140.reducible
        Bulk.Hyb141.reducible))
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg142.reducible
        Bulk.Hyb143.reducible)
      (cat_reducible_range
        Bulk.Hyb144.reducible
        Bulk.Hyb145.reducible))))

theorem part_158_165 : ReducibleInRange 158 165 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    Bulk.Cfg158.reducible
    (cat_reducible_range
      Bulk.Cfg159.reducible
      Bulk.Cfg160.reducible))
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Cfg161.reducible
      Bulk.Cfg162.reducible)
    (cat_reducible_range
      Bulk.Cfg163.reducible
      Bulk.Cfg164.reducible)))

theorem part_166_173 : ReducibleInRange 166 173 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    Bulk.Cfg166.reducible
    (cat_reducible_range
      Bulk.Cfg167.reducible
      Bulk.Cfg168.reducible))
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Cfg169.reducible
      Bulk.Cfg170.reducible)
    (cat_reducible_range
      Bulk.Hyb171.reducible
      Bulk.Cfg172.reducible)))

theorem part_174_177 : ReducibleInRange 174 177 theConfigs :=
  (cat_reducible_range
  Bulk.Cfg174.reducible
  (cat_reducible_range
    Bulk.Cfg175.reducible
    Bulk.Cfg176.reducible))

theorem part_179_181 : ReducibleInRange 179 181 theConfigs :=
  (cat_reducible_range
  Bulk.Hyb179.reducible
  Bulk.Cfg180.reducible)

theorem part_192_205 : ReducibleInRange 192 205 theConfigs :=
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
        Bulk.Cfg200.reducible))
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg201.reducible
        Bulk.Hyb202.reducible)
      (cat_reducible_range
        Bulk.Hyb203.reducible
        Bulk.Cfg204.reducible))))

theorem part_206_209 : ReducibleInRange 206 209 theConfigs :=
  (cat_reducible_range
  Bulk.Cfg206.reducible
  (cat_reducible_range
    Bulk.Cfg207.reducible
    Bulk.Cfg208.reducible))

theorem part_211_241 : ReducibleInRange 211 241 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg211.reducible
        (cat_reducible_range
          Bulk.Cfg212.reducible
          Bulk.Cfg213.reducible))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg214.reducible
          Bulk.Cfg215.reducible)
        (cat_reducible_range
          Bulk.Cfg216.reducible
          Bulk.Cfg217.reducible)))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Hyb218.reducible
          Bulk.Cfg219.reducible)
        (cat_reducible_range
          Bulk.Cfg220.reducible
          Bulk.Cfg221.reducible))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg222.reducible
          Bulk.Cfg223.reducible)
        (cat_reducible_range
          Bulk.Cfg224.reducible
          Bulk.Cfg225.reducible))))
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg226.reducible
        (cat_reducible_range
          Bulk.Hyb227.reducible
          Bulk.Hyb228.reducible))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg229.reducible
          Bulk.Hyb230.reducible)
        (cat_reducible_range
          Bulk.Cfg231.reducible
          Bulk.Cfg232.reducible)))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg233.reducible
          Bulk.Hyb234.reducible)
        (cat_reducible_range
          Bulk.Cfg235.reducible
          Bulk.Cfg236.reducible))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg237.reducible
          Bulk.Cfg238.reducible)
        (cat_reducible_range
          Bulk.Cfg239.reducible
          Bulk.Cfg240.reducible)))))

theorem part_252_266 : ReducibleInRange 252 266 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Hyb252.reducible
      (cat_reducible_range
        Bulk.Cfg253.reducible
        Bulk.Hyb254.reducible))
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg255.reducible
        Bulk.Hyb256.reducible)
      (cat_reducible_range
        Bulk.Cfg257.reducible
        Bulk.Cfg258.reducible)))
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Hyb259.reducible
      (cat_reducible_range
        Bulk.Cfg260.reducible
        Bulk.Hyb261.reducible))
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg262.reducible
        Bulk.Cfg263.reducible)
      (cat_reducible_range
        Bulk.Cfg264.reducible
        Bulk.Cfg265.reducible))))

theorem part_269_271 : ReducibleInRange 269 271 theConfigs :=
  (cat_reducible_range
  Bulk.Cfg269.reducible
  Bulk.Cfg270.reducible)

theorem part_273_275 : ReducibleInRange 273 275 theConfigs :=
  (cat_reducible_range
  Bulk.Cfg273.reducible
  Bulk.Cfg274.reducible)

theorem part_276_323 : ReducibleInRange 276 323 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg276.reducible
          Bulk.Cfg277.reducible)
        (cat_reducible_range
          Bulk.Cfg278.reducible
          (cat_reducible_range
            Bulk.Cfg279.reducible
            Bulk.Hyb280.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg281.reducible
          (cat_reducible_range
            Bulk.Hyb282.reducible
            Bulk.Cfg283.reducible))
        (cat_reducible_range
          Bulk.Cfg284.reducible
          (cat_reducible_range
            Bulk.Hyb285.reducible
            Bulk.Cfg286.reducible))))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg287.reducible
          (cat_reducible_range
            Bulk.Cfg288.reducible
            Bulk.Hyb289.reducible))
        (cat_reducible_range
          Bulk.Hyb290.reducible
          (cat_reducible_range
            Bulk.Cfg291.reducible
            Bulk.Hyb292.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg293.reducible
          (cat_reducible_range
            Bulk.Cfg294.reducible
            Bulk.Hyb295.reducible))
        (cat_reducible_range
          Bulk.Cfg296.reducible
          (cat_reducible_range
            Bulk.Cfg297.reducible
            Bulk.Cfg298.reducible)))))
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg299.reducible
          (cat_reducible_range
            Bulk.Hyb300.reducible
            Bulk.Cfg301.reducible))
        (cat_reducible_range
          Bulk.Cfg302.reducible
          (cat_reducible_range
            Bulk.Hyb303.reducible
            Bulk.Cfg304.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg305.reducible
          (cat_reducible_range
            Bulk.Cfg306.reducible
            Bulk.Cfg307.reducible))
        (cat_reducible_range
          Bulk.Hyb308.reducible
          (cat_reducible_range
            Bulk.Cfg309.reducible
            Bulk.Hyb310.reducible))))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Hyb311.reducible
          (cat_reducible_range
            Bulk.Cfg312.reducible
            Bulk.Cfg313.reducible))
        (cat_reducible_range
          Bulk.Cfg314.reducible
          (cat_reducible_range
            Bulk.Cfg315.reducible
            Bulk.Cfg316.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Hyb317.reducible
          (cat_reducible_range
            Bulk.Cfg318.reducible
            Bulk.Cfg319.reducible))
        (cat_reducible_range
          Bulk.Cfg320.reducible
          (cat_reducible_range
            Bulk.Cfg321.reducible
            Bulk.Cfg322.reducible))))))

theorem part_324_325 : ReducibleInRange 324 325 theConfigs :=
  Bulk.Cfg324.reducible

theorem part_329_330 : ReducibleInRange 329 330 theConfigs :=
  Bulk.Cfg329.reducible

theorem part_333_334 : ReducibleInRange 333 334 theConfigs :=
  Bulk.Cfg333.reducible

theorem part_338_340 : ReducibleInRange 338 340 theConfigs :=
  (cat_reducible_range
  Bulk.Hyb338.reducible
  Bulk.Cfg339.reducible)

theorem part_344_350 : ReducibleInRange 344 350 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    Bulk.Cfg344.reducible
    (cat_reducible_range
      Bulk.Cfg345.reducible
      Bulk.Cfg346.reducible))
  (cat_reducible_range
    Bulk.Cfg347.reducible
    (cat_reducible_range
      Bulk.Cfg348.reducible
      Bulk.Cfg349.reducible)))

theorem part_353_360 : ReducibleInRange 353 360 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    Bulk.Hyb353.reducible
    (cat_reducible_range
      Bulk.Cfg354.reducible
      Bulk.Hyb355.reducible))
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Cfg356.reducible
      Bulk.Cfg357.reducible)
    (cat_reducible_range
      Bulk.Hyb358.reducible
      Bulk.Cfg359.reducible)))

theorem part_377_382 : ReducibleInRange 377 382 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    Bulk.Hyb377.reducible
    Bulk.Hyb378.reducible)
  (cat_reducible_range
    Bulk.Hyb379.reducible
    (cat_reducible_range
      Bulk.Hyb380.reducible
      Bulk.Hyb381.reducible)))

theorem part_383_384 : ReducibleInRange 383 384 theConfigs :=
  Bulk.Cfg383.reducible

theorem part_385_401 : ReducibleInRange 385 401 theConfigs :=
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
        Bulk.Cfg400.reducible))))

theorem part_407_408 : ReducibleInRange 407 408 theConfigs :=
  Bulk.Cfg407.reducible

theorem part_409_412 : ReducibleInRange 409 412 theConfigs :=
  (cat_reducible_range
  Bulk.Cfg409.reducible
  (cat_reducible_range
    Bulk.Hyb410.reducible
    Bulk.Hyb411.reducible))

theorem part_472_475 : ReducibleInRange 472 475 theConfigs :=
  (cat_reducible_range
  Bulk.Cfg472.reducible
  (cat_reducible_range
    Bulk.Hyb473.reducible
    Bulk.Cfg474.reducible))

theorem part_476_479 : ReducibleInRange 476 479 theConfigs :=
  (cat_reducible_range
  Bulk.Cfg476.reducible
  (cat_reducible_range
    Bulk.Cfg477.reducible
    Bulk.Cfg478.reducible))

theorem part_480_482 : ReducibleInRange 480 482 theConfigs :=
  (cat_reducible_range
  Bulk.Cfg480.reducible
  Bulk.Cfg481.reducible)

theorem part_483_524 : ReducibleInRange 483 524 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg483.reducible
          Bulk.Cfg484.reducible)
        (cat_reducible_range
          Bulk.Hyb485.reducible
          (cat_reducible_range
            Bulk.Cfg486.reducible
            Bulk.Cfg487.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg488.reducible
          Bulk.Hyb489.reducible)
        (cat_reducible_range
          Bulk.Cfg490.reducible
          (cat_reducible_range
            Bulk.Cfg491.reducible
            Bulk.Cfg492.reducible))))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg493.reducible
          Bulk.Cfg494.reducible)
        (cat_reducible_range
          Bulk.Cfg495.reducible
          (cat_reducible_range
            Bulk.Cfg496.reducible
            Bulk.Cfg497.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Hyb498.reducible
          Bulk.Cfg499.reducible)
        (cat_reducible_range
          Bulk.Cfg500.reducible
          (cat_reducible_range
            Bulk.Hyb501.reducible
            Bulk.Hyb502.reducible)))))
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg503.reducible
          Bulk.Hyb504.reducible)
        (cat_reducible_range
          Bulk.Cfg505.reducible
          (cat_reducible_range
            Bulk.Hyb506.reducible
            Bulk.Cfg507.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg508.reducible
          Bulk.Cfg509.reducible)
        (cat_reducible_range
          Bulk.Cfg510.reducible
          (cat_reducible_range
            Bulk.Cfg511.reducible
            Bulk.Cfg512.reducible))))
    (cat_reducible_range
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg513.reducible
          Bulk.Cfg514.reducible)
        (cat_reducible_range
          Bulk.Cfg515.reducible
          (cat_reducible_range
            Bulk.Cfg516.reducible
            Bulk.Cfg517.reducible)))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg518.reducible
          (cat_reducible_range
            Bulk.Cfg519.reducible
            Bulk.Cfg520.reducible))
        (cat_reducible_range
          Bulk.Hyb521.reducible
          (cat_reducible_range
            Bulk.Cfg522.reducible
            Bulk.Cfg523.reducible))))))

theorem part_526_528 : ReducibleInRange 526 528 theConfigs :=
  (cat_reducible_range
  Bulk.Cfg526.reducible
  Bulk.Cfg527.reducible)

theorem part_529_555 : ReducibleInRange 529 555 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg529.reducible
        (cat_reducible_range
          Bulk.Hyb530.reducible
          Bulk.Cfg531.reducible))
      (cat_reducible_range
        Bulk.Cfg532.reducible
        (cat_reducible_range
          Bulk.Cfg533.reducible
          Bulk.Hyb534.reducible)))
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg535.reducible
        (cat_reducible_range
          Bulk.Cfg536.reducible
          Bulk.Cfg537.reducible))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg538.reducible
          Bulk.Hyb539.reducible)
        (cat_reducible_range
          Bulk.Cfg540.reducible
          Bulk.Hyb541.reducible))))
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Hyb542.reducible
        (cat_reducible_range
          Bulk.Cfg543.reducible
          Bulk.Cfg544.reducible))
      (cat_reducible_range
        Bulk.Cfg545.reducible
        (cat_reducible_range
          Bulk.Cfg546.reducible
          Bulk.Cfg547.reducible)))
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg548.reducible
        (cat_reducible_range
          Bulk.Hyb549.reducible
          Bulk.Cfg550.reducible))
      (cat_reducible_range
        (cat_reducible_range
          Bulk.Cfg551.reducible
          Bulk.Cfg552.reducible)
        (cat_reducible_range
          Bulk.Cfg553.reducible
          Bulk.Cfg554.reducible)))))

theorem part_556_558 : ReducibleInRange 556 558 theConfigs :=
  (cat_reducible_range
  Bulk.Cfg556.reducible
  Bulk.Cfg557.reducible)

theorem part_559_566 : ReducibleInRange 559 566 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    Bulk.Cfg559.reducible
    (cat_reducible_range
      Bulk.Cfg560.reducible
      Bulk.Hyb561.reducible))
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Hyb562.reducible
      Bulk.Cfg563.reducible)
    (cat_reducible_range
      Bulk.Cfg564.reducible
      Bulk.Cfg565.reducible)))

theorem part_583_588 : ReducibleInRange 583 588 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    Bulk.Hyb583.reducible
    Bulk.Hyb584.reducible)
  (cat_reducible_range
    Bulk.Cfg585.reducible
    (cat_reducible_range
      Bulk.Cfg586.reducible
      Bulk.Hyb587.reducible)))

theorem part_589_593 : ReducibleInRange 589 593 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    Bulk.Cfg589.reducible
    Bulk.Cfg590.reducible)
  (cat_reducible_range
    Bulk.Cfg591.reducible
    Bulk.Hyb592.reducible))

theorem part_594_597 : ReducibleInRange 594 597 theConfigs :=
  (cat_reducible_range
  Bulk.Cfg594.reducible
  (cat_reducible_range
    Bulk.Cfg595.reducible
    Bulk.Cfg596.reducible))

theorem part_599_605 : ReducibleInRange 599 605 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    Bulk.Cfg599.reducible
    (cat_reducible_range
      Bulk.Cfg600.reducible
      Bulk.Cfg601.reducible))
  (cat_reducible_range
    Bulk.Hyb602.reducible
    (cat_reducible_range
      Bulk.Cfg603.reducible
      Bulk.Cfg604.reducible)))

theorem part_606_621 : ReducibleInRange 606 621 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    (cat_reducible_range
      Bulk.Cfg606.reducible
      (cat_reducible_range
        Bulk.Cfg607.reducible
        Bulk.Cfg608.reducible))
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg609.reducible
        Bulk.Cfg610.reducible)
      (cat_reducible_range
        Bulk.Cfg611.reducible
        Bulk.Hyb612.reducible)))
  (cat_reducible_range
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Cfg613.reducible
        Bulk.Cfg614.reducible)
      (cat_reducible_range
        Bulk.Cfg615.reducible
        Bulk.Cfg616.reducible))
    (cat_reducible_range
      (cat_reducible_range
        Bulk.Hyb617.reducible
        Bulk.Cfg618.reducible)
      (cat_reducible_range
        Bulk.Hyb619.reducible
        Bulk.Hyb620.reducible))))

theorem part_624_628 : ReducibleInRange 624 628 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    Bulk.Cfg624.reducible
    Bulk.Hyb625.reducible)
  (cat_reducible_range
    Bulk.Cfg626.reducible
    Bulk.Cfg627.reducible))

theorem part_629_633 : ReducibleInRange 629 633 theConfigs :=
  (cat_reducible_range
  (cat_reducible_range
    Bulk.Hyb629.reducible
    Bulk.Cfg630.reducible)
  (cat_reducible_range
    Bulk.Cfg631.reducible
    Bulk.Cfg632.reducible))

def newSlots : List ℕ := [
  19, 28, 29, 32, 35, 36, 40, 42, 47, 96, 97, 113, 114, 116,
  127, 130, 131, 165, 173, 178, 205, 241, 266, 267, 268, 275, 325, 330,
  331, 332, 340, 350, 351, 352, 382, 384, 405, 406, 408, 418, 475, 482,
  524, 528, 558, 570, 582, 593, 605, 623, 628]
def intervals : List (ℕ × ℕ) := [
   (0,10), (11,16), (20,21), (22,23), (24,26), (27,28), (30,32),
   (33,35), (37,40), (41,42), (43,47), (54,55), (58,60), (61,80),
   (81,83), (84,85), (86,96), (98,100), (101,102), (103,112), (115,116),
   (122,123), (126,127), (128,130), (132,146), (149,150), (151,152), (158,165),
   (166,173), (174,177), (179,181), (182,190), (192,205), (206,209), (211,241),
   (245,246), (248,251), (252,266), (269,271), (273,275), (276,323), (324,325),
   (327,328), (329,330), (333,334), (338,340), (342,343), (344,350), (353,360),
   (363,365), (366,369), (370,376), (377,382), (383,384), (385,401), (403,404),
   (407,408), (409,412), (416,417), (422,423), (425,429), (432,433), (435,471),
   (472,475), (476,479), (480,482), (483,524), (526,528), (529,555), (556,558),
   (559,566), (567,569), (572,576), (578,581), (583,588), (589,593), (594,597),
   (599,605), (606,621), (624,628), (629,633)]
def excluded : List ℕ := BoundaryTriangleExtensionResidual.excluded ++ newSlots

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
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl
  · exact BoundaryTriangleExtensionResidual.part_0_10
  · exact BoundaryTriangleExtensionResidual.part_11_16
  · exact part_20_21
  · exact FanCatalogueResidual.retained_22_23
  · exact BoundaryTriangleExtensionResidual.part_24_26
  · exact part_27_28
  · exact part_30_32
  · exact part_33_35
  · exact part_37_40
  · exact part_41_42
  · exact part_43_47
  · exact SkeletonCatalogueResidual.retained_54_55
  · exact SkeletonCatalogueResidual.retained_58_60
  · exact SkeletonCatalogueResidual.retained_61_80
  · exact SkeletonCatalogueResidual.retained_81_83
  · exact SkeletonCatalogueResidual.retained_84_85
  · exact part_86_96
  · exact part_98_100
  · exact SkeletonCatalogueResidual.retained_101_102
  · exact SkeletonCatalogueResidual.retained_103_112
  · exact part_115_116
  · exact SkeletonCatalogueResidual.retained_122_123
  · exact part_126_127
  · exact part_128_130
  · exact part_132_146
  · exact SkeletonCatalogueResidual.retained_149_150
  · exact SkeletonCatalogueResidual.retained_151_152
  · exact part_158_165
  · exact part_166_173
  · exact part_174_177
  · exact part_179_181
  · exact SkeletonCatalogueResidual.retained_182_190
  · exact part_192_205
  · exact part_206_209
  · exact part_211_241
  · exact SkeletonCatalogueResidual.configuration246
  · exact SkeletonCatalogueResidual.retained_248_251
  · exact part_252_266
  · exact part_269_271
  · exact part_273_275
  · exact part_276_323
  · exact part_324_325
  · exact BoundaryTriangleExtensionResidual.part_327_328
  · exact part_329_330
  · exact part_333_334
  · exact part_338_340
  · exact SkeletonCatalogueResidual.retained_342_343
  · exact part_344_350
  · exact part_353_360
  · exact SkeletonCatalogueResidual.retained_363_365
  · exact SkeletonCatalogueResidual.retained_366_369
  · exact SkeletonCatalogueResidual.retained_370_376
  · exact part_377_382
  · exact part_383_384
  · exact part_385_401
  · exact SkeletonCatalogueResidual.retained_403_404
  · exact part_407_408
  · exact part_409_412
  · exact SkeletonCatalogueResidual.retained_416_417
  · exact SkeletonCatalogueResidual.retained_422_423
  · exact SkeletonCatalogueResidual.retained_425_429
  · exact SkeletonCatalogueResidual.retained_432_433
  · exact SkeletonCatalogueResidual.retained_435_471
  · exact part_472_475
  · exact part_476_479
  · exact part_480_482
  · exact part_483_524
  · exact part_526_528
  · exact part_529_555
  · exact part_556_558
  · exact part_559_566
  · exact BoundaryTriangleExtensionResidual.part_567_569
  · exact SkeletonCatalogueResidual.retained_572_576
  · exact SkeletonCatalogueResidual.retained_578_581
  · exact part_583_588
  · exact part_589_593
  · exact part_594_597
  · exact part_599_605
  · exact part_606_621
  · exact part_624_628
  · exact part_629_633

theorem reducible (i : ℕ) (bound : i < 633)
    (wheel : i ≠ 18) (fan : i ≠ 23)
    (alternate : i ∉ SkeletonCatalogueResidual.alternateSlots)
    (degree : i ≠ 323 ∧ i ≠ 566 ∧ i ≠ 621)
    (extension : i ≠ 10 ∧ i ≠ 26 ∧ i ≠ 326 ∧ i ≠ 569 ∧ i ≠ 622)
    (chain : i ∉ newSlots) : CfReducible (getElem! theConfigs i) := by
  have absent : i ∉ excluded := by
    simp [excluded, BoundaryTriangleExtensionResidual.excluded,
      FanDegreeCatalogueResidual.excluded, wheel,fan,alternate,chain,
      degree.1,degree.2.1,degree.2.2,
      extension.1,extension.2.1,extension.2.2.1,extension.2.2.2.1,extension.2.2.2.2]
  have hit := (covered ⟨i,bound⟩).resolve_left absent
  obtain ⟨p,member,inside⟩ := List.any_eq_true.mp hit
  have limits := of_decide_eq_true inside
  exact interval_repair p member i limits.1 limits.2

end FourColor.TriangleChainResidual
