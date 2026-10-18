import MettapediaFourColor.P2ConditionalCatalogue
import FourColor.Bulk.Cfg.Grp08_00
import FourColor.Bulk.Cfg.Grp09_00
import FourColor.Bulk.Cfg.Grp10_00
import FourColor.Bulk.Cfg.Grp11_00
import FourColor.Bulk.Cfg.Grp12_00
import FourColor.Bulk.Cfg.Grp13_00
import FourColor.Bulk.Cfg.Hyb072
import FourColor.Bulk.Cfg.Hyb073
import FourColor.Bulk.Cfg.Hyb082
import FourColor.Bulk.Cfg.Grp12_01
import FourColor.Bulk.Cfg.Hyb094
import FourColor.Bulk.Cfg.Grp13_01
import FourColor.Bulk.Cfg.Grp14_00
import FourColor.Bulk.Cfg.Grp11_01
import FourColor.Bulk.Cfg.Grp12_02
import FourColor.Bulk.Cfg.Hyb140
import FourColor.Bulk.Cfg.Hyb141
import FourColor.Bulk.Cfg.Hyb144
import FourColor.Bulk.Cfg.Hyb151
import FourColor.Bulk.Cfg.Grp12_03
import FourColor.Bulk.Cfg.Grp13_03
import FourColor.Bulk.Cfg.Grp13_04
import FourColor.Bulk.Cfg.Hyb191
import FourColor.Bulk.Cfg.Hyb196
import FourColor.Bulk.Cfg.Hyb197
import FourColor.Bulk.Cfg.Grp13_05
import FourColor.Bulk.Cfg.Grp14_01
import FourColor.Bulk.Cfg.Grp13_06
import FourColor.Bulk.Cfg.Hyb218
import FourColor.Bulk.Cfg.Grp14_02
import FourColor.Bulk.Cfg.Grp14_03
import FourColor.Bulk.Cfg.Hyb227
import FourColor.Bulk.Cfg.Hyb228
import FourColor.Bulk.Cfg.Grp14_05
import FourColor.Bulk.Cfg.Grp12_04
import FourColor.Bulk.Cfg.Hyb259
import FourColor.Bulk.Cfg.Grp13_08
import FourColor.Bulk.Cfg.Hyb280
import FourColor.Bulk.Cfg.Grp14_07
import FourColor.Bulk.Cfg.Grp14_08
import FourColor.Bulk.Cfg.Hyb292
import FourColor.Bulk.Cfg.Grp14_09
import FourColor.Bulk.Cfg.Grp14_10
import FourColor.Bulk.Cfg.Grp14_12
import FourColor.Bulk.Cfg.Hyb355
import FourColor.Bulk.Cfg.Hyb358
import FourColor.Bulk.Cfg.Grp12_05
import FourColor.Bulk.Cfg.Hyb378
import FourColor.Bulk.Cfg.Hyb379
import FourColor.Bulk.Cfg.Hyb380
import FourColor.Bulk.Cfg.Hyb381
import FourColor.Bulk.Cfg.Grp13_09
import FourColor.Bulk.Cfg.Hyb393
import FourColor.Bulk.Cfg.Grp14_14
import FourColor.Bulk.Cfg.Hyb398
import FourColor.Bulk.Cfg.Grp12_07
import FourColor.Bulk.Cfg.Hyb453
import FourColor.Bulk.Cfg.Grp13_11
import FourColor.Bulk.Cfg.Hyb457
import FourColor.Bulk.Cfg.Grp13_13
import FourColor.Bulk.Cfg.Grp14_17
import FourColor.Bulk.Cfg.Hyb504
import FourColor.Bulk.Cfg.Grp14_18
import FourColor.Bulk.Cfg.Hyb561
import FourColor.Bulk.Cfg.Grp14_24

/-!
# Independent residual certificates for the conditional adjacent-pentagon theorem

Each listed witness is the existing proof of its own configuration. The full
catalogue reducibility theorem is not used. This statement is conditional on
the unproved P2 law; it leaves all original coverage obligations in place.
The imported groups contain additional unused certificates, so logical
dependency compression does not remove every omitted certificate artifact.
-/

namespace FourColor.P2ConditionalCatalogue

set_option maxRecDepth 100000

set_option maxHeartbeats 1000000 in
-- The finite residual disjunction has 118 distinct certificate applications.
theorem retained_indices_reducible :
    ∀ i ∈ retainedIndices, CfReducible theConfigs[i]! := by
  intro i member
  simp only [retainedIndices, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bulk.Cfg003.reducible 3 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg006.reducible 6 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg012.reducible 12 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg013.reducible 13 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg016.reducible 16 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg017.reducible 17 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg018.reducible 18 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg020.reducible 20 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg021.reducible 21 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg022.reducible 22 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg035.reducible 35 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg036.reducible 36 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg046.reducible 46 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg048.reducible 48 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg049.reducible 49 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg054.reducible 54 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg057.reducible 57 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg058.reducible 58 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg060.reducible 60 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg063.reducible 63 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb072.reducible 72 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb073.reducible 73 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg074.reducible 74 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg075.reducible 75 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg077.reducible 77 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb082.reducible 82 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg083.reducible 83 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg084.reducible 84 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb094.reducible 94 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg095.reducible 95 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg096.reducible 96 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg097.reducible 97 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg099.reducible 99 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg100.reducible 100 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg101.reducible 101 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg102.reducible 102 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg103.reducible 103 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg105.reducible 105 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg108.reducible 108 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg109.reducible 109 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg115.reducible 115 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg134.reducible 134 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg135.reducible 135 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg136.reducible 136 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg139.reducible 139 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb140.reducible 140 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb141.reducible 141 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg142.reducible 142 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb144.reducible 144 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg147.reducible 147 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb151.reducible 151 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg177.reducible 177 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg178.reducible 178 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg182.reducible 182 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg183.reducible 183 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg184.reducible 184 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg185.reducible 185 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg186.reducible 186 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg188.reducible 188 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg189.reducible 189 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb191.reducible 191 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb196.reducible 196 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb197.reducible 197 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg199.reducible 199 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg209.reducible 209 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg210.reducible 210 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg217.reducible 217 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb218.reducible 218 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg221.reducible 221 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg222.reducible 222 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg223.reducible 223 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg224.reducible 224 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg225.reducible 225 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg226.reducible 226 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb227.reducible 227 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb228.reducible 228 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg231.reducible 231 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg249.reducible 249 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg255.reducible 255 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg257.reducible 257 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb259.reducible 259 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg269.reducible 269 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb280.reducible 280 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg284.reducible 284 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg286.reducible 286 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg287.reducible 287 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg291.reducible 291 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb292.reducible 292 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg296.reducible 296 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg297.reducible 297 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg298.reducible 298 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg304.reducible 304 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg318.reducible 318 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg333.reducible 333 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb355.reducible 355 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb358.reducible 358 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg369.reducible 369 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb378.reducible 378 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb379.reducible 379 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb380.reducible 380 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb381.reducible 381 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb393.reducible 393 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg396.reducible 396 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb398.reducible 398 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg400.reducible 400 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb453.reducible 453 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg454.reducible 454 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb457.reducible 457 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg463.reducible 463 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg464.reducible 464 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg466.reducible 466 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg468.reducible 468 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb504.reducible 504 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg508.reducible 508 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg509.reducible 509 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg511.reducible 511 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb561.reducible 561 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg618.reducible 618 (by decide +kernel) (by decide +kernel)

theorem retained_reducible : ∀ cf ∈ retained, CfReducible cf := by
  intro cf member
  obtain ⟨i, kept, rfl⟩ := List.mem_map.mp member
  exact retained_indices_reducible i kept

/-- The universal theorem is conditional solely on the adjacent-pentagon law.
Its logical closure retains 118 individual classical repair certificates. -/
theorem fourColorTheorem_of_P2 : P2Conditional.P2Law → FourColorTheorem := by
  intro law
  exact fourColorTheorem law retained_reducible

end FourColor.P2ConditionalCatalogue
