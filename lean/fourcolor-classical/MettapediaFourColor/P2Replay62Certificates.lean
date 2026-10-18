import MettapediaFourColor.P2Replay62Base
import FourColor.Bulk.Cfg.Grp08_00
import FourColor.Bulk.Cfg.Grp09_00
import FourColor.Bulk.Cfg.Grp10_00
import FourColor.Bulk.Cfg.Grp11_00
import FourColor.Bulk.Cfg.Grp12_00
import FourColor.Bulk.Cfg.Grp13_00
import FourColor.Bulk.Cfg.Hyb072
import FourColor.Bulk.Cfg.Hyb073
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
import FourColor.Bulk.Cfg.Grp13_03
import FourColor.Bulk.Cfg.Grp13_04
import FourColor.Bulk.Cfg.Hyb191
import FourColor.Bulk.Cfg.Hyb197
import FourColor.Bulk.Cfg.Grp13_06
import FourColor.Bulk.Cfg.Hyb218
import FourColor.Bulk.Cfg.Grp14_02
import FourColor.Bulk.Cfg.Hyb228
import FourColor.Bulk.Cfg.Hyb280
import FourColor.Bulk.Cfg.Grp14_09
import FourColor.Bulk.Cfg.Hyb355
import FourColor.Bulk.Cfg.Hyb358
import FourColor.Bulk.Cfg.Hyb379
import FourColor.Bulk.Cfg.Hyb380
import FourColor.Bulk.Cfg.Hyb381
import FourColor.Bulk.Cfg.Hyb393
import FourColor.Bulk.Cfg.Hyb457

/-!
# The 62 retained original repair certificates

These are individual existing certificates. No full-catalogue reducibility
proof is invoked. Imported certificate groups may contain unused artifacts;
the endpoint's exact logical repair dependencies are audited separately.
-/

namespace FourColor.P2Replay62

set_option maxRecDepth 100000

set_option maxHeartbeats 1000000 in
-- The finite disjunction applies exactly the listed 62 existing certificates.
theorem indices_reducible : ∀ i ∈ indices, CfReducible theConfigs[i]! := by
  intro i member
  simp only [indices, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact Bulk.Cfg003.reducible 3 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg006.reducible 6 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg012.reducible 12 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg013.reducible 13 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg016.reducible 16 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg017.reducible 17 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg020.reducible 20 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg021.reducible 21 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg022.reducible 22 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg035.reducible 35 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg036.reducible 36 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg046.reducible 46 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg048.reducible 48 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg049.reducible 49 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg057.reducible 57 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg058.reducible 58 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb072.reducible 72 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb073.reducible 73 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg074.reducible 74 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg075.reducible 75 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb094.reducible 94 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg095.reducible 95 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg096.reducible 96 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg097.reducible 97 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg100.reducible 100 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg101.reducible 101 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg102.reducible 102 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg103.reducible 103 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg109.reducible 109 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg115.reducible 115 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg136.reducible 136 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb140.reducible 140 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb141.reducible 141 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg142.reducible 142 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb144.reducible 144 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb151.reducible 151 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg177.reducible 177 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg182.reducible 182 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg183.reducible 183 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg184.reducible 184 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg186.reducible 186 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg188.reducible 188 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg189.reducible 189 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb191.reducible 191 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb197.reducible 197 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg199.reducible 199 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg217.reducible 217 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb218.reducible 218 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg222.reducible 222 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg223.reducible 223 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb228.reducible 228 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg255.reducible 255 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb280.reducible 280 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg297.reducible 297 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Cfg333.reducible 333 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb355.reducible 355 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb358.reducible 358 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb379.reducible 379 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb380.reducible 380 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb381.reducible 381 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb393.reducible 393 (by decide +kernel) (by decide +kernel)
  · exact Bulk.Hyb457.reducible 457 (by decide +kernel) (by decide +kernel)

theorem retained_reducible : ∀ cf ∈ retained, CfReducible cf := by
  intro cf member
  obtain ⟨i, kept, rfl⟩ := List.mem_map.mp member
  exact indices_reducible i kept

end FourColor.P2Replay62
