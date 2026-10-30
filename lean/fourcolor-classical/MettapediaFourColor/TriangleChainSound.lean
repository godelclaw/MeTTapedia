import MettapediaFourColor.TriangleChainARepair
import MettapediaFourColor.TriangleChainBRepair
import MettapediaFourColor.TriangleChainCRepair
import MettapediaFourColor.TriangleChainDRepair
import MettapediaFourColor.TriangleChainERepair
import MettapediaFourColor.TriangleChainFRepair
import MettapediaFourColor.TriangleChainGRepair
import MettapediaFourColor.R019WheelRecognition
import MettapediaFourColor.TriangleChainResidual
import MettapediaFourColor.BoundaryTriangleExtensionRepair
import MettapediaFourColor.R024FanRecognition
import MettapediaFourColor.SkeletonRectangleRepair
import MettapediaFourColor.SkeletonGeneratorRepair
import MettapediaFourColor.SkeletonSecondRepair
import MettapediaFourColor.SkeletonThirdRepair
import MettapediaFourColor.SkeletonFourthRepair
import MettapediaFourColor.SkeletonFifthRepair
import MettapediaFourColor.JointTriangleRepair
import MettapediaFourColor.ReflectionSkeletonRepair
import MettapediaFourColor.R049DegreeRepair
import MettapediaFourColor.R101DegreeRepair
import MettapediaFourColor.R017DegreeRepair
import MettapediaFourColor.R106DegreeRepair
import MettapediaFourColor.R150DegreeRepair
import MettapediaFourColor.R104DegreeRepair
import MettapediaFourColor.R184DegreeRepair
import MettapediaFourColor.R209DegreeRepair
import MettapediaFourColor.R211DegreeRepair
import MettapediaFourColor.R078DegreeRepair
import MettapediaFourColor.ClassicalAssembly

/-!
# Complete occurrence exclusion with compatible repair chains

Fifty-one further slots use the same boundary-triangle reconstruction law.
Every chain transports one complete marked-edge assignment. The remaining
classical repairs and all geometric coverage tests remain available.
-/

namespace FourColor.TriangleChainSound

open Hypermap

set_option maxRecDepth 32768

variable {D : Type} [Finite D] {G : Hypermap D}

set_option maxHeartbeats 800000 in
-- Elaborate the complete occurrence dispatch with all shared native repair branches.
theorem no_fitted_configuration (minimal : G.MinimalCounterExample) (x : D) :
    ¬ G.Fit x theQuizTree := by
  intro fit
  obtain ⟨cf, member, right, occurrence⟩ := fit_theQuizTree minimal.plain minimal.cubic x fit
  obtain ⟨i, bound, rfl⟩ := List.getElem_of_mem member
  by_cases wheel : i = 18
  · subst i
    rcases occurrence with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact R019WheelRecognition.not_fit G minimal y hy
    · exact R019WheelRecognition.not_fit G.mirror minimal.mirror y hy
  · by_cases fan : i = 23
    · subst i
      rcases occurrence with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact R024FanRecognition.not_fit G minimal y hy
      · exact R024FanRecognition.not_fit G.mirror minimal.mirror y hy
    · obtain ⟨root, valid⟩ := valid_cfquiz right
      have embedded := embeddable_cfquiz right
      have plain : (cfmap (theConfigs[i]'bound)).map.Plain := embedded.base.base.base.base.plain
      have quasicubic : (cfmap (theConfigs[i]'bound)).map.Quasicubic
          (cfring (theConfigs[i]'bound)) := embedded.base.base.base.base.quasicubic
      have reducible : ∃ cc : List (cfmap (theConfigs[i]'bound)).Dart,
          (cfmap (theConfigs[i]'bound)).map.CReducible (cfring (theConfigs[i]'bound)) cc := by
        by_cases c020 : i = 19
        · subst i
          refine ⟨cfcontract TriangleChainGInputs.selected020, ?_⟩
          exact TriangleChainGRepair.reducible020
        by_cases c029 : i = 28
        · subst i
          refine ⟨cfcontract TriangleChainAInputs.selected029, ?_⟩
          exact TriangleChainARepair.reducible029
        by_cases c030 : i = 29
        · subst i
          refine ⟨cfcontract TriangleChainBInputs.selected030, ?_⟩
          exact TriangleChainBRepair.reducible030
        by_cases c033 : i = 32
        · subst i
          refine ⟨cfcontract TriangleChainDInputs.selected033, ?_⟩
          exact TriangleChainDRepair.reducible033
        by_cases c036 : i = 35
        · subst i
          refine ⟨cfcontract TriangleChainDInputs.selected036, ?_⟩
          exact TriangleChainDRepair.reducible036
        by_cases c037 : i = 36
        · subst i
          refine ⟨cfcontract TriangleChainCInputs.selected037, ?_⟩
          exact TriangleChainCRepair.reducible037
        by_cases c041 : i = 40
        · subst i
          refine ⟨cfcontract TriangleChainEInputs.selected041, ?_⟩
          exact TriangleChainERepair.reducible041
        by_cases c043 : i = 42
        · subst i
          refine ⟨cfcontract TriangleChainEInputs.selected043, ?_⟩
          exact TriangleChainERepair.reducible043
        by_cases c048 : i = 47
        · subst i
          refine ⟨cfcontract TriangleChainBInputs.selected048, ?_⟩
          exact TriangleChainBRepair.reducible048
        by_cases c097 : i = 96
        · subst i
          refine ⟨cfcontract TriangleChainAInputs.selected097, ?_⟩
          exact TriangleChainARepair.reducible097
        by_cases c098 : i = 97
        · subst i
          refine ⟨cfcontract TriangleChainAInputs.selected098, ?_⟩
          exact TriangleChainARepair.reducible098
        by_cases c114 : i = 113
        · subst i
          refine ⟨cfcontract TriangleChainGInputs.selected114, ?_⟩
          exact TriangleChainGRepair.reducible114
        by_cases c115 : i = 114
        · subst i
          refine ⟨cfcontract TriangleChainFInputs.selected115, ?_⟩
          exact TriangleChainFRepair.reducible115
        by_cases c117 : i = 116
        · subst i
          refine ⟨cfcontract TriangleChainAInputs.selected117, ?_⟩
          exact TriangleChainARepair.reducible117
        by_cases c128 : i = 127
        · subst i
          refine ⟨cfcontract TriangleChainCInputs.selected128, ?_⟩
          exact TriangleChainCRepair.reducible128
        by_cases c131 : i = 130
        · subst i
          refine ⟨cfcontract TriangleChainFInputs.selected131, ?_⟩
          exact TriangleChainFRepair.reducible131
        by_cases c132 : i = 131
        · subst i
          refine ⟨cfcontract TriangleChainDInputs.selected132, ?_⟩
          exact TriangleChainDRepair.reducible132
        by_cases c166 : i = 165
        · subst i
          refine ⟨cfcontract TriangleChainEInputs.selected166, ?_⟩
          exact TriangleChainERepair.reducible166
        by_cases c174 : i = 173
        · subst i
          refine ⟨cfcontract TriangleChainFInputs.selected174, ?_⟩
          exact TriangleChainFRepair.reducible174
        by_cases c179 : i = 178
        · subst i
          refine ⟨cfcontract TriangleChainAInputs.selected179, ?_⟩
          exact TriangleChainARepair.reducible179
        by_cases c206 : i = 205
        · subst i
          refine ⟨cfcontract TriangleChainGInputs.selected206, ?_⟩
          exact TriangleChainGRepair.reducible206
        by_cases c242 : i = 241
        · subst i
          refine ⟨cfcontract TriangleChainGInputs.selected242, ?_⟩
          exact TriangleChainGRepair.reducible242
        by_cases c267 : i = 266
        · subst i
          refine ⟨cfcontract TriangleChainAInputs.selected267, ?_⟩
          exact TriangleChainARepair.reducible267
        by_cases c268 : i = 267
        · subst i
          refine ⟨cfcontract TriangleChainBInputs.selected268, ?_⟩
          exact TriangleChainBRepair.reducible268
        by_cases c269 : i = 268
        · subst i
          refine ⟨cfcontract TriangleChainGInputs.selected269, ?_⟩
          exact TriangleChainGRepair.reducible269
        by_cases c276 : i = 275
        · subst i
          refine ⟨cfcontract TriangleChainCInputs.selected276, ?_⟩
          exact TriangleChainCRepair.reducible276
        by_cases c326 : i = 325
        · subst i
          refine ⟨cfcontract TriangleChainBInputs.selected326, ?_⟩
          exact TriangleChainBRepair.reducible326
        by_cases c331 : i = 330
        · subst i
          refine ⟨cfcontract TriangleChainBInputs.selected331, ?_⟩
          exact TriangleChainBRepair.reducible331
        by_cases c332 : i = 331
        · subst i
          refine ⟨cfcontract TriangleChainBInputs.selected332, ?_⟩
          exact TriangleChainBRepair.reducible332
        by_cases c333 : i = 332
        · subst i
          refine ⟨cfcontract TriangleChainCInputs.selected333, ?_⟩
          exact TriangleChainCRepair.reducible333
        by_cases c341 : i = 340
        · subst i
          refine ⟨cfcontract TriangleChainDInputs.selected341, ?_⟩
          exact TriangleChainDRepair.reducible341
        by_cases c351 : i = 350
        · subst i
          refine ⟨cfcontract TriangleChainCInputs.selected351, ?_⟩
          exact TriangleChainCRepair.reducible351
        by_cases c352 : i = 351
        · subst i
          refine ⟨cfcontract TriangleChainEInputs.selected352, ?_⟩
          exact TriangleChainERepair.reducible352
        by_cases c353 : i = 352
        · subst i
          refine ⟨cfcontract TriangleChainCInputs.selected353, ?_⟩
          exact TriangleChainCRepair.reducible353
        by_cases c383 : i = 382
        · subst i
          refine ⟨cfcontract TriangleChainFInputs.selected383, ?_⟩
          exact TriangleChainFRepair.reducible383
        by_cases c385 : i = 384
        · subst i
          refine ⟨cfcontract TriangleChainDInputs.selected385, ?_⟩
          exact TriangleChainDRepair.reducible385
        by_cases c406 : i = 405
        · subst i
          refine ⟨cfcontract TriangleChainAInputs.selected406, ?_⟩
          exact TriangleChainARepair.reducible406
        by_cases c407 : i = 406
        · subst i
          refine ⟨cfcontract TriangleChainGInputs.selected407, ?_⟩
          exact TriangleChainGRepair.reducible407
        by_cases c409 : i = 408
        · subst i
          refine ⟨cfcontract TriangleChainBInputs.selected409, ?_⟩
          exact TriangleChainBRepair.reducible409
        by_cases c419 : i = 418
        · subst i
          refine ⟨cfcontract TriangleChainFInputs.selected419, ?_⟩
          exact TriangleChainFRepair.reducible419
        by_cases c476 : i = 475
        · subst i
          refine ⟨cfcontract TriangleChainDInputs.selected476, ?_⟩
          exact TriangleChainDRepair.reducible476
        by_cases c483 : i = 482
        · subst i
          refine ⟨cfcontract TriangleChainEInputs.selected483, ?_⟩
          exact TriangleChainERepair.reducible483
        by_cases c525 : i = 524
        · subst i
          refine ⟨cfcontract TriangleChainCInputs.selected525, ?_⟩
          exact TriangleChainCRepair.reducible525
        by_cases c529 : i = 528
        · subst i
          refine ⟨cfcontract TriangleChainEInputs.selected529, ?_⟩
          exact TriangleChainERepair.reducible529
        by_cases c559 : i = 558
        · subst i
          refine ⟨cfcontract TriangleChainFInputs.selected559, ?_⟩
          exact TriangleChainFRepair.reducible559
        by_cases c571 : i = 570
        · subst i
          refine ⟨cfcontract TriangleChainDInputs.selected571, ?_⟩
          exact TriangleChainDRepair.reducible571
        by_cases c583 : i = 582
        · subst i
          refine ⟨cfcontract TriangleChainEInputs.selected583, ?_⟩
          exact TriangleChainERepair.reducible583
        by_cases c594 : i = 593
        · subst i
          refine ⟨cfcontract TriangleChainFInputs.selected594, ?_⟩
          exact TriangleChainFRepair.reducible594
        by_cases c606 : i = 605
        · subst i
          refine ⟨cfcontract TriangleChainGInputs.selected606, ?_⟩
          exact TriangleChainGRepair.reducible606
        by_cases c624 : i = 623
        · subst i
          refine ⟨cfcontract TriangleChainAInputs.selected624, ?_⟩
          exact TriangleChainARepair.reducible624
        by_cases c629 : i = 628
        · subst i
          refine ⟨cfcontract TriangleChainBInputs.selected629, ?_⟩
          exact TriangleChainBRepair.reducible629
        by_cases c324 : i = 323
        · subst i
          refine ⟨cfcontract BoundaryTriangleExtensionInputs.selected324, ?_⟩
          exact BoundaryTriangleExtensionRepair.reducible324
        by_cases c567 : i = 566
        · subst i
          refine ⟨cfcontract BoundaryTriangleExtensionInputs.selected567, ?_⟩
          exact BoundaryTriangleExtensionRepair.reducible567
        by_cases c622 : i = 621
        · subst i
          refine ⟨cfcontract BoundaryTriangleExtensionInputs.selected622, ?_⟩
          exact BoundaryTriangleExtensionRepair.reducible622
        by_cases c011 : i = 10
        · subst i
          refine ⟨cfcontract BoundaryTriangleExtensionInputs.selected011, ?_⟩
          exact BoundaryTriangleExtensionRepair.reducible011
        by_cases c027 : i = 26
        · subst i
          refine ⟨cfcontract BoundaryTriangleExtensionInputs.selected027, ?_⟩
          exact BoundaryTriangleExtensionRepair.reducible027
        by_cases c327 : i = 326
        · subst i
          refine ⟨cfcontract BoundaryTriangleExtensionInputs.selected327, ?_⟩
          exact BoundaryTriangleExtensionRepair.reducible327
        by_cases c570 : i = 569
        · subst i
          refine ⟨cfcontract BoundaryTriangleExtensionInputs.selected570, ?_⟩
          exact BoundaryTriangleExtensionRepair.reducible570
        by_cases c623 : i = 622
        · subst i
          refine ⟨cfcontract BoundaryTriangleExtensionInputs.selected623, ?_⟩
          exact BoundaryTriangleExtensionRepair.reducible623
        by_cases c017 : i = 16
        · subst i
          refine ⟨cfcontract R017DegreeInputs.selected017, ?_⟩
          exact R017DegreeRepair.reducible017
        by_cases c018 : i = 17
        · subst i
          refine ⟨cfcontract ReflectionSkeletonInputs.selected018, ?_⟩
          exact ReflectionSkeletonRepair.reducible018
        by_cases c022 : i = 21
        · subst i
          refine ⟨cfcontract SkeletonGeneratorInputs.selected022, ?_⟩
          exact SkeletonGeneratorRepair.reducible022
        by_cases c049 : i = 48
        · subst i
          refine ⟨cfcontract R049DegreeInputs.selected049, ?_⟩
          exact R049DegreeRepair.reducible049
        by_cases c050 : i = 49
        · subst i
          refine ⟨cfcontract R049DegreeInputs.selected050, ?_⟩
          exact R049DegreeRepair.reducible050
        by_cases c051 : i = 50
        · subst i
          refine ⟨cfcontract ReflectionSkeletonInputs.selected051, ?_⟩
          exact ReflectionSkeletonRepair.reducible051
        by_cases c052 : i = 51
        · subst i
          refine ⟨cfcontract SkeletonSecondInputs.selected052, ?_⟩
          exact SkeletonSecondRepair.reducible052
        by_cases c053 : i = 52
        · subst i
          refine ⟨cfcontract R017DegreeInputs.selected053, ?_⟩
          exact R017DegreeRepair.reducible053
        by_cases c054 : i = 53
        · subst i
          refine ⟨cfcontract SkeletonSecondInputs.selected054, ?_⟩
          exact SkeletonSecondRepair.reducible054
        by_cases c056 : i = 55
        · subst i
          refine ⟨cfcontract R017DegreeInputs.selected056, ?_⟩
          exact R017DegreeRepair.reducible056
        by_cases c057 : i = 56
        · subst i
          refine ⟨cfcontract SkeletonSecondInputs.selected057, ?_⟩
          exact SkeletonSecondRepair.reducible057
        by_cases c058 : i = 57
        · subst i
          refine ⟨cfcontract SkeletonSecondInputs.selected058, ?_⟩
          exact SkeletonSecondRepair.reducible058
        by_cases c061 : i = 60
        · subst i
          refine ⟨cfcontract R017DegreeInputs.selected061, ?_⟩
          exact R017DegreeRepair.reducible061
        by_cases c081 : i = 80
        · subst i
          refine ⟨cfcontract SkeletonGeneratorInputs.selected081, ?_⟩
          exact SkeletonGeneratorRepair.reducible081
        by_cases c084 : i = 83
        · subst i
          refine ⟨cfcontract ReflectionSkeletonInputs.selected084, ?_⟩
          exact ReflectionSkeletonRepair.reducible084
        by_cases c086 : i = 85
        · subst i
          refine ⟨cfcontract SkeletonFifthInputs.selected086, ?_⟩
          exact SkeletonFifthRepair.reducible086
        by_cases c101 : i = 100
        · subst i
          refine ⟨cfcontract R101DegreeInputs.selected101, ?_⟩
          exact R101DegreeRepair.reducible101
        by_cases c103 : i = 102
        · subst i
          refine ⟨cfcontract SkeletonThirdInputs.selected103, ?_⟩
          exact SkeletonThirdRepair.reducible103
        by_cases c113 : i = 112
        · subst i
          refine ⟨cfcontract R017DegreeInputs.selected113, ?_⟩
          exact R017DegreeRepair.reducible113
        by_cases c118 : i = 117
        · subst i
          refine ⟨cfcontract R017DegreeInputs.selected118, ?_⟩
          exact R017DegreeRepair.reducible118
        by_cases c119 : i = 118
        · subst i
          refine ⟨cfcontract R017DegreeInputs.selected119, ?_⟩
          exact R017DegreeRepair.reducible119
        by_cases c120 : i = 119
        · subst i
          refine ⟨cfcontract R017DegreeInputs.selected120, ?_⟩
          exact R017DegreeRepair.reducible120
        by_cases c121 : i = 120
        · subst i
          refine ⟨cfcontract SkeletonSecondInputs.selected121, ?_⟩
          exact SkeletonSecondRepair.reducible121
        by_cases c122 : i = 121
        · subst i
          refine ⟨cfcontract SkeletonSecondInputs.selected122, ?_⟩
          exact SkeletonSecondRepair.reducible122
        by_cases c124 : i = 123
        · subst i
          refine ⟨cfcontract R017DegreeInputs.selected124, ?_⟩
          exact R017DegreeRepair.reducible124
        by_cases c125 : i = 124
        · subst i
          refine ⟨cfcontract R049DegreeInputs.selected125, ?_⟩
          exact R049DegreeRepair.reducible125
        by_cases c126 : i = 125
        · subst i
          refine ⟨cfcontract SkeletonSecondInputs.selected126, ?_⟩
          exact SkeletonSecondRepair.reducible126
        by_cases c147 : i = 146
        · subst i
          refine ⟨cfcontract SkeletonGeneratorInputs.selected147, ?_⟩
          exact SkeletonGeneratorRepair.reducible147
        by_cases c148 : i = 147
        · subst i
          refine ⟨cfcontract ReflectionSkeletonInputs.selected148, ?_⟩
          exact ReflectionSkeletonRepair.reducible148
        by_cases c149 : i = 148
        · subst i
          refine ⟨cfcontract SkeletonGeneratorInputs.selected149, ?_⟩
          exact SkeletonGeneratorRepair.reducible149
        by_cases c151 : i = 150
        · subst i
          refine ⟨cfcontract JointTriangleInputs.selected151, ?_⟩
          exact JointTriangleRepair.reducible151
        by_cases c153 : i = 152
        · subst i
          refine ⟨cfcontract SkeletonFourthInputs.selected153, ?_⟩
          exact SkeletonFourthRepair.reducible153
        by_cases c154 : i = 153
        · subst i
          refine ⟨cfcontract SkeletonFifthInputs.selected154, ?_⟩
          exact SkeletonFifthRepair.reducible154
        by_cases c155 : i = 154
        · subst i
          refine ⟨cfcontract R104DegreeInputs.selected155, ?_⟩
          exact R104DegreeRepair.reducible155
        by_cases c156 : i = 155
        · subst i
          refine ⟨cfcontract R104DegreeInputs.selected156, ?_⟩
          exact R104DegreeRepair.reducible156
        by_cases c157 : i = 156
        · subst i
          refine ⟨cfcontract SkeletonFifthInputs.selected157, ?_⟩
          exact SkeletonFifthRepair.reducible157
        by_cases c158 : i = 157
        · subst i
          refine ⟨cfcontract SkeletonFifthInputs.selected158, ?_⟩
          exact SkeletonFifthRepair.reducible158
        by_cases c178 : i = 177
        · subst i
          refine ⟨cfcontract SkeletonFourthInputs.selected178, ?_⟩
          exact SkeletonFourthRepair.reducible178
        by_cases c182 : i = 181
        · subst i
          refine ⟨cfcontract SkeletonThirdInputs.selected182, ?_⟩
          exact SkeletonThirdRepair.reducible182
        by_cases c191 : i = 190
        · subst i
          refine ⟨cfcontract ReflectionSkeletonInputs.selected191, ?_⟩
          exact ReflectionSkeletonRepair.reducible191
        by_cases c192 : i = 191
        · subst i
          refine ⟨cfcontract SkeletonThirdInputs.selected192, ?_⟩
          exact SkeletonThirdRepair.reducible192
        by_cases c210 : i = 209
        · subst i
          refine ⟨cfcontract R106DegreeInputs.selected210, ?_⟩
          exact R106DegreeRepair.reducible210
        by_cases c211 : i = 210
        · subst i
          refine ⟨cfcontract R211DegreeInputs.selected211, ?_⟩
          exact R211DegreeRepair.reducible211
        by_cases c243 : i = 242
        · subst i
          refine ⟨cfcontract R184DegreeInputs.selected243, ?_⟩
          exact R184DegreeRepair.reducible243
        by_cases c244 : i = 243
        · subst i
          refine ⟨cfcontract SkeletonGeneratorInputs.selected244, ?_⟩
          exact SkeletonGeneratorRepair.reducible244
        by_cases c245 : i = 244
        · subst i
          refine ⟨cfcontract SkeletonFourthInputs.selected245, ?_⟩
          exact SkeletonFourthRepair.reducible245
        by_cases c247 : i = 246
        · subst i
          refine ⟨cfcontract SkeletonFifthInputs.selected247, ?_⟩
          exact SkeletonFifthRepair.reducible247
        by_cases c248 : i = 247
        · subst i
          refine ⟨cfcontract R104DegreeInputs.selected248, ?_⟩
          exact R104DegreeRepair.reducible248
        by_cases c252 : i = 251
        · subst i
          refine ⟨cfcontract SkeletonFourthInputs.selected252, ?_⟩
          exact SkeletonFourthRepair.reducible252
        by_cases c272 : i = 271
        · subst i
          refine ⟨cfcontract R211DegreeInputs.selected272, ?_⟩
          exact R211DegreeRepair.reducible272
        by_cases c273 : i = 272
        · subst i
          refine ⟨cfcontract R211DegreeInputs.selected273, ?_⟩
          exact R211DegreeRepair.reducible273
        by_cases c329 : i = 328
        · subst i
          refine ⟨cfcontract SkeletonSecondInputs.selected329, ?_⟩
          exact SkeletonSecondRepair.reducible329
        by_cases c335 : i = 334
        · subst i
          refine ⟨cfcontract ReflectionSkeletonInputs.selected335, ?_⟩
          exact ReflectionSkeletonRepair.reducible335
        by_cases c336 : i = 335
        · subst i
          refine ⟨cfcontract SkeletonSecondInputs.selected336, ?_⟩
          exact SkeletonSecondRepair.reducible336
        by_cases c337 : i = 336
        · subst i
          refine ⟨cfcontract SkeletonSecondInputs.selected337, ?_⟩
          exact SkeletonSecondRepair.reducible337
        by_cases c338 : i = 337
        · subst i
          refine ⟨cfcontract R049DegreeInputs.selected338, ?_⟩
          exact R049DegreeRepair.reducible338
        by_cases c342 : i = 341
        · subst i
          refine ⟨cfcontract SkeletonSecondInputs.selected342, ?_⟩
          exact SkeletonSecondRepair.reducible342
        by_cases c344 : i = 343
        · subst i
          refine ⟨cfcontract R078DegreeInputs.selected344, ?_⟩
          exact R078DegreeRepair.reducible344
        by_cases c361 : i = 360
        · subst i
          refine ⟨cfcontract SkeletonGeneratorInputs.selected361, ?_⟩
          exact SkeletonGeneratorRepair.reducible361
        by_cases c362 : i = 361
        · subst i
          refine ⟨cfcontract R101DegreeInputs.selected362, ?_⟩
          exact R101DegreeRepair.reducible362
        by_cases c363 : i = 362
        · subst i
          refine ⟨cfcontract R078DegreeInputs.selected363, ?_⟩
          exact R078DegreeRepair.reducible363
        by_cases c366 : i = 365
        · subst i
          refine ⟨cfcontract SkeletonThirdInputs.selected366, ?_⟩
          exact SkeletonThirdRepair.reducible366
        by_cases c370 : i = 369
        · subst i
          refine ⟨cfcontract ReflectionSkeletonInputs.selected370, ?_⟩
          exact ReflectionSkeletonRepair.reducible370
        by_cases c377 : i = 376
        · subst i
          refine ⟨cfcontract R101DegreeInputs.selected377, ?_⟩
          exact R101DegreeRepair.reducible377
        by_cases c402 : i = 401
        · subst i
          refine ⟨cfcontract SkeletonSecondInputs.selected402, ?_⟩
          exact SkeletonSecondRepair.reducible402
        by_cases c403 : i = 402
        · subst i
          refine ⟨cfcontract R049DegreeInputs.selected403, ?_⟩
          exact R049DegreeRepair.reducible403
        by_cases c405 : i = 404
        · subst i
          refine ⟨cfcontract SkeletonRectangleInputs.selected405, ?_⟩
          exact SkeletonRectangleRepair.reducible405
        by_cases c413 : i = 412
        · subst i
          refine ⟨cfcontract R101DegreeInputs.selected413, ?_⟩
          exact R101DegreeRepair.reducible413
        by_cases c414 : i = 413
        · subst i
          refine ⟨cfcontract SkeletonGeneratorInputs.selected414, ?_⟩
          exact SkeletonGeneratorRepair.reducible414
        by_cases c415 : i = 414
        · subst i
          refine ⟨cfcontract SkeletonRectangleInputs.selected415, ?_⟩
          exact SkeletonRectangleRepair.reducible415
        by_cases c416 : i = 415
        · subst i
          refine ⟨cfcontract SkeletonGeneratorInputs.selected416, ?_⟩
          exact SkeletonGeneratorRepair.reducible416
        by_cases c418 : i = 417
        · subst i
          refine ⟨cfcontract ReflectionSkeletonInputs.selected418, ?_⟩
          exact ReflectionSkeletonRepair.reducible418
        by_cases c420 : i = 419
        · subst i
          refine ⟨cfcontract R101DegreeInputs.selected420, ?_⟩
          exact R101DegreeRepair.reducible420
        by_cases c421 : i = 420
        · subst i
          refine ⟨cfcontract SkeletonRectangleInputs.selected421, ?_⟩
          exact SkeletonRectangleRepair.reducible421
        by_cases c422 : i = 421
        · subst i
          refine ⟨cfcontract R184DegreeInputs.selected422, ?_⟩
          exact R184DegreeRepair.reducible422
        by_cases c424 : i = 423
        · subst i
          refine ⟨cfcontract R078DegreeInputs.selected424, ?_⟩
          exact R078DegreeRepair.reducible424
        by_cases c425 : i = 424
        · subst i
          refine ⟨cfcontract R078DegreeInputs.selected425, ?_⟩
          exact R078DegreeRepair.reducible425
        by_cases c430 : i = 429
        · subst i
          refine ⟨cfcontract SkeletonGeneratorInputs.selected430, ?_⟩
          exact SkeletonGeneratorRepair.reducible430
        by_cases c431 : i = 430
        · subst i
          refine ⟨cfcontract SkeletonThirdInputs.selected431, ?_⟩
          exact SkeletonThirdRepair.reducible431
        by_cases c432 : i = 431
        · subst i
          refine ⟨cfcontract SkeletonFourthInputs.selected432, ?_⟩
          exact SkeletonFourthRepair.reducible432
        by_cases c434 : i = 433
        · subst i
          refine ⟨cfcontract SkeletonFourthInputs.selected434, ?_⟩
          exact SkeletonFourthRepair.reducible434
        by_cases c435 : i = 434
        · subst i
          refine ⟨cfcontract R104DegreeInputs.selected435, ?_⟩
          exact R104DegreeRepair.reducible435
        by_cases c472 : i = 471
        · subst i
          refine ⟨cfcontract R209DegreeInputs.selected472, ?_⟩
          exact R209DegreeRepair.reducible472
        by_cases c480 : i = 479
        · subst i
          refine ⟨cfcontract R211DegreeInputs.selected480, ?_⟩
          exact R211DegreeRepair.reducible480
        by_cases c526 : i = 525
        · subst i
          refine ⟨cfcontract R209DegreeInputs.selected526, ?_⟩
          exact R209DegreeRepair.reducible526
        by_cases c556 : i = 555
        · subst i
          refine ⟨cfcontract R101DegreeInputs.selected556, ?_⟩
          exact R101DegreeRepair.reducible556
        by_cases c572 : i = 571
        · subst i
          refine ⟨cfcontract SkeletonThirdInputs.selected572, ?_⟩
          exact SkeletonThirdRepair.reducible572
        by_cases c577 : i = 576
        · subst i
          refine ⟨cfcontract SkeletonThirdInputs.selected577, ?_⟩
          exact SkeletonThirdRepair.reducible577
        by_cases c578 : i = 577
        · subst i
          refine ⟨cfcontract SkeletonThirdInputs.selected578, ?_⟩
          exact SkeletonThirdRepair.reducible578
        by_cases c582 : i = 581
        · subst i
          refine ⟨cfcontract SkeletonThirdInputs.selected582, ?_⟩
          exact SkeletonThirdRepair.reducible582
        by_cases c589 : i = 588
        · subst i
          refine ⟨cfcontract R150DegreeInputs.selected589, ?_⟩
          exact R150DegreeRepair.reducible589
        by_cases c598 : i = 597
        · subst i
          refine ⟨cfcontract SkeletonThirdInputs.selected598, ?_⟩
          exact SkeletonThirdRepair.reducible598
        by_cases c599 : i = 598
        · subst i
          refine ⟨cfcontract R150DegreeInputs.selected599, ?_⟩
          exact R150DegreeRepair.reducible599
        have hi : i < 633 := by simpa only [SkeletonCatalogueResidual.length] using bound
        have alternate : i ∉ SkeletonCatalogueResidual.alternateSlots := by
          simp [SkeletonCatalogueResidual.alternateSlots,
            c017, c018, c022, c049, c050, c051, c052, c053, c054,
            c056, c057, c058, c061, c081, c084, c086, c101, c103,
            c113, c118, c119, c120, c121, c122, c124, c125, c126,
            c147, c148, c149, c151, c153, c154, c155, c156, c157,
            c158, c178, c182, c191, c192, c210, c211, c243, c244,
            c245, c247, c248, c252, c272, c273, c329, c335, c336,
            c337, c338, c342, c344, c361, c362, c363, c366, c370,
            c377, c402, c403, c405, c413, c414, c415, c416, c418,
            c420, c421, c422, c424, c425, c430, c431, c432, c434,
            c435, c472, c480, c526, c556, c572, c577, c578, c582,
            c589, c598, c599]
        have chain : i ∉ TriangleChainResidual.newSlots := by
          simp [TriangleChainResidual.newSlots,
            c020, c029, c030, c033, c036, c037, c041, c043, c048, c097,
            c098, c114, c115, c117, c128, c131, c132, c166, c174, c179,
            c206, c242, c267, c268, c269, c276, c326, c331, c332, c333,
            c341, c351, c352, c353, c383, c385, c406, c407, c409, c419,
            c476, c483, c525, c529, c559, c571, c583, c594, c606, c624,
            c629]
        refine ⟨cfcontract (theConfigs[i]'bound), ?_⟩
        change CfReducible (theConfigs[i]'bound)
        simpa only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem bound,
          Option.getD_some] using
          TriangleChainResidual.reducible i hi wheel fan alternate
          ⟨c324,c567,c622⟩ ⟨c011,c027,c327,c570,c623⟩ chain
      obtain ⟨cc, repair⟩ := reducible
      rcases occurrence with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact ClassicalAssembly.no_embedded_reduction embedded minimal
          (quiz_preembedding minimal.plain minimal.cubic plain quasicubic valid hy) repair
      · exact ClassicalAssembly.no_embedded_reduction embedded minimal.mirror
          (quiz_preembedding ((plain_mirror G).mpr minimal.plain)
            ((cubic_mirror G).mpr minimal.cubic) plain quasicubic valid hy) repair
/-- The existing part checker is sound with native wheel and fan exclusions
in the R019 and R024 slots. Its tests and all configuration-recognition data are unchanged. -/
theorem redpart_sound : RedpartSound theRedpart := by
  intro D _ G minimal y q hq
  exact no_fit_redpart minimal.plainCubicPentagonal
    (no_fitted_configuration minimal) hq y

end FourColor.TriangleChainSound
