import MettapediaFourColor.LocalPortPriceWord

/-!
# A schedule for a single exposed neighbour

This schedule uses the same nine positions and the same orbit
verification as the growth inequality. Its extra term charges a
choice at site five only when the two flanks agree.
-/
namespace FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure.Nine
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord Moment
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Pivot

set_option linter.style.longLine false in
def row (b : ℕ) : ℕ :=
  (if b < 128 then
    (if b < 64 then
    (if b < 32 then
    (if b < 16 then
    (if b < 8 then
    (if b < 4 then
    (if b < 2 then
    (if b < 1 then
    1 else
    1) else
    (if b < 3 then
    1 else
    1)) else
    (if b < 6 then
    (if b < 5 then
    1 else
    1) else
    (if b < 7 then
    1 else
    1))) else
    (if b < 12 then
    (if b < 10 then
    (if b < 9 then
    1 else
    1) else
    (if b < 11 then
    338542336333389769731 else
    38773737918907548163)) else
    (if b < 14 then
    (if b < 13 then
    1 else
    309728305915796397059) else
    (if b < 15 then
    1 else
    1)))) else
    (if b < 24 then
    (if b < 20 then
    (if b < 18 then
    (if b < 17 then
    1 else
    1) else
    (if b < 19 then
    1 else
    1)) else
    (if b < 22 then
    (if b < 21 then
    1 else
    11535321675823838408405191014500515589298594312) else
    (if b < 23 then
    4240135871139676675 else
    1))) else
    (if b < 28 then
    (if b < 26 then
    (if b < 25 then
    1 else
    1) else
    (if b < 27 then
    1 else
    1)) else
    (if b < 30 then
    (if b < 29 then
    1 else
    1) else
    (if b < 31 then
    1 else
    1))))) else
    (if b < 48 then
    (if b < 40 then
    (if b < 36 then
    (if b < 34 then
    (if b < 33 then
    1 else
    1) else
    (if b < 35 then
    304988345527056993795 else
    1)) else
    (if b < 38 then
    (if b < 37 then
    1 else
    1) else
    (if b < 39 then
    294666033608606351875 else
    300417156686544116739))) else
    (if b < 44 then
    (if b < 42 then
    (if b < 41 then
    1 else
    1) else
    (if b < 43 then
    3364907629883328920663391277492530357651068263976324037235543641612 else
    6505633752350506448885749233495046)) else
    (if b < 46 then
    (if b < 45 then
    1 else
    2743194577201941590835237311749623000764169074767201701349291536175117) else
    (if b < 47 then
    1 else
    1)))) else
    (if b < 56 then
    (if b < 52 then
    (if b < 50 then
    (if b < 49 then
    1 else
    1) else
    (if b < 51 then
    1 else
    1)) else
    (if b < 54 then
    (if b < 53 then
    1 else
    1) else
    (if b < 55 then
    1 else
    1))) else
    (if b < 60 then
    (if b < 58 then
    (if b < 57 then
    1 else
    1) else
    (if b < 59 then
    1 else
    1)) else
    (if b < 62 then
    (if b < 61 then
    1 else
    1) else
    (if b < 63 then
    1 else
    1)))))) else
    (if b < 96 then
    (if b < 80 then
    (if b < 72 then
    (if b < 68 then
    (if b < 66 then
    (if b < 65 then
    1 else
    1) else
    (if b < 67 then
    1 else
    1)) else
    (if b < 70 then
    (if b < 69 then
    1 else
    1244831550857623518790298945228650056199) else
    (if b < 71 then
    296965103952616756227 else
    305028878988855221251))) else
    (if b < 76 then
    (if b < 74 then
    (if b < 73 then
    1 else
    1) else
    (if b < 75 then
    195870657963898727213455771992933529013195388679203073546 else
    663731745686928446769932553695816710)) else
    (if b < 78 then
    (if b < 77 then
    1 else
    668787097130477640054321901630968838) else
    (if b < 79 then
    1 else
    1)))) else
    (if b < 88 then
    (if b < 84 then
    (if b < 82 then
    (if b < 81 then
    1 else
    1) else
    (if b < 83 then
    77196677746161875620045748502044300492408328 else
    1)) else
    (if b < 86 then
    (if b < 85 then
    359958422261386470826483947383874645732378680167049240795147 else
    135388097474198021231770591997254473186072743531774956509898824642400295609721153482036558431547923363742496551143013082569145342463751375389621504730153276556670038078554655797181338361292898132728782611161146546465244666277154930005825704567066297126544820043547187) else
    (if b < 87 then
    11534624772390868827620949149824624194298328584 else
    447325453487806664931262595589))) else
    (if b < 92 then
    (if b < 90 then
    (if b < 89 then
    306195320449883439619 else
    1) else
    (if b < 91 then
    1 else
    1)) else
    (if b < 94 then
    (if b < 93 then
    1 else
    1) else
    (if b < 95 then
    1 else
    1))))) else
    (if b < 112 then
    (if b < 104 then
    (if b < 100 then
    (if b < 98 then
    (if b < 97 then
    1 else
    1) else
    (if b < 99 then
    294812410406274601987 else
    1)) else
    (if b < 102 then
    (if b < 101 then
    1 else
    552811684160049702769156) else
    (if b < 103 then
    1 else
    10004822799262699011))) else
    (if b < 108 then
    (if b < 106 then
    (if b < 105 then
    1 else
    1) else
    (if b < 107 then
    448148453491071931047571998270928937261302097307580673938848496892519437 else
    1)) else
    (if b < 110 then
    (if b < 109 then
    551045361127110027261956 else
    1) else
    (if b < 111 then
    1 else
    1)))) else
    (if b < 120 then
    (if b < 116 then
    (if b < 114 then
    (if b < 113 then
    1 else
    1) else
    (if b < 115 then
    1 else
    1)) else
    (if b < 118 then
    (if b < 117 then
    1934292793071769091 else
    162818866582999401833610184220890869127733768) else
    (if b < 119 then
    1 else
    1))) else
    (if b < 124 then
    (if b < 122 then
    (if b < 121 then
    1 else
    1) else
    (if b < 123 then
    294758358552026048515 else
    1)) else
    (if b < 126 then
    (if b < 125 then
    1 else
    1) else
    (if b < 127 then
    1 else
    1))))))) else
    (if b < 192 then
    (if b < 160 then
    (if b < 144 then
    (if b < 136 then
    (if b < 132 then
    (if b < 130 then
    (if b < 129 then
    1 else
    1) else
    (if b < 131 then
    1 else
    294382347445600782851)) else
    (if b < 134 then
    (if b < 133 then
    1 else
    10846101168227148182506449567001094) else
    (if b < 135 then
    1 else
    1))) else
    (if b < 140 then
    (if b < 138 then
    (if b < 137 then
    1 else
    7949358510341219766725016159856042116533882635214691447831102611250968113217536527) else
    (if b < 139 then
    1 else
    5219216701876756347478308565371813635079)) else
    (if b < 142 then
    (if b < 141 then
    1 else
    3387810978472339440395837801506963752458964363025031535035600652812) else
    (if b < 143 then
    1 else
    294161681543658211843)))) else
    (if b < 152 then
    (if b < 148 then
    (if b < 146 then
    (if b < 145 then
    484636632098511510575620 else
    1) else
    (if b < 147 then
    1 else
    1)) else
    (if b < 150 then
    (if b < 149 then
    1 else
    3342490154617177346885208253078508288192818450088257366843276664561281548835815565343945267683271808355674106376186198580846364405723074399514167809718814) else
    (if b < 151 then
    1 else
    97130642109202977755299523946674624981667336))) else
    (if b < 156 then
    (if b < 154 then
    (if b < 153 then
    1 else
    1) else
    (if b < 155 then
    1 else
    1)) else
    (if b < 158 then
    (if b < 157 then
    1 else
    505429295895993410636952030721926565324919816) else
    (if b < 159 then
    1 else
    1))))) else
    (if b < 176 then
    (if b < 168 then
    (if b < 164 then
    (if b < 162 then
    (if b < 161 then
    1 else
    2358916519467565054077658065729263900630208535331887626) else
    (if b < 163 then
    11375307101529964686755209103247389286100905992 else
    15299895915231385906658307826762257324271218184)) else
    (if b < 166 then
    (if b < 165 then
    1 else
    7480825370791503595956462598660302676314411914312292724847159916489226298825419867438671604236928173077222180361288448760768126140706161062548762788717466941967527335013232046304661131447552809250317147816551241000046303966244876852764211265494477677024305) else
    (if b < 167 then
    1 else
    5908262160003109214477305266693))) else
    (if b < 172 then
    (if b < 170 then
    (if b < 169 then
    459811987507549582748274673312862996489019237947795320584198781857470989 else
    25910821886869269623213330711756168664124676775293149297762449814537260550314494821797777665308262372337737098675414915171802946458437272735056415488485929055672742333634410510781269003451048470587638708551569374511532593588815209557784834426486403593397937232619202302661484930247898999231471074161502154823346294371450430) else
    (if b < 171 then
    3340649188087059403230844657370315373876440158417995890931163674435356253119362432297800658702641797450922735158465618374197977183142992694518885445070878 else
    128549122015872280965842664805298741259567284318852454290763379488665248346376174515417488824887399830101552809940758818235054480336133683929867375410316835094536377116417924474247818154440508369174428537974150156506517156117847772527046123690552933400749371751448627)) else
    (if b < 174 then
    (if b < 173 then
    1 else
    389454087662550847639637829811180154225607114985937996787861751794567179691695673140480945081322623962666715754554001565063176566632961139750819240230527633851771205888140224719453951488217468489054249585577488930210559558188) else
    (if b < 175 then
    1 else
    166697622820545984639832187397)))) else
    (if b < 184 then
    (if b < 180 then
    (if b < 178 then
    (if b < 177 then
    6149657783912630275 else
    1) else
    (if b < 179 then
    1 else
    39151663718348328513312260)) else
    (if b < 182 then
    (if b < 181 then
    11478872823486449256219482389358013812881776648 else
    1475581364815621755685013377735981465227420357272122599593764570154652843208475449217542015735936869010500606276861326075420829798248834311575687552402661742435356120963421061307299013306549555943236804467936511006669760906283) else
    (if b < 183 then
    662235868306241569723346231204002310 else
    5053426188882595247869642932741))) else
    (if b < 188 then
    (if b < 186 then
    (if b < 185 then
    3951937998992706563 else
    26858737084138580823782578551545193428521537167158269446247947) else
    (if b < 187 then
    3361122943979226333283181249758319904431721007496711128032728594444 else
    1)) else
    (if b < 190 then
    (if b < 189 then
    1 else
    86910950301240725882177959356126972121607) else
    (if b < 191 then
    1 else
    1)))))) else
    (if b < 224 then
    (if b < 208 then
    (if b < 200 then
    (if b < 196 then
    (if b < 194 then
    (if b < 193 then
    1 else
    1) else
    (if b < 195 then
    1 else
    1)) else
    (if b < 198 then
    (if b < 197 then
    1 else
    1) else
    (if b < 199 then
    1 else
    1))) else
    (if b < 204 then
    (if b < 202 then
    (if b < 201 then
    1 else
    1) else
    (if b < 203 then
    1 else
    1)) else
    (if b < 206 then
    (if b < 205 then
    1 else
    1) else
    (if b < 207 then
    1 else
    1)))) else
    (if b < 216 then
    (if b < 212 then
    (if b < 210 then
    (if b < 209 then
    16670067613582494211 else
    1493186691431292287141616595636868618178167577255945) else
    (if b < 211 then
    673431841968130436294323977944574470 else
    88273365232296041773365118818802331842567)) else
    (if b < 214 then
    (if b < 213 then
    11389669842716589557148315541442761595972499976 else
    7586853051362901251864390490654188465488501358649121611869345612533591562776917517464142557108057921798240799179224972126492860870062799901715267112411336739217323074592) else
    (if b < 215 then
    38584979943084611519923204 else
    26809364175147896832352857605))) else
    (if b < 220 then
    (if b < 218 then
    (if b < 217 then
    333721530021197384195 else
    6383937050948399651429429378033158) else
    (if b < 219 then
    11483402633772183755710040627429555904666425864 else
    1)) else
    (if b < 222 then
    (if b < 221 then
    1 else
    25651571952145524414886429367647945857633075956288437369726475) else
    (if b < 223 then
    1 else
    39636009877311952581299204))))) else
    (if b < 240 then
    (if b < 232 then
    (if b < 228 then
    (if b < 226 then
    (if b < 225 then
    1 else
    1) else
    (if b < 227 then
    1 else
    1)) else
    (if b < 230 then
    (if b < 229 then
    1 else
    40090824631853580889898500) else
    (if b < 231 then
    1 else
    1))) else
    (if b < 236 then
    (if b < 234 then
    (if b < 233 then
    71830156402595463683 else
    23571862979838153338687557105990866319879) else
    (if b < 235 then
    11385402665252748950823391044622614967848566792 else
    11385662647001636324082017808885228647096007176)) else
    (if b < 238 then
    (if b < 237 then
    1 else
    1) else
    (if b < 239 then
    1 else
    1)))) else
    (if b < 248 then
    (if b < 244 then
    (if b < 242 then
    (if b < 241 then
    1 else
    1) else
    (if b < 243 then
    1 else
    1)) else
    (if b < 246 then
    (if b < 245 then
    37260816067180377091 else
    86897613850928912459694147398146177897991) else
    (if b < 247 then
    1564995012264731139 else
    1))) else
    (if b < 252 then
    (if b < 250 then
    (if b < 249 then
    1 else
    294371732060881551875) else
    (if b < 251 then
    1 else
    1)) else
    (if b < 254 then
    (if b < 253 then
    1 else
    38586236710830063471297028) else
    (if b < 255 then
    1 else
    1))))))))

/-- The nonnegative orbit test includes both choices for the
names on the side of the split avoiding the first colour. -/
def test (b : ℕ) := Schedule.checkRow row b

set_option Elab.async false
def testBlock (j : ℕ) := (List.range 16).all fun i => test (i + 16 * j)

private theorem testBlock_0 : testBlock 0 = true := by decide +kernel
private theorem testBlock_1 : testBlock 1 = true := by decide +kernel
private theorem testBlock_2 : testBlock 2 = true := by decide +kernel
private theorem testBlock_3 : testBlock 3 = true := by decide +kernel
private theorem testBlock_4 : testBlock 4 = true := by decide +kernel
private theorem testBlock_5 : testBlock 5 = true := by decide +kernel
private theorem testBlock_6 : testBlock 6 = true := by decide +kernel
private theorem testBlock_7 : testBlock 7 = true := by decide +kernel
private theorem testBlock_8 : testBlock 8 = true := by decide +kernel
private theorem testBlock_9 : testBlock 9 = true := by decide +kernel
private theorem testBlock_10 : testBlock 10 = true := by decide +kernel
private theorem testBlock_11 : testBlock 11 = true := by decide +kernel
private theorem testBlock_12 : testBlock 12 = true := by decide +kernel
private theorem testBlock_13 : testBlock 13 = true := by decide +kernel
private theorem testBlock_14 : testBlock 14 = true := by decide +kernel
private theorem testBlock_15 : testBlock 15 = true := by decide +kernel

theorem checked {b : ℕ} (hb : b < 256) : test b = true := by
  have h : testBlock (b / 16) = true := by
    have j : b / 16 < 16 := by omega
    generalize b / 16 = t at *
    interval_cases t
    · exact testBlock_0
    · exact testBlock_1
    · exact testBlock_2
    · exact testBlock_3
    · exact testBlock_4
    · exact testBlock_5
    · exact testBlock_6
    · exact testBlock_7
    · exact testBlock_8
    · exact testBlock_9
    · exact testBlock_10
    · exact testBlock_11
    · exact testBlock_12
    · exact testBlock_13
    · exact testBlock_14
    · exact testBlock_15
  have y := List.all_eq_true.mp h (b % 16) (List.mem_range.mpr (by omega))
  simpa only [Nat.mod_add_div] using y

theorem valid : Schedule.Valid row := by
  refine ⟨?_,checked⟩
  have e : (List.range 256).all (fun n => decide (0 < row n % 512)) = true := by decide +kernel
  exact fun b h => of_decide_eq_true (List.all_eq_true.mp e b (List.mem_range.mpr h))

end Pivot
end FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure.Nine
