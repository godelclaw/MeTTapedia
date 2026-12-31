import MettapediaFourColor.LocalPortPriceBits

/-!
# Prices for the path of degrees five, six, five

Rows are indexed by the split. The second coordinate within
a split is unchanged in price on interchanging the two names
in the layer avoiding the origin.
-/
namespace FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure.Nine
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord Moment
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

-- A row is one packed numeral. Each of its entries is checked below.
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
    294760918097184162307) else
    (if b < 7 then
    1 else
    1))) else
    (if b < 12 then
    (if b < 10 then
    (if b < 9 then
    1 else
    1) else
    (if b < 11 then
    344306943856759548931 else
    126395772274128192003)) else
    (if b < 14 then
    (if b < 13 then
    1 else
    328175049990579690499) else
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
    86997387217421064490283165169161930858503) else
    (if b < 23 then
    294740669611440348163 else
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
    74554837063526515203) else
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
    464092727023638941187 else
    1)) else
    (if b < 38 then
    (if b < 37 then
    1 else
    40888626954452952570663428) else
    (if b < 39 then
    19111021085666843651 else
    332699205106140453891))) else
    (if b < 44 then
    (if b < 42 then
    (if b < 41 then
    1 else
    1) else
    (if b < 43 then
    11400820271779989543223560994425833081542020616 else
    5399432734980912588064131667973)) else
    (if b < 46 then
    (if b < 45 then
    694783381748674377037316 else
    564853140396571926635779217413) else
    (if b < 47 then
    44511666305399788547 else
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
    5319430249576308112231839040005) else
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
    337328941806961035779)) else
    (if b < 70 then
    (if b < 69 then
    1 else
    99593873561248671570012174216194619362823) else
    (if b < 71 then
    1 else
    353451951618249726979))) else
    (if b < 76 then
    (if b < 74 then
    (if b < 73 then
    1 else
    1) else
    (if b < 75 then
    57809056106408244182279969819466269945012854644625368246156570045857797000206 else
    376078601977576741193482386401807331135935509669267294917959648781)) else
    (if b < 78 then
    (if b < 77 then
    1 else
    1) else
    (if b < 79 then
    46817526906807915523 else
    307442825431560225283)))) else
    (if b < 88 then
    (if b < 84 then
    (if b < 82 then
    (if b < 81 then
    1 else
    1) else
    (if b < 83 then
    87017995676977438806814787960135291251208 else
    97064246103836135618685223452199231750883419680777)) else
    (if b < 86 then
    (if b < 85 then
    165426295659746628668262891035550646837046121958296402322418596364 else
    7496691241850133196310196796597463558675032082334215794726948049171097942199416170790315810737194235954680031561595329948208177920309098171911002167457159171051454959499321471735677621382918004650733166960981107440066311240893490135196082343782242167357489) else
    (if b < 87 then
    741064096496763707231972257798392331404850696 else
    94091396571635549040420922881050957587463))) else
    (if b < 92 then
    (if b < 90 then
    (if b < 89 then
    1 else
    1) else
    (if b < 91 then
    4061905958112731126127326680873740199429932542703396715510166731276 else
    1)) else
    (if b < 94 then
    (if b < 93 then
    19120177679931022851 else
    57791394675701675148062816614955249060563527648171015136556265885683280793614) else
    (if b < 95 then
    40016730488411785731 else
    1))))) else
    (if b < 112 then
    (if b < 104 then
    (if b < 100 then
    (if b < 98 then
    (if b < 97 then
    1 else
    1) else
    (if b < 99 then
    294812815029640631299 else
    1)) else
    (if b < 102 then
    (if b < 101 then
    1 else
    210381847005587538886063123405703776969692168) else
    (if b < 103 then
    1 else
    56122034827257466371))) else
    (if b < 108 then
    (if b < 106 then
    (if b < 105 then
    1 else
    1) else
    (if b < 107 then
    38644010071583764794059780 else
    12519956293960844787511939980700515089741530632)) else
    (if b < 110 then
    (if b < 109 then
    1 else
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
    294756414394476020739)) else
    (if b < 118 then
    (if b < 117 then
    1 else
    38629876298737555408434692) else
    (if b < 119 then
    1 else
    1))) else
    (if b < 124 then
    (if b < 122 then
    (if b < 121 then
    1 else
    1) else
    (if b < 123 then
    19228265376658489859 else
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
    323004914800559391235)) else
    (if b < 134 then
    (if b < 133 then
    1 else
    6095098446348872003356164) else
    (if b < 135 then
    630145765331236447062532 else
    1))) else
    (if b < 140 then
    (if b < 138 then
    (if b < 137 then
    14220224572811380739 else
    662378895452436363708959690798938118) else
    (if b < 139 then
    96686715185960018886474003943134087360519 else
    445165340617837062710241052675817561937527279195657)) else
    (if b < 142 then
    (if b < 141 then
    1 else
    3637927671185162758803393131887934441199173647555301100434824415756) else
    (if b < 143 then
    1 else
    294161760709099391491)))) else
    (if b < 152 then
    (if b < 148 then
    (if b < 146 then
    (if b < 145 then
    1 else
    1) else
    (if b < 147 then
    1 else
    1)) else
    (if b < 150 then
    (if b < 149 then
    1 else
    21020224099029882485169646027230961580467744696673969340480251908961528680593790673523487832996580408138420373380167689973106973264182635689057701796025217057) else
    (if b < 151 then
    319816530920016087270350917637 else
    10017614065649492040095236))) else
    (if b < 156 then
    (if b < 154 then
    (if b < 153 then
    1 else
    1546291225439646700630201641751561458082451708005351335235212246096032615524494863) else
    (if b < 155 then
    1 else
    1)) else
    (if b < 158 then
    (if b < 157 then
    1 else
    89131370132504279237124402191281158) else
    (if b < 159 then
    1 else
    1))))) else
    (if b < 176 then
    (if b < 168 then
    (if b < 164 then
    (if b < 162 then
    (if b < 161 then
    11770151768473993731 else
    26937005142329970933645459604972429273458547932020910843783179) else
    (if b < 163 then
    662900697196750125784874388697142790 else
    21582141310156187598082904183586264983332882237532672010)) else
    (if b < 166 then
    (if b < 165 then
    1 else
    183104890253954020807003384931158350599459770396125377159723924567721400665735508564823090703942736422277600236452957617395084283130871187785693705155626413271242582109121925944702180786738590006433305524738498358410060015695857418043731787651759038131834356506973662267031558094746094932283653594562955323) else
    (if b < 167 then
    1627951685971606484497200478375024056745907522024499978184715 else
    25644155258852793272920661573142258227903760760971989915041803))) else
    (if b < 172 then
    (if b < 170 then
    (if b < 169 then
    25612615111896789147435094629839145236690580551203979756099083 else
    28085064842727331286537495167042463289091554075247617411058215765866295872955127420061405793782593342582936085755498864991920177378888429679681113011352288396659259422292811270603230089404708874972355524536383723724668754124462325263962527048022454757726159302659914200918996237338644465803492338933942916897953557515140670) else
    (if b < 171 then
    358915365936479486444450270595663486745828413370792547715795852936241784316412318711259744702721214858446057483249845906239845318477308760879281842990115194655959260550370663216921881533388460664240975700484259214860687030074021644851172348198348792771209711260825012138836562842166 else
    3220142011202807643214165948069292887881350200727959563601007299691351363231745278468888431565443844372009370048499238644240905817403695641850239962099426930335264344911814467025162444230692)) else
    (if b < 174 then
    (if b < 173 then
    1 else
    708652695245409117305981306302071855723092818568773897020364576530358786899106350894778045970990826663058211841844390481892850389966359998630552382639566584425923126038101836170999979374106599404517482353884290811483068938237690588599835942159004875849082209513991710073656411458940179642726393819617570875) else
    (if b < 175 then
    1 else
    1)))) else
    (if b < 184 then
    (if b < 180 then
    (if b < 178 then
    (if b < 177 then
    44196067438153172995 else
    213129428458899414641286545601844328425493720547338024970) else
    (if b < 179 then
    38546948629482269531444740 else
    38557018309540831066330116)) else
    (if b < 182 then
    (if b < 181 then
    1 else
    62379988874507740496610192931824344519315872111086510374670904008742258907931506306383983041044713242999166161161652268210428079578490864856369464821036280956733817409592993545514700853864951772095073697688632755705206057561544030668899185217583929615185626148260363673578289634719095580943982649) else
    (if b < 183 then
    1 else
    12374445781157885218466591327846478178311))) else
    (if b < 188 then
    (if b < 186 then
    (if b < 185 then
    85809989348683418627 else
    195638716224592491867821483857698015260092294962640098826) else
    (if b < 187 then
    1 else
    1)) else
    (if b < 190 then
    (if b < 189 then
    309167719997364242435 else
    3362307960172532430392529941514030723091242616036370647523027612172) else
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
    463108070124045979677078609837743659364786465140691773266880238719650830)) else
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
    1 else
    1545413297233911694912846274408915235880088767579145) else
    (if b < 211 then
    5056600090507993736376104540677 else
    26140052544190729218816895324281194728221337271503374944575499)) else
    (if b < 214 then
    (if b < 213 then
    1 else
    25024047732166266990494881574717543246403376334824154959245661539669952262292134504083310954774108735813888900600383592311689851537364299547917154540945387741538935112878381870704245838779489165778433575793576296288624890416) else
    (if b < 215 then
    38574354654800663603846148 else
    1))) else
    (if b < 220 then
    (if b < 218 then
    (if b < 217 then
    309509993706500131331 else
    94318263775240573953366062385087494) else
    (if b < 219 then
    13043345133643562592752517240866391547124673544 else
    1)) else
    (if b < 222 then
    (if b < 221 then
    1 else
    63418367325419447798308788835950650383905747099596486472572466336619527416846) else
    (if b < 223 then
    1 else
    1))))) else
    (if b < 240 then
    (if b < 232 then
    (if b < 228 then
    (if b < 226 then
    (if b < 225 then
    1 else
    117933505790666867203) else
    (if b < 227 then
    1 else
    1)) else
    (if b < 230 then
    (if b < 229 then
    1 else
    11386274141730898661128986108062641041294774792) else
    (if b < 231 then
    304754156422269511683 else
    294328569646713938435))) else
    (if b < 236 then
    (if b < 234 then
    (if b < 233 then
    294308232787056137219 else
    57471362780157980467284379141025514683488368732824982734036308492) else
    (if b < 235 then
    2468321082229385925506564 else
    5492996827869108147328004)) else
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
    248263175586527848451) else
    (if b < 243 then
    1 else
    147977018940962662403)) else
    (if b < 246 then
    (if b < 245 then
    84530958395875013635 else
    1492560391203941180603912294330950400501328143450633) else
    (if b < 247 then
    1 else
    1))) else
    (if b < 252 then
    (if b < 250 then
    (if b < 249 then
    1 else
    294372787600097280515) else
    (if b < 251 then
    1 else
    1)) else
    (if b < 254 then
    (if b < 253 then
    1 else
    38586198664420409230754308) else
    (if b < 255 then
    1 else
    1))))))))

/-- Each slot holds an eight-bit key and a nine-bit price. The
multiplier and the number of slots occupy the first 18 bits.
An absent key costs zero. Neither successful hits nor good hashing
are proof assumptions. -/
def fee (b x : ℕ) : ℤ :=
  let w := row b
  let k := min x (x ^^^ b)
  let i := (k * ((w >>> 9) % 512) % 257) % (w % 512)
  let e := (w >>> (18 + 17 * i)) % 131072
  let p := e >>> 8
  if e % 256 != k then 0
  else if p == 255 then 4096
  else if p < 256 then (p : ℤ) else 256 - (p : ℤ)

def sumCode (b : ℕ) : Arcs 9 → ℕ → ℤ
  | [], x => fee b x
  | (i,j) :: ps, x => sumCode b ps x + sumCode b ps (x ^^^ xorArc i j)

def audit (b x : ℕ) : Bool :=
  if fee b x < 0 then
    (lists (read b) 4 (turns (read b))).all fun ps => decide (0 ≤ sumCode b ps x)
  else true

def keyAt (w j : ℕ) := (w >>> (18 + 17 * j)) % 256

def checkRow (b : ℕ) :=
  let w := row b
  (List.range (w % 512)).all fun i =>
    let k := keyAt w i
    audit b k && audit b (k ^^^ b)

theorem at_key {b x : ℕ} (hb : b < 256) (ok : checkRow b = true) (neg : fee b x < 0) :
    audit b x = true := by
  let w := row b
  let k := min x (x ^^^ b)
  let i := (k * ((w >>> 9) % 512) % 257) % (w % 512)
  have size : 0 < w % 512 := by
    have e : (List.range 256).all (fun n => decide (0 < row n % 512)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp e b (List.mem_range.mpr hb))
  have ih : i < w % 512 := Nat.mod_lt _ size
  have H := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i (List.mem_range.mpr ih))
  have agree : keyAt w i = k := by
    by_contra bad
    have z : ((w >>> (18 + 17*i)) % 131072) % 256 ≠ k := by
      rwa [Nat.mod_mod_of_dvd _ (show 256 ∣ 131072 by decide)]
    have eq : fee b x = 0 := ite_eq_left (bne_iff_ne.mpr z)
    omega
  rw [agree] at H
  rcases min_choice x (x ^^^ b) with h|h
  · rw [← h]
    exact H.1
  · have done : k ^^^ b = x := by rw [show k = _ from h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [done] at H
    exact H.2

end FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure.Nine
