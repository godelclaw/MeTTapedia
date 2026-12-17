import MettapediaFourColor.LayerSupply

/-! # Distance and horizontal path checks on five rotations

Rows use base-62 digits (0–9, A–Z, a–z). Each stores the distance,
neighbour count, cyclic list of neighbours, mate and path to that mate.
The paths pair odd vertices. No colour data occur. The geometric result
for any matching simple sphere is Profile.reconstruct. The 162-vertex
case lifts from the 42-vertex profile via Layer.Tower.reconstruct.
-/
namespace FourColor.Layer.Examples

private def digit (c : Char) :=
  if c ≤ '9' then c.toNat - 48 else
  if c ≤ 'Z' then c.toNat - 55 else c.toNat - 61

def decode (a : Array String) : Profile :=
  let v := a.map fun r => r.toList.map digit
  let row := fun i : ℕ => v[i]?.getD []
  let size := fun i => (row i)[1]?.getD 0
  { n := a.size
    level := fun i => (row i)[0]?.getD 0
    row := fun i => ((row i).drop 2).take (size i)
    mate := fun i => (row i)[size i + 2]?.getD 0
    route := fun i => (row i).drop (size i + 3) }

def turn19 := decode #[
  "3512345A2A", "260578621", "3616A9302", "2529B4044", "253BC5033",
  "254C710616", "258DA21515", "165CFE817", "167EGD618", "26AHIB329",
  "356DH92020", "169IFC43B", "15BF754GBIG", "25GHA68HH", "05FIG87FF",
  "05CBIE7EE", "15EIHD8CIBC", "25DGI9ADD", "16HGEFB9I"]
theorem turn19_checked : turn19.check = true := by decide +kernel

def centre19 := decode #[
  "151234533", "160578621", "0616A9302", "1529B4000", "253BC5055",
  "254C71044", "158DA21AA", "265CFE817", "267EGD618", "16AHIB329",
  "156DH9266", "269IFC43B", "35BF754FF", "25GHA68HH", "35FIG87GG",
  "35CBIE7CC", "35EIHD8EE", "25DGI9ADD", "26HGEFB9I"]
theorem centre19_checked : centre19.check = true := by decide +kernel

def left20_22222222 := decode #[
  "151234544", "060567821", "160189A32", "2602ABC43", "1503CD500",
  "0604DE615", "1515EF777", "1516FG866", "1517G92D76ED", "2528GHAGG",
  "2529HB3C3C", "363AHIJCB", "253BJD4A3A", "154CJE58E678", "165DJIF6E",
  "266EIHG7F", "257FH9899", "369GFIBAH", "25BHFEJJJ", "25BIEDCII"]
theorem left20_22222222_checked : left20_22222222.check = true := by decide +kernel

def left20_33333333 := decode #[
  "151234533", "260567821", "250189399", "15029A400", "0603ABC54",
  "1604CD615", "2515DE7EE", "3616EFG87", "3617GH928", "2528HA322",
  "1539HB4IBI", "164AHGICB", "064BIJD5C", "155CJE6JJ", "256DJF766",
  "257EJIGHGH", "267FIBH8G", "258GBA9FGF", "15BGFJCABA", "15CIFEDDD"]
theorem left20_33333333_checked : left20_33333333.check = true := by decide +kernel

def oneEar := decode #[
  "27C2SO5KGOO", "25FJNRV7F7", "260CDUTS2", "05CGHED9HI9", "15GKLIHCGC",
  "160OPMLK5", "25OSTQPKO0K", "25DEFVU1F1", "15EHIJFAJNA", "05ILMNJ3IH3",
  "15MPQRN8NJ8", "35QTUVRSTS", "150G3D24G4", "16C3E7U2D", "16D3H8F7E",
  "261V7E8JF", "160K4H3CG", "06E3G4I8H", "06H4L9J8I", "161F8I9NJ",
  "2505L4G60O6", "16I4K5M9L", "06AN9L5PM", "161J9MARN", "250S6P500",
  "16AM5O6QP", "26AP6TBRQ", "261NAQBVR", "3502T6OBTB", "36BQ6S2UT",
  "26BT2D7VU", "361RBU7FV"]
theorem oneEar_checked : oneEar.check = true := by decide +kernel

def refine42 := decode #[
  "15GFEDC1GI1", "15HJKIC0IG0", "25LNMHD7LP7", "35OQPLE4O4", "35RTSOF3O3",
  "25IVURG9Vd9", "35WYXJMAXA", "25ZaWNP2PL2", "15bcZQSBbeB", "25debTU5dV5",
  "35XfdVK6X6", "15Yacef8eb8", "060DH1IGC", "160EL2HCD", "260FO3LDE",
  "260GR4OEF", "160CI5RFG", "161CD2MJH", "161KV5GCI", "261HM6XKJ",
  "261JXAVIK", "262DE3PNL", "262NW6JHM", "362LP7WMN", "363EF4SQO",
  "263QZ7NLP", "263OS8ZPQ", "264FG5UTR", "264Tb8QOS", "264RU9bST",
  "365Vd9TRU", "265IKAdUV", "266MN7aYW", "366YfAKJX", "266WaBfXY",
  "167PQ8caZ", "167ZcBYWa", "168ST9ecb", "068beBaZc", "269UVAfed",
  "169dfBcbe", "26AXYBedf"]
theorem refine42_checked : refine42.check = true := by decide +kernel

end FourColor.Layer.Examples
