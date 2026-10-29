import Mettapedia.QuantumTheory.YangMills.WilsonConditionalCellData
import Mettapedia.Analysis.IsometricGramCertificate
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Range
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Exact Gram certificate for the rooted four-dimensional cell

The cell has sixteen vertices and sixty-four positively oriented edges.
Removing the fifteen edges of its increasing-coordinate tree leaves
forty-nine independent edge variables. The coefficient generator below
lists the ninety-six plaquette curls and eight times the four full-path
averages, including the neighbour-cell transports.

The rational Gram witness is stored as bounded flat hexadecimal strings. Their pure
decoder, residual inequalities and equality with the generated coefficient
Gram matrix are checked by kernel reduction. A numerical search may propose
these witnesses; no property of that search is assumed. The resulting
certificate permits four arbitrary, possibly noncommuting, isometries.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalCellCertificate
open WilsonConditionalCellData

private def powTwoAux : Nat → Nat → Nat
  | 0, _ => 1
  | fuel+1, n => if n=0 then 1 else
      let a := powTwoAux fuel (n/2)
      if n%2=0 then a*a else 2*a*a

private def powTwo (n : Nat) : Nat := powTwoAux 24 n

private def readInt (b : Nat) (w i : Nat) : Int :=
  let z := b / powTwo (w*i) % powTwo w
  if z%2=0 then (z/2:Int) else -((z/2+1:Nat):Int)

private def tri (i j : Nat) : Nat := i*(i+1)/2+j

private def dEntry (m i j : Nat) : Int :=
  if i<j then readInt (dBlob m j) 24 i else readInt (dBlob m i) 24 j

private def lEntry (i j : Nat) : Int := readInt (lBlob i) 24 j

private def gramFour (i j : Nat) : Int := readInt (gramBlob i) 6 j

private def shiftEntry (i j : Nat) : Int :=
  if i/49=0 ∧ j/49=0 then -(List.range 4).foldl (fun a m => a+dEntry m i j) 0
  else if i/49=j/49 then dEntry (i/49-1) (i%49) (j%49) else 0

private def residual (i j : Nat) : Int :=
  1374389534720*gramFour i j + 5242880*shiftEntry i j -
    (if i<49 ∧ i=j then 549755813888 else 0) -
    5*(List.range (min i j+1)).foldl (fun a k => a+lEntry i k*lEntry j k) 0

private def rowOffSum (i : Nat) : Nat :=
  (List.range 245).foldl (fun a j => a+if i=j then 0 else (residual i j).natAbs) 0

private def rowCheck (i : Nat) : Bool := decide ((rowOffSum i:Int) ≤ residual i i)

private def fullRowCheck (i : Nat) : Bool :=
  rowCheck i && decide (residual i i ≤ 2147483648)


def cellBit (v μ : Nat) : Nat := (v/2^(3-μ))%2

def treeEdge (e : Nat) : Bool :=
  let v := e/4
  let μ := e%4
  decide (cellBit v μ=0) &&
    (List.range 4).all (fun ν => decide (μ<ν → cellBit v ν=0))

def freeEdges : List Nat := (List.range 64).filter (fun e => !treeEdge e)

theorem freeEdges_length : freeEdges.length=49 := by decide +kernel

def freeEdge (k : Nat) : Nat := freeEdges[k]?.getD 0

def flipCell (v μ : Nat) : Nat :=
  if cellBit v μ=0 then v+2^(3-μ) else v-2^(3-μ)

def plane (p : Nat) : Nat × Nat :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)][p]?.getD (0,0)

def scaledCellCoefficient (r col : Nat) : Int :=
  let m := col/49
  let e := freeEdge (col%49)
  if r<96 then
    let v := r%16
    let μ := (plane (r/16)).1
    let ν := (plane (r/16)).2
    (if m=0 ∧ e=4*v+μ then 2 else 0) -
    (if m=(if cellBit v ν=0 then 0 else ν+1) ∧ e=4*flipCell v ν+μ then 2 else 0) +
    (if m=(if cellBit v μ=0 then 0 else μ+1) ∧ e=4*flipCell v μ+ν then 2 else 0) -
    (if m=0 ∧ e=4*v+ν then 2 else 0)
  else
    let μ := r-96
    if e%4=μ then
      if m=0 then (if cellBit (e/4) μ=0 then 1 else 2)
      else if m=μ+1 ∧ cellBit (e/4) μ=0 then 1 else 0
    else 0

private def actualGramFour (i j : Nat) : Int :=
  (List.range 100).foldl
    (fun a r => a+scaledCellCoefficient r i*scaledCellCoefficient r j) 0

private def coefficientRowCheck (i : Nat) : Bool :=
  (List.range 245).all (fun j => decide (actualGramFour i j=gramFour i j))



private theorem row0_verified : fullRowCheck 0=true := by decide +kernel
private theorem row1_verified : fullRowCheck 1=true := by decide +kernel
private theorem row2_verified : fullRowCheck 2=true := by decide +kernel
private theorem row3_verified : fullRowCheck 3=true := by decide +kernel
private theorem row4_verified : fullRowCheck 4=true := by decide +kernel
private theorem row5_verified : fullRowCheck 5=true := by decide +kernel
private theorem row6_verified : fullRowCheck 6=true := by decide +kernel
private theorem row7_verified : fullRowCheck 7=true := by decide +kernel
private theorem row8_verified : fullRowCheck 8=true := by decide +kernel
private theorem row9_verified : fullRowCheck 9=true := by decide +kernel
private theorem row10_verified : fullRowCheck 10=true := by decide +kernel
private theorem row11_verified : fullRowCheck 11=true := by decide +kernel
private theorem row12_verified : fullRowCheck 12=true := by decide +kernel
private theorem row13_verified : fullRowCheck 13=true := by decide +kernel
private theorem row14_verified : fullRowCheck 14=true := by decide +kernel
private theorem row15_verified : fullRowCheck 15=true := by decide +kernel
private theorem row16_verified : fullRowCheck 16=true := by decide +kernel
private theorem row17_verified : fullRowCheck 17=true := by decide +kernel
private theorem row18_verified : fullRowCheck 18=true := by decide +kernel
private theorem row19_verified : fullRowCheck 19=true := by decide +kernel
private theorem row20_verified : fullRowCheck 20=true := by decide +kernel
private theorem row21_verified : fullRowCheck 21=true := by decide +kernel
private theorem row22_verified : fullRowCheck 22=true := by decide +kernel
private theorem row23_verified : fullRowCheck 23=true := by decide +kernel
private theorem row24_verified : fullRowCheck 24=true := by decide +kernel
private theorem row25_verified : fullRowCheck 25=true := by decide +kernel
private theorem row26_verified : fullRowCheck 26=true := by decide +kernel
private theorem row27_verified : fullRowCheck 27=true := by decide +kernel
private theorem row28_verified : fullRowCheck 28=true := by decide +kernel
private theorem row29_verified : fullRowCheck 29=true := by decide +kernel
private theorem row30_verified : fullRowCheck 30=true := by decide +kernel
private theorem row31_verified : fullRowCheck 31=true := by decide +kernel
private theorem row32_verified : fullRowCheck 32=true := by decide +kernel
private theorem row33_verified : fullRowCheck 33=true := by decide +kernel
private theorem row34_verified : fullRowCheck 34=true := by decide +kernel
private theorem row35_verified : fullRowCheck 35=true := by decide +kernel
private theorem row36_verified : fullRowCheck 36=true := by decide +kernel
private theorem row37_verified : fullRowCheck 37=true := by decide +kernel
private theorem row38_verified : fullRowCheck 38=true := by decide +kernel
private theorem row39_verified : fullRowCheck 39=true := by decide +kernel
private theorem row40_verified : fullRowCheck 40=true := by decide +kernel
private theorem row41_verified : fullRowCheck 41=true := by decide +kernel
private theorem row42_verified : fullRowCheck 42=true := by decide +kernel
private theorem row43_verified : fullRowCheck 43=true := by decide +kernel
private theorem row44_verified : fullRowCheck 44=true := by decide +kernel
private theorem row45_verified : fullRowCheck 45=true := by decide +kernel
private theorem row46_verified : fullRowCheck 46=true := by decide +kernel
private theorem row47_verified : fullRowCheck 47=true := by decide +kernel
private theorem row48_verified : fullRowCheck 48=true := by decide +kernel
private theorem row49_verified : fullRowCheck 49=true := by decide +kernel
private theorem row50_verified : fullRowCheck 50=true := by decide +kernel
private theorem row51_verified : fullRowCheck 51=true := by decide +kernel
private theorem row52_verified : fullRowCheck 52=true := by decide +kernel
private theorem row53_verified : fullRowCheck 53=true := by decide +kernel
private theorem row54_verified : fullRowCheck 54=true := by decide +kernel
private theorem row55_verified : fullRowCheck 55=true := by decide +kernel
private theorem row56_verified : fullRowCheck 56=true := by decide +kernel
private theorem row57_verified : fullRowCheck 57=true := by decide +kernel
private theorem row58_verified : fullRowCheck 58=true := by decide +kernel
private theorem row59_verified : fullRowCheck 59=true := by decide +kernel
private theorem row60_verified : fullRowCheck 60=true := by decide +kernel
private theorem row61_verified : fullRowCheck 61=true := by decide +kernel
private theorem row62_verified : fullRowCheck 62=true := by decide +kernel
private theorem row63_verified : fullRowCheck 63=true := by decide +kernel
private theorem row64_verified : fullRowCheck 64=true := by decide +kernel
private theorem row65_verified : fullRowCheck 65=true := by decide +kernel
private theorem row66_verified : fullRowCheck 66=true := by decide +kernel
private theorem row67_verified : fullRowCheck 67=true := by decide +kernel
private theorem row68_verified : fullRowCheck 68=true := by decide +kernel
private theorem row69_verified : fullRowCheck 69=true := by decide +kernel
private theorem row70_verified : fullRowCheck 70=true := by decide +kernel
private theorem row71_verified : fullRowCheck 71=true := by decide +kernel
private theorem row72_verified : fullRowCheck 72=true := by decide +kernel
private theorem row73_verified : fullRowCheck 73=true := by decide +kernel
private theorem row74_verified : fullRowCheck 74=true := by decide +kernel
private theorem row75_verified : fullRowCheck 75=true := by decide +kernel
private theorem row76_verified : fullRowCheck 76=true := by decide +kernel
private theorem row77_verified : fullRowCheck 77=true := by decide +kernel
private theorem row78_verified : fullRowCheck 78=true := by decide +kernel
private theorem row79_verified : fullRowCheck 79=true := by decide +kernel
private theorem row80_verified : fullRowCheck 80=true := by decide +kernel
private theorem row81_verified : fullRowCheck 81=true := by decide +kernel
private theorem row82_verified : fullRowCheck 82=true := by decide +kernel
private theorem row83_verified : fullRowCheck 83=true := by decide +kernel
private theorem row84_verified : fullRowCheck 84=true := by decide +kernel
private theorem row85_verified : fullRowCheck 85=true := by decide +kernel
private theorem row86_verified : fullRowCheck 86=true := by decide +kernel
private theorem row87_verified : fullRowCheck 87=true := by decide +kernel
private theorem row88_verified : fullRowCheck 88=true := by decide +kernel
private theorem row89_verified : fullRowCheck 89=true := by decide +kernel
private theorem row90_verified : fullRowCheck 90=true := by decide +kernel
private theorem row91_verified : fullRowCheck 91=true := by decide +kernel
private theorem row92_verified : fullRowCheck 92=true := by decide +kernel
private theorem row93_verified : fullRowCheck 93=true := by decide +kernel
private theorem row94_verified : fullRowCheck 94=true := by decide +kernel
private theorem row95_verified : fullRowCheck 95=true := by decide +kernel
private theorem row96_verified : fullRowCheck 96=true := by decide +kernel
private theorem row97_verified : fullRowCheck 97=true := by decide +kernel
private theorem row98_verified : fullRowCheck 98=true := by decide +kernel
private theorem row99_verified : fullRowCheck 99=true := by decide +kernel
private theorem row100_verified : fullRowCheck 100=true := by decide +kernel
private theorem row101_verified : fullRowCheck 101=true := by decide +kernel
private theorem row102_verified : fullRowCheck 102=true := by decide +kernel
private theorem row103_verified : fullRowCheck 103=true := by decide +kernel
private theorem row104_verified : fullRowCheck 104=true := by decide +kernel
private theorem row105_verified : fullRowCheck 105=true := by decide +kernel
private theorem row106_verified : fullRowCheck 106=true := by decide +kernel
private theorem row107_verified : fullRowCheck 107=true := by decide +kernel
private theorem row108_verified : fullRowCheck 108=true := by decide +kernel
private theorem row109_verified : fullRowCheck 109=true := by decide +kernel
private theorem row110_verified : fullRowCheck 110=true := by decide +kernel
private theorem row111_verified : fullRowCheck 111=true := by decide +kernel
private theorem row112_verified : fullRowCheck 112=true := by decide +kernel
private theorem row113_verified : fullRowCheck 113=true := by decide +kernel
private theorem row114_verified : fullRowCheck 114=true := by decide +kernel
private theorem row115_verified : fullRowCheck 115=true := by decide +kernel
private theorem row116_verified : fullRowCheck 116=true := by decide +kernel
private theorem row117_verified : fullRowCheck 117=true := by decide +kernel
private theorem row118_verified : fullRowCheck 118=true := by decide +kernel
private theorem row119_verified : fullRowCheck 119=true := by decide +kernel
private theorem row120_verified : fullRowCheck 120=true := by decide +kernel
private theorem row121_verified : fullRowCheck 121=true := by decide +kernel
private theorem row122_verified : fullRowCheck 122=true := by decide +kernel
private theorem row123_verified : fullRowCheck 123=true := by decide +kernel
private theorem row124_verified : fullRowCheck 124=true := by decide +kernel
private theorem row125_verified : fullRowCheck 125=true := by decide +kernel
private theorem row126_verified : fullRowCheck 126=true := by decide +kernel
private theorem row127_verified : fullRowCheck 127=true := by decide +kernel
private theorem row128_verified : fullRowCheck 128=true := by decide +kernel
private theorem row129_verified : fullRowCheck 129=true := by decide +kernel
private theorem row130_verified : fullRowCheck 130=true := by decide +kernel
private theorem row131_verified : fullRowCheck 131=true := by decide +kernel
private theorem row132_verified : fullRowCheck 132=true := by decide +kernel
private theorem row133_verified : fullRowCheck 133=true := by decide +kernel
private theorem row134_verified : fullRowCheck 134=true := by decide +kernel
private theorem row135_verified : fullRowCheck 135=true := by decide +kernel
private theorem row136_verified : fullRowCheck 136=true := by decide +kernel
private theorem row137_verified : fullRowCheck 137=true := by decide +kernel
private theorem row138_verified : fullRowCheck 138=true := by decide +kernel
private theorem row139_verified : fullRowCheck 139=true := by decide +kernel
private theorem row140_verified : fullRowCheck 140=true := by decide +kernel
private theorem row141_verified : fullRowCheck 141=true := by decide +kernel
private theorem row142_verified : fullRowCheck 142=true := by decide +kernel
private theorem row143_verified : fullRowCheck 143=true := by decide +kernel
private theorem row144_verified : fullRowCheck 144=true := by decide +kernel
private theorem row145_verified : fullRowCheck 145=true := by decide +kernel
private theorem row146_verified : fullRowCheck 146=true := by decide +kernel
private theorem row147_verified : fullRowCheck 147=true := by decide +kernel
private theorem row148_verified : fullRowCheck 148=true := by decide +kernel
private theorem row149_verified : fullRowCheck 149=true := by decide +kernel
private theorem row150_verified : fullRowCheck 150=true := by decide +kernel
private theorem row151_verified : fullRowCheck 151=true := by decide +kernel
private theorem row152_verified : fullRowCheck 152=true := by decide +kernel
private theorem row153_verified : fullRowCheck 153=true := by decide +kernel
private theorem row154_verified : fullRowCheck 154=true := by decide +kernel
private theorem row155_verified : fullRowCheck 155=true := by decide +kernel
private theorem row156_verified : fullRowCheck 156=true := by decide +kernel
private theorem row157_verified : fullRowCheck 157=true := by decide +kernel
private theorem row158_verified : fullRowCheck 158=true := by decide +kernel
private theorem row159_verified : fullRowCheck 159=true := by decide +kernel
private theorem row160_verified : fullRowCheck 160=true := by decide +kernel
private theorem row161_verified : fullRowCheck 161=true := by decide +kernel
private theorem row162_verified : fullRowCheck 162=true := by decide +kernel
private theorem row163_verified : fullRowCheck 163=true := by decide +kernel
private theorem row164_verified : fullRowCheck 164=true := by decide +kernel
private theorem row165_verified : fullRowCheck 165=true := by decide +kernel
private theorem row166_verified : fullRowCheck 166=true := by decide +kernel
private theorem row167_verified : fullRowCheck 167=true := by decide +kernel
private theorem row168_verified : fullRowCheck 168=true := by decide +kernel
private theorem row169_verified : fullRowCheck 169=true := by decide +kernel
private theorem row170_verified : fullRowCheck 170=true := by decide +kernel
private theorem row171_verified : fullRowCheck 171=true := by decide +kernel
private theorem row172_verified : fullRowCheck 172=true := by decide +kernel
private theorem row173_verified : fullRowCheck 173=true := by decide +kernel
private theorem row174_verified : fullRowCheck 174=true := by decide +kernel
private theorem row175_verified : fullRowCheck 175=true := by decide +kernel
private theorem row176_verified : fullRowCheck 176=true := by decide +kernel
private theorem row177_verified : fullRowCheck 177=true := by decide +kernel
private theorem row178_verified : fullRowCheck 178=true := by decide +kernel
private theorem row179_verified : fullRowCheck 179=true := by decide +kernel
private theorem row180_verified : fullRowCheck 180=true := by decide +kernel
private theorem row181_verified : fullRowCheck 181=true := by decide +kernel
private theorem row182_verified : fullRowCheck 182=true := by decide +kernel
private theorem row183_verified : fullRowCheck 183=true := by decide +kernel
private theorem row184_verified : fullRowCheck 184=true := by decide +kernel
private theorem row185_verified : fullRowCheck 185=true := by decide +kernel
private theorem row186_verified : fullRowCheck 186=true := by decide +kernel
private theorem row187_verified : fullRowCheck 187=true := by decide +kernel
private theorem row188_verified : fullRowCheck 188=true := by decide +kernel
private theorem row189_verified : fullRowCheck 189=true := by decide +kernel
private theorem row190_verified : fullRowCheck 190=true := by decide +kernel
private theorem row191_verified : fullRowCheck 191=true := by decide +kernel
private theorem row192_verified : fullRowCheck 192=true := by decide +kernel
private theorem row193_verified : fullRowCheck 193=true := by decide +kernel
private theorem row194_verified : fullRowCheck 194=true := by decide +kernel
private theorem row195_verified : fullRowCheck 195=true := by decide +kernel
private theorem row196_verified : fullRowCheck 196=true := by decide +kernel
private theorem row197_verified : fullRowCheck 197=true := by decide +kernel
private theorem row198_verified : fullRowCheck 198=true := by decide +kernel
private theorem row199_verified : fullRowCheck 199=true := by decide +kernel
private theorem row200_verified : fullRowCheck 200=true := by decide +kernel
private theorem row201_verified : fullRowCheck 201=true := by decide +kernel
private theorem row202_verified : fullRowCheck 202=true := by decide +kernel
private theorem row203_verified : fullRowCheck 203=true := by decide +kernel
private theorem row204_verified : fullRowCheck 204=true := by decide +kernel
private theorem row205_verified : fullRowCheck 205=true := by decide +kernel
private theorem row206_verified : fullRowCheck 206=true := by decide +kernel
private theorem row207_verified : fullRowCheck 207=true := by decide +kernel
private theorem row208_verified : fullRowCheck 208=true := by decide +kernel
private theorem row209_verified : fullRowCheck 209=true := by decide +kernel
private theorem row210_verified : fullRowCheck 210=true := by decide +kernel
private theorem row211_verified : fullRowCheck 211=true := by decide +kernel
private theorem row212_verified : fullRowCheck 212=true := by decide +kernel
private theorem row213_verified : fullRowCheck 213=true := by decide +kernel
private theorem row214_verified : fullRowCheck 214=true := by decide +kernel
private theorem row215_verified : fullRowCheck 215=true := by decide +kernel
private theorem row216_verified : fullRowCheck 216=true := by decide +kernel
private theorem row217_verified : fullRowCheck 217=true := by decide +kernel
private theorem row218_verified : fullRowCheck 218=true := by decide +kernel
private theorem row219_verified : fullRowCheck 219=true := by decide +kernel
private theorem row220_verified : fullRowCheck 220=true := by decide +kernel
private theorem row221_verified : fullRowCheck 221=true := by decide +kernel
private theorem row222_verified : fullRowCheck 222=true := by decide +kernel
private theorem row223_verified : fullRowCheck 223=true := by decide +kernel
private theorem row224_verified : fullRowCheck 224=true := by decide +kernel
private theorem row225_verified : fullRowCheck 225=true := by decide +kernel
private theorem row226_verified : fullRowCheck 226=true := by decide +kernel
private theorem row227_verified : fullRowCheck 227=true := by decide +kernel
private theorem row228_verified : fullRowCheck 228=true := by decide +kernel
private theorem row229_verified : fullRowCheck 229=true := by decide +kernel
private theorem row230_verified : fullRowCheck 230=true := by decide +kernel
private theorem row231_verified : fullRowCheck 231=true := by decide +kernel
private theorem row232_verified : fullRowCheck 232=true := by decide +kernel
private theorem row233_verified : fullRowCheck 233=true := by decide +kernel
private theorem row234_verified : fullRowCheck 234=true := by decide +kernel
private theorem row235_verified : fullRowCheck 235=true := by decide +kernel
private theorem row236_verified : fullRowCheck 236=true := by decide +kernel
private theorem row237_verified : fullRowCheck 237=true := by decide +kernel
private theorem row238_verified : fullRowCheck 238=true := by decide +kernel
private theorem row239_verified : fullRowCheck 239=true := by decide +kernel
private theorem row240_verified : fullRowCheck 240=true := by decide +kernel
private theorem row241_verified : fullRowCheck 241=true := by decide +kernel
private theorem row242_verified : fullRowCheck 242=true := by decide +kernel
private theorem row243_verified : fullRowCheck 243=true := by decide +kernel
private theorem row244_verified : fullRowCheck 244=true := by decide +kernel
private theorem coefficient_row0_verified : coefficientRowCheck 0=true := by decide +kernel
private theorem coefficient_row1_verified : coefficientRowCheck 1=true := by decide +kernel
private theorem coefficient_row2_verified : coefficientRowCheck 2=true := by decide +kernel
private theorem coefficient_row3_verified : coefficientRowCheck 3=true := by decide +kernel
private theorem coefficient_row4_verified : coefficientRowCheck 4=true := by decide +kernel
private theorem coefficient_row5_verified : coefficientRowCheck 5=true := by decide +kernel
private theorem coefficient_row6_verified : coefficientRowCheck 6=true := by decide +kernel
private theorem coefficient_row7_verified : coefficientRowCheck 7=true := by decide +kernel
private theorem coefficient_row8_verified : coefficientRowCheck 8=true := by decide +kernel
private theorem coefficient_row9_verified : coefficientRowCheck 9=true := by decide +kernel
private theorem coefficient_row10_verified : coefficientRowCheck 10=true := by decide +kernel
private theorem coefficient_row11_verified : coefficientRowCheck 11=true := by decide +kernel
private theorem coefficient_row12_verified : coefficientRowCheck 12=true := by decide +kernel
private theorem coefficient_row13_verified : coefficientRowCheck 13=true := by decide +kernel
private theorem coefficient_row14_verified : coefficientRowCheck 14=true := by decide +kernel
private theorem coefficient_row15_verified : coefficientRowCheck 15=true := by decide +kernel
private theorem coefficient_row16_verified : coefficientRowCheck 16=true := by decide +kernel
private theorem coefficient_row17_verified : coefficientRowCheck 17=true := by decide +kernel
private theorem coefficient_row18_verified : coefficientRowCheck 18=true := by decide +kernel
private theorem coefficient_row19_verified : coefficientRowCheck 19=true := by decide +kernel
private theorem coefficient_row20_verified : coefficientRowCheck 20=true := by decide +kernel
private theorem coefficient_row21_verified : coefficientRowCheck 21=true := by decide +kernel
private theorem coefficient_row22_verified : coefficientRowCheck 22=true := by decide +kernel
private theorem coefficient_row23_verified : coefficientRowCheck 23=true := by decide +kernel
private theorem coefficient_row24_verified : coefficientRowCheck 24=true := by decide +kernel
private theorem coefficient_row25_verified : coefficientRowCheck 25=true := by decide +kernel
private theorem coefficient_row26_verified : coefficientRowCheck 26=true := by decide +kernel
private theorem coefficient_row27_verified : coefficientRowCheck 27=true := by decide +kernel
private theorem coefficient_row28_verified : coefficientRowCheck 28=true := by decide +kernel
private theorem coefficient_row29_verified : coefficientRowCheck 29=true := by decide +kernel
private theorem coefficient_row30_verified : coefficientRowCheck 30=true := by decide +kernel
private theorem coefficient_row31_verified : coefficientRowCheck 31=true := by decide +kernel
private theorem coefficient_row32_verified : coefficientRowCheck 32=true := by decide +kernel
private theorem coefficient_row33_verified : coefficientRowCheck 33=true := by decide +kernel
private theorem coefficient_row34_verified : coefficientRowCheck 34=true := by decide +kernel
private theorem coefficient_row35_verified : coefficientRowCheck 35=true := by decide +kernel
private theorem coefficient_row36_verified : coefficientRowCheck 36=true := by decide +kernel
private theorem coefficient_row37_verified : coefficientRowCheck 37=true := by decide +kernel
private theorem coefficient_row38_verified : coefficientRowCheck 38=true := by decide +kernel
private theorem coefficient_row39_verified : coefficientRowCheck 39=true := by decide +kernel
private theorem coefficient_row40_verified : coefficientRowCheck 40=true := by decide +kernel
private theorem coefficient_row41_verified : coefficientRowCheck 41=true := by decide +kernel
private theorem coefficient_row42_verified : coefficientRowCheck 42=true := by decide +kernel
private theorem coefficient_row43_verified : coefficientRowCheck 43=true := by decide +kernel
private theorem coefficient_row44_verified : coefficientRowCheck 44=true := by decide +kernel
private theorem coefficient_row45_verified : coefficientRowCheck 45=true := by decide +kernel
private theorem coefficient_row46_verified : coefficientRowCheck 46=true := by decide +kernel
private theorem coefficient_row47_verified : coefficientRowCheck 47=true := by decide +kernel
private theorem coefficient_row48_verified : coefficientRowCheck 48=true := by decide +kernel
private theorem coefficient_row49_verified : coefficientRowCheck 49=true := by decide +kernel
private theorem coefficient_row50_verified : coefficientRowCheck 50=true := by decide +kernel
private theorem coefficient_row51_verified : coefficientRowCheck 51=true := by decide +kernel
private theorem coefficient_row52_verified : coefficientRowCheck 52=true := by decide +kernel
private theorem coefficient_row53_verified : coefficientRowCheck 53=true := by decide +kernel
private theorem coefficient_row54_verified : coefficientRowCheck 54=true := by decide +kernel
private theorem coefficient_row55_verified : coefficientRowCheck 55=true := by decide +kernel
private theorem coefficient_row56_verified : coefficientRowCheck 56=true := by decide +kernel
private theorem coefficient_row57_verified : coefficientRowCheck 57=true := by decide +kernel
private theorem coefficient_row58_verified : coefficientRowCheck 58=true := by decide +kernel
private theorem coefficient_row59_verified : coefficientRowCheck 59=true := by decide +kernel
private theorem coefficient_row60_verified : coefficientRowCheck 60=true := by decide +kernel
private theorem coefficient_row61_verified : coefficientRowCheck 61=true := by decide +kernel
private theorem coefficient_row62_verified : coefficientRowCheck 62=true := by decide +kernel
private theorem coefficient_row63_verified : coefficientRowCheck 63=true := by decide +kernel
private theorem coefficient_row64_verified : coefficientRowCheck 64=true := by decide +kernel
private theorem coefficient_row65_verified : coefficientRowCheck 65=true := by decide +kernel
private theorem coefficient_row66_verified : coefficientRowCheck 66=true := by decide +kernel
private theorem coefficient_row67_verified : coefficientRowCheck 67=true := by decide +kernel
private theorem coefficient_row68_verified : coefficientRowCheck 68=true := by decide +kernel
private theorem coefficient_row69_verified : coefficientRowCheck 69=true := by decide +kernel
private theorem coefficient_row70_verified : coefficientRowCheck 70=true := by decide +kernel
private theorem coefficient_row71_verified : coefficientRowCheck 71=true := by decide +kernel
private theorem coefficient_row72_verified : coefficientRowCheck 72=true := by decide +kernel
private theorem coefficient_row73_verified : coefficientRowCheck 73=true := by decide +kernel
private theorem coefficient_row74_verified : coefficientRowCheck 74=true := by decide +kernel
private theorem coefficient_row75_verified : coefficientRowCheck 75=true := by decide +kernel
private theorem coefficient_row76_verified : coefficientRowCheck 76=true := by decide +kernel
private theorem coefficient_row77_verified : coefficientRowCheck 77=true := by decide +kernel
private theorem coefficient_row78_verified : coefficientRowCheck 78=true := by decide +kernel
private theorem coefficient_row79_verified : coefficientRowCheck 79=true := by decide +kernel
private theorem coefficient_row80_verified : coefficientRowCheck 80=true := by decide +kernel
private theorem coefficient_row81_verified : coefficientRowCheck 81=true := by decide +kernel
private theorem coefficient_row82_verified : coefficientRowCheck 82=true := by decide +kernel
private theorem coefficient_row83_verified : coefficientRowCheck 83=true := by decide +kernel
private theorem coefficient_row84_verified : coefficientRowCheck 84=true := by decide +kernel
private theorem coefficient_row85_verified : coefficientRowCheck 85=true := by decide +kernel
private theorem coefficient_row86_verified : coefficientRowCheck 86=true := by decide +kernel
private theorem coefficient_row87_verified : coefficientRowCheck 87=true := by decide +kernel
private theorem coefficient_row88_verified : coefficientRowCheck 88=true := by decide +kernel
private theorem coefficient_row89_verified : coefficientRowCheck 89=true := by decide +kernel
private theorem coefficient_row90_verified : coefficientRowCheck 90=true := by decide +kernel
private theorem coefficient_row91_verified : coefficientRowCheck 91=true := by decide +kernel
private theorem coefficient_row92_verified : coefficientRowCheck 92=true := by decide +kernel
private theorem coefficient_row93_verified : coefficientRowCheck 93=true := by decide +kernel
private theorem coefficient_row94_verified : coefficientRowCheck 94=true := by decide +kernel
private theorem coefficient_row95_verified : coefficientRowCheck 95=true := by decide +kernel
private theorem coefficient_row96_verified : coefficientRowCheck 96=true := by decide +kernel
private theorem coefficient_row97_verified : coefficientRowCheck 97=true := by decide +kernel
private theorem coefficient_row98_verified : coefficientRowCheck 98=true := by decide +kernel
private theorem coefficient_row99_verified : coefficientRowCheck 99=true := by decide +kernel
private theorem coefficient_row100_verified : coefficientRowCheck 100=true := by decide +kernel
private theorem coefficient_row101_verified : coefficientRowCheck 101=true := by decide +kernel
private theorem coefficient_row102_verified : coefficientRowCheck 102=true := by decide +kernel
private theorem coefficient_row103_verified : coefficientRowCheck 103=true := by decide +kernel
private theorem coefficient_row104_verified : coefficientRowCheck 104=true := by decide +kernel
private theorem coefficient_row105_verified : coefficientRowCheck 105=true := by decide +kernel
private theorem coefficient_row106_verified : coefficientRowCheck 106=true := by decide +kernel
private theorem coefficient_row107_verified : coefficientRowCheck 107=true := by decide +kernel
private theorem coefficient_row108_verified : coefficientRowCheck 108=true := by decide +kernel
private theorem coefficient_row109_verified : coefficientRowCheck 109=true := by decide +kernel
private theorem coefficient_row110_verified : coefficientRowCheck 110=true := by decide +kernel
private theorem coefficient_row111_verified : coefficientRowCheck 111=true := by decide +kernel
private theorem coefficient_row112_verified : coefficientRowCheck 112=true := by decide +kernel
private theorem coefficient_row113_verified : coefficientRowCheck 113=true := by decide +kernel
private theorem coefficient_row114_verified : coefficientRowCheck 114=true := by decide +kernel
private theorem coefficient_row115_verified : coefficientRowCheck 115=true := by decide +kernel
private theorem coefficient_row116_verified : coefficientRowCheck 116=true := by decide +kernel
private theorem coefficient_row117_verified : coefficientRowCheck 117=true := by decide +kernel
private theorem coefficient_row118_verified : coefficientRowCheck 118=true := by decide +kernel
private theorem coefficient_row119_verified : coefficientRowCheck 119=true := by decide +kernel
private theorem coefficient_row120_verified : coefficientRowCheck 120=true := by decide +kernel
private theorem coefficient_row121_verified : coefficientRowCheck 121=true := by decide +kernel
private theorem coefficient_row122_verified : coefficientRowCheck 122=true := by decide +kernel
private theorem coefficient_row123_verified : coefficientRowCheck 123=true := by decide +kernel
private theorem coefficient_row124_verified : coefficientRowCheck 124=true := by decide +kernel
private theorem coefficient_row125_verified : coefficientRowCheck 125=true := by decide +kernel
private theorem coefficient_row126_verified : coefficientRowCheck 126=true := by decide +kernel
private theorem coefficient_row127_verified : coefficientRowCheck 127=true := by decide +kernel
private theorem coefficient_row128_verified : coefficientRowCheck 128=true := by decide +kernel
private theorem coefficient_row129_verified : coefficientRowCheck 129=true := by decide +kernel
private theorem coefficient_row130_verified : coefficientRowCheck 130=true := by decide +kernel
private theorem coefficient_row131_verified : coefficientRowCheck 131=true := by decide +kernel
private theorem coefficient_row132_verified : coefficientRowCheck 132=true := by decide +kernel
private theorem coefficient_row133_verified : coefficientRowCheck 133=true := by decide +kernel
private theorem coefficient_row134_verified : coefficientRowCheck 134=true := by decide +kernel
private theorem coefficient_row135_verified : coefficientRowCheck 135=true := by decide +kernel
private theorem coefficient_row136_verified : coefficientRowCheck 136=true := by decide +kernel
private theorem coefficient_row137_verified : coefficientRowCheck 137=true := by decide +kernel
private theorem coefficient_row138_verified : coefficientRowCheck 138=true := by decide +kernel
private theorem coefficient_row139_verified : coefficientRowCheck 139=true := by decide +kernel
private theorem coefficient_row140_verified : coefficientRowCheck 140=true := by decide +kernel
private theorem coefficient_row141_verified : coefficientRowCheck 141=true := by decide +kernel
private theorem coefficient_row142_verified : coefficientRowCheck 142=true := by decide +kernel
private theorem coefficient_row143_verified : coefficientRowCheck 143=true := by decide +kernel
private theorem coefficient_row144_verified : coefficientRowCheck 144=true := by decide +kernel
private theorem coefficient_row145_verified : coefficientRowCheck 145=true := by decide +kernel
private theorem coefficient_row146_verified : coefficientRowCheck 146=true := by decide +kernel
private theorem coefficient_row147_verified : coefficientRowCheck 147=true := by decide +kernel
private theorem coefficient_row148_verified : coefficientRowCheck 148=true := by decide +kernel
private theorem coefficient_row149_verified : coefficientRowCheck 149=true := by decide +kernel
private theorem coefficient_row150_verified : coefficientRowCheck 150=true := by decide +kernel
private theorem coefficient_row151_verified : coefficientRowCheck 151=true := by decide +kernel
private theorem coefficient_row152_verified : coefficientRowCheck 152=true := by decide +kernel
private theorem coefficient_row153_verified : coefficientRowCheck 153=true := by decide +kernel
private theorem coefficient_row154_verified : coefficientRowCheck 154=true := by decide +kernel
private theorem coefficient_row155_verified : coefficientRowCheck 155=true := by decide +kernel
private theorem coefficient_row156_verified : coefficientRowCheck 156=true := by decide +kernel
private theorem coefficient_row157_verified : coefficientRowCheck 157=true := by decide +kernel
private theorem coefficient_row158_verified : coefficientRowCheck 158=true := by decide +kernel
private theorem coefficient_row159_verified : coefficientRowCheck 159=true := by decide +kernel
private theorem coefficient_row160_verified : coefficientRowCheck 160=true := by decide +kernel
private theorem coefficient_row161_verified : coefficientRowCheck 161=true := by decide +kernel
private theorem coefficient_row162_verified : coefficientRowCheck 162=true := by decide +kernel
private theorem coefficient_row163_verified : coefficientRowCheck 163=true := by decide +kernel
private theorem coefficient_row164_verified : coefficientRowCheck 164=true := by decide +kernel
private theorem coefficient_row165_verified : coefficientRowCheck 165=true := by decide +kernel
private theorem coefficient_row166_verified : coefficientRowCheck 166=true := by decide +kernel
private theorem coefficient_row167_verified : coefficientRowCheck 167=true := by decide +kernel
private theorem coefficient_row168_verified : coefficientRowCheck 168=true := by decide +kernel
private theorem coefficient_row169_verified : coefficientRowCheck 169=true := by decide +kernel
private theorem coefficient_row170_verified : coefficientRowCheck 170=true := by decide +kernel
private theorem coefficient_row171_verified : coefficientRowCheck 171=true := by decide +kernel
private theorem coefficient_row172_verified : coefficientRowCheck 172=true := by decide +kernel
private theorem coefficient_row173_verified : coefficientRowCheck 173=true := by decide +kernel
private theorem coefficient_row174_verified : coefficientRowCheck 174=true := by decide +kernel
private theorem coefficient_row175_verified : coefficientRowCheck 175=true := by decide +kernel
private theorem coefficient_row176_verified : coefficientRowCheck 176=true := by decide +kernel
private theorem coefficient_row177_verified : coefficientRowCheck 177=true := by decide +kernel
private theorem coefficient_row178_verified : coefficientRowCheck 178=true := by decide +kernel
private theorem coefficient_row179_verified : coefficientRowCheck 179=true := by decide +kernel
private theorem coefficient_row180_verified : coefficientRowCheck 180=true := by decide +kernel
private theorem coefficient_row181_verified : coefficientRowCheck 181=true := by decide +kernel
private theorem coefficient_row182_verified : coefficientRowCheck 182=true := by decide +kernel
private theorem coefficient_row183_verified : coefficientRowCheck 183=true := by decide +kernel
private theorem coefficient_row184_verified : coefficientRowCheck 184=true := by decide +kernel
private theorem coefficient_row185_verified : coefficientRowCheck 185=true := by decide +kernel
private theorem coefficient_row186_verified : coefficientRowCheck 186=true := by decide +kernel
private theorem coefficient_row187_verified : coefficientRowCheck 187=true := by decide +kernel
private theorem coefficient_row188_verified : coefficientRowCheck 188=true := by decide +kernel
private theorem coefficient_row189_verified : coefficientRowCheck 189=true := by decide +kernel
private theorem coefficient_row190_verified : coefficientRowCheck 190=true := by decide +kernel
private theorem coefficient_row191_verified : coefficientRowCheck 191=true := by decide +kernel
private theorem coefficient_row192_verified : coefficientRowCheck 192=true := by decide +kernel
private theorem coefficient_row193_verified : coefficientRowCheck 193=true := by decide +kernel
private theorem coefficient_row194_verified : coefficientRowCheck 194=true := by decide +kernel
private theorem coefficient_row195_verified : coefficientRowCheck 195=true := by decide +kernel
private theorem coefficient_row196_verified : coefficientRowCheck 196=true := by decide +kernel
private theorem coefficient_row197_verified : coefficientRowCheck 197=true := by decide +kernel
private theorem coefficient_row198_verified : coefficientRowCheck 198=true := by decide +kernel
private theorem coefficient_row199_verified : coefficientRowCheck 199=true := by decide +kernel
private theorem coefficient_row200_verified : coefficientRowCheck 200=true := by decide +kernel
private theorem coefficient_row201_verified : coefficientRowCheck 201=true := by decide +kernel
private theorem coefficient_row202_verified : coefficientRowCheck 202=true := by decide +kernel
private theorem coefficient_row203_verified : coefficientRowCheck 203=true := by decide +kernel
private theorem coefficient_row204_verified : coefficientRowCheck 204=true := by decide +kernel
private theorem coefficient_row205_verified : coefficientRowCheck 205=true := by decide +kernel
private theorem coefficient_row206_verified : coefficientRowCheck 206=true := by decide +kernel
private theorem coefficient_row207_verified : coefficientRowCheck 207=true := by decide +kernel
private theorem coefficient_row208_verified : coefficientRowCheck 208=true := by decide +kernel
private theorem coefficient_row209_verified : coefficientRowCheck 209=true := by decide +kernel
private theorem coefficient_row210_verified : coefficientRowCheck 210=true := by decide +kernel
private theorem coefficient_row211_verified : coefficientRowCheck 211=true := by decide +kernel
private theorem coefficient_row212_verified : coefficientRowCheck 212=true := by decide +kernel
private theorem coefficient_row213_verified : coefficientRowCheck 213=true := by decide +kernel
private theorem coefficient_row214_verified : coefficientRowCheck 214=true := by decide +kernel
private theorem coefficient_row215_verified : coefficientRowCheck 215=true := by decide +kernel
private theorem coefficient_row216_verified : coefficientRowCheck 216=true := by decide +kernel
private theorem coefficient_row217_verified : coefficientRowCheck 217=true := by decide +kernel
private theorem coefficient_row218_verified : coefficientRowCheck 218=true := by decide +kernel
private theorem coefficient_row219_verified : coefficientRowCheck 219=true := by decide +kernel
private theorem coefficient_row220_verified : coefficientRowCheck 220=true := by decide +kernel
private theorem coefficient_row221_verified : coefficientRowCheck 221=true := by decide +kernel
private theorem coefficient_row222_verified : coefficientRowCheck 222=true := by decide +kernel
private theorem coefficient_row223_verified : coefficientRowCheck 223=true := by decide +kernel
private theorem coefficient_row224_verified : coefficientRowCheck 224=true := by decide +kernel
private theorem coefficient_row225_verified : coefficientRowCheck 225=true := by decide +kernel
private theorem coefficient_row226_verified : coefficientRowCheck 226=true := by decide +kernel
private theorem coefficient_row227_verified : coefficientRowCheck 227=true := by decide +kernel
private theorem coefficient_row228_verified : coefficientRowCheck 228=true := by decide +kernel
private theorem coefficient_row229_verified : coefficientRowCheck 229=true := by decide +kernel
private theorem coefficient_row230_verified : coefficientRowCheck 230=true := by decide +kernel
private theorem coefficient_row231_verified : coefficientRowCheck 231=true := by decide +kernel
private theorem coefficient_row232_verified : coefficientRowCheck 232=true := by decide +kernel
private theorem coefficient_row233_verified : coefficientRowCheck 233=true := by decide +kernel
private theorem coefficient_row234_verified : coefficientRowCheck 234=true := by decide +kernel
private theorem coefficient_row235_verified : coefficientRowCheck 235=true := by decide +kernel
private theorem coefficient_row236_verified : coefficientRowCheck 236=true := by decide +kernel
private theorem coefficient_row237_verified : coefficientRowCheck 237=true := by decide +kernel
private theorem coefficient_row238_verified : coefficientRowCheck 238=true := by decide +kernel
private theorem coefficient_row239_verified : coefficientRowCheck 239=true := by decide +kernel
private theorem coefficient_row240_verified : coefficientRowCheck 240=true := by decide +kernel
private theorem coefficient_row241_verified : coefficientRowCheck 241=true := by decide +kernel
private theorem coefficient_row242_verified : coefficientRowCheck 242=true := by decide +kernel
private theorem coefficient_row243_verified : coefficientRowCheck 243=true := by decide +kernel
private theorem coefficient_row244_verified : coefficientRowCheck 244=true := by decide +kernel

private theorem all_rows_checked (i : Fin 245) : fullRowCheck i.val=true := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact row0_verified
  · exact row1_verified
  · exact row2_verified
  · exact row3_verified
  · exact row4_verified
  · exact row5_verified
  · exact row6_verified
  · exact row7_verified
  · exact row8_verified
  · exact row9_verified
  · exact row10_verified
  · exact row11_verified
  · exact row12_verified
  · exact row13_verified
  · exact row14_verified
  · exact row15_verified
  · exact row16_verified
  · exact row17_verified
  · exact row18_verified
  · exact row19_verified
  · exact row20_verified
  · exact row21_verified
  · exact row22_verified
  · exact row23_verified
  · exact row24_verified
  · exact row25_verified
  · exact row26_verified
  · exact row27_verified
  · exact row28_verified
  · exact row29_verified
  · exact row30_verified
  · exact row31_verified
  · exact row32_verified
  · exact row33_verified
  · exact row34_verified
  · exact row35_verified
  · exact row36_verified
  · exact row37_verified
  · exact row38_verified
  · exact row39_verified
  · exact row40_verified
  · exact row41_verified
  · exact row42_verified
  · exact row43_verified
  · exact row44_verified
  · exact row45_verified
  · exact row46_verified
  · exact row47_verified
  · exact row48_verified
  · exact row49_verified
  · exact row50_verified
  · exact row51_verified
  · exact row52_verified
  · exact row53_verified
  · exact row54_verified
  · exact row55_verified
  · exact row56_verified
  · exact row57_verified
  · exact row58_verified
  · exact row59_verified
  · exact row60_verified
  · exact row61_verified
  · exact row62_verified
  · exact row63_verified
  · exact row64_verified
  · exact row65_verified
  · exact row66_verified
  · exact row67_verified
  · exact row68_verified
  · exact row69_verified
  · exact row70_verified
  · exact row71_verified
  · exact row72_verified
  · exact row73_verified
  · exact row74_verified
  · exact row75_verified
  · exact row76_verified
  · exact row77_verified
  · exact row78_verified
  · exact row79_verified
  · exact row80_verified
  · exact row81_verified
  · exact row82_verified
  · exact row83_verified
  · exact row84_verified
  · exact row85_verified
  · exact row86_verified
  · exact row87_verified
  · exact row88_verified
  · exact row89_verified
  · exact row90_verified
  · exact row91_verified
  · exact row92_verified
  · exact row93_verified
  · exact row94_verified
  · exact row95_verified
  · exact row96_verified
  · exact row97_verified
  · exact row98_verified
  · exact row99_verified
  · exact row100_verified
  · exact row101_verified
  · exact row102_verified
  · exact row103_verified
  · exact row104_verified
  · exact row105_verified
  · exact row106_verified
  · exact row107_verified
  · exact row108_verified
  · exact row109_verified
  · exact row110_verified
  · exact row111_verified
  · exact row112_verified
  · exact row113_verified
  · exact row114_verified
  · exact row115_verified
  · exact row116_verified
  · exact row117_verified
  · exact row118_verified
  · exact row119_verified
  · exact row120_verified
  · exact row121_verified
  · exact row122_verified
  · exact row123_verified
  · exact row124_verified
  · exact row125_verified
  · exact row126_verified
  · exact row127_verified
  · exact row128_verified
  · exact row129_verified
  · exact row130_verified
  · exact row131_verified
  · exact row132_verified
  · exact row133_verified
  · exact row134_verified
  · exact row135_verified
  · exact row136_verified
  · exact row137_verified
  · exact row138_verified
  · exact row139_verified
  · exact row140_verified
  · exact row141_verified
  · exact row142_verified
  · exact row143_verified
  · exact row144_verified
  · exact row145_verified
  · exact row146_verified
  · exact row147_verified
  · exact row148_verified
  · exact row149_verified
  · exact row150_verified
  · exact row151_verified
  · exact row152_verified
  · exact row153_verified
  · exact row154_verified
  · exact row155_verified
  · exact row156_verified
  · exact row157_verified
  · exact row158_verified
  · exact row159_verified
  · exact row160_verified
  · exact row161_verified
  · exact row162_verified
  · exact row163_verified
  · exact row164_verified
  · exact row165_verified
  · exact row166_verified
  · exact row167_verified
  · exact row168_verified
  · exact row169_verified
  · exact row170_verified
  · exact row171_verified
  · exact row172_verified
  · exact row173_verified
  · exact row174_verified
  · exact row175_verified
  · exact row176_verified
  · exact row177_verified
  · exact row178_verified
  · exact row179_verified
  · exact row180_verified
  · exact row181_verified
  · exact row182_verified
  · exact row183_verified
  · exact row184_verified
  · exact row185_verified
  · exact row186_verified
  · exact row187_verified
  · exact row188_verified
  · exact row189_verified
  · exact row190_verified
  · exact row191_verified
  · exact row192_verified
  · exact row193_verified
  · exact row194_verified
  · exact row195_verified
  · exact row196_verified
  · exact row197_verified
  · exact row198_verified
  · exact row199_verified
  · exact row200_verified
  · exact row201_verified
  · exact row202_verified
  · exact row203_verified
  · exact row204_verified
  · exact row205_verified
  · exact row206_verified
  · exact row207_verified
  · exact row208_verified
  · exact row209_verified
  · exact row210_verified
  · exact row211_verified
  · exact row212_verified
  · exact row213_verified
  · exact row214_verified
  · exact row215_verified
  · exact row216_verified
  · exact row217_verified
  · exact row218_verified
  · exact row219_verified
  · exact row220_verified
  · exact row221_verified
  · exact row222_verified
  · exact row223_verified
  · exact row224_verified
  · exact row225_verified
  · exact row226_verified
  · exact row227_verified
  · exact row228_verified
  · exact row229_verified
  · exact row230_verified
  · exact row231_verified
  · exact row232_verified
  · exact row233_verified
  · exact row234_verified
  · exact row235_verified
  · exact row236_verified
  · exact row237_verified
  · exact row238_verified
  · exact row239_verified
  · exact row240_verified
  · exact row241_verified
  · exact row242_verified
  · exact row243_verified
  · exact row244_verified

private theorem all_coefficients_checked (i : Fin 245) : coefficientRowCheck i.val=true := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact coefficient_row0_verified
  · exact coefficient_row1_verified
  · exact coefficient_row2_verified
  · exact coefficient_row3_verified
  · exact coefficient_row4_verified
  · exact coefficient_row5_verified
  · exact coefficient_row6_verified
  · exact coefficient_row7_verified
  · exact coefficient_row8_verified
  · exact coefficient_row9_verified
  · exact coefficient_row10_verified
  · exact coefficient_row11_verified
  · exact coefficient_row12_verified
  · exact coefficient_row13_verified
  · exact coefficient_row14_verified
  · exact coefficient_row15_verified
  · exact coefficient_row16_verified
  · exact coefficient_row17_verified
  · exact coefficient_row18_verified
  · exact coefficient_row19_verified
  · exact coefficient_row20_verified
  · exact coefficient_row21_verified
  · exact coefficient_row22_verified
  · exact coefficient_row23_verified
  · exact coefficient_row24_verified
  · exact coefficient_row25_verified
  · exact coefficient_row26_verified
  · exact coefficient_row27_verified
  · exact coefficient_row28_verified
  · exact coefficient_row29_verified
  · exact coefficient_row30_verified
  · exact coefficient_row31_verified
  · exact coefficient_row32_verified
  · exact coefficient_row33_verified
  · exact coefficient_row34_verified
  · exact coefficient_row35_verified
  · exact coefficient_row36_verified
  · exact coefficient_row37_verified
  · exact coefficient_row38_verified
  · exact coefficient_row39_verified
  · exact coefficient_row40_verified
  · exact coefficient_row41_verified
  · exact coefficient_row42_verified
  · exact coefficient_row43_verified
  · exact coefficient_row44_verified
  · exact coefficient_row45_verified
  · exact coefficient_row46_verified
  · exact coefficient_row47_verified
  · exact coefficient_row48_verified
  · exact coefficient_row49_verified
  · exact coefficient_row50_verified
  · exact coefficient_row51_verified
  · exact coefficient_row52_verified
  · exact coefficient_row53_verified
  · exact coefficient_row54_verified
  · exact coefficient_row55_verified
  · exact coefficient_row56_verified
  · exact coefficient_row57_verified
  · exact coefficient_row58_verified
  · exact coefficient_row59_verified
  · exact coefficient_row60_verified
  · exact coefficient_row61_verified
  · exact coefficient_row62_verified
  · exact coefficient_row63_verified
  · exact coefficient_row64_verified
  · exact coefficient_row65_verified
  · exact coefficient_row66_verified
  · exact coefficient_row67_verified
  · exact coefficient_row68_verified
  · exact coefficient_row69_verified
  · exact coefficient_row70_verified
  · exact coefficient_row71_verified
  · exact coefficient_row72_verified
  · exact coefficient_row73_verified
  · exact coefficient_row74_verified
  · exact coefficient_row75_verified
  · exact coefficient_row76_verified
  · exact coefficient_row77_verified
  · exact coefficient_row78_verified
  · exact coefficient_row79_verified
  · exact coefficient_row80_verified
  · exact coefficient_row81_verified
  · exact coefficient_row82_verified
  · exact coefficient_row83_verified
  · exact coefficient_row84_verified
  · exact coefficient_row85_verified
  · exact coefficient_row86_verified
  · exact coefficient_row87_verified
  · exact coefficient_row88_verified
  · exact coefficient_row89_verified
  · exact coefficient_row90_verified
  · exact coefficient_row91_verified
  · exact coefficient_row92_verified
  · exact coefficient_row93_verified
  · exact coefficient_row94_verified
  · exact coefficient_row95_verified
  · exact coefficient_row96_verified
  · exact coefficient_row97_verified
  · exact coefficient_row98_verified
  · exact coefficient_row99_verified
  · exact coefficient_row100_verified
  · exact coefficient_row101_verified
  · exact coefficient_row102_verified
  · exact coefficient_row103_verified
  · exact coefficient_row104_verified
  · exact coefficient_row105_verified
  · exact coefficient_row106_verified
  · exact coefficient_row107_verified
  · exact coefficient_row108_verified
  · exact coefficient_row109_verified
  · exact coefficient_row110_verified
  · exact coefficient_row111_verified
  · exact coefficient_row112_verified
  · exact coefficient_row113_verified
  · exact coefficient_row114_verified
  · exact coefficient_row115_verified
  · exact coefficient_row116_verified
  · exact coefficient_row117_verified
  · exact coefficient_row118_verified
  · exact coefficient_row119_verified
  · exact coefficient_row120_verified
  · exact coefficient_row121_verified
  · exact coefficient_row122_verified
  · exact coefficient_row123_verified
  · exact coefficient_row124_verified
  · exact coefficient_row125_verified
  · exact coefficient_row126_verified
  · exact coefficient_row127_verified
  · exact coefficient_row128_verified
  · exact coefficient_row129_verified
  · exact coefficient_row130_verified
  · exact coefficient_row131_verified
  · exact coefficient_row132_verified
  · exact coefficient_row133_verified
  · exact coefficient_row134_verified
  · exact coefficient_row135_verified
  · exact coefficient_row136_verified
  · exact coefficient_row137_verified
  · exact coefficient_row138_verified
  · exact coefficient_row139_verified
  · exact coefficient_row140_verified
  · exact coefficient_row141_verified
  · exact coefficient_row142_verified
  · exact coefficient_row143_verified
  · exact coefficient_row144_verified
  · exact coefficient_row145_verified
  · exact coefficient_row146_verified
  · exact coefficient_row147_verified
  · exact coefficient_row148_verified
  · exact coefficient_row149_verified
  · exact coefficient_row150_verified
  · exact coefficient_row151_verified
  · exact coefficient_row152_verified
  · exact coefficient_row153_verified
  · exact coefficient_row154_verified
  · exact coefficient_row155_verified
  · exact coefficient_row156_verified
  · exact coefficient_row157_verified
  · exact coefficient_row158_verified
  · exact coefficient_row159_verified
  · exact coefficient_row160_verified
  · exact coefficient_row161_verified
  · exact coefficient_row162_verified
  · exact coefficient_row163_verified
  · exact coefficient_row164_verified
  · exact coefficient_row165_verified
  · exact coefficient_row166_verified
  · exact coefficient_row167_verified
  · exact coefficient_row168_verified
  · exact coefficient_row169_verified
  · exact coefficient_row170_verified
  · exact coefficient_row171_verified
  · exact coefficient_row172_verified
  · exact coefficient_row173_verified
  · exact coefficient_row174_verified
  · exact coefficient_row175_verified
  · exact coefficient_row176_verified
  · exact coefficient_row177_verified
  · exact coefficient_row178_verified
  · exact coefficient_row179_verified
  · exact coefficient_row180_verified
  · exact coefficient_row181_verified
  · exact coefficient_row182_verified
  · exact coefficient_row183_verified
  · exact coefficient_row184_verified
  · exact coefficient_row185_verified
  · exact coefficient_row186_verified
  · exact coefficient_row187_verified
  · exact coefficient_row188_verified
  · exact coefficient_row189_verified
  · exact coefficient_row190_verified
  · exact coefficient_row191_verified
  · exact coefficient_row192_verified
  · exact coefficient_row193_verified
  · exact coefficient_row194_verified
  · exact coefficient_row195_verified
  · exact coefficient_row196_verified
  · exact coefficient_row197_verified
  · exact coefficient_row198_verified
  · exact coefficient_row199_verified
  · exact coefficient_row200_verified
  · exact coefficient_row201_verified
  · exact coefficient_row202_verified
  · exact coefficient_row203_verified
  · exact coefficient_row204_verified
  · exact coefficient_row205_verified
  · exact coefficient_row206_verified
  · exact coefficient_row207_verified
  · exact coefficient_row208_verified
  · exact coefficient_row209_verified
  · exact coefficient_row210_verified
  · exact coefficient_row211_verified
  · exact coefficient_row212_verified
  · exact coefficient_row213_verified
  · exact coefficient_row214_verified
  · exact coefficient_row215_verified
  · exact coefficient_row216_verified
  · exact coefficient_row217_verified
  · exact coefficient_row218_verified
  · exact coefficient_row219_verified
  · exact coefficient_row220_verified
  · exact coefficient_row221_verified
  · exact coefficient_row222_verified
  · exact coefficient_row223_verified
  · exact coefficient_row224_verified
  · exact coefficient_row225_verified
  · exact coefficient_row226_verified
  · exact coefficient_row227_verified
  · exact coefficient_row228_verified
  · exact coefficient_row229_verified
  · exact coefficient_row230_verified
  · exact coefficient_row231_verified
  · exact coefficient_row232_verified
  · exact coefficient_row233_verified
  · exact coefficient_row234_verified
  · exact coefficient_row235_verified
  · exact coefficient_row236_verified
  · exact coefficient_row237_verified
  · exact coefficient_row238_verified
  · exact coefficient_row239_verified
  · exact coefficient_row240_verified
  · exact coefficient_row241_verified
  · exact coefficient_row242_verified
  · exact coefficient_row243_verified
  · exact coefficient_row244_verified

noncomputable section
open Finset
open scoped Classical InnerProductSpace
set_option maxHeartbeats 4000000

private lemma fold_range_sum {M : Type*} [AddCommMonoid M] (f : Nat → M) (n : Nat) :
    (List.range n).foldl (fun a j => a+f j) 0=∑ j∈Finset.range n,f j := by
  calc
    _ = ((List.range n).map f).sum := by rw [List.sum_eq_foldl,List.foldl_map]
    _ = (List.range n).toFinset.sum f := (List.sum_toFinset f (List.nodup_range : (List.range n).Nodup)).symm
    _ = _ := by
      congr 1
      ext j
      simp only [List.mem_toFinset,List.mem_range,Finset.mem_range]

private theorem residual_diag_bound (i : Fin 245) : (residual i.val i.val : ℝ) ≤ 2147483648 := by
  have h := Bool.and_eq_true_iff.mp (all_rows_checked i)
  have hi : residual i.val i.val ≤ (2147483648:Int) := of_decide_eq_true h.2
  exact_mod_cast hi

private theorem actualGram_eq (i j : Fin 245) :
    actualGramFour i.val j.val=gramFour i.val j.val := by
  exact of_decide_eq_true ((List.all_eq_true.mp (all_coefficients_checked i))
    j.val (List.mem_range.mpr j.isLt))

private theorem gramFour_symm (i j : Fin 245) : gramFour i.val j.val=gramFour j.val i.val := by
  rw [←actualGram_eq i j,←actualGram_eq j i]
  unfold actualGramFour
  rw [fold_range_sum,fold_range_sum]
  simp only [mul_comm]

private theorem residual_row_bound_nat (i : Fin 245) :
    ((∑ j : Fin 245,(if i=j then 0 else (residual i.val j.val).natAbs : Nat)):Int) ≤ residual i.val i.val := by
  have h := Bool.and_eq_true_iff.mp (all_rows_checked i)
  have hi : (rowOffSum i.val:Int) ≤ residual i.val i.val := of_decide_eq_true h.1
  have he : rowOffSum i.val=(∑ j : Fin 245,if i=j then 0 else (residual i.val j.val).natAbs) := by
    unfold rowOffSum
    rw [fold_range_sum]
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Fin.ext_iff]
  rw [he] at hi
  exact hi

private theorem residual_row_bound (i : Fin 245) :
    (∑ j : Fin 245,if i=j then 0 else |(residual i.val j.val:ℝ)|) ≤ (residual i.val i.val:ℝ) := by
  have h := residual_row_bound_nat i
  have hreal : ((∑ j : Fin 245,(if i=j then 0 else (residual i.val j.val).natAbs : Nat)):ℝ) ≤
      (residual i.val i.val:ℝ) := by
    have hh := (Int.cast_le (R := ℝ)).mpr h
    simpa only [Int.cast_sum,Int.cast_natCast] using hh
  simpa only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_natAbs,Int.cast_abs] using hreal

private theorem dEntry_symm (m i j : Nat) : dEntry m i j=dEntry m j i := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [dEntry,h,not_lt_of_ge (le_of_lt h)]
  · rfl
  · simp [dEntry,h,not_lt_of_ge (le_of_lt h)]

private theorem shiftEntry_symm (i j : Nat) : shiftEntry i j=shiftEntry j i := by
  by_cases hi : i/49=0 <;> by_cases hj : j/49=0
  · simp only [shiftEntry,hi,hj,and_self,ite_true]
    rw [fold_range_sum,fold_range_sum]
    simp only [dEntry_symm]
  · simp [shiftEntry,hi,hj,Ne.symm hj]
  · simp [shiftEntry,hi,hj,Ne.symm hi]
  · by_cases h : i/49=j/49
    · simp only [shiftEntry,hi,hj,false_and,and_false,ite_false,h,ite_true]
      rw [dEntry_symm]
    · simp [shiftEntry,hi,hj,h,Ne.symm h]

private theorem residual_symm (i j : Fin 245) : residual i.val j.val=residual j.val i.val := by
  unfold residual
  rw [gramFour_symm i j,shiftEntry_symm, min_comm i.val j.val]
  have hc : (if i.val<49 ∧ i.val=j.val then (549755813888:Int) else 0)=
      (if j.val<49 ∧ j.val=i.val then (549755813888:Int) else 0) := by
    by_cases h : i=j
    · subst j; rfl
    · have hn : i.val≠j.val := by simpa only [Fin.ext_iff] using h
      simp [hn,Ne.symm hn]
  rw [hc,fold_range_sum,fold_range_sum]
  simp only [mul_comm]

private lemma sum_cutoff {M : Type*} [AddCommMonoid M] (f : Nat → M) (b : Nat) (hb : b<245) :
    (∑ k : Fin 245,if k.val ≤ b then f k.val else 0)=∑ k∈Finset.range (b+1),f k := by
  change (∑ k : Fin 245,(fun k : Nat => if k ≤ b then f k else 0) k.val)=_
  rw [Fin.sum_univ_eq_sum_range (fun k : Nat => if k ≤ b then f k else 0) 245]
  calc
    _ = ∑ k∈Finset.range (b+1),if k ≤ b then f k else 0 := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k hk hnot
      have hh : ¬k ≤ b := by
        have hnot' := hnot
        simp only [Finset.mem_range] at hnot'
        omega
      simp only [hh,ite_false]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [if_pos (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hk)]

private def lowerInt (i k : Fin 245) : Int := if k.val ≤ i.val then lEntry i.val k.val else 0

private theorem lower_product (i j k : Fin 245) :
    lowerInt i k*lowerInt j k =
      if k.val ≤ min i.val j.val then lEntry i.val k.val*lEntry j.val k.val else 0 := by
  simp only [lowerInt,le_min_iff]
  split_ifs <;> simp_all

private theorem residual_eq (i j : Fin 245) : residual i.val j.val=
    1374389534720*gramFour i.val j.val+5242880*shiftEntry i.val j.val-
      (if i.val<49 ∧ i.val=j.val then 549755813888 else 0)-
      5*(∑ k : Fin 245,lowerInt i k*lowerInt j k) := by
  unfold residual
  rw [fold_range_sum]
  simp_rw [lower_product]
  rw [sum_cutoff (fun k => lEntry i.val k*lEntry j.val k) (min i.val j.val)
    (lt_of_le_of_lt (min_le_left i.val j.val) i.isLt)]

private def cellGram (i j : Fin 245) : ℝ :=
  (gramFour i.val j.val:ℝ)/4 - (if i.val<49 ∧ i=j then (1:ℝ)/10 else 0) +
    (shiftEntry i.val j.val:ℝ)/1048576

private def cellLower (i k : Fin 245) : ℝ := (lowerInt i k:ℝ)/1048576

private def cellResidual (i j : Fin 245) : ℝ := (residual i.val j.val:ℝ)/5497558138880

private theorem cellGram_decomposition (i j : Fin 245) :
    cellGram i j=(∑ k,cellLower i k*cellLower j k)+cellResidual i j := by
  have hr := congrArg (fun z : Int => (z:ℝ)) (residual_eq i j)
  simp only [Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_ofNat,Int.cast_sum,
    Int.cast_ite,Int.cast_zero,Fin.ext_iff] at hr
  simp only [cellGram,cellLower,cellResidual,Fin.ext_iff]
  have hs : (∑ k : Fin 245,(lowerInt i k:ℝ)/1048576*((lowerInt j k:ℝ)/1048576))=
      (∑ k : Fin 245,(lowerInt i k:ℝ)*(lowerInt j k:ℝ))/1099511627776 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hs]
  split_ifs at * <;> linarith only [hr]

private theorem cellResidual_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Fin 245 → E) : 0≤Mettapedia.Analysis.IsometricGramCertificate.form cellResidual v := by
  have hh := Mettapedia.Analysis.IsometricGramCertificate.form_nonneg_of_diagonal_dominance
    (fun i j : Fin 245 => (residual i.val j.val:ℝ))
    (fun i j => by rw [residual_symm i j]) residual_diag_bound residual_row_bound v
  simpa only [Mettapedia.Analysis.IsometricGramCertificate.form,cellResidual,div_mul_eq_mul_div,←Finset.sum_div]
    using (div_nonneg hh (by norm_num : (0:ℝ)≤5497558138880))

private theorem cellGram_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Fin 245 → E) : 0≤Mettapedia.Analysis.IsometricGramCertificate.form cellGram v := by
  exact Mettapedia.Analysis.IsometricGramCertificate.form_nonneg_of_gram_residual cellGram cellResidual cellLower
    cellGram_decomposition cellResidual_nonneg v

def cellCoefficient (r : Fin 100) (a : Fin 245) : ℝ :=
  (scaledCellCoefficient r.val a.val:ℝ)/2

private theorem coefficient_gram (i j : Fin 245) :
    (∑ r,cellCoefficient r i*cellCoefficient r j)=(gramFour i.val j.val:ℝ)/4 := by
  have h := congrArg (fun z : Int => (z:ℝ)) (actualGram_eq i j)
  rw [actualGramFour,fold_range_sum,←Fin.sum_univ_eq_sum_range] at h
  simp only [Int.cast_sum,Int.cast_mul] at h
  simp only [cellCoefficient]
  have he : (∑ r : Fin 100,(scaledCellCoefficient r.val i.val:ℝ)/2*
      ((scaledCellCoefficient r.val j.val:ℝ)/2))=
      (∑ r : Fin 100,(scaledCellCoefficient r.val i.val:ℝ)*
        (scaledCellCoefficient r.val j.val:ℝ))/4 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [he,h]

def flatten : (Option (Fin 4) × Fin 49) ≃ Fin 245 :=
  (Equiv.prodCongr (finSuccEquiv 4).symm (Equiv.refl (Fin 49))).trans finProdFinEquiv

private theorem flatten_none_val (i : Fin 49) : (flatten (none,i)).val=i.val := by
  simp [flatten,finProdFinEquiv]

private theorem flatten_some_val (μ : Fin 4) (i : Fin 49) :
    (flatten (some μ,i)).val=i.val+49*(μ.val+1) := by
  simp [flatten,finProdFinEquiv]

theorem flatten_mod (a : Option (Fin 4) × Fin 49) : (flatten a).val%49=a.2.val := by
  rcases a with ⟨o,i⟩
  cases o with
  | none => simp [flatten_none_val,Nat.mod_eq_of_lt i.isLt]
  | some μ => simp [flatten_some_val,Nat.mod_eq_of_lt i.isLt]

theorem flatten_div (a : Option (Fin 4) × Fin 49) :
    (flatten a).val/49=match a.1 with | none => 0 | some μ => μ.val+1 := by
  rcases a with ⟨o,i⟩
  cases o with
  | none => simp [flatten_none_val,Nat.div_eq_of_lt i.isLt]
  | some μ => simp [flatten_some_val,Nat.add_mul_div_left,Nat.div_eq_of_lt i.isLt]

private def shiftedD (μ : Fin 4) (i j : Fin 49) : ℝ := (dEntry μ.val i.val j.val:ℝ)/1048576

private theorem shiftEntry_flatten (a b : Option (Fin 4) × Fin 49) :
    (shiftEntry (flatten a).val (flatten b).val:ℝ)/1048576=
      Mettapedia.Analysis.IsometricGramCertificate.isometryShift shiftedD a b := by
  rcases a with ⟨o,i⟩
  rcases b with ⟨p,j⟩
  cases o with
  | none => cases p with
    | none =>
      simp only [shiftEntry,flatten_none_val,Nat.div_eq_of_lt i.isLt,
        Nat.div_eq_of_lt j.isLt,and_self,ite_true]
      rw [fold_range_sum,←Fin.sum_univ_eq_sum_range]
      simp only [Int.cast_neg,Int.cast_sum,neg_div,Finset.sum_div,
        Mettapedia.Analysis.IsometricGramCertificate.isometryShift,shiftedD]
    | some ν =>
      simp [shiftEntry,flatten_div,Mettapedia.Analysis.IsometricGramCertificate.isometryShift]
  | some μ => cases p with
    | none =>
      simp [shiftEntry,flatten_div,Mettapedia.Analysis.IsometricGramCertificate.isometryShift]
    | some ν =>
      simp only [shiftEntry,flatten_div,Nat.succ_ne_zero,false_and,ite_false,
        flatten_mod,Mettapedia.Analysis.IsometricGramCertificate.isometryShift,shiftedD]
      by_cases h : μ=ν
      · subst ν
        simp only [ite_true,Nat.add_sub_cancel]
      · have hv : μ.val+1≠ν.val+1 := by omega
        have hv0 : μ.val≠ν.val := by simpa only [Fin.ext_iff] using h
        simp [h,hv,hv0]

private theorem diagonal_flatten (a b : Option (Fin 4) × Fin 49) :
    (if (flatten a).val<49 ∧ flatten a=flatten b then (1:ℝ)/10 else 0)=
      Mettapedia.Analysis.IsometricGramCertificate.originalDiagonal (1/10) a b := by
  have he : (flatten a=flatten b) ↔ a=b := flatten.injective.eq_iff
  simp only [he]
  rcases a with ⟨o,i⟩
  rcases b with ⟨p,j⟩
  cases o with
  | none => cases p <;> simp [flatten_none_val,i.isLt,Mettapedia.Analysis.IsometricGramCertificate.originalDiagonal]
  | some μ =>
    have hm : ¬(flatten (some μ,i)).val<49 := by rw [flatten_some_val];omega
    cases p <;> simp [hm,Mettapedia.Analysis.IsometricGramCertificate.originalDiagonal]

private theorem cellGram_flatten (a b : Option (Fin 4) × Fin 49) :
    cellGram (flatten a) (flatten b)=
      (∑ r,cellCoefficient r (flatten a)*cellCoefficient r (flatten b))-
      Mettapedia.Analysis.IsometricGramCertificate.originalDiagonal (1/10) a b+
      Mettapedia.Analysis.IsometricGramCertificate.isometryShift shiftedD a b := by
  rw [coefficient_gram]
  simp only [cellGram]
  rw [diagonal_flatten,shiftEntry_flatten]

theorem coefficient_isometry_gap {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Fin 4 → E →ₗᵢ[ℝ] E) (v : Fin 49 → E) :
    (1/10:ℝ)*(∑ i,‖v i‖^2) ≤
      ∑ r : Fin 100,‖∑ a : Option (Fin 4) × Fin 49,
        cellCoefficient r (flatten a) • Mettapedia.Analysis.IsometricGramCertificate.transported U v a‖^2 := by
  apply Mettapedia.Analysis.IsometricGramCertificate.isometry_coercivity_of_gram
    (fun r a => cellCoefficient r (flatten a)) shiftedD (1/10)
    (fun a b => cellGram (flatten a) (flatten b)) _ cellGram_flatten U v
  intro w
  rw [Mettapedia.Analysis.IsometricGramCertificate.form_reindex]
  exact cellGram_nonneg _


end
end Mettapedia.QuantumTheory.YangMills.WilsonConditionalCellCertificate
