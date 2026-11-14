/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalCellData
import Mettapedia.QuantumTheory.YangMills.MaxwellRootChartCalibration
/-!
# Exact data for a Maxwell cell with a fixed exterior

A sparse rational field on the four-dimensional side-six torus. The six
independent tree-gauge roots in the plaquettes based at zero satisfy the
stationarity equations for curl energy plus four times the complete-cell
average mass, with retained field zero. The (0,1) curl at zero is 9/8;
plaquettes based elsewhere and every kernel mismatch are at most 15/32.

The 46 sparse coefficients are packed in a flat hexadecimal string.
Scalar caches and all geometric certificates are checked by kernel reduction.
`MaxwellCellBoundary` supplies the real-valued interpretation and the regional
minimum theorem. This is finite Gaussian data, not a nonlinear Wilson bound.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1000000
open Finset
namespace Mettapedia.QuantumTheory.YangMills.MaxwellCellBoundary.Data
open StrongCouplingCrossing WilsonDyadicGeometry MaxwellAveragedBlock
abbrev FineLink := Link 4 3
abbrev FinePlaquette := Plaquette 4 3

def encodeLink (l : FineLink) : Nat :=
  ((((l.1 0).val*6+(l.1 1).val)*6+(l.1 2).val)*6+(l.1 3).val)*4+l.2.val

private def packed : Nat := 1095726824888037691025293789621951418556569564413856413259922000126177900443729665506520742343925357864376558305194345207892358129124908872234160319995065993122956362772262770113865961187370202319414795259382058290213282970009588726534650158411940253029790016955154409094611152994469089916743662433159894650759764545258185756925201188175042989231127329778705317822961946830218648467317249185381872337340847858517674780777097390627487074630906401798410598254304444646870209492875994666675525402514790601903255075867090072979836786098474469653428942147450901811655137614172243815217023677237977547758609955491135691042689895426213540310560947512245634684743788340468140709258046322422707220387435548531640226706726928561756613386397434400106237030477182035935429155173324636480271828691028833

private def packedHex : String := "2318146fab71d411881328b0bab6c8ba051beadc75045c051beadc75021f8146fab71d410f80a37d5b8ea087204611273d20438028df56e3a808dc146fab71d3e46a100e98fe01f206028df56e3a81028051beadc7508120e3b7bf86a84080a37d5b8ea0203851beadc74f8fd428df56e3a807e8146fab71d403f1115593b51f41f80a37d5b8ea00f68175b0d145fc6f8146fab71d403780a37d5b8ea01b283a63a0b2ef8d9028df56e3a806c0146fab71d4010e0a37d5b8ea0085051beadc750042028df56e3a7c17e146fab71d400ac0a37d5b8e9f05504786d80e6582a423c36c0732c15028df56e3a7e0a70a37d5b8ea0052051beadc74f825c51beadc74fc12c146fab71d3e0950a37d5b8e9f04a0f53c0955ef82444ca2c2eadac120348cf476fce019079d68ab10400c014fd375ba8801800008eddf6000a14f19b0d31800402a24b18b61"

private lemma packed_decode : WilsonConditionalCellData.decodeHexRow packedHex=packed := by decide +kernel

def denominator : ℤ := 802500020896

private def word (k : Fin 46) : Nat := packed/2^(57*k.val)%2^57

private def cachedWord (k : Nat) : Nat :=
  match k with
  | 0=>70549748419425
  | 1=>88680552753548
  | 2=>105553153718232
  | 3=>422392760285009
  | 4=>440327941566724
  | 5=>2535080415442919
  | 6=>2552183569230699
  | 7=>2605750083038175
  | 8=>2621937903439519
  | 9=>2639530089483935
  | 10=>2657824458349887
  | 11=>2885820694105759
  | 12=>2938597252239008
  | 13=>2956891621104959
  | 14=>2973693851475147
  | 15=>2991286037519563
  | 16=>3026558182461087
  | 17=>3360809717304992
  | 18=>4645039298547359
  | 19=>4680223670636192
  | 20=>4750592414813856
  | 21=>15200350925196960
  | 22=>15270719669374624
  | 23=>15288111231755743
  | 24=>15622563390262944
  | 25=>15692932134440608
  | 26=>17346296687120767
  | 27=>17734327898414400
  | 28=>17751706921816564
  | 29=>17803994459770528
  | 30=>17821586645814944
  | 31=>18138245994614431
  | 32=>18155838180658848
  | 33=>18173217204061012
  | 34=>18190408142778836
  | 35=>18225855833425744
  | 36=>19880273660338207
  | 37=>19950241157189279
  | 38=>75998945894698656
  | 39=>76069214327044672
  | 40=>76421158359764640
  | 41=>76491527103942304
  | 42=>78532922867916096
  | 43=>78602589429272224
  | 44=>78955047560129388
  | 45=>79024801894338208
  | _=>0

private lemma cachedWord_correct : ∀k : Fin 46,cachedWord k.val=word k := by decide +kernel

private def lookup : Nat→Nat→Nat→Nat→ℤ
  | 0,_,_,_=>0
  | fuel+1,lo,hi,index=>
    if lo < hi then
      let mid:=(lo+hi)/2
      let row:=cachedWord mid
      let key:=row/2^44
      if index < key then lookup fuel lo mid index
      else if key < index then lookup fuel (mid+1) hi index
      else if (row%2^44)%2=0 then (((row%2^44)/2:Nat):ℤ)
      else -((((row%2^44)/2)+1:Nat):ℤ)
    else 0

def coefficient (l : FineLink) : ℤ := lookup 6 0 46 (encodeLink l)

def linearCurl (A : FineLink→ℤ) (p : FinePlaquette) : ℤ :=
  A (linkAt p 0)+A (linkAt p 1)-A (linkAt p 2)-A (linkAt p 3)

def block16 (A : FineLink→ℤ) (l : Link 4 0) : ℤ :=
  ∑ε : Cell 4,(A (cellPoint l.1 ε,l.2)+A (cellPoint l.1 ε+step l.2,l.2))

def selectedLink (i : Fin 6) : FineLink :=
  ![(step 3,0),(step 3,1),(step 3,2),(step 2,0),(step 2,1),(step 1,0)] i

def target : FinePlaquette := (0,⟨(0,1),by decide⟩)

lemma target_curvature : 8*linearCurl coefficient target=9*denominator := by decide +kernel

lemma other_curvatures : ∀p : FinePlaquette,p.1≠0→
    32*|linearCurl coefficient p|≤15*denominator := by
  have h : ∀a b c d : ZMod 6,∀v : Plane 4, (![a,b,c,d]:Site 4 3)≠0→
      32*|linearCurl coefficient (![a,b,c,d],v)|≤15*denominator := by decide +kernel
  intro p
  exact MaxwellRootChartCalibration.vector_cases
    (P:=fun x=>x≠0→32*|linearCurl coefficient (x,p.2)|≤15*denominator)
    (fun a b c d=>h a b c d p.2) p.1

lemma kernel_mismatch : ∀l : Link 4 0,
    2*|block16 coefficient l|≤15*denominator := by
  have h : ∀a b c d : ZMod 3,∀μ : Fin 4,
      2*|block16 coefficient (![a,b,c,d],μ)|≤15*denominator := by decide +kernel
  intro l
  exact MaxwellRootChartCalibration.vector_cases
    (P:=fun x=>2*|block16 coefficient (x,l.2)|≤15*denominator)
    (fun a b c d=>h a b c d l.2) l.1

lemma stationary : ∀i : Fin 6,
    64*MaxwellRootChartCalibration.curlAdj coefficient (selectedLink i)+
      block16 coefficient (halfLink (n:=0) (selectedLink i))+
      block16 coefficient (halfLink (n:=0) ((selectedLink i).1-step (selectedLink i).2,(selectedLink i).2))=0 := by
  decide +kernel

lemma gauge_certificate : ∀x : Site 4 3,WilsonMaxwellBlock.gaugePotential (n:=0) coefficient x=0 := by
  have h : ∀a b c d : ZMod 6,
      WilsonMaxwellBlock.gaugePotential (n:=0) coefficient ![a,b,c,d]=0 := by decide +kernel
  exact MaxwellRootChartCalibration.vector_cases h

end Mettapedia.QuantumTheory.YangMills.MaxwellCellBoundary.Data
