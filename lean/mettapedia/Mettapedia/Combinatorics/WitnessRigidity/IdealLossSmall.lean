import Mettapedia.Combinatorics.WitnessRigidity.IdealLossCheck

/-!
# The remaining relation certificates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IdealLoss
open Finset Matrix SubsetTest ResidualKernel SquarePair
open scoped Classical

variable {K V Y D R : Type*} [Field K] [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [CommRing R] {h t p r : ℕ} {q : ℕ → ℕ} {n k : ℕ}

open CoreMinor

namespace Witness21

def left := indices 4 1 1 0
def bases := indices 4 0 1 0
def rows := uses 1 1 0

def target := table 1
  257

def dual := table 1
  257

set_option maxHeartbeats 3200000 in
theorem evaluate : check Layer21.forms left bases rows target := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem scaled : inverse 1 0 dual target := by decide +kernel

theorem upper (odd : (2 : K) ≠ 0) :
    ∃ (v : Choice (Fin 4) 2 1 3 1) (z : Fin 1 → Fin 4 → K), IsUnit (minor v z) :=
  certify (k := 0) Layer21.forms left bases rows dual target 0 (by decide)
    (by decide +kernel) (by decide +kernel) evaluate scaled odd

end Witness21


namespace Witness31

def left := indices 6 2 6 837592278
def bases := indices 6 1 6 44790
def rows := uses 1 6 0

def target := table 6
  17121336398016978914072027005084450009951973183339277096098178645451710301052684339218583174382337

def dual := table 6
  17188346732995210365926339628534423525615232701137066413703146424056458238203770614320726922101505

set_option maxHeartbeats 3200000 in
theorem evaluate : check Layer31.forms left bases rows target := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem scaled : inverse 6 1 dual target := by decide +kernel

theorem upper (odd : (2 : K) ≠ 0) :
    ∃ (v : Choice (Fin 6) 3 1 3 6) (z : Fin 1 → Fin 6 → K), IsUnit (minor v z) :=
  certify (k := 1) Layer31.forms left bases rows dual target 1 (by decide)
    (by decide +kernel) (by decide +kernel) evaluate scaled odd

end Witness31


namespace Witness32

def left := indices 6 1 2 6
def bases := indices 6 0 2 0
def rows := uses 2 2 2

def target := table 2
  34561458433

def dual := table 2
  34560934145

set_option maxHeartbeats 3200000 in
theorem evaluate : check Layer32.forms left bases rows target := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem scaled : inverse 2 0 dual target := by decide +kernel

theorem upper (odd : (2 : K) ≠ 0) :
    ∃ (v : Choice (Fin 6) 3 2 3 2) (z : Fin 2 → Fin 6 → K), IsUnit (minor v z) :=
  certify (k := 0) Layer32.forms left bases rows dual target 0 (by decide)
    (by decide +kernel) (by decide +kernel) evaluate scaled odd

end Witness32


namespace Witness42

def left := indices 8 2 15 665786519462782259138233352
def bases := indices 8 1 15 34546106835520
def rows := uses 2 15 10922

def target := table 15
  1930013224163078465268945613183399899774474674932984478100682934785735582428022688831781154824939301774422294166773182142426819304676057252560922262287252253596892600167926428924008189846336685921982451342450812152182879762398402487815430601445565125533641632756510705158359766617278648211065897358845156500646796780742333897133618072627356214115131042901344173608454437971673307023193310786887927972687792833184244762658224817937949504608032800724912970556245571326747582015600641446866807023586556747596162549060648515031857104043601154952215969987925984950926778693202257324986933679536060052225086925964031

def dual := table 15
  1922459385286195112336011313619397080713024479774533862245115069256139669742539260200263437386965839075050266828681761559736917216638342862266714717853198492844275817466038704089123043202362357541349053142120362459057473090189053838014582023195116329333082169170559150628782281872263223065509362483457379809034295401390891506507527351493992557627465603107957170043606380702391073039295561393706629495392588775592969324595989893632407310138926826077142972540829519658807658866481372592915765466759286620510588159355914417663500776431114872043833576758268698766060445620409729679414977418179999850586315612357375

set_option maxHeartbeats 3200000 in
theorem evaluate : check Layer42.forms left bases rows target := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem scaled : inverse 15 1 dual target := by decide +kernel

theorem upper (odd : (2 : K) ≠ 0) :
    ∃ (v : Choice (Fin 8) 4 2 3 15) (z : Fin 2 → Fin 8 → K), IsUnit (minor v z) :=
  certify (k := 1) Layer42.forms left bases rows dual target 1 (by decide)
    (by decide +kernel) (by decide +kernel) evaluate scaled odd

end Witness42


namespace Witness43

def left := indices 8 1 3 129
def bases := indices 8 0 3 0
def rows := uses 3 3 21

def target := table 3
  1211300846974060800114433

def dual := table 3
  1216023213456999164542721

set_option maxHeartbeats 3200000 in
theorem evaluate : check Layer43.forms left bases rows target := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem scaled : inverse 3 0 dual target := by decide +kernel

theorem upper (odd : (2 : K) ≠ 0) :
    ∃ (v : Choice (Fin 8) 4 3 3 3) (z : Fin 3 → Fin 8 → K), IsUnit (minor v z) :=
  certify (k := 0) Layer43.forms left bases rows dual target 0 (by decide)
    (by decide +kernel) (by decide +kernel) evaluate scaled odd

end Witness43

end Mettapedia.Combinatorics.WitnessRigidity.IdealLoss
