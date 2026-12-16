import Mettapedia.Combinatorics.WitnessRigidity.DirectionalPrices

/-!
# Necessary constraints for simultaneous restriction witnesses

Every code has to be realized once with at most P ones and once
with at most Q zeros. These witnesses can differ. This is equivalent
to coverage in a prescribed band or, on crossing the diagonal P+Q=n,
to coverage separately on each of several prescribed layers.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

variable {c n P Q d m U V : ℕ} {D E : Diagram}

structure Region (c n P Q : ℕ) : Prop where
  size : c+1 ≤ n
  lo : c ≤ 2*P
  hi : c ≤ 2*Q
  left : 2*c ≤ n+P
  right : 2*c ≤ n+Q
  lowPrice : 4*c ≤ n+2*P+Q
  highPrice : 4*c ≤ n+P+2*Q
  spread : 5*c ≤ n+2*P+2*Q

namespace Diagram

def Within (D : Diagram) (P Q : ℕ) (r : Code D.Live) : Prop :=
  (∃ w, D.cut w = r ∧ D.bits true w ≤ P) ∧ (∃ w, D.cut w = r ∧ D.bits false w ≤ Q)

def Supplies (D : Diagram) (P Q : ℕ) := ∀ r, D.Within P Q r

theorem Within.weaken {r : Code D.Live} (h : D.Within P Q r) (x : P ≤ U) (y : Q ≤ V) :
    D.Within U V r := by
  obtain ⟨⟨w,i,j⟩,⟨z,k,l⟩⟩ := h
  exact ⟨⟨w,i,j.trans x⟩,⟨z,k,l.trans y⟩⟩

theorem Supplies.weaken (h : D.Supplies P Q) (x : P ≤ U) (y : Q ≤ V) : D.Supplies U V :=
  fun r => (h r).weaken x y

theorem supplies_iff (D : Diagram) (P Q : ℕ) :
    D.Supplies P Q ↔ (∀ r, D.Hits r) ∧ D.threshold true ≤ P ∧ D.threshold false ≤ Q := by
  rw [threshold_le_iff,threshold_le_iff]
  constructor
  · intro h
    have e (r) : D.Hits r ∧ D.price true r ≤ P ∧ D.price false r ≤ Q := by
      obtain ⟨⟨w,i,j⟩,⟨z,k,l⟩⟩ := h r
      exact ⟨⟨w,i⟩,(price_le _ i).trans j,(price_le _ k).trans l⟩
    exact ⟨fun r => (e r).1,fun r => (e r).2.1,fun r => (e r).2.2⟩
  rintro ⟨h,i,j⟩ r
  obtain ⟨w,f,x⟩ := (h r).minimizer true
  obtain ⟨z,g,y⟩ := (h r).minimizer false
  exact ⟨⟨w,f,x.le.trans (i r)⟩,⟨z,g,y.le.trans (j r)⟩⟩

theorem Supplies.region (t : Formula D) (c : 2 ≤ D.c) (h : D.Supplies P Q) :
    Region D.c D.n P Q := by
  obtain ⟨hit,x,y⟩ := (supplies_iff D P Q).mp h
  have act : D.Active := fun r => hit _
  have force : D.Forced false := hit _
  have atMost (p) : D.threshold p ≤ D.n := by
    apply (threshold_le_iff ..).mpr
    intro r
    obtain ⟨w,e⟩ := hit r
    have := t.cost_sum w
    exact (price_le p e).trans (by cases p <;> omega)
  have size := Covers.information ((band_iff t 0 D.n).mpr
    ⟨hit,by simpa using atMost true,by simpa using atMost false⟩) t
  have i := live_half t act c true
  have j := live_half t act c false
  have f := (directional t act (by omega) false).bound false force
  have g := (directional t act (by omega) true).bound false force
  have l := (balance t act (by omega)).bound false force
  have k := atMost false
  have r := atMost true
  unfold charge U at *
  unfold threshold at *
  have s : D.live true ≤ D.budget false true := le_max_left ..
  have v : D.live false ≤ D.budget false false := le_max_left ..
  constructor <;> omega

theorem band_supply (t : Formula D) {j w : ℕ} (hj : j ≤ D.n) :
    D.Covers j w ↔ D.Supplies (j+w) (D.n-j) := by
  rw [band_iff t,supplies_iff]
  have e : D.threshold false + j ≤ D.n ↔ D.threshold false ≤ D.n-j := by omega
  rw [e]

theorem layers_supply (t : Formula D) {i j : ℕ} (ij : i ≤ j) (hj : j ≤ D.n) :
    (∀ k, i ≤ k → k ≤ j → D.Covers k 0) ↔ D.Supplies i (D.n-j) := by
  rw [supplies_iff]
  constructor
  · intro h
    obtain ⟨g,x,_⟩ := (band_iff t i 0).mp (h i le_rfl ij)
    have y := ((band_iff t j 0).mp (h j ij le_rfl)).2.2
    exact ⟨g,x,by omega⟩
  rintro ⟨h,x,y⟩ k _ _
  exact (band_iff t k 0).mpr ⟨h,by omega,by omega⟩

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
