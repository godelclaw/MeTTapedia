import MettapediaFourColor.StraightIsolatedBounds
import MettapediaFourColor.StraightIsolatedAt8
import MettapediaFourColor.StraightIsolatedAt9
import MettapediaFourColor.StraightIsolatedAt10
import MettapediaFourColor.StraightIsolatedAt11
import MettapediaFourColor.StraightIsolatedAt12

/-!
# Isolated large vertices cannot account for all twelve units of curvature
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}


open Incidence

variable (apart : Independent G) (safe : PairChecks R) (h : StripRules R)
    (d : G.Dart) (num : G.degree d.fst = n + 5) (high : 7 ≤ G.degree d.fst)
include geo apart h

omit apart in
include num high in
theorem conservative_bill (u : Index n → View)
    (alone : ¬Touch G d.fst) (sizes : ∀ i, (u i).size = 5 → G.degree (places R d i) = 5)
    (mem : ∀ i, u i ∈ View.states) (walking : ∀ i, View.Link (u i) (u (i + 1))) :
    (∑ i, View.bill (u i) (u (i+1))) + 216 ≤ 36 * ((n:ℤ)+5) := by
  by_cases large : 13 ≤ n + 5
  · exact View.long_bound u large mem walking
  have upper : n + 5 ≤ 12 := by omega
  have lower : 7 ≤ n + 5 := by omega
  have ll : 2 ≤ n := by omega
  have uu : n ≤ 7 := by omega
  interval_cases n
  · apply Transfer.seven_walk u mem walking
    simpa only [show Transfer.offset u 0 = u by funext i; simp [Transfer.offset]] using
       not_crowded geo h d num high u alone sizes (by decide) 0
  · exact Transfer.branch Transfer.done8 lower upper u mem walking
      (not_covered geo h d num high u alone sizes book8)
  · exact Transfer.branch Transfer.done9 lower upper u mem walking
      (not_crowded geo h d num high u alone sizes (by decide))
  · exact Transfer.branch Transfer.done10 lower upper u mem walking
      (not_covered geo h d num high u alone sizes book10)
  · exact Transfer.branch Transfer.done11 lower upper u mem walking
      (not_covered geo h d num high u alone sizes book11)
  · exact Transfer.branch Transfer.done12 lower upper u mem walking
      (not_covered geo h d num high u alone sizes book12)

omit apart in
include num high in
theorem rim_bill_local (u : Index n → View)
    (alone : ¬Touch G d.fst) (sizes : ∀ i, (u i).size = G.degree (places R d i))
    (mem : ∀ i, u i ∈ View.states) (walking : ∀ i, View.Link (u i) (u (i + 1))) :
    (∑ i, View.bill (u i) (u (i+1))) + 216 ≤ 36 * ((n:ℤ)+5) :=
  conservative_bill geo h d num high u alone
    (fun i e => (sizes i).symm.trans e) mem walking

include num high in
theorem rim_bill (u : Index n → View)
    (ok : ∀ i : Index n, Named G (places R d i) (places R d (i - 1))
      (places R d (i + 1)) (rim R d i) (u i)) :
    (∑ i, View.bill (u i) (u (i+1))) + 216 ≤ 36 * ((n:ℤ)+5) := by
  exact rim_bill_local geo h d num high u (apart _ high) (true_size geo apart d high u ok)
    (fun i => (ok i).mem) (linked geo apart h d num high u ok)

include safe in
theorem balanced_high (a : W) (large : 7 ≤ G.degree a) :
    net R a + 12 * arrivals G a + 216 ≤ 36 * G.degree a := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  let d : G.Dart := ⟨(a,x),e⟩
  let n := G.degree a - 5
  have num : G.degree d.fst = n + 5 := by change G.degree a = _; unfold n; omega
  have big : 7 ≤ G.degree d.fst := large
  choose u ok using named_rim geo apart safe h d num big
  have b := debit geo apart h d num big u ok
  have c := rim_bill geo apart h d num big u ok
  change net R d.fst + 12 * arrivals G d.fst + 216 ≤ 36 * G.degree d.fst
  omega

include safe in
theorem impossible : False :=
  shortage geo h apart safe (balanced_high geo apart safe h)

omit apart in
include safe in
theorem touching : ∃ a b, 7 ≤ G.degree a ∧ G.Adj a b ∧ 7 ≤ G.degree b := by
  by_contra no
  apply impossible geo _ safe h
  rintro a high ⟨b,e,large⟩
  exact no ⟨a,b,high,e,large⟩


end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
