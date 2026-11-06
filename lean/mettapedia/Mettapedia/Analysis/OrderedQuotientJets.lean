/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Ordered derivatives of a normalized scalar weight

The arrays `n w` and `z w` represent ordered derivatives of a numerator and
its denominator, each divided by the undifferentiated denominator. Appending
a direction differentiates either array by `a_w ↦ a_{w ++ [r]} - a_w z_[r]`.

`jet0` through `jet4` retain every denominator correction. Their derivative
identities preserve the order within each word, including repeated labels.
Only scalar factors commute. The absolute coefficient sums are respectively
1, 2, 6, 26 and 150. The bounds and continuity statements use only derivatives
through their stated order; no higher-order control is inferred.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
namespace Mettapedia.Analysis.OrderedQuotientJets
variable {ι : Type*}

lemma hasDerivAt_normalized {F Z : ℝ → ℝ} {f z : ℝ}
    (hF : HasDerivAt F f 0) (hZ : HasDerivAt Z z 0) (hZ0 : Z 0 ≠ 0) :
    HasDerivAt (fun t => F t / Z t) (f / Z 0 - (F 0 / Z 0)*(z / Z 0)) 0 := by
  convert! hF.div hZ hZ0 using 1
  field_simp

def jet0 (n _z : List ι → ℝ) : ℝ :=
  (1:ℝ)*(n [])

def jet1 (n z : List ι → ℝ) (a : ι) : ℝ :=
  (-1:ℝ)*(n [] *z [a])+
    (1:ℝ)*(n [a])

theorem jet1_bound (n z : List ι → ℝ) {C A : ℝ} (_hC : 0≤C) (hA : 0≤A)
    (hn : ∀w, w.length≤1 → |n w|≤C^w.length*A)
    (hz : ∀w, w.length≤1 → |z w|≤C^w.length) (a : ι) :
    |jet1 n z a| ≤2*C^1*A := by
  unfold jet1
  have hn_0 : |n []|≤C^0*A := hn [] (by simp)
  have hn_1 : |n [a]|≤C^1*A := hn [a] (by simp)
  have hz_0 : |z [a]|≤C^1 := hz [a] (by simp)
  calc
    _ ≤ |(-1:ℝ)*(n [] *z [a])|+
      |(1:ℝ)*(n [a])| := by
      repeat first | exact le_rfl | apply (abs_add_le _ _).trans; apply add_le_add
    _ ≤ (1:ℝ)*((C^0*A)*C^1)+
    (1:ℝ)*((C^1*A)) := by
      simp only [abs_mul]
      norm_num only
      gcongr
    _ = _ := by ring

def jet2 (n z : List ι → ℝ) (a b : ι) : ℝ :=
  (2:ℝ)*(n [] *z [a] *z [b])+
    (-1:ℝ)*(n [] *z [a,b])+
    (-1:ℝ)*(n [a] *z [b])+
    (1:ℝ)*(n [a,b])+
    (-1:ℝ)*(n [b] *z [a])

theorem jet2_bound (n z : List ι → ℝ) {C A : ℝ} (hC : 0≤C) (hA : 0≤A)
    (hn : ∀w, w.length≤2 → |n w|≤C^w.length*A)
    (hz : ∀w, w.length≤2 → |z w|≤C^w.length) (a b : ι) :
    |jet2 n z a b| ≤6*C^2*A := by
  unfold jet2
  have hn_0 : |n []|≤C^0*A := hn [] (by simp)
  have hn_1 : |n [a]|≤C^1*A := hn [a] (by simp)
  have hn_2 : |n [a,b]|≤C^2*A := hn [a,b] (by simp)
  have hn_3 : |n [b]|≤C^1*A := hn [b] (by simp)
  have hz_0 : |z [a]|≤C^1 := hz [a] (by simp)
  have hz_1 : |z [a,b]|≤C^2 := hz [a,b] (by simp)
  have hz_2 : |z [b]|≤C^1 := hz [b] (by simp)
  calc
    _ ≤ |(2:ℝ)*(n [] *z [a] *z [b])|+
      |(-1:ℝ)*(n [] *z [a,b])|+
      |(-1:ℝ)*(n [a] *z [b])|+
      |(1:ℝ)*(n [a,b])|+
      |(-1:ℝ)*(n [b] *z [a])| := by
      repeat first | exact le_rfl | apply (abs_add_le _ _).trans; apply add_le_add
    _ ≤ (2:ℝ)*((C^0*A)*C^1*C^1)+
    (1:ℝ)*((C^0*A)*C^2)+
    (1:ℝ)*((C^1*A)*C^1)+
    (1:ℝ)*((C^2*A))+
    (1:ℝ)*((C^1*A)*C^1) := by
      simp only [abs_mul]
      norm_num only
      gcongr
    _ = _ := by ring

def jet3 (n z : List ι → ℝ) (a b c : ι) : ℝ :=
  (-6:ℝ)*(n [] *z [a] *z [b] *z [c])+
    (2:ℝ)*(n [] *z [a] *z [b,c])+
    (2:ℝ)*(n [] *z [a,b] *z [c])+
    (-1:ℝ)*(n [] *z [a,b,c])+
    (2:ℝ)*(n [] *z [a,c] *z [b])+
    (2:ℝ)*(n [a] *z [b] *z [c])+
    (-1:ℝ)*(n [a] *z [b,c])+
    (-1:ℝ)*(n [a,b] *z [c])+
    (1:ℝ)*(n [a,b,c])+
    (-1:ℝ)*(n [a,c] *z [b])+
    (2:ℝ)*(n [b] *z [a] *z [c])+
    (-1:ℝ)*(n [b] *z [a,c])+
    (-1:ℝ)*(n [b,c] *z [a])+
    (2:ℝ)*(n [c] *z [a] *z [b])+
    (-1:ℝ)*(n [c] *z [a,b])

theorem jet3_bound (n z : List ι → ℝ) {C A : ℝ} (hC : 0≤C) (hA : 0≤A)
    (hn : ∀w, w.length≤3 → |n w|≤C^w.length*A)
    (hz : ∀w, w.length≤3 → |z w|≤C^w.length) (a b c : ι) :
    |jet3 n z a b c| ≤26*C^3*A := by
  unfold jet3
  have hn_0 : |n []|≤C^0*A := hn [] (by simp)
  have hn_1 : |n [a]|≤C^1*A := hn [a] (by simp)
  have hn_2 : |n [a,b]|≤C^2*A := hn [a,b] (by simp)
  have hn_3 : |n [a,b,c]|≤C^3*A := hn [a,b,c] (by simp)
  have hn_4 : |n [a,c]|≤C^2*A := hn [a,c] (by simp)
  have hn_5 : |n [b]|≤C^1*A := hn [b] (by simp)
  have hn_6 : |n [b,c]|≤C^2*A := hn [b,c] (by simp)
  have hn_7 : |n [c]|≤C^1*A := hn [c] (by simp)
  have hz_0 : |z [a]|≤C^1 := hz [a] (by simp)
  have hz_1 : |z [a,b]|≤C^2 := hz [a,b] (by simp)
  have hz_2 : |z [a,b,c]|≤C^3 := hz [a,b,c] (by simp)
  have hz_3 : |z [a,c]|≤C^2 := hz [a,c] (by simp)
  have hz_4 : |z [b]|≤C^1 := hz [b] (by simp)
  have hz_5 : |z [b,c]|≤C^2 := hz [b,c] (by simp)
  have hz_6 : |z [c]|≤C^1 := hz [c] (by simp)
  calc
    _ ≤ |(-6:ℝ)*(n [] *z [a] *z [b] *z [c])|+
      |(2:ℝ)*(n [] *z [a] *z [b,c])|+
      |(2:ℝ)*(n [] *z [a,b] *z [c])|+
      |(-1:ℝ)*(n [] *z [a,b,c])|+
      |(2:ℝ)*(n [] *z [a,c] *z [b])|+
      |(2:ℝ)*(n [a] *z [b] *z [c])|+
      |(-1:ℝ)*(n [a] *z [b,c])|+
      |(-1:ℝ)*(n [a,b] *z [c])|+
      |(1:ℝ)*(n [a,b,c])|+
      |(-1:ℝ)*(n [a,c] *z [b])|+
      |(2:ℝ)*(n [b] *z [a] *z [c])|+
      |(-1:ℝ)*(n [b] *z [a,c])|+
      |(-1:ℝ)*(n [b,c] *z [a])|+
      |(2:ℝ)*(n [c] *z [a] *z [b])|+
      |(-1:ℝ)*(n [c] *z [a,b])| := by
      repeat first | exact le_rfl | apply (abs_add_le _ _).trans; apply add_le_add
    _ ≤ (6:ℝ)*((C^0*A)*C^1*C^1*C^1)+
    (2:ℝ)*((C^0*A)*C^1*C^2)+
    (2:ℝ)*((C^0*A)*C^2*C^1)+
    (1:ℝ)*((C^0*A)*C^3)+
    (2:ℝ)*((C^0*A)*C^2*C^1)+
    (2:ℝ)*((C^1*A)*C^1*C^1)+
    (1:ℝ)*((C^1*A)*C^2)+
    (1:ℝ)*((C^2*A)*C^1)+
    (1:ℝ)*((C^3*A))+
    (1:ℝ)*((C^2*A)*C^1)+
    (2:ℝ)*((C^1*A)*C^1*C^1)+
    (1:ℝ)*((C^1*A)*C^2)+
    (1:ℝ)*((C^2*A)*C^1)+
    (2:ℝ)*((C^1*A)*C^1*C^1)+
    (1:ℝ)*((C^1*A)*C^2) := by
      simp only [abs_mul]
      norm_num only
      gcongr
    _ = _ := by ring

def jet4 (n z : List ι → ℝ) (a b c d : ι) : ℝ :=
  (24:ℝ)*(n [] *z [a] *z [b] *z [c] *z [d])+
    (-6:ℝ)*(n [] *z [a] *z [b] *z [c,d])+
    (-6:ℝ)*(n [] *z [a] *z [b,c] *z [d])+
    (2:ℝ)*(n [] *z [a] *z [b,c,d])+
    (-6:ℝ)*(n [] *z [a] *z [b,d] *z [c])+
    (-6:ℝ)*(n [] *z [a,b] *z [c] *z [d])+
    (2:ℝ)*(n [] *z [a,b] *z [c,d])+
    (2:ℝ)*(n [] *z [a,b,c] *z [d])+
    (-1:ℝ)*(n [] *z [a,b,c,d])+
    (2:ℝ)*(n [] *z [a,b,d] *z [c])+
    (-6:ℝ)*(n [] *z [a,c] *z [b] *z [d])+
    (2:ℝ)*(n [] *z [a,c] *z [b,d])+
    (2:ℝ)*(n [] *z [a,c,d] *z [b])+
    (-6:ℝ)*(n [] *z [a,d] *z [b] *z [c])+
    (2:ℝ)*(n [] *z [a,d] *z [b,c])+
    (-6:ℝ)*(n [a] *z [b] *z [c] *z [d])+
    (2:ℝ)*(n [a] *z [b] *z [c,d])+
    (2:ℝ)*(n [a] *z [b,c] *z [d])+
    (-1:ℝ)*(n [a] *z [b,c,d])+
    (2:ℝ)*(n [a] *z [b,d] *z [c])+
    (2:ℝ)*(n [a,b] *z [c] *z [d])+
    (-1:ℝ)*(n [a,b] *z [c,d])+
    (-1:ℝ)*(n [a,b,c] *z [d])+
    (1:ℝ)*(n [a,b,c,d])+
    (-1:ℝ)*(n [a,b,d] *z [c])+
    (2:ℝ)*(n [a,c] *z [b] *z [d])+
    (-1:ℝ)*(n [a,c] *z [b,d])+
    (-1:ℝ)*(n [a,c,d] *z [b])+
    (2:ℝ)*(n [a,d] *z [b] *z [c])+
    (-1:ℝ)*(n [a,d] *z [b,c])+
    (-6:ℝ)*(n [b] *z [a] *z [c] *z [d])+
    (2:ℝ)*(n [b] *z [a] *z [c,d])+
    (2:ℝ)*(n [b] *z [a,c] *z [d])+
    (-1:ℝ)*(n [b] *z [a,c,d])+
    (2:ℝ)*(n [b] *z [a,d] *z [c])+
    (2:ℝ)*(n [b,c] *z [a] *z [d])+
    (-1:ℝ)*(n [b,c] *z [a,d])+
    (-1:ℝ)*(n [b,c,d] *z [a])+
    (2:ℝ)*(n [b,d] *z [a] *z [c])+
    (-1:ℝ)*(n [b,d] *z [a,c])+
    (-6:ℝ)*(n [c] *z [a] *z [b] *z [d])+
    (2:ℝ)*(n [c] *z [a] *z [b,d])+
    (2:ℝ)*(n [c] *z [a,b] *z [d])+
    (-1:ℝ)*(n [c] *z [a,b,d])+
    (2:ℝ)*(n [c] *z [a,d] *z [b])+
    (2:ℝ)*(n [c,d] *z [a] *z [b])+
    (-1:ℝ)*(n [c,d] *z [a,b])+
    (-6:ℝ)*(n [d] *z [a] *z [b] *z [c])+
    (2:ℝ)*(n [d] *z [a] *z [b,c])+
    (2:ℝ)*(n [d] *z [a,b] *z [c])+
    (-1:ℝ)*(n [d] *z [a,b,c])+
    (2:ℝ)*(n [d] *z [a,c] *z [b])

theorem jet4_bound (n z : List ι → ℝ) {C A : ℝ} (hC : 0≤C) (hA : 0≤A)
    (hn : ∀w, w.length≤4 → |n w|≤C^w.length*A)
    (hz : ∀w, w.length≤4 → |z w|≤C^w.length) (a b c d : ι) :
    |jet4 n z a b c d| ≤150*C^4*A := by
  unfold jet4
  have hn_0 : |n []|≤C^0*A := hn [] (by simp)
  have hn_1 : |n [a]|≤C^1*A := hn [a] (by simp)
  have hn_2 : |n [a,b]|≤C^2*A := hn [a,b] (by simp)
  have hn_3 : |n [a,b,c]|≤C^3*A := hn [a,b,c] (by simp)
  have hn_4 : |n [a,b,c,d]|≤C^4*A := hn [a,b,c,d] (by simp)
  have hn_5 : |n [a,b,d]|≤C^3*A := hn [a,b,d] (by simp)
  have hn_6 : |n [a,c]|≤C^2*A := hn [a,c] (by simp)
  have hn_7 : |n [a,c,d]|≤C^3*A := hn [a,c,d] (by simp)
  have hn_8 : |n [a,d]|≤C^2*A := hn [a,d] (by simp)
  have hn_9 : |n [b]|≤C^1*A := hn [b] (by simp)
  have hn_10 : |n [b,c]|≤C^2*A := hn [b,c] (by simp)
  have hn_11 : |n [b,c,d]|≤C^3*A := hn [b,c,d] (by simp)
  have hn_12 : |n [b,d]|≤C^2*A := hn [b,d] (by simp)
  have hn_13 : |n [c]|≤C^1*A := hn [c] (by simp)
  have hn_14 : |n [c,d]|≤C^2*A := hn [c,d] (by simp)
  have hn_15 : |n [d]|≤C^1*A := hn [d] (by simp)
  have hz_0 : |z [a]|≤C^1 := hz [a] (by simp)
  have hz_1 : |z [a,b]|≤C^2 := hz [a,b] (by simp)
  have hz_2 : |z [a,b,c]|≤C^3 := hz [a,b,c] (by simp)
  have hz_3 : |z [a,b,c,d]|≤C^4 := hz [a,b,c,d] (by simp)
  have hz_4 : |z [a,b,d]|≤C^3 := hz [a,b,d] (by simp)
  have hz_5 : |z [a,c]|≤C^2 := hz [a,c] (by simp)
  have hz_6 : |z [a,c,d]|≤C^3 := hz [a,c,d] (by simp)
  have hz_7 : |z [a,d]|≤C^2 := hz [a,d] (by simp)
  have hz_8 : |z [b]|≤C^1 := hz [b] (by simp)
  have hz_9 : |z [b,c]|≤C^2 := hz [b,c] (by simp)
  have hz_10 : |z [b,c,d]|≤C^3 := hz [b,c,d] (by simp)
  have hz_11 : |z [b,d]|≤C^2 := hz [b,d] (by simp)
  have hz_12 : |z [c]|≤C^1 := hz [c] (by simp)
  have hz_13 : |z [c,d]|≤C^2 := hz [c,d] (by simp)
  have hz_14 : |z [d]|≤C^1 := hz [d] (by simp)
  calc
    _ ≤ |(24:ℝ)*(n [] *z [a] *z [b] *z [c] *z [d])|+
      |(-6:ℝ)*(n [] *z [a] *z [b] *z [c,d])|+
      |(-6:ℝ)*(n [] *z [a] *z [b,c] *z [d])|+
      |(2:ℝ)*(n [] *z [a] *z [b,c,d])|+
      |(-6:ℝ)*(n [] *z [a] *z [b,d] *z [c])|+
      |(-6:ℝ)*(n [] *z [a,b] *z [c] *z [d])|+
      |(2:ℝ)*(n [] *z [a,b] *z [c,d])|+
      |(2:ℝ)*(n [] *z [a,b,c] *z [d])|+
      |(-1:ℝ)*(n [] *z [a,b,c,d])|+
      |(2:ℝ)*(n [] *z [a,b,d] *z [c])|+
      |(-6:ℝ)*(n [] *z [a,c] *z [b] *z [d])|+
      |(2:ℝ)*(n [] *z [a,c] *z [b,d])|+
      |(2:ℝ)*(n [] *z [a,c,d] *z [b])|+
      |(-6:ℝ)*(n [] *z [a,d] *z [b] *z [c])|+
      |(2:ℝ)*(n [] *z [a,d] *z [b,c])|+
      |(-6:ℝ)*(n [a] *z [b] *z [c] *z [d])|+
      |(2:ℝ)*(n [a] *z [b] *z [c,d])|+
      |(2:ℝ)*(n [a] *z [b,c] *z [d])|+
      |(-1:ℝ)*(n [a] *z [b,c,d])|+
      |(2:ℝ)*(n [a] *z [b,d] *z [c])|+
      |(2:ℝ)*(n [a,b] *z [c] *z [d])|+
      |(-1:ℝ)*(n [a,b] *z [c,d])|+
      |(-1:ℝ)*(n [a,b,c] *z [d])|+
      |(1:ℝ)*(n [a,b,c,d])|+
      |(-1:ℝ)*(n [a,b,d] *z [c])|+
      |(2:ℝ)*(n [a,c] *z [b] *z [d])|+
      |(-1:ℝ)*(n [a,c] *z [b,d])|+
      |(-1:ℝ)*(n [a,c,d] *z [b])|+
      |(2:ℝ)*(n [a,d] *z [b] *z [c])|+
      |(-1:ℝ)*(n [a,d] *z [b,c])|+
      |(-6:ℝ)*(n [b] *z [a] *z [c] *z [d])|+
      |(2:ℝ)*(n [b] *z [a] *z [c,d])|+
      |(2:ℝ)*(n [b] *z [a,c] *z [d])|+
      |(-1:ℝ)*(n [b] *z [a,c,d])|+
      |(2:ℝ)*(n [b] *z [a,d] *z [c])|+
      |(2:ℝ)*(n [b,c] *z [a] *z [d])|+
      |(-1:ℝ)*(n [b,c] *z [a,d])|+
      |(-1:ℝ)*(n [b,c,d] *z [a])|+
      |(2:ℝ)*(n [b,d] *z [a] *z [c])|+
      |(-1:ℝ)*(n [b,d] *z [a,c])|+
      |(-6:ℝ)*(n [c] *z [a] *z [b] *z [d])|+
      |(2:ℝ)*(n [c] *z [a] *z [b,d])|+
      |(2:ℝ)*(n [c] *z [a,b] *z [d])|+
      |(-1:ℝ)*(n [c] *z [a,b,d])|+
      |(2:ℝ)*(n [c] *z [a,d] *z [b])|+
      |(2:ℝ)*(n [c,d] *z [a] *z [b])|+
      |(-1:ℝ)*(n [c,d] *z [a,b])|+
      |(-6:ℝ)*(n [d] *z [a] *z [b] *z [c])|+
      |(2:ℝ)*(n [d] *z [a] *z [b,c])|+
      |(2:ℝ)*(n [d] *z [a,b] *z [c])|+
      |(-1:ℝ)*(n [d] *z [a,b,c])|+
      |(2:ℝ)*(n [d] *z [a,c] *z [b])| := by
      repeat first | exact le_rfl | apply (abs_add_le _ _).trans; apply add_le_add
    _ ≤ (24:ℝ)*((C^0*A)*C^1*C^1*C^1*C^1)+
    (6:ℝ)*((C^0*A)*C^1*C^1*C^2)+
    (6:ℝ)*((C^0*A)*C^1*C^2*C^1)+
    (2:ℝ)*((C^0*A)*C^1*C^3)+
    (6:ℝ)*((C^0*A)*C^1*C^2*C^1)+
    (6:ℝ)*((C^0*A)*C^2*C^1*C^1)+
    (2:ℝ)*((C^0*A)*C^2*C^2)+
    (2:ℝ)*((C^0*A)*C^3*C^1)+
    (1:ℝ)*((C^0*A)*C^4)+
    (2:ℝ)*((C^0*A)*C^3*C^1)+
    (6:ℝ)*((C^0*A)*C^2*C^1*C^1)+
    (2:ℝ)*((C^0*A)*C^2*C^2)+
    (2:ℝ)*((C^0*A)*C^3*C^1)+
    (6:ℝ)*((C^0*A)*C^2*C^1*C^1)+
    (2:ℝ)*((C^0*A)*C^2*C^2)+
    (6:ℝ)*((C^1*A)*C^1*C^1*C^1)+
    (2:ℝ)*((C^1*A)*C^1*C^2)+
    (2:ℝ)*((C^1*A)*C^2*C^1)+
    (1:ℝ)*((C^1*A)*C^3)+
    (2:ℝ)*((C^1*A)*C^2*C^1)+
    (2:ℝ)*((C^2*A)*C^1*C^1)+
    (1:ℝ)*((C^2*A)*C^2)+
    (1:ℝ)*((C^3*A)*C^1)+
    (1:ℝ)*((C^4*A))+
    (1:ℝ)*((C^3*A)*C^1)+
    (2:ℝ)*((C^2*A)*C^1*C^1)+
    (1:ℝ)*((C^2*A)*C^2)+
    (1:ℝ)*((C^3*A)*C^1)+
    (2:ℝ)*((C^2*A)*C^1*C^1)+
    (1:ℝ)*((C^2*A)*C^2)+
    (6:ℝ)*((C^1*A)*C^1*C^1*C^1)+
    (2:ℝ)*((C^1*A)*C^1*C^2)+
    (2:ℝ)*((C^1*A)*C^2*C^1)+
    (1:ℝ)*((C^1*A)*C^3)+
    (2:ℝ)*((C^1*A)*C^2*C^1)+
    (2:ℝ)*((C^2*A)*C^1*C^1)+
    (1:ℝ)*((C^2*A)*C^2)+
    (1:ℝ)*((C^3*A)*C^1)+
    (2:ℝ)*((C^2*A)*C^1*C^1)+
    (1:ℝ)*((C^2*A)*C^2)+
    (6:ℝ)*((C^1*A)*C^1*C^1*C^1)+
    (2:ℝ)*((C^1*A)*C^1*C^2)+
    (2:ℝ)*((C^1*A)*C^2*C^1)+
    (1:ℝ)*((C^1*A)*C^3)+
    (2:ℝ)*((C^1*A)*C^2*C^1)+
    (2:ℝ)*((C^2*A)*C^1*C^1)+
    (1:ℝ)*((C^2*A)*C^2)+
    (6:ℝ)*((C^1*A)*C^1*C^1*C^1)+
    (2:ℝ)*((C^1*A)*C^1*C^2)+
    (2:ℝ)*((C^1*A)*C^2*C^1)+
    (1:ℝ)*((C^1*A)*C^3)+
    (2:ℝ)*((C^1*A)*C^2*C^1) := by
      simp only [abs_mul]
      norm_num only
      gcongr
    _ = _ := by ring

theorem hasDerivAt_jet0 (n z : ℝ → List ι → ℝ) (a : ι)
    (hn : ∀w, w.length≤0 → HasDerivAt (fun t=>n t w)
      (n 0 (w++[a])-n 0 w*z 0 [a]) 0)
    (_hz : ∀w, w.length≤0 → HasDerivAt (fun t=>z t w)
      (z 0 (w++[a])-z 0 w*z 0 [a]) 0) :
    HasDerivAt (fun t=>jet0 (n t) (z t) )
      (jet1 (n 0) (z 0) a) 0 := by
  have h0 := ((hn [] (by simp)).const_mul (1:ℝ))
  have hh := h0
  convert! hh using 1
  dsimp only [jet0, jet1, List.nil_append, List.cons_append, List.append_nil]
  ring

theorem hasDerivAt_jet1 (n z : ℝ → List ι → ℝ) (a b : ι)
    (hn : ∀w, w.length≤1 → HasDerivAt (fun t=>n t w)
      (n 0 (w++[b])-n 0 w*z 0 [b]) 0)
    (hz : ∀w, w.length≤1 → HasDerivAt (fun t=>z t w)
      (z 0 (w++[b])-z 0 w*z 0 [b]) 0) :
    HasDerivAt (fun t=>jet1 (n t) (z t) a)
      (jet2 (n 0) (z 0) a b) 0 := by
  have h0 := (((hn [] (by simp)).fun_mul (hz [a] (by simp))).const_mul (-1:ℝ))
  have h1 := ((hn [a] (by simp)).const_mul (1:ℝ))
  have hh := (h0.fun_add h1)
  convert! hh using 1
  dsimp only [jet1, jet2, List.nil_append, List.cons_append, List.append_nil]
  ring

theorem hasDerivAt_jet2 (n z : ℝ → List ι → ℝ) (a b c : ι)
    (hn : ∀w, w.length≤2 → HasDerivAt (fun t=>n t w)
      (n 0 (w++[c])-n 0 w*z 0 [c]) 0)
    (hz : ∀w, w.length≤2 → HasDerivAt (fun t=>z t w)
      (z 0 (w++[c])-z 0 w*z 0 [c]) 0) :
    HasDerivAt (fun t=>jet2 (n t) (z t) a b)
      (jet3 (n 0) (z 0) a b c) 0 := by
  have h0 := ((((hn [] (by simp)).fun_mul (hz [a] (by simp))).fun_mul (hz [b] (by simp))).const_mul (2:ℝ))
  have h1 := (((hn [] (by simp)).fun_mul (hz [a,b] (by simp))).const_mul (-1:ℝ))
  have h2 := (((hn [a] (by simp)).fun_mul (hz [b] (by simp))).const_mul (-1:ℝ))
  have h3 := ((hn [a,b] (by simp)).const_mul (1:ℝ))
  have h4 := (((hn [b] (by simp)).fun_mul (hz [a] (by simp))).const_mul (-1:ℝ))
  have hh := ((((h0.fun_add h1).fun_add h2).fun_add h3).fun_add h4)
  convert! hh using 1
  dsimp only [jet2, jet3, List.nil_append, List.cons_append, List.append_nil]
  ring

theorem hasDerivAt_jet3 (n z : ℝ → List ι → ℝ) (a b c d : ι)
    (hn : ∀w, w.length≤3 → HasDerivAt (fun t=>n t w)
      (n 0 (w++[d])-n 0 w*z 0 [d]) 0)
    (hz : ∀w, w.length≤3 → HasDerivAt (fun t=>z t w)
      (z 0 (w++[d])-z 0 w*z 0 [d]) 0) :
    HasDerivAt (fun t=>jet3 (n t) (z t) a b c)
      (jet4 (n 0) (z 0) a b c d) 0 := by
  have h0 := (((((hn [] (by simp)).fun_mul (hz [a] (by simp))).fun_mul (hz [b] (by simp))).fun_mul (hz [c] (by simp))).const_mul (-6:ℝ))
  have h1 := ((((hn [] (by simp)).fun_mul (hz [a] (by simp))).fun_mul (hz [b,c] (by simp))).const_mul (2:ℝ))
  have h2 := ((((hn [] (by simp)).fun_mul (hz [a,b] (by simp))).fun_mul (hz [c] (by simp))).const_mul (2:ℝ))
  have h3 := (((hn [] (by simp)).fun_mul (hz [a,b,c] (by simp))).const_mul (-1:ℝ))
  have h4 := ((((hn [] (by simp)).fun_mul (hz [a,c] (by simp))).fun_mul (hz [b] (by simp))).const_mul (2:ℝ))
  have h5 := ((((hn [a] (by simp)).fun_mul (hz [b] (by simp))).fun_mul (hz [c] (by simp))).const_mul (2:ℝ))
  have h6 := (((hn [a] (by simp)).fun_mul (hz [b,c] (by simp))).const_mul (-1:ℝ))
  have h7 := (((hn [a,b] (by simp)).fun_mul (hz [c] (by simp))).const_mul (-1:ℝ))
  have h8 := ((hn [a,b,c] (by simp)).const_mul (1:ℝ))
  have h9 := (((hn [a,c] (by simp)).fun_mul (hz [b] (by simp))).const_mul (-1:ℝ))
  have h10 := ((((hn [b] (by simp)).fun_mul (hz [a] (by simp))).fun_mul (hz [c] (by simp))).const_mul (2:ℝ))
  have h11 := (((hn [b] (by simp)).fun_mul (hz [a,c] (by simp))).const_mul (-1:ℝ))
  have h12 := (((hn [b,c] (by simp)).fun_mul (hz [a] (by simp))).const_mul (-1:ℝ))
  have h13 := ((((hn [c] (by simp)).fun_mul (hz [a] (by simp))).fun_mul (hz [b] (by simp))).const_mul (2:ℝ))
  have h14 := (((hn [c] (by simp)).fun_mul (hz [a,b] (by simp))).const_mul (-1:ℝ))
  have hh := ((((((((((((((h0.fun_add h1).fun_add h2).fun_add h3).fun_add h4).fun_add h5).fun_add h6).fun_add h7).fun_add h8).fun_add h9).fun_add h10).fun_add h11).fun_add h12).fun_add h13).fun_add h14)
  convert! hh using 1
  dsimp only [jet3, jet4, List.nil_append, List.cons_append, List.append_nil]
  ring

lemma continuous_jet1 {X : Type*} [TopologicalSpace X]
    (n z : X → List ι → ℝ)
    (hn : ∀w, w.length≤1 → Continuous (fun x=>n x w))
    (hz : ∀w, w.length≤1 → Continuous (fun x=>z x w)) (a : ι) :
    Continuous (fun x=>jet1 (n x) (z x) a) := by
  have hn_0 := hn [] (by simp)
  have hn_1 := hn [a] (by simp)
  have hz_0 := hz [a] (by simp)
  unfold jet1
  fun_prop

lemma continuous_jet2 {X : Type*} [TopologicalSpace X]
    (n z : X → List ι → ℝ)
    (hn : ∀w, w.length≤2 → Continuous (fun x=>n x w))
    (hz : ∀w, w.length≤2 → Continuous (fun x=>z x w)) (a b : ι) :
    Continuous (fun x=>jet2 (n x) (z x) a b) := by
  have hn_0 := hn [] (by simp)
  have hn_1 := hn [a] (by simp)
  have hn_2 := hn [a,b] (by simp)
  have hn_3 := hn [b] (by simp)
  have hz_0 := hz [a] (by simp)
  have hz_1 := hz [a,b] (by simp)
  have hz_2 := hz [b] (by simp)
  unfold jet2
  fun_prop

lemma continuous_jet3 {X : Type*} [TopologicalSpace X]
    (n z : X → List ι → ℝ)
    (hn : ∀w, w.length≤3 → Continuous (fun x=>n x w))
    (hz : ∀w, w.length≤3 → Continuous (fun x=>z x w)) (a b c : ι) :
    Continuous (fun x=>jet3 (n x) (z x) a b c) := by
  have hn_0 := hn [] (by simp)
  have hn_1 := hn [a] (by simp)
  have hn_2 := hn [a,b] (by simp)
  have hn_3 := hn [a,b,c] (by simp)
  have hn_4 := hn [a,c] (by simp)
  have hn_5 := hn [b] (by simp)
  have hn_6 := hn [b,c] (by simp)
  have hn_7 := hn [c] (by simp)
  have hz_0 := hz [a] (by simp)
  have hz_1 := hz [a,b] (by simp)
  have hz_2 := hz [a,b,c] (by simp)
  have hz_3 := hz [a,c] (by simp)
  have hz_4 := hz [b] (by simp)
  have hz_5 := hz [b,c] (by simp)
  have hz_6 := hz [c] (by simp)
  unfold jet3
  fun_prop

lemma continuous_jet4 {X : Type*} [TopologicalSpace X]
    (n z : X → List ι → ℝ)
    (hn : ∀w, w.length≤4 → Continuous (fun x=>n x w))
    (hz : ∀w, w.length≤4 → Continuous (fun x=>z x w)) (a b c d : ι) :
    Continuous (fun x=>jet4 (n x) (z x) a b c d) := by
  have hn_0 := hn [] (by simp)
  have hn_1 := hn [a] (by simp)
  have hn_2 := hn [a,b] (by simp)
  have hn_3 := hn [a,b,c] (by simp)
  have hn_4 := hn [a,b,c,d] (by simp)
  have hn_5 := hn [a,b,d] (by simp)
  have hn_6 := hn [a,c] (by simp)
  have hn_7 := hn [a,c,d] (by simp)
  have hn_8 := hn [a,d] (by simp)
  have hn_9 := hn [b] (by simp)
  have hn_10 := hn [b,c] (by simp)
  have hn_11 := hn [b,c,d] (by simp)
  have hn_12 := hn [b,d] (by simp)
  have hn_13 := hn [c] (by simp)
  have hn_14 := hn [c,d] (by simp)
  have hn_15 := hn [d] (by simp)
  have hz_0 := hz [a] (by simp)
  have hz_1 := hz [a,b] (by simp)
  have hz_2 := hz [a,b,c] (by simp)
  have hz_3 := hz [a,b,c,d] (by simp)
  have hz_4 := hz [a,b,d] (by simp)
  have hz_5 := hz [a,c] (by simp)
  have hz_6 := hz [a,c,d] (by simp)
  have hz_7 := hz [a,d] (by simp)
  have hz_8 := hz [b] (by simp)
  have hz_9 := hz [b,c] (by simp)
  have hz_10 := hz [b,c,d] (by simp)
  have hz_11 := hz [b,d] (by simp)
  have hz_12 := hz [c] (by simp)
  have hz_13 := hz [c,d] (by simp)
  have hz_14 := hz [d] (by simp)
  unfold jet4
  fun_prop

end Mettapedia.Analysis.OrderedQuotientJets
