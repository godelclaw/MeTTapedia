import Mettapedia.Combinatorics.WitnessRigidity.FiberLiftWiring

/-!
# Adding an arbitrary observation on a designated set of sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberLift
open Finset CrossRead ProbeProjection FiberMonitor FiberReserve FiberCorner
open scoped Classical

noncomputable section

variable {I V : Type} [Fintype I] [AddCancelCommMonoid V]
variable {v : I → V} {s : V} {x : Bits I} {S T U : Finset I} {h : ℕ}

theorem enlarge (v : I → V) (he : forms v S = forms v T)
    (hs : Disjoint U S) (ht : Disjoint U T) :
    forms v (U ∪ S) = forms v (U ∪ T) := by
  induction U using Finset.induction_on with
  | empty => simpa
  | @insert i U hi ih =>
    rw [disjoint_insert_left] at hs ht
    rw [insert_union,insert_union,new_forms _ (by simp [hi,hs.1]),
      new_forms _ (by simp [hi,ht.1]),ih hs.2 ht.2]

variable {B : Type} [AddCancelCommMonoid B]

omit [Fintype I] in
theorem pair_sum (u : I → B) (v : I → V) (T : Finset I) (x : Bits I) :
    tally (fun i => (u i,v i)) T x = (tally u T x,tally v T x) := by
  unfold tally
  induction T using Finset.induction_on with
  | empty => simp; rfl
  | @insert i T hi ih =>
    rw [sum_insert hi,sum_insert hi,sum_insert hi,ih]
    cases x i <;> simp

theorem on_subset {u : I → B} (h : ∀ i ∉ S, u i = 0) (ht : Disjoint S T) :
    forms (fun i => (v i,u i)) T = (forms v T).image (fun b => (b,0)) := by
  have he (x : Bits I) : tally u T x = 0 :=
    sum_eq_zero fun i hi => by simp [h i (disjoint_right.mp ht hi)]
  ext b
  simp only [mem_forms,pair_sum,he,mem_image]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,⟨x,rfl⟩,rfl⟩
  rintro ⟨_,⟨x,rfl⟩,rfl⟩
  exact ⟨x,rfl⟩

theorem extra {u : I → B} (hv : Short v h) (hu : ∀ i ∉ S, u i = 0) :
    Short (fun i => (v i,u i)) (S.card+h) := by
  intro T
  obtain ⟨W,hw,hc,he⟩ := hv (T \ S)
  have he' : Disjoint S W := sdiff_disjoint.symm.mono_right hw
  refine ⟨T ∩ S ∪ W,union_subset inter_subset_left (hw.trans sdiff_subset),
    (card_union_le _ _).trans (Nat.add_le_add (card_le_card inter_subset_right) hc),?_⟩
  have hh : forms (fun i => (v i,u i)) W = forms (fun i => (v i,u i)) (T \ S) := by
    rw [on_subset hu he',on_subset hu sdiff_disjoint.symm,he]
  have hs := enlarge _ hh (he'.mono_left (inter_subset_right (s₁ := T)))
    (sdiff_disjoint.symm.mono_left inter_subset_right)
  rwa [show T ∩ S ∪ T \ S = T by ext i; simp; tauto] at hs

def pin (S : Finset I) (v : I → V) (i : I) := (v i, if i ∈ S then (1:ℕ) else 0)

def ZeroOn (S : Finset I) (x : Bits I) := ∀ i ∈ S, x i = false

theorem pin_short (hv : Short v h) (S : Finset I) : Short (pin S v) (S.card+h) :=
  extra hv fun _ hi => ite_eq_right hi

theorem pin_iff :
    cell (pin S v) (s,0) x ↔ cell v s x ∧ ZeroOn S x := by
  change tally (pin S v) univ x = (s,0) ↔ _
  unfold pin
  rw [pair_sum,Prod.mk.injEq]
  refine and_congr_right fun _ => ?_
  rw [tally,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro h i hi
    have := h i (mem_univ _)
    cases e : x i <;> simp_all
  intro h i _
  by_cases hi : i ∈ S
  · simp [h i hi]
  simp [hi]

end

end Mettapedia.Combinatorics.WitnessRigidity.FiberLift
