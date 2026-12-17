import Mettapedia.Combinatorics.WitnessRigidity.DecoderDual
import Mettapedia.Combinatorics.WitnessRigidity.DecoderProduct
import Mettapedia.Combinatorics.WitnessRigidity.TwelvePoints

/-!
# A twelve-state obstruction at exactly three halves

The six columns consisting of the five coordinates and the constant
have a self-orthogonal space of dependencies. A short matrix identity
certifies this property without enumerating any code assignments.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Observation

variable {X J K : Type*} [Field K] {V : Set (X → K)} {d k m : ℕ}

theorem CanDecode.pad (h : CanDecode V d k) (le : k ≤ m) : CanDecode V d m := by
  obtain ⟨p,hp⟩ := h
  let e : Fin k ↪ Fin m := ⟨Fin.castLE le,fun _ _ h => Fin.ext (congrArg (@Fin.val m) h)⟩
  let q (x) := (p x).map e
  have v : Decodes (bits K p) q 1 := by
    refine ⟨(map_injective _).comp hp.inj,?_⟩
    rintro _ ⟨i,rfl⟩
    simpa [q,bit] using read_bit K q (e i)
  exact ⟨q,by simpa using hp.compose v⟩

theorem exact_width (h : CanDecode V d (k+1)) (lo : ¬CanDecode V d k) :
    width V d = ↑(k+1 : ℕ) :=
  width_eq.mpr ⟨h,fun j hj => by
    by_contra! e
    exact lo (CanDecode.pad hj (by omega))⟩

variable [Fintype X] [Fintype J] [DecidableEq X]

theorem isotropic_of_matrix {U : Set (X → F)} (A B : J → X → F)
    (read : ∀ i, A i ∈ power U 1)
    (id : ∀ x y, (∑ i, (A i x * B i y + B i x * A i y)) =
      if x = y then (1:F) else 0) : IsotropicDual U := by
  intro μ h
  have ann (P Q : J → X → F) (z : ∀ i, pair μ (P i) = 0 ∨ pair μ (Q i) = 0) :
      ∑ x, ∑ y, μ x * μ y * ∑ i, P i x * Q i y = 0 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset X)) (t := (univ : Finset J))]
    apply sum_eq_zero
    intro i _
    have a : pair μ (Q i) * pair μ (P i) = 0 := mul_eq_zero.mpr (z i).symm
    rw [← a,pair,pair,sum_mul_sum]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
  have a := ann A B (fun i => .inl (h _ (read i)))
  have b := ann B A (fun i => .inr (h _ (read i)))
  have eq : pair μ μ = ∑ x, ∑ y, μ x * μ y * (∑ i, (A i x * B i y + B i x * A i y)) := by
    simp [pair,id,mul_ite]
  rw [eq]
  simp_rw [sum_add_distrib,mul_add,sum_add_distrib]
  rw [a,b,add_zero]

namespace Twelve
open ConferenceSection

def column (i : Fin 6) (x : Fin 12) := feature i (ConferenceSection.good x.val)

def companion (i : Fin 6) (x : Fin 12) :=
  ConferenceSection.coeff 0xaa0a88154a961a9200900951662692999914 (6*x.val+i.val)

set_option maxHeartbeats 800000 in
theorem matrix (x y : Fin 12) :
    (∑ i, (column i x * companion i y + companion i x * column i y)) =
      if x = y then (1:F) else 0 := by
  revert x y
  decide +kernel

theorem isotropic : IsotropicDual (bits F accepted) := by
  apply isotropic_of_matrix column companion _ matrix
  intro i
  change (fun x : Fin 12 => feature i (ConferenceSection.good x.val)) ∈ _
  by_cases a : i.val = 5
  · simpa [feature,a] using
      (constant (V := bits F accepted) (d := 1) (1:F))
  let j : Fin 5 := ⟨i.val,by omega⟩
  have e : j.castSucc = i := Fin.ext rfl
  have m := read_bit F accepted (false,j)
  simpa only [accepted,point_bit,e] using m

theorem lower : ¬CanDecode (readings table) 2 4 := by
  rintro ⟨c,h⟩
  let p (i) : Points table := ⟨accepted i,accepted_in i⟩
  have inj : Function.Injective p := fun _ _ e => accepted_inj (congrArg Subtype.val e)
  apply isotropic.width (d := 2) (k := 4) (by decide) (by simp)
  have r := h.restrict p inj
  refine ⟨_,r.inj,?_⟩
  rintro _ ⟨i,rfl⟩
  exact r.read _ ⟨_,⟨i,rfl⟩,rfl⟩

theorem upper : CanDecode (readings table) 1 5 := by
  let c (x : Points table) := x.val.image Prod.snd
  have e (x : Points table) (i : Site) : i.2 ∈ c x ↔ i ∈ x.val := by
    obtain ⟨x,hx⟩ := x
    have mem : x ∈ support := by simpa [table] using hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp mem
    simp [c,accepted,point]
  refine ⟨c,fun x y eq => Subtype.ext (Finset.ext fun i => by rw [← e x,← e y,eq]),?_⟩
  rintro _ ⟨i,rfl⟩
  convert read_bit F c i.2 using 1
  funext x
  simp [bit,e x i]

theorem width_five : width (readings table) 2 = ↑(5:ℕ) := by
  obtain ⟨c,u⟩ := upper
  exact exact_width (k := 4) ⟨c,u.mono (by decide)⟩ lower

theorem sharp_endpoint :
    Fintype.card Site = 7+3 ∧ Indicator table ∧ DegreeLE table 7 ∧
    (∀ e < 7, ¬ DegreeLE table e) ∧ 2*weight table = 3*2^3 ∧
    width (readings table) 2 = ↑(3+2:ℕ) :=
  ⟨by simp [Site],indicator,degree,degree.tight (m := 3) (by simp [Site])
    (by rw [weight_eq];decide) (by rw [weight_eq];decide),by rw [weight_eq];decide,width_five⟩

end Twelve
end Mettapedia.Combinatorics.WitnessRigidity.Observation
