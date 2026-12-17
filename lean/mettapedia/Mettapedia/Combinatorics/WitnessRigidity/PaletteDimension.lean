import Mettapedia.Combinatorics.WitnessRigidity.PaletteLabels

/-!
# Any separating map needs at least one output dimension per site
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

open Observation

variable {I J : Type*}

theorem trit_read [Fintype I] (L : Input I →ₗ[F] F) :
    (fun w => L (unpack w)) ∈ power (cells I) 1 := by
  classical
  let a (i : I) : Input I := (Pi.single i 1,0)
  let b (i : I) : Input I := (0,Pi.single i 1)
  have f (w : I → F × F) :
      unpack w = ∑ i, ((w i).1 • a i + (w i).2 • b i) := by
    ext j <;> simp [unpack,a,b,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
  have u (i : I) : (fun w : I → F × F => (w i).1) ∈ power (cells I) 1 :=
    observe ⟨i,readBit true,⟨true,rfl⟩,rfl⟩
  have v (i : I) : (fun w : I → F × F => (w i).2) ∈ power (cells I) 1 :=
    observe ⟨i,readBit false,⟨false,rfl⟩,rfl⟩
  simp_rw [f,map_sum,map_add,map_smul,smul_eq_mul]
  apply Observation.sum
  intro i _
  simp_rw [mul_comm _ (L (a i)),mul_comm _ (L (b i))]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (u i)) (Submodule.smul_mem _ _ (v i))

theorem trit_quad [Fintype I] {q : Input I → F} (h : Quadratic q) :
    (fun w => q (unpack w)) ∈ power (cells I) 2 := by
  classical
  exact pullback (e := 1) (d := 2) (f := q) (unpack (I := I)) (V := linear (Input I)) (W := cells I)
    (fun _ z => by obtain ⟨l,rfl⟩ := z; exact trit_read l) (quadratic_power h)

def legal (I : Type*) : Set (Input I) := {p | Valid p.1 p.2}

theorem count_degrees [Fintype I] [Fintype J] {P : Input I → Vec J}
    (h : Quadratic P) (s : Separating P) : Fintype.card I ≤ Fintype.card J ∧
      (3 ∣ (P '' legal I).ncard → Fintype.card I < Fintype.card J) := by
  classical
  let A := (P '' legal I).toFinset
  let chi (z : Vec J) (w : I → F × F) : F := if P (unpack w) = z then 1 else 0
  let y (z : Vec J) (i : J) (w : I → F × F) := tritLabel (z i) (P (unpack w) i)
  have d (i : J) := trit_quad (q := fun w => P w i) (components.mp h i)
  have u (z : Vec J) (i : J) : y z i ∈ power (cells I) 4 := tritLabel_degree (d i) _
  have f (z : Vec J) : chi z = fun w => ∏ i, y z i w := by
    funext w
    exact (label_product z (P (unpack w))).symm
  have t : (fun w => ∑ z ∈ A, chi z w) = tensor (fun _ : I => letter) := by
    funext w
    by_cases v : Valid (unpack w).1 (unpack w).2
    · have a : P (unpack w) ∈ A := Set.mem_toFinset.mpr ⟨_,v,rfl⟩
      simp [chi,a,(letters_value w).mpr v]
    have n : P (unpack w) ∉ A := by
      intro k
      obtain ⟨p,hp,e⟩ := Set.mem_toFinset.mp k
      exact v (s _ _ e hp)
    unfold Valid at v
    push Not at v
    obtain ⟨i,u,r⟩ := v
    have d : tensor (fun _ : I => letter) w = 0 := prod_eq_zero (mem_univ i)
      (by simp [letter,show (w i).1 = 0 from u,show (w i).2 ≠ 0 from r])
    simp [chi,n,d]
  have k (z : Vec J) : chi z ∈ power (cells I) (Fintype.card J * 4) := by
    have g := Observation.product univ (y z) (fun _ => 4) (fun i _ => u z i)
    rwa [sum_const_nat (fun _ _ => rfl),card_univ,← f] at g
  have l := Observation.sum (V := cells I) A chi (fun z _ => k z)
  rw [t] at l
  have pos := local_detect.lower l
  refine ⟨by omega,?_⟩
  intro small
  have van : (A.card : F) = 0 := by
    change (↑(P '' legal I).toFinset.card : F) = 0
    rw [Set.ncard_eq_toFinset_card'] at small
    obtain ⟨b,e⟩ := small
    rw [e,Nat.cast_mul,show (↑(3:ℕ) : F) = 0 by decide,zero_mul]
  have drop (z : Vec J) : chi z - chi 0 ∈ power (cells I) (Fintype.card J * 4 - 1) := by
    rw [f,f]
    have g := lose_degree (d := 3) (y z) (y 0) (u z) (u 0)
      (fun i => tritLabel_diff (d i) (z i)) univ
    rwa [card_univ] at g
  have r := Observation.sum (V := cells I) A (fun z => chi z - chi 0) (fun z _ => drop z)
  simp only [Pi.sub_apply,sum_sub_distrib,sum_const,nsmul_eq_mul,van,zero_mul,sub_zero,t] at r
  have p := local_detect.lower r
  have a : 0 < A.card := card_pos.mpr
    ⟨P 0,Set.mem_toFinset.mpr ⟨0,fun _ _ => rfl,rfl⟩⟩
  have c : 3 ≤ A.card := Nat.le_of_dvd a (by
    rw [Set.ncard_eq_toFinset_card'] at small; exact small)
  have j : 0 < Fintype.card J := by
    have := Finset.card_le_univ A
    simp only [Vec,Fintype.card_fun,F,ZMod.card] at this
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at this
    omega
  omega

theorem dimensions [Fintype I] [Fintype J] {P : Input I → Vec J}
    (h : Quadratic P) (s : Separating P) : Fintype.card I ≤ Fintype.card J :=
  (count_degrees h s).1

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
