import Mettapedia.QuantumTheory.YangMills.BinaryDuality
import Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock

/-!
# Flat binary link fields on the four-torus

The sums of a flat field along positive paths are unchanged by
permutations. The path to each nonzero site and four periods then
determine a flat connection even when the sides are even.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.BinaryTorus

open BinaryFlux (Bits twice)
open TwistPlanes (Bit Label)
open CenteredConnectors SU2CenteredBlock
open StrongCouplingCrossing (Plane)

abbrev Bonds (X : Type) := Bits (X × Axis)
abbrev Plaquettes (X : Type) := Bits (Plane 4 × X)

variable {X : Type} [AddCommGroup X] (e : Axis → X)

def curl (U : Bonds X) (x : X) (i j : Axis) :=
  U (x,i) + U (x+e i,j) + U (x+e j,i) + U (x,j)

def boundary : Bonds X →+ Plaquettes X where
  toFun := fun U px => curl e U px.2 px.1.1.1 px.1.1.2
  map_zero' := by ext; simp [curl]
  map_add' := by intros; ext; simp [curl]; abel

variable {e}

theorem square {U : Bonds X} (h : boundary e U = 0) (x : X) (i j : Axis) :
    U (x,i) + U (x+e i,j) = U (x,j) + U (x+e j,i) := by
  have ho {k l : Axis} (hl : k<l) :
      U (x,k) + U (x+e k,l) = U (x,l) + U (x+e l,k) := by
    have hu : curl e U x k l = 0 := congrFun h (⟨(k,l),hl⟩,x)
    have hv := congrArg (· + (U (x,l) + U (x+e l,k))) hu
    unfold curl at hv
    rw [add_assoc (U (x,k) + _),add_assoc (U (x,k) + _),add_comm (U (x+e l,k)) (U (x,l)),
      twice, add_zero,zero_add] at hv
    exact hv
  rcases lt_trichotomy i j with hij|rfl|hji
  · exact ho hij
  · rfl
  · exact (ho hji).symm

variable (e)

def run (U : Bonds X) (x : X) : List Axis → Bit
  | [] => 0
  | i::r => U (x,i) + run U (x+e i) r

theorem run_add (U V : Bonds X) (x : X) (r : List Axis) :
    run e (U+V) x r = run e U x r + run e V x r := by
  induction r generalizing x with
  | nil => simp [run]
  | cons i r ih => simp only [run,Pi.add_apply,ih]; abel

theorem run_append (U : Bonds X) (x : X) (r s : List Axis) :
    run e U x (r++s) = run e U x r + run e U (x+(r.map e).sum) s := by
  induction r generalizing x with
  | nil => simp [run]
  | cons i r ih => simp [run,ih,add_assoc]

theorem reorder {U : Bonds X} (h : boundary e U = 0) (x : X)
    {r s : List Axis} (he : r.Perm s) : run e U x r = run e U x s := by
  induction he generalizing x with
  | nil => rfl
  | cons i hp ih => simp [run,ih]
  | swap i j r =>
    simp only [run,← add_assoc]
    rw [square h x j i,add_right_comm x]
  | trans _ _ ih₁ ih₂ => exact (ih₁ x).trans (ih₂ x)

variable (n : Axis → ℕ) [∀ i, NeZero (n i)]

def route (x : Box n) : List Axis :=
  List.replicate (x 0).val 0 ++ List.replicate (x 1).val 1 ++
    List.replicate (x 2).val 2 ++ List.replicate (x 3).val 3

omit [∀ i, NeZero (n i)] in
theorem hits (x : Box n) (i : Axis) : (route n x).count i = (x i).val := by
  fin_cases i <;> simp [route,List.count_replicate]

theorem endpoint (x : Box n) : ((route n x).map (unit n)).sum = x := by
  funext i
  simp only [route,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,
    Pi.add_apply,Pi.smul_apply]
  fin_cases i <;> simp [unit,nsmul_eq_mul]

def lap (i : Axis) : List Axis := List.replicate (n i) i

omit [∀ i, NeZero (n i)] in
theorem lap_zero (i : Axis) : ((lap n i).map (unit n)).sum = 0 := by
  funext j
  by_cases h : j = i
  · subst j
    simp [lap,List.sum_replicate,Pi.smul_apply,unit,nsmul_eq_mul]
  · simp [lap,List.sum_replicate,Pi.smul_apply,unit,h]

theorem advance (x : Box n) (i : Axis) :
    (x i).val + 1 = ((x+unit n i) i).val +
      (if (x i).val + 1 = n i then n i else 0) := by
  have he : (x+unit n i) i = ((↑((x i).val+1) : ZMod (n i))) := by simp [unit]
  rw [he,ZMod.val_natCast]
  by_cases h : (x i).val + 1 = n i
  · simp [h]
  · have hlt : (x i).val + 1 < n i := by have := (x i).val_lt; omega
    simp [h,Nat.mod_eq_of_lt hlt]

theorem path_change (x : Box n) (i : Axis) :
    (route n x ++ [i]).Perm
      ((if (x i).val + 1 = n i then lap n i else []) ++ route n (x+unit n i)) := by
  apply List.perm_iff_count.mpr
  intro j
  by_cases h : j = i
  · subst j
    have hu := advance n x i
    split <;> rename_i hh <;> simp [List.count_append,hits,lap,hh] at hu ⊢ <;> omega
  · split <;> simp [List.count_append,lap,hits,h,Ne.symm h,unit,List.count_replicate]

/-- The extra edge contributes the period precisely on wraparound. -/
theorem crossing {U : Bonds (Box n)} (h : boundary (unit n) U = 0)
    (x : Box n) (i : Axis) :
    run (unit n) U 0 (route n x) + U (x,i) =
      (if (x i).val + 1 = n i then run (unit n) U 0 (lap n i) else 0) +
        run (unit n) U 0 (route n (x+unit n i)) := by
  have he := reorder _ h 0 (path_change n x i)
  by_cases hi : (x i).val + 1 = n i <;>
    simpa [hi,run_append,lap_zero,endpoint,run] using he

def record (U : Bonds (Box n)) :
    (boundary (unit n)).range × Bits {x : Box n // x ≠ 0} × Bits Axis :=
  ((boundary (unit n)).rangeRestrict U,
    (fun x => run (unit n) U 0 (route n x.val)),
    fun i => run (unit n) U 0 (lap n i))

theorem record_injective : Function.Injective (record n) := by
  intro U V he
  have hc : boundary (unit n) (U+V) = 0 := by
    have h : boundary (unit n) U = boundary (unit n) V :=
      congrArg (fun p => p.1.val) he
    rw [map_add,h,BinaryFlux.dup]
  have hp (i) : run (unit n) (U+V) 0 (lap n i) = 0 := by
    have h : run (unit n) U 0 (lap n i) = run (unit n) V 0 (lap n i) :=
      congrArg (fun p => p.2.2 i) he
    rw [run_add,h,twice]
  have hx (x) : run (unit n) (U+V) 0 (route n x) = 0 := by
    by_cases hz : x = 0
    · simp [hz,route,run]
    have h : run (unit n) U 0 (route n x) = run (unit n) V 0 (route n x) :=
      congrArg (fun p => p.2.1 ⟨x,hz⟩) he
    rw [run_add,h,twice]
  funext l
  obtain ⟨x,i⟩ := l
  have hu := crossing n hc x i
  simp only [hp,hx,ite_self,zero_add,Pi.add_apply] at hu
  exact add_right_cancel (hu.trans (twice (V (x,i))).symm)


abbrev Image := (boundary (unit n)).range

theorem plane_card : Fintype.card (Plane 4) = 6 := by decide

theorem image_lower : 2^(3*(Fintype.card (Box n) - 1)) ≤ Fintype.card (Image n) := by
  let V := Fintype.card (Box n)
  have he := Fintype.card_le_of_injective _ (record_injective n)
  have hc : Fintype.card {x : Box n // x ≠ 0} = V - 1 := by
    rw [Fintype.card_subtype_compl (fun x : Box n => x = 0)]
    simp [V]
  have hb : Fintype.card Bit = 2 := ZMod.card _
  simp only [Bonds,Bits,Fintype.card_fun,hb,Fintype.card_prod,hc,Axis,Fintype.card_fin] at he
  have hv : 0 < V := Fintype.card_pos
  have hu : V * 4 = 3*(V-1)+(V-1)+4 := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(V-1) * 2^4 by positivity)
  rw [← mul_assoc,← pow_add,← pow_add,← hu]
  exact he

theorem count :
    Fintype.card (Plaquettes (Box n)) ≤
      Fintype.card Label * Fintype.card (Image n) * Fintype.card (Image n) := by
  have hp : Fintype.card Bit = 2 := ZMod.card _
  have hv : 0 < Fintype.card (Box n) := Fintype.card_pos
  refine le_trans ?_ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (image_lower n)) (image_lower n))
  simp only [Plaquettes,Bits,Label,Fintype.card_fun,Fintype.card_prod,hp,plane_card,← pow_add]
  exact le_of_eq (congrArg (fun k : ℕ => 2^k) (by omega))

end Mettapedia.QuantumTheory.YangMills.BinaryTorus
