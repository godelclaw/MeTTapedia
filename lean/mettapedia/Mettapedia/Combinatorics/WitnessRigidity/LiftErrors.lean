import Mettapedia.Combinatorics.WitnessRigidity.ErrorFloor

/-!
# Counting errors on the original bits

The compressed symbol at the origin has twelve realizations.
Every other symbol has a unique realization. All these points
lie in the affine closure.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace ConferenceSection

open Observation

variable {J : Type*} [Fintype J] [DecidableEq J]

def realize : (s : Sample) → Fin (prize s) → Finset Site
  | none, i => accepted i
  | some t, _ => rejected t

theorem realize_good (s : Sample) (i : Fin (prize s)) :
    table (realize s i) ≠ 0 ↔ s = none := by
  cases s with
  | none => exact iff_of_true (accepted_in i) rfl
  | some t => simp [realize,rejected_out]

theorem realize_hull (s : Sample) (i : Fin (prize s)) :
    Hull (bits F id) target 1 (realize s i) := by
  cases s with
  | none => exact hull_of_mem (accepted_in i)
  | some t => exact probe_hull (some t)

theorem realize_eq {s t : Sample} {i : Fin (prize s)} {k : Fin (prize t)}
    (h : realize s i = realize t k) : s = t := by
  have e := realize_good s i
  rw [h,realize_good] at e
  cases s <;> cases t
  · rfl
  · simp at e
  · simp at e
  exact congrArg some (rejected_inj h)

theorem realize_inj (s : Sample) : Function.Injective (realize s) := by
  cases s with
  | none => exact accepted_inj
  | some i => simp [realize,Function.Injective,prize]

abbrev Choice (s : J → Sample) := ∀ j, Fin (prize (s j))

def raw (s : J → Sample) (k : Choice s) (j : J) := realize (s j) (k j)

def physical (a : Σ s : J → Sample, Choice s) := flatten (raw a.1 a.2)

theorem physical_inj : Function.Injective (physical (J := J)) := by
  rintro ⟨s,i⟩ ⟨t,k⟩ h
  have e : raw s i = raw t k := by
    simpa [physical] using congrArg Observation.row h
  have eq : s = t := funext fun j => realize_eq (congrFun e j)
  subst t
  have v : i = k := funext fun j => realize_inj _ (congrFun e j)
  rw [v]

omit [DecidableEq J] in
theorem center_binary (s : J → Sample) :
    copiesOf J center s = 0 ∨ copiesOf J center s = 1 :=
  tensor_binary (t := fun _ : J => center) (fun _ x => by cases x <;> simp [center]) s

theorem physical_good (s : J → Sample) (k : Choice s) :
    copiesOf J center s ≠ 0 ↔ copies (physical ⟨s,k⟩) := by
  have e (x) : center x ≠ 0 ↔ x = none := by cases x <;> simp [center]
  simp [copiesOf,prod_ne_zero_iff,copies,physical,raw,e,realize_good]

open scoped Classical in
noncomputable def extras (P : Finset (J × Site) → Prop) :=
  univ.filter (fun x => P x ∧ ¬ copies x)

theorem prices_le {f : (J → Sample) → F} (P : Finset (J × Site) → Prop)
    (binary : ∀ s, f s = 0 ∨ f s = 1)
    (valid : ∀ x, copies x → P x)
    (lift : ∀ s k, f s ≠ 0 ↔ P (physical ⟨s,k⟩)) :
    prices J f ≤ (extras P).card := by
  classical
  let R (x) := if P x ∧ ¬copies x then 1 else (0:ℕ)
  have e (s : J → Sample) (i : Choice s) :
      ZMod.val ((f - copiesOf J center) s) = R (physical ⟨s,i⟩) := by
    have hc := physical_good s i
    have he := lift s i
    by_cases ok : copies (physical ⟨s,i⟩)
    · have h := valid _ ok
      simp [Pi.sub_apply,(binary s).resolve_left (he.mpr h),
        (center_binary s).resolve_left (hc.mpr ok),R,ok]
    have z := not_ne_iff.mp (mt hc.mp ok)
    by_cases hx : P (physical ⟨s,i⟩)
    · simp [R,hx,ok,z,(binary s).resolve_left (he.mpr hx),ZMod.val_one_eq_one_mod]
    simp [R,hx,z,not_ne_iff.mp (mt he.mp hx)]
  have he : prices J f = ∑ a : Σ s : J → Sample, Choice s, R (physical a) := by
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro s _
    simp_rw [← e]
    simp [copiesOf,Fintype.card_pi,Choice]
  rw [he,← sum_image physical_inj.injOn]
  refine (sum_le_univ_sum_of_nonneg (f := R) (fun _ => Nat.zero_le _)).trans_eq ?_
  simp [R,extras,sum_boole]

theorem replace_base {u : Finset Site → F} (z : ∀ x, target x → u x = 0)
    (s : Sample) (i : Fin (prize s)) : u (realize s i) = u (probe s) := by
  cases s with
  | none => exact (z _ (accepted_in i)).trans (z _ (accepted_in 0)).symm
  | some t => rfl

theorem valid_affine {l : Finset (J × Site) → F} (h : LinearForm l)
    (z : ∀ x, copies x → l x = 0) (s : J → Sample) (k : Choice s) :
    l (physical ⟨s,k⟩) = 0 := by
  have hull : Hull (blockReads F J Site) (All (fun _ => target)) 1 (raw s k) :=
    hull_product.mpr (fun j => realize_hull _ (k j))
  exact hull _ (block_power.mpr h.cost.degree)
    (fun x hx => z (flatten x) (by simpa only [copies,row_flatten,All,target] using hx))

theorem valid_quadratic {q : Finset (J × Site) → F} (h : DegreeLE q 2)
    (z : ∀ x, copies x → q x = 0) :
    ∃ g ∈ localPower J (bits F signal) 1, ∀ s k, q (physical ⟨s,k⟩) = g s := by
  let V := fun _ : J => bits F (id : Finset Site → Finset Site)
  let P := fun _ : J => target
  let b := fun _ : J => accepted 0
  have base : All P b := fun _ => accepted_in 0
  let f := fun y => q (flatten y)
  have read : f ∈ power (localReads V) (1+1) := block_power.mpr h
  have valid : ∀ x, All P x → f x = 0 := fun x hx =>
    z (flatten x) (by simpa only [copies,row_flatten,All,target,P] using hx)
  let u := fun j => restrictAt f j b
  have vz (j x) (hx : target x) : u j x = 0 := valid _ (update_all base hx)
  let p := fun _ : J => probe
  have cheap : (fun y => f (assemble p y)) ∈ localPower J (bits F signal) 1 :=
    traces_power (V := V) (W := fun _ : J => bits F signal) (p := p) base
      (fun _ => probe_hull) (fun _ => signal_cheap) ⟨f,read,valid,rfl⟩
  refine ⟨_,cheap,?_⟩
  intro s k
  change f (raw s k) = f (assemble p s)
  rw [split_on_hull (d := 1) read valid base (a := raw s k)
        (fun j => realize_hull _ (k j)),
      split_on_hull (d := 1) read valid base (a := assemble p s)
        (fun j => probe_hull _)]
  exact sum_congr rfl fun j _ => replace_base (vz j) (s j) (k j)

variable {A I : Type*}

def satisfies (l : A → Finset (J × Site) → F) (q : I → Finset (J × Site) → F)
    (x : Finset (J × Site)) := (∀ a, l a x = 0) ∧ ∀ i, q i x = 0

/-- Validity on all good inputs forces many errors when one equation is saved. -/
theorem extra_lower [Fintype I] (l : A → Finset (J × Site) → F)
    (q : I → Finset (J × Site) → F)
    (dl : ∀ a, LinearForm (l a)) (dq : ∀ i, DegreeLE (q i) 2)
    (valid : ∀ x, copies x → satisfies l q x)
    (budget : 2 * Fintype.card I < 3 * Fintype.card J) :
    floorCount (Fintype.card J) ≤ (extras (satisfies l q)).card := by
  classical
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  choose g read eq using fun i => valid_quadratic (dq i)
    (fun x hx => (valid x hx).2 i)
  let f (s : J → Sample) : F := if ∀ i, g i s = 0 then 1 else 0
  have binary (s) : f s = 0 ∨ f s = 1 := by unfold f; split <;> simp
  have hit (s) : f s ≠ 0 ↔ ∀ i, g i s = 0 := by simp [f]
  have lift (s) (k : Choice s) : f s ≠ 0 ↔ satisfies l q (physical ⟨s,k⟩) := by
    have e (a) : l a (physical ⟨s,k⟩) = 0 :=
      valid_affine (dl a) (fun x hx => (valid x hx).1 a) s k
    rw [hit,satisfies,and_iff_right e]
    simp_rw [eq]
  have deg : f ∈ localPower J (bits F signal) (2 * Fintype.card I) := by
    have h := equations g (fun _ => univ.erase 0) (fun _ => 1)
      (V := localReads (fun _ : J => bits F signal))
      read (fun _ _ nz => mem_erase.mpr ⟨nz,mem_univ _⟩) binary hit
    rwa [sum_const_nat (fun _ _ => rfl),card_erase_of_mem (mem_univ _),
      card_univ,card_univ,show Fintype.card F = 3 from ZMod.card 3,
      show 3-1 = 2 by decide,mul_one,Nat.mul_comm] at h
  exact (scale_error deg budget (even_two_mul _)).trans (prices_le _ binary valid lift)

end ConferenceSection

end Mettapedia.Combinatorics.WitnessRigidity
