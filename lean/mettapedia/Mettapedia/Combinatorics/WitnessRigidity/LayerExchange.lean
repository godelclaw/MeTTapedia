import Mettapedia.Combinatorics.WitnessRigidity.LayerInterpolation

/-!
# Exchanging two coordinates on a layer

Any change of value on a layer occurs on some exchange edge.
Restrict to the two orientations of that edge and subtract.
Every surviving monomial loses at least one degree.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LayerClosure

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  {n d j q : ℕ} {E : Set ℕ} {f : Finset ι → K}
  {a b : ι} {x y : Finset ι}

omit [Fintype ι] [Field K] in
theorem exchange (hx : x.card = j) (hy : y.card = j) (ne : f x ≠ f y) :
    ∃ a b : ι, ∃ t : Finset ι, a ≠ b ∧ a ∉ t ∧ b ∉ t ∧ t.card + 1 = j ∧
      f (insert a t) ≠ f (insert b t) := by
  induction x using WellFounded.induction (measure (fun s : Finset ι => (s \ y).card)).wf with
  | h x ih =>
    have diff : x ≠ y := fun e => ne (congrArg f e)
    obtain ⟨a,ha,ha'⟩ := not_subset.mp (show ¬x ⊆ y from fun h =>
      diff (eq_of_subset_of_card_le h (by omega)))
    obtain ⟨b,hb,hb'⟩ := not_subset.mp (show ¬y ⊆ x from fun h =>
      diff (eq_of_subset_of_card_le h (by omega)).symm)
    have hne : a ≠ b := by rintro rfl; contradiction
    have ba := notMem_mono (erase_subset a x) hb'
    have size : (x.erase a).card + 1 = j := by rw [← hx,card_erase_add_one ha]
    by_cases h : f (insert a (x.erase a)) = f (insert b (x.erase a))
    · rw [insert_erase ha] at h
      apply ih (insert b (x.erase a)) _ (by rw [card_insert_of_notMem ba,size])
        (by rwa [← h])
      change (insert b (x.erase a) \ y).card < (x \ y).card
      rw [insert_sdiff_of_mem _ hb,erase_sdiff_comm]
      exact card_erase_lt_of_mem (mem_sdiff.mpr ⟨ha,ha'⟩)
    exact ⟨a,b,x.erase a,hne,notMem_erase _ _,ba,size,h⟩

def rest (a b : ι) := ({a,b} : Finset ι)ᶜ

def embed (s : Finset ι) (x : Finset s) : Finset ι :=
  x.map (Function.Embedding.subtype (· ∈ s))

def restrictTo (s : Finset ι) (x : Finset ι) : Finset s := x.subtype (· ∈ s)

omit [Fintype ι] [DecidableEq ι] in
theorem embed_subset (s : Finset ι) (x : Finset s) : embed s x ⊆ s := by
  intro i hi
  obtain ⟨u,_,rfl⟩ := mem_map.mp hi
  exact u.property

omit [Fintype ι] in
theorem embed_restrict (s x : Finset ι) : embed s (restrictTo s x) = x ∩ s := by
  rw [embed,restrictTo,subtype_map,filter_mem_eq_inter]

omit [Fintype ι] [DecidableEq ι] in
theorem embed_card (s : Finset ι) (x : Finset s) : (embed s x).card = x.card := card_map _

theorem rest_card (ne : a ≠ b) : Fintype.card (rest a b) = Fintype.card ι - 2 := by
  rw [Fintype.card_coe,rest,card_compl,card_pair ne]

theorem subset_rest : x ⊆ rest a b ↔ a ∉ x ∧ b ∉ x := by
  simp [rest,subset_iff]
  grind

theorem rest_avoids (a b : ι) (x : Finset (rest a b)) :
    a ∉ embed (rest a b) x ∧ b ∉ embed (rest a b) x :=
  subset_rest.mp (embed_subset _ _)

theorem pull_degree {κ : Type*} [Fintype κ] [DecidableEq κ] (h : DegreeLE f d)
    (u : Finset κ → Finset ι) (lin : ∀ i, DegreeLE (fun x => bit K i (u x)) 1) :
    DegreeLE (fun x => f (u x)) d := by
  apply Observation.power_id.mp
  have t := Observation.pullback (V := Observation.bits K (id : Finset ι → Finset ι))
    (W := Observation.bits K (id : Finset κ → Finset κ)) (e := 1) u
    (by rintro _ ⟨i,rfl⟩; exact Observation.power_id.mpr (lin i))
    (Observation.power_id.mpr h)
  rwa [Nat.mul_one] at t

theorem embed_degree (hf : DegreeLE f d) (s : Finset ι) :
    DegreeLE (fun x => f (embed s x)) d := by
  apply pull_degree hf
  intro i
  by_cases h : i ∈ s
  · have e : (fun x => bit K i (embed s x)) = bit K (⟨i,h⟩ : s) := by
      funext x
      have l : i ∈ embed s x ↔ (⟨i,h⟩ : s) ∈ x := by
        constructor
        · intro hx
          obtain ⟨j,hj,e⟩ := mem_map.mp hx
          exact (show j = ⟨i,h⟩ from Subtype.ext e) ▸ hj
        exact fun hx => mem_map.mpr ⟨_,hx,rfl⟩
      simp only [bit,l]
    rw [e]
    exact (LinearForm.bit _ _).cost.degree
  have e : (fun x => bit K i (embed s x)) = fun _ => 0 := by
    funext x
    simp [bit,notMem_mono (embed_subset s x) h]
  rw [e]
  exact ((Cost.constant _).mono (by omega)).degree

theorem restrict_degree (s : Finset ι) {g : Finset s → K} (hg : DegreeLE g d) :
    DegreeLE (fun x => g (restrictTo s x)) d := by
  apply pull_degree hg
  intro i
  have e : (fun x => bit K i (restrictTo s x)) = bit K (i : ι) := by
    funext x
    simp [bit,restrictTo]
  rw [e]
  exact (LinearForm.bit _ _).cost.degree

theorem degree_zero_constant (h : DegreeLE f 0) : ∀ x y, f x = f y := by
  obtain ⟨c,hc,rfl⟩ := representation h
  have e (x) : (boolean K ι 1).apply c x = c ∅ := by
    unfold Table.apply
    rw [sum_eq_single ∅]
    · simp [boolean,monomial]
    · intro t _ ht
      rw [hc _ (by simpa [boolean] using card_pos.mpr (nonempty_iff_ne_empty.mpr ht)),mul_zero]
    · simp
  exact fun _ _ => (e _).trans (e _).symm

end LayerClosure

end Mettapedia.Combinatorics.WitnessRigidity
