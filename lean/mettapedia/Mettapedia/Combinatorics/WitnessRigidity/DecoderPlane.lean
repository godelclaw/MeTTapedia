import Mettapedia.Combinatorics.WitnessRigidity.DecoderSlice

/-!
# The branch of a shortest quadratic code is a punctured half cube

A literal pinned by a single active bit either stays pinned on that
branch or coincides with the bit. In the latter case two such literals
give a parity constraint. The opposite branch has to miss the entire
half cube because no restricted quadratic has a single hit there.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Observation.Faces

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {c : State ι → Finset J} {q : Finset J → Finset (Bool × ι)}
  {b : Bool} {i j : ι} {p v : Finset J → F}

theorem Short.saturate (h : Short c q) (lin : LinearForm p)
    (pin : ∀ s : {s : Finset ι // s ≠ ∅}, i ∈ s.val → p (c (b,s)) = 1)
    {s : {s : Finset ι // s ≠ ∅}} (hs : j ∈ s.val) (hz : p (c (b,s)) ≠ 1)
    {t : {s : Finset ι // s ≠ ∅}} (ht : j ∈ t.val) (nt : i ∉ t.val) :
    p (c (b,t)) ≠ 1 := by
  let f (z) := output q b j z * (p z - 1)
  have d : DegreeLE f 3 :=
    ((h.ext.read (b,j)).cost.mul (lin.sub (LinearForm.const _)).cost).degree
  have pos : 0 < weight f := weight_pos.mpr
    ⟨c (b,s),mul_ne_zero ((h.eval ..).mpr ⟨rfl,hs⟩) (sub_ne_zero.mpr hz)⟩
  have m := (degree_iff.mp d).minimum (by rwa [weight_twist])
  rw [weight_twist,h.size] at m
  have sub : (univ.filter fun z => f z ≠ 0) ⊆ fibre c b j {i} := by
    intro z h'
    have nz := mem_filter.mp h' |>.2
    obtain ⟨u,hu,rfl⟩ := h.hit (left_ne_zero_of_mul nz)
    apply fibre_mem c b u hu
    intro a ha e
    rw [mem_singleton.mp ha] at e
    exact nz (by simp [f,pin u e])
  have ne : j ≠ i := by rintro rfl; exact nt ht
  have eq := eq_of_subset_of_card_le sub (by
    rw [fibre_size h.inj,card_pair ne]
    rwa [show Fintype.card ι - 2 = Fintype.card ι + 1 - 3 by omega])
  have hit := fibre_mem c b t ht (Y := {i}) (by simpa)
  rw [← eq,mem_filter] at hit
  exact fun e => hit.2 (by simp [f,e])

theorem Short.split (h : Short c q) (hp : Indicator p) (lin : LinearForm p)
    (pin : ∀ s : {s : Finset ι // s ≠ ∅}, i ∈ s.val → p (c (b,s)) = 1) :
    (∀ s : {s : Finset ι // s ≠ ∅}, p (c (b,s)) = 1) ∨
    (∀ s : {s : Finset ι // s ≠ ∅}, p (c (b,s)) = bit F i s.val) := by
  by_cases a : ∀ s : {s : Finset ι // s ≠ ∅}, p (c (b,s)) = 1
  · exact .inl a
  push Not at a
  obtain ⟨s,hs⟩ := a
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr s.property
  have ns : i ∉ s.val := fun w => hs (pin s w)
  right
  intro t
  by_cases ht : i ∈ t.val
  · simp [bit,ht,pin t ht]
  obtain ⟨k,hk⟩ := nonempty_iff_ne_empty.mpr t.property
  let u : {s : Finset ι // s ≠ ∅} :=
    ⟨s.val ∪ t.val,nonempty_iff_ne_empty.mp ⟨j,mem_union_left _ hj⟩⟩
  have nu : i ∉ u.val := by simp [u,ns,ht]
  have h₁ := h.saturate lin pin hj hs (t := u) (mem_union_left _ hj) nu
  have h₂ := h.saturate lin pin (s := u) (j := k) (mem_union_right _ hk) h₁ hk ht
  rw [bit,ite_eq_right ht]
  exact (hp _).resolve_right h₂

/-- Agreement of the two readings is decidable by examining one bit
after all other bits have been supplied. -/
def Half (p v : Finset J → F) : Prop :=
  ∃ k, ∀ x y, x.erase k = y.erase k → p x = v x → p y = v y → x = y

omit [Fintype J] in
theorem half_literal (k : J) (a : Bool)
    (other : ∀ x y : Finset J, x.erase k = y.erase k → v x = v y) :
    Half (literal k a) v := by
  refine ⟨k,fun x y e hx hy => ?_⟩
  ext j
  by_cases h : j = k
  · subst j
    exact literal_inj k a (hx.trans ((other _ _ e).trans hy.symm))
  simpa [h] using (congrArg (fun z => j ∈ z) e).to_iff

theorem Half.size (h : Half p v) :
    (univ.filter fun z => p z = v z).card ≤ 2^(Fintype.card J - 1) := by
  obtain ⟨k,inj⟩ := h
  let S := univ.filter fun z => p z = v z
  have sub : (S.image (fun z => z.erase k)) ⊆ (univ.erase k).powerset := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact mem_powerset.mpr (erase_subset_erase _ (subset_univ _))
  have a := card_le_card sub
  rw [card_image_of_injOn,card_powerset,card_erase_of_mem (mem_univ k),card_univ] at a
  · exact a
  intro x hx y hy eq
  exact inj x y eq (mem_filter.mp hx).2 (mem_filter.mp hy).2

def arm (c : State ι → Finset J) (b : Bool) :=
  univ.image fun s : {s : Finset ι // s ≠ ∅} => c (b,s)

omit [Fintype J] in
theorem arm_size (inj : Function.Injective c) (b : Bool) :
    (arm c b).card = 2^Fintype.card ι - 1 := by
  rw [arm,card_image_of_injective _ (fun x y e => (Prod.mk.inj (inj e)).2),card_univ]
  have e := Fintype.card_subtype_compl (α := Finset ι) (· = ∅)
  rwa [Fintype.card_subtype_eq,Fintype.card_finset] at e

theorem Short.opposite (h : Short c q) (hp : Indicator p) (hv : Indicator v)
    (lp : LinearForm p) (lv : LinearForm v) (half : Half p v)
    (same : ∀ s : {s : Finset ι // s ≠ ∅}, p (c (b,s)) = v (c (b,s)))
    (s : {s : Finset ι // s ≠ ∅}) : p (c (!b,s)) + v (c (!b,s)) = 1 := by
  have diff : p (c (!b,s)) ≠ v (c (!b,s)) := by
    intro e
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr s.property
    let f (z : Finset J) := output q (!b) j z * (1 - (p z - v z)*(p z - v z))
    have l := (lp.sub lv).cost
    have d : DegreeLE f 4 :=
      ((h.ext.read (!b,j)).cost.mul ((Cost.one.mono (by decide : 0 ≤ 2)).sub (l.mul l))).degree
    have pos : 0 < weight f := weight_pos.mpr
      ⟨c (!b,s),by simpa [f,e] using (h.eval (!b) j (!b,s)).mpr ⟨rfl,hj⟩⟩
    let T := univ.filter fun z => f z ≠ 0
    have dis : Disjoint T (arm c b) := by
      apply disjoint_left.mpr
      intro z hz ha
      obtain ⟨u,_,rfl⟩ := mem_image.mp ha
      have n := (h.eval (!b) j (b,u)).mp (left_ne_zero_of_mul (mem_filter.mp hz).2)
      simp at n
    have sub : T ∪ arm c b ⊆ univ.filter fun z => p z = v z := by
      intro z hz
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp hz with hz|hz
      · have nz := (mem_filter.mp hz).2
        rcases hp z with a|a <;> rcases hv z with g|g <;> simp [f,a,g] at nz ⊢
      obtain ⟨t,_,rfl⟩ := mem_image.mp hz
      exact same t
    have u := (card_le_card sub).trans half.size
    rw [card_union_of_disjoint dis,arm_size h.inj,h.size,Nat.add_sub_cancel] at u
    have w := (degree_iff.mp d).minimum (by rwa [weight_twist])
    rw [weight_twist,h.size] at w
    have n := h.big
    have := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1 ≤ Fintype.card ι + 1 - 4 by omega)
    change weight f + _ ≤ _ at u
    omega
  rcases hp (c (!b,s)) with a|a <;> rcases hv (c (!b,s)) with g|g <;> simp [a,g] at diff ⊢

end Mettapedia.Combinatorics.WitnessRigidity.Observation.Faces
