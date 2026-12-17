import Mettapedia.Combinatorics.WitnessRigidity.DecoderPins

/-!
# Saturation of slices of a shortest code

Each reconstructed bit is active on a quarter of the used cube up to the
two holes. The weight gap forces both holes to decode to the origin.
Multiplying by an affine test gives the next slice at minimum distance.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Observation.Faces

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {c : State ι → Finset J} {q : Finset J → Finset (Bool × ι)}

def fibre (c : State ι → Finset J) (b : Bool) (i : ι) (Y : Finset ι) :=
  (insert i Y)ᶜ.powerset.image fun s => c (b,⟨insert i s,by simp⟩)

omit [Fintype J] in
theorem fibre_size (inj : Function.Injective c) (b : Bool) (i : ι) (Y : Finset ι) :
    (fibre c b i Y).card = 2^(Fintype.card ι - (insert i Y).card) := by
  unfold fibre
  rw [card_image_of_injOn,card_powerset,card_compl]
  intro s hs t ht he
  have n {u} (hu : u ∈ (insert i Y)ᶜ.powerset) : i ∉ u := fun h =>
    mem_compl.mp (mem_powerset.mp hu h) (mem_insert_self ..)
  have e : insert i s = insert i t := congrArg (fun x : State ι => x.2.val) (inj he)
  simpa [n hs,n ht] using congrArg (fun u => u.erase i) e

omit [Fintype J] in
theorem fibre_mem (c : State ι → Finset J) (b : Bool) (s : {s : Finset ι // s ≠ ∅})
    {i : ι} (hi : i ∈ s.val) {Y : Finset ι} (dis : ∀ j ∈ Y, j ∉ s.val) :
    c (b,s) ∈ fibre c b i Y := by
  refine mem_image.mpr ⟨s.val.erase i,mem_powerset.mpr ?_,?_⟩
  · intro j hj
    obtain ⟨n,h⟩ := mem_erase.mp hj
    exact mem_compl.mpr (fun x => dis j ((mem_insert.mp x).resolve_left n) h)
  · exact congrArg c (Prod.ext rfl (Subtype.ext (insert_erase hi)))

structure Short (c : State ι → Finset J) (q : Finset J → Finset (Bool × ι)) : Prop where
  size : Fintype.card J = Fintype.card ι + 1
  big : 5 ≤ Fintype.card ι
  inj : Function.Injective c
  ext : Extension F physical c q 2

def output (q : Finset J → Finset (Bool × ι)) (b : Bool) (i : ι) (z : Finset J) :=
  bit F (b,i) (q z)

omit [DecidableEq J] in
theorem Short.eval (h : Short c q) (b : Bool) (i : ι) (x : State ι) :
    output q b i (c x) ≠ 0 ↔ x.1 = b ∧ i ∈ x.2.val := by
  simp [output,h.ext.agrees,physical,bit]

theorem Short.exact (h : Short c q) (b : Bool) (i : ι) :
    (univ.filter fun z => output q b i z ≠ 0) = fibre c b i ∅ := by
  let T := univ.filter fun z => output q b i z ≠ 0
  have incl : fibre c b i ∅ ⊆ T := by
    intro z hz
    obtain ⟨s,_,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,(h.eval ..).mpr ⟨rfl,mem_insert_self ..⟩⟩
  have sub : T ∩ univ.image c ⊆ fibre c b i ∅ := by
    intro z hz
    obtain ⟨a,d⟩ := mem_inter.mp hz
    obtain ⟨⟨u,s⟩,_,rfl⟩ := mem_image.mp d
    obtain ⟨e,hi⟩ := (h.eval ..).mp (mem_filter.mp a).2
    change u = b at e
    subst u
    exact fibre_mem c b s hi (by simp)
  have u := card_le_univ (T ∪ univ.image c)
  rw [Fintype.card_finset,h.size,pow_succ] at u
  have t := card_union_add_card_inter T (univ.image c)
  rw [card_image_of_injective _ h.inj,card_univ,count] at t
  have a := card_le_card sub
  have n := h.big
  have size := fibre_size h.inj b i ∅
  simp only [insert_empty_eq,card_singleton] at size
  have d := (h.ext.read (b,i)).gap
  change T.card = 0 ∨ 2^2*T.card = _ ∨ _ ≤ 4*(2^2*T.card) at d
  rw [h.size,pow_succ] at d
  have e : 2^Fintype.card ι = 2^(Fintype.card ι-1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have l := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 4 ≤ Fintype.card ι - 1 by omega)
  exact (eq_of_subset_of_card_le incl (by omega)).symm

theorem Short.hit (h : Short c q) {b : Bool} {i : ι} {z : Finset J}
    (hz : output q b i z ≠ 0) :
    ∃ s : {s : Finset ι // s ≠ ∅}, i ∈ s.val ∧ z = c (b,s) := by
  have e : z ∈ fibre c b i ∅ := by rw [← h.exact]; exact mem_filter.mpr ⟨mem_univ _,hz⟩
  obtain ⟨s,_,rfl⟩ := mem_image.mp e
  exact ⟨⟨insert i s,by simp⟩,mem_insert_self ..,rfl⟩

theorem Short.pin (h : Short c q) : ∃ (b : Bool) (i : ι) (j k : J) (a t : Bool),
    j ≠ k ∧ ∀ s : {s : Finset ι // s ≠ ∅}, i ∈ s.val →
      literal j a (c (b,s)) = 1 ∧ literal k t (c (b,s)) = 1 := by
  have n := h.big
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  let x : State ι := (false,⟨{i},by simp⟩)
  have exists_hit : ∃ (b : Bool) (a : ι) (z : Finset J),
      output q b a z ≠ 0 ∧ output q b a zᶜ = 0 := by
    by_contra! hno
    have e (b : Bool) (a : ι) (z : Finset J) :
        output q b a z ≠ 0 → output q b a zᶜ ≠ 0 := hno b a z
    obtain ⟨s,_,hs⟩ := h.hit (e false i (c x) ((h.eval ..).mpr ⟨rfl,by simp [x]⟩))
    have same : physical x = physical (false,s) := by
      rw [← h.ext.agrees,← h.ext.agrees (false,s),← hs]
      ext ⟨u,j⟩
      have g : output q u j (c x) ≠ 0 ↔ output q u j (c x)ᶜ ≠ 0 :=
        ⟨e u j _,fun p => by simpa using e u j _ p⟩
      simpa [output,bit] using g
    rw [← physical_inj same] at hs
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by rw [h.size];omega)
    have t := (congrArg (fun z => j ∈ z) hs).to_iff
    simp at t
  obtain ⟨b,a,z,p,r⟩ := exists_hit
  have w : weight (output q b a) = 2^(Fintype.card ι-1) := by
    rw [weight,h.exact,fibre_size h.inj]
    simp
  obtain ⟨j,k,u,t,ne,m⟩ := two_pins (f := output q b a)
    (fun _ => bit_eq_zero_or_one ..) (by rw [h.size];omega) (h.ext.read _) w p r
  exact ⟨b,a,j,k,u,t,ne,fun s hs => m _ ((h.eval ..).mpr ⟨rfl,hs⟩)⟩

end Mettapedia.Combinatorics.WitnessRigidity.Observation.Faces
