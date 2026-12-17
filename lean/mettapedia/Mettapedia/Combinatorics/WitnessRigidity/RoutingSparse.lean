import Mettapedia.Combinatorics.WitnessRigidity.RoutingStore

/-!
# Half as many witness trits suffice for every mask up to a linear weight

For 288n sites there is a quadratic system using 144n trits, sound
on every mask. It accepts all valid inputs of mask weight at most n.
The zero baseline works for every input and each site's two increments
are fixed. Thus a test confined to those masks cannot exclude this rate.
The same system necessarily misses a valid input of larger weight.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Routing

open Lift

variable {I K Y G B D L : Type*} [Fintype I] [Fintype K]

def signs (b : I → Bool) : Vec I := fun i => if b i then 1 else 0

/-- A witness alone cannot specify every mark vector at half-rate. -/
theorem missing [Nonempty I] [AddCommGroup Y] {q : Point I (Vec K) → Y}
    (read : Vec K → Vec I) (det : ∀ x y z, q (x,y,z) = 0 →
      ∀ i, mark (x i) (y i) = read z i)
    (half : 2 * Fintype.card K ≤ Fintype.card I) :
    ∃ b : I → Bool, ∀ z, q (1,signs b,z) ≠ 0 := by
  classical
  by_contra! h
  choose z sol using h
  have inj : Function.Injective z := by
    intro b c eq
    funext i
    have e := det _ _ _ (sol b) i
    rw [eq,← det _ _ _ (sol c)] at e
    unfold signs at e
    cases hb : b i <;> cases hc : c i <;> simp_all [mark]
  have count : 2^Fintype.card I ≤ 3^Fintype.card K := by
    simpa [Vec,Fintype.card_fun,ZMod.card] using Fintype.card_le_of_injective z inj
  exact (half_impossible Fintype.card_pos count).not_ge half

variable [DecidableEq I] [AddCommGroup Y]

structure Sparse (q : Point I (Vec K) → Y) (n : ℕ) : Prop where
  quad : Quadratic q
  sound : ∀ x y z, q (x,y,z) = 0 → Valid x y
  cover : ∀ x y, Valid x y → weight y ≤ n → ∃ z, q (x,y,z) = 0
  baseline : ∀ x, q (x,0,0) = 0
  unit : ∃ w : I → Vec K, ∀ x i, x i ≠ 0 →
    q (x,Pi.single i 1,if x i = 1 then w i else 0) = 0

omit [Fintype K] in
theorem Sparse.not_exact {q : Point I (Vec K) → Y} {n : ℕ} (p : Sparse q n)
    (miss : ∃ b : I → Bool, ∀ z, q (1,signs b,z) ≠ 0) :
    ¬ Exact q ∧ ∃ x y, Valid x y ∧ n < weight y ∧ ∀ z, q (x,y,z) ≠ 0 := by
  obtain ⟨b,hb⟩ := miss
  have yes : Valid 1 (signs b) := fun i h => False.elim (one_ne_zero h)
  refine ⟨fun ex => ?_,1,signs b,yes,?_,hb⟩
  · obtain ⟨z,hz⟩ := (ex ..).mpr yes
    exact hb z hz
  by_contra! sm
  obtain ⟨z,hz⟩ := p.cover _ _ yes sm
  exact hb z hz

variable [Fintype G] [Fintype B] [Fintype D] [Fintype L]
  [DecidableEq D] [DecidableEq G] [DecidableEq B] {n : ℕ} {f : G → D → L}

omit [Fintype L] in
theorem Routes.unit (r : Routes f n) (hn : 0 < n) :
    ∃ w : G × B → Vec (Aux G B D L), ∀ (x : Vec (G × B)) i, x i ≠ 0 →
      system f (x,Pi.single i 1,if x i = 1 then w i else 0) = 0 := by
  have single (i : G × B) : Stores f (Pi.single i 1) := by
    apply r.sparse
    · intro j
      rw [Pi.single_apply]; split <;> simp [Bit]
    have eq : (univ.filter fun j => (Pi.single i 1 : Vec (G × B)) j ≠ 0) = {i} := by
      ext k
      simp [Pi.single_apply]
    rw [weight,eq,card_singleton]; exact hn
  choose w hw using single
  refine ⟨w,fun x i ne => ?_⟩
  split
  next pos =>
    apply (solution ..).mpr
    refine ⟨(hw i).1,fun j => ?_⟩
    rw [(hw i).2,Pi.single_apply]
    split
    next eq => subst j; exact (mark_one _).mpr pos
    exact mark_zero _
  next neg =>
    apply (solution ..).mpr
    refine ⟨by constructor <;> simp [Bit,selectBit,payload],fun j => ?_⟩
    simp only [decode,selectBit,Pi.zero_apply,zero_mul,sum_const_zero,Pi.single_apply]
    split
    next eq =>
      subst j
      exact ((legal (x i) 1).mpr (fun h => False.elim (ne h))).resolve_right
        (fun h => neg ((mark_one _).mp h))
    exact mark_zero _

omit [Fintype L] in
theorem Routes.system_sparse (r : Routes f n) (hn : 0 < n) :
    Sparse (system (B := B) f) n :=
  ⟨quadratic _,sound _,r.complete,baseline _,r.unit hn⟩

theorem cannot_cover [Nonempty (G × B)] (r : Routes f n) (hn : 0 < n)
    (half : 2 * Fintype.card (Aux G B D L) ≤ Fintype.card (G × B)) :
    ¬ Exact (system (B := B) f) ∧ ∃ x y : Vec (G × B),
      Valid x y ∧ n < weight y ∧ ∀ z, system f (x,y,z) ≠ 0 :=
  (r.system_sparse hn).not_exact (missing (decode f)
    (fun _ _ _ ok => ((solution ..).mp ok).2) half)

abbrev GroupIndex (n : ℕ) := Fin (12*n)
abbrev DataIndex := Fin 24
abbrev ChoiceIndex := Fin 6
abbrev SlotIndex (n : ℕ) := Fin (3*n)

theorem half_sparse (n : ℕ) (hn : 0 < n) :
    Fintype.card (GroupIndex n × DataIndex) = 288*n ∧
    Fintype.card (Aux (GroupIndex n) DataIndex ChoiceIndex (SlotIndex n)) = 144*n ∧
    Fintype.card (Checks (GroupIndex n) DataIndex ChoiceIndex (SlotIndex n)) = 864*n ∧
    ∃ f : GroupIndex n → ChoiceIndex → SlotIndex n, Sparse (system (B := DataIndex) f) n ∧
      ¬ Exact (system (B := DataIndex) f) := by
  obtain ⟨f,h⟩ := table n hn
  have : Nonempty (GroupIndex n × DataIndex) := ⟨⟨⟨0,by omega⟩,0⟩⟩
  refine ⟨?_,?_,?_,f,h.system_sparse hn,(cannot_cover h hn ?_).1⟩ <;>
    simp [GroupIndex,DataIndex,ChoiceIndex,SlotIndex,Aux,Checks,Fintype.card_prod] <;> omega

end Mettapedia.Combinatorics.WitnessRigidity.Routing
