import Mettapedia.ProbabilityTheory.WitnessWeights

/-!
On the full cube, conflicting dependencies are detected by a difference of two counts.
The statements concern finite certificate sets. They do not assert compiler cost bounds.
-/
namespace Mettapedia.ProbabilityTheory.WitnessWeights
open Finset
variable {n : ℕ}

def flipBit (i : Fin n) (x : World n) := Function.update x i (!(x i))

def Quiet {α : Type*} (f : World n → α) (i : Fin n) : Prop :=
  ∀ x, f x = f (flipBit i x)

private theorem agree {α : Type*} (f : World n → α) (x y : World n)
    (h : ∀ i, x i ≠ y i → Quiet f i) : f x = f y := by
  suffices ∀ S : Finset (Fin n), ∀ z : World n, (∀ i, z i ≠ y i → i ∈ S ∧ Quiet f i) →
      f z = f y from this univ x fun i hi => ⟨mem_univ _,h i hi⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro z hz
    have e : z = y := funext fun i => by
      by_contra hi
      exact notMem_empty _ (hz i hi).1
    rw [e]
  | @insert i S hi ih =>
    intro z hz
    by_cases he : z i = y i
    · apply ih z
      intro j hj
      have hji : j ≠ i := by rintro rfl; contradiction
      exact ⟨(mem_insert.mp (hz j hj).1).resolve_left hji,(hz j hj).2⟩
    rw [(hz i he).2 z]
    apply ih
    intro j hj
    have hji : j ≠ i := by
      rintro rfl
      simp only [flipBit,Function.update_self] at hj
      cases u : z j <;> cases v : y j <;> simp_all
    rw [flipBit,Function.update_of_ne hji] at hj
    exact ⟨(mem_insert.mp (hz j hj).1).resolve_left hji,(hz j hj).2⟩

theorem safe_iff_quiet {P : Profile n} (ht : ∀ x, P.m x ≠ 0) :
    Safe P ↔ ∀ i, Quiet P.q i ∨ Quiet P.m i := by
  classical
  rw [safe_iff_split ⟨fun _ => false,ht _⟩]
  constructor
  · rintro ⟨s,h⟩ i
    cases hi : s i
    · left
      intro x
      have e : splice s x (flipBit i x) = flipBit i x := by
        funext j
        by_cases hj : j = i
        · subst j; simp [splice,hi]
        · simp [splice,flipBit,Function.update_of_ne hj]
      exact ((congrArg P.q e.symm).trans (h _ _ (ht _) (ht _)).1).symm
    · right
      intro x
      have e : splice s (flipBit i x) x = flipBit i x := by
        funext j
        by_cases hj : j = i
        · subst j; simp [splice,hi]
        · simp [splice,flipBit,Function.update_of_ne hj]
      exact ((congrArg P.m e.symm).trans (h _ _ (ht _) (ht _)).2).symm
  · intro h
    let s : World n := fun i => decide (Quiet P.m i)
    refine ⟨s,fun x y _ _ => ⟨agree _ _ _ ?_,agree _ _ _ ?_⟩⟩
    · intro i hi
      exact (h i).resolve_right (fun e => hi (by simp [splice,s,e]))
    · intro i hi
      by_contra e
      exact hi (by simp [splice,s,e])

def changes (P : Profile n) (i : Fin n) : ℕ :=
  ∑ x, if P.q x = P.q (flipBit i x) then 0 else P.m x * P.m (flipBit i x)

def sameCount (P : Profile n) : ℕ :=
  ∑ i, changes P i * ∑ y, (P.m y ^ 2 + P.m (flipBit i y) ^ 2)

def crossCount (P : Profile n) : ℕ :=
  ∑ i, changes P i * ∑ y, 2 * P.m y * P.m (flipBit i y)

def energy (P : Profile n) : ℤ :=
  ∑ i, (changes P i : ℤ) * ∑ y, ((P.m y : ℤ) - P.m (flipBit i y))^2

theorem count_gap (P : Profile n) :
    (sameCount P : ℤ) - crossCount P = energy P := by
  unfold sameCount crossCount energy
  push_cast
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro y _
  ring

theorem safe_iff_counts {P : Profile n} (ht : ∀ x, P.m x ≠ 0) :
    Safe P ↔ sameCount P = crossCount P := by
  rw [safe_iff_quiet ht, ← Nat.cast_inj (R := ℤ), ← sub_eq_zero, count_gap]
  have no (i) : changes P i = 0 ↔ Quiet P.q i := by
    simp [changes, sum_eq_zero_iff, ht, Quiet]
  have sq (i) : (∑ y, ((P.m y : ℤ) - P.m (flipBit i y))^2) = 0 ↔ Quiet P.m i := by
    rw [sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
    simp [sub_eq_zero, Quiet]
  unfold energy
  rw [sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (Int.natCast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)]
  simp [mul_eq_zero,no,sq]

/-- An ordered pair of accepted certificates at neighbours with opposite answers. -/
def changesSet {H : Type*} (q : World n → Bool) (w : World n → Finset H) (i : Fin n) :=
  univ.sigma fun x => if q x = q (flipBit i x) then ∅ else w x ×ˢ w (flipBit i x)

def sameSet {H : Type*} (q : World n → Bool) (w : World n → Finset H) :=
  univ.sigma fun i => changesSet q w i ×ˢ (univ.sigma fun y =>
    (w y ×ˢ w y).disjSum (w (flipBit i y) ×ˢ w (flipBit i y)))

def crossSet {H : Type*} (q : World n → Bool) (w : World n → Finset H) :=
  univ.sigma fun i => changesSet q w i ×ˢ (univ.sigma fun y =>
    ((univ : Finset Bool) ×ˢ w y) ×ˢ w (flipBit i y))

theorem safe_iff_certificate_card {H : Type*} (q : World n → Bool) (w : World n → Finset H)
    (ht : ∀ x, (w x).Nonempty) :
    Safe (ofWitnesses q w) ↔ (sameSet q w).card = (crossSet q w).card := by
  rw [safe_iff_counts (fun x => (card_pos.mpr (ht x)).ne')]
  simp [sameSet,crossSet,changesSet, sameCount,crossCount,changes,ofWitnesses,
    Algebra.QuantaleWeakness.bennettWeakness,apply_ite Finset.card,pow_two]
  rfl


/-- Only the accepted pairs and their answer bits are inspected. The verifier
does not have to compute a separate function giving the forced answer. -/
def differingPairs {H : Type*} (w : World n → Finset (Bool × H)) (i : Fin n) :=
  univ.sigma fun x =>
    (w x ×ˢ w (flipBit i x)).filter fun pair => pair.1.1 ≠ pair.2.1

theorem differingPairs_eq {H : Type*} (q : World n → Bool) (w : World n → Finset (Bool × H))
    (hf : ∀ x, ∀ b ∈ w x, b.1 = q x) (i : Fin n) :
    differingPairs w i = changesSet q w i := by
  unfold differingPairs changesSet
  congr 1
  funext x
  ext ⟨b,c⟩
  by_cases hb : b ∈ w x
  · by_cases hc : c ∈ w (flipBit i x)
    · by_cases e : q x = q (flipBit i x) <;> simp [e,hb,hc,hf x b hb,hf _ c hc]
    · split <;> simp [hc]
  · split <;> simp [hb]

theorem safe_iff_verifier_counts {H : Type*} (q : World n → Bool)
    (w : World n → Finset (Bool × H)) (ht : ∀ x, (w x).Nonempty)
    (hf : ∀ x, ∀ b ∈ w x, b.1 = q x) :
    Safe (ofWitnesses q w) ↔
      (univ.sigma fun i => differingPairs w i ×ˢ (univ.sigma fun y =>
        (w y ×ˢ w y).disjSum (w (flipBit i y) ×ˢ w (flipBit i y)))).card =
      (univ.sigma fun i => differingPairs w i ×ˢ (univ.sigma fun y =>
        ((univ : Finset Bool) ×ˢ w y) ×ˢ w (flipBit i y))).card := by
  simp only [differingPairs_eq q w hf]
  exact safe_iff_certificate_card q w ht

/-- A tagged dummy makes the promise total even for an empty set of satisfying assignments. -/
def tagged {H : Type*} (F : Bool → Finset H) : Profile 1 :=
  ofWitnesses (fun x => x 0) (fun x => ({()} : Finset Unit).disjSum (F (x 0)))

theorem tagged_safe_iff {H : Type*} (F : Bool → Finset H) :
    Safe (tagged F) ↔ (F false).card = (F true).card := by
  have m (x) : (tagged F).m x = 1 + (F (x 0)).card := by
    simp [tagged,ofWitnesses,Algebra.QuantaleWeakness.bennettWeakness]
  rw [safe_iff_quiet (fun x => by rw [m]; omega)]
  constructor
  · intro h
    rcases h 0 with h|h
    · simpa [tagged,ofWitnesses,flipBit] using h (fun _ => false)
    · simpa [m,flipBit] using h (fun _ => false)
  · intro h i
    right
    intro x
    have e (b) : (F b).card = (F true).card := by cases b <;> simp [h]
    rw [m,m,e,e ((flipBit i x) 0)]
end Mettapedia.ProbabilityTheory.WitnessWeights
