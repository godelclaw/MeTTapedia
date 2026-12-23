import Mettapedia.Combinatorics.WitnessRigidity.DisclosureLate
import Mettapedia.Combinatorics.WitnessRigidity.ChoiceTernary

/-!
# Verifying shifted words with a shared label

A separator is a verifier for the validity of a word. On a vertical cube
two horizontal tests at one site recover a whole trit. The price of
recovering all trits is controlled by how the mixed part of the quadratic
map varies on that cube. No restriction is needed on the two pure parts.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Disclosure.Ternary
open Mettapedia.Combinatorics.WitnessRigidity.Choice.Ternary
open Finset
variable {m : ℕ} {Y : Type*}

abbrev Input (m : ℕ) := Fin m → K
def vertical (x : Input m) : Word m := fun i => (0,x i)
def test (i : Fin m) (a : K) : Word m := fun j => (if j = i then a else 0,0)

def legal (a b : K) := (a,b) ≠ (1,2) ∧ (a,b) ≠ (2,1)

theorem read_trit : ∀ b c : K, (∀ a, legal a b ↔ legal a c) → b = c := by
  unfold legal K
  decide

theorem vertical_good (x : Input m) : vertical x ∈ good m := by
  intro i
  simp [vertical,show (0 : K) ≠ 2 by decide]

theorem test_good (x : Input m) (i : Fin m) (a : K) :
    vertical x + test i a ∈ good m ↔ legal a (x i) := by
  constructor
  · intro h
    simpa [vertical,test,legal] using h i
  · intro h j
    by_cases e : j = i
    · simpa [vertical,test,legal,e] using h
    · simp [vertical,test,e,show (0 : K) ≠ 2 by decide]

def separates (P : Word m → Y) :=
  ∀ x ∈ good m, ∀ y, y ∉ good m → P x ≠ P y

theorem recover {P : Word m → Y} (sep : separates P) (x y : Input m) (i : Fin m)
    (same : ∀ a, P (vertical x + test i a) = P (vertical y + test i a)) :
    x i = y i := by
  apply read_trit
  intro a
  rw [← test_good,← test_good]
  exact ⟨fun h => by_contra fun no => sep _ h _ no (same a),
    fun h => by_contra fun no => sep _ h _ no (same a).symm⟩

variable [AddCommGroup Y] [Module K Y]
variable (B : Word m →ₗ[K] Word m →ₗ[K] Y)

/-- Only the mixed readings at the chosen site enter. -/
def mixed (i : Fin m) (x : Input m) (a : K) :=
  B (vertical x) (test i a) + B (test i a) (vertical x)

def quad (b : Y) (L : Word m →ₗ[K] Y) (x : Word m) := b + L x + B x x

theorem translated (b : Y) (L : Word m →ₗ[K] Y) (x : Input m) (i : Fin m) (a : K) :
    quad B b L (vertical x + test i a) =
      quad B b L (vertical x) + (L (test i a) + B (test i a) (test i a)) + mixed B i x a := by
  simp only [quad,mixed,map_add,LinearMap.add_apply]
  abel

variable {B} {b : Y} {L : Word m →ₗ[K] Y}

/-- A label class needs one distinguishing test per pair. Its site may
depend on the pair. There is no common ordering requirement. -/
def resolves {Z : Type*} (B : Word m →ₗ[K] Word m →ₗ[K] Y) (label : Input m → Z) :=
  ∀ x y, label x = label y → x ≠ y →
    ∃ i, x i ≠ y i ∧ mixed B i x = mixed B i y

theorem readout {Z : Type*} {label : Input m → Z}
    (sep : separates (quad B b L)) (cover : resolves B label) (x y : Input m)
    (same : quad B b L (vertical x) = quad B b L (vertical y)) (e : label x = label y) :
    x = y := by
  by_contra ne
  obtain ⟨i,hi,he⟩ := cover x y e ne
  apply hi
  apply recover sep
  intro a
  rw [translated,translated,same,he]

/-- Every further predicate, including legality under an arbitrary
simultaneous shift, can be verified from the output and the same label. -/
theorem verifies {r : ℕ} {label : Input m → Fin r}
    (sep : separates (quad B b L)) (cover : resolves B label)
    {W : Type*} (A : Input m → Finset W) :
    Verifies (quad B b L ∘ vertical) A r := by
  rw [verifies_iff,← Choice.advice]
  exact ⟨label,fun x y h e => congrArg A (readout sep cover x y h e)⟩

theorem tradeoff [Finite Y] {Z : Type*} [Finite Z] {label : Input m → Z}
    (sep : separates (quad B b L)) (cover : resolves B label) :
    3 ^ m ≤ (quad B b L '' good m).ncard * Nat.card Z := by
  let f : Input m → (quad B b L '' good m) × Z :=
    fun x => (⟨_,vertical x,vertical_good x,rfl⟩,label x)
  have inj : Function.Injective f := by
    intro x y e
    exact readout sep cover x y (congrArg (fun z => z.1.val) e) (congrArg Prod.snd e)
  have h := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod,Nat.card_coe_set_eq] at h
  simpa [Input,Nat.card_fun,Nat.card_fin,show Nat.card K = 3 by
    rw [Nat.card_eq_fintype_card]; exact ZMod.card _] using h

/-- Revealing k exceptional trits suffices if each remaining mixed reading
depends only on them and on strictly earlier trits. -/
theorem triangular [Finite Y] (sep : separates (quad B b L)) (s : Finset (Fin m))
    (prior : ∀ i ∉ s, ∀ x y : Input m, (∀ j ∈ s, x j = y j) →
      (∀ j < i, x j = y j) → mixed B i x = mixed B i y) :
    3 ^ m ≤ (quad B b L '' good m).ncard * 3 ^ s.card := by
  let label : Input m → (↥s → K) := fun x j => x j
  have cover : resolves B label := by
    intro x y e ne
    have same : ∀ j ∈ s, x j = y j := fun j hj => congrFun e ⟨j,hj⟩
    let d := univ.filter (fun i => x i ≠ y i)
    have hd : d.Nonempty := by
      by_contra bad
      exact ne (funext fun i => by_contra fun h => bad ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    let i := d.min' hd
    have diff : x i ≠ y i := (mem_filter.mp (min'_mem _ hd)).2
    refine ⟨i,diff,prior i (fun hi => diff (same i hi)) x y same ?_⟩
    intro j lt
    by_contra bad
    exact lt.not_ge (min'_le _ j (mem_filter.mpr ⟨mem_univ _,bad⟩))
  have h := tradeoff sep cover
  simpa [Nat.card_fun,show Nat.card K = 3 by
    rw [Nat.card_eq_fintype_card]; exact ZMod.card _] using h

theorem triangular_bound [Finite Y] (sep : separates (quad B b L)) (s : Finset (Fin m))
    (prior : ∀ i ∉ s, ∀ x y : Input m, (∀ j ∈ s, x j = y j) →
      (∀ j < i, x j = y j) → mixed B i x = mixed B i y) :
    3 ^ (m - s.card) ≤ (quad B b L '' good m).ncard := by
  have h := triangular sep s prior
  have le : s.card ≤ m := by simpa using card_le_univ s
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3 ^ s.card by positivity)
  rwa [← pow_add,Nat.sub_add_cancel le]

/-- The probe method has a sharp failure mode. If each site reading
already determines its trit, every resolving auxiliary label is injective.
This tests the method independently of the size of the legal image. -/
theorem obstruction {Z : Type*}
    (localRead : ∀ i (x y : Input m), mixed B i x = mixed B i y → x i = y i)
    {label : Input m → Z} : resolves B label ↔ Function.Injective label := by
  constructor
  · intro h x y e
    by_contra ne
    obtain ⟨i,hi,he⟩ := h x y e ne
    exact hi (localRead i x y he)
  · exact fun inj x y e ne => (ne (inj e)).elim

/-- All three single-site minimum-dimensional marks exhibit that failure.
The mixed reading here is the second difference at (0,s) and (1,0). -/
theorem mark_reading :
    ∀ c s t : K,
      let mark := fun a b : K => (a - c * (a + b))^2 - (a+b)^2
      let delta := fun v => mark 1 v - mark 1 0 - mark 0 v + mark 0 0
      delta s = delta t → s = t := by
  unfold K
  decide

end Mettapedia.Combinatorics.WitnessRigidity.Disclosure.Ternary
