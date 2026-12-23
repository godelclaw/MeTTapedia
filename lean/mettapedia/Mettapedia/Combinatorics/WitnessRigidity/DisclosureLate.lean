import Mettapedia.Combinatorics.WitnessRigidity.Disclosure
import Mettapedia.Combinatorics.WitnessRigidity.ChoicePublic

/-!
# Delayed disclosure and verification

Two-element restrictions already force each summary class to be a chain.
Exact verification requires the entire row, even when a single chain suffices
for promised construction.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Disclosure
open Finset
variable {X W : Type*} {A : X → Finset W} {allowed : Finset W → Prop} {r : ℕ}

def WidthLE (A : X → Finset W) (r : ℕ) :=
  ∀ s : Finset (Finset W), (↑s : Set (Finset W)) ⊆ Set.range A →
    IsAntichain (· ≤ ·) (s : Set (Finset W)) → s.card ≤ r

def Serves (A : X → Finset W) (allowed : Finset W → Prop) (e : X → Fin r) :=
  ∀ t, allowed t → ∃ d : Fin r → W,
    ∀ x, feasible A t x → d (e x) ∈ t ∧ d (e x) ∈ A x

/-- A fixed label separates all incomparable rows exactly when it can answer
all future restrictions, provided two-element tests are available. -/
theorem serves_iff [Finite X] [Nonempty W] [DecidableEq W]
    (e : X → Fin r) (pairs : ∀ a b, allowed {a,b}) :
    Serves A allowed e ↔ ∀ x y, e x = e y → A x ≤ A y ∨ A y ≤ A x := by
  classical
  constructor
  · intro h x y eq
    by_contra! no
    obtain ⟨a,ha,na⟩ := not_subset.mp no.1
    obtain ⟨b,hb,nb⟩ := not_subset.mp no.2
    obtain ⟨d,hd⟩ := h _ (pairs a b)
    obtain ⟨p,q⟩ := hd x ⟨a,by simp,ha⟩
    rw [eq] at p q
    have z := (hd y ⟨b,by simp,hb⟩).2
    simp only [mem_insert,mem_singleton] at p
    exact p.elim (fun h => na (h ▸ z)) (fun h => nb (h ▸ q))
  intro h t _
  let := Fintype.ofFinite X
  have pick : ∀ i, ∃ w, ∀ x, e x = i → feasible A t x → w ∈ t ∧ w ∈ A x := by
    intro i
    let s := univ.filter (fun x => e x = i ∧ feasible A t x)
    by_cases ne : s.Nonempty
    · obtain ⟨y,hy,low⟩ := s.exists_minimalFor A ne
      obtain ⟨eq,w,hw,ha⟩ := (mem_filter.mp hy).2
      refine ⟨w,fun x ex hx => ⟨hw,?_⟩⟩
      have mx : x ∈ s := mem_filter.mpr ⟨mem_univ _,ex,hx⟩
      have le : A y ⊆ A x := (h y x (eq.trans ex.symm)).elim id (low mx)
      exact le ha
    · exact ⟨Classical.arbitrary W,fun x ex hx =>
        (ne ⟨x,mem_filter.mpr ⟨mem_univ _,ex,hx⟩⟩).elim⟩
  choose d hd using pick
  exact ⟨d,fun x => hd _ x rfl⟩

theorem late_chains [Finite X] [Nonempty W] [DecidableEq W]
    (pairs : ∀ a b, allowed {a,b}) :
    Late A allowed r ↔ ∃ e : X → Fin r, ∀ x y, e x = e y → A x ≤ A y ∨ A y ≤ A x := by
  exact exists_congr fun e => serves_iff e pairs

theorem late_iff [Finite X] [Nonempty W] [DecidableEq W]
    (pairs : ∀ a b, allowed {a,b}) : Late A allowed r ↔ WidthLE A r := by
  classical
  rw [late_chains pairs]
  constructor
  · rintro ⟨e,h⟩ s sub anti
    choose g hg using fun w : ↥s => sub w.property
    have inj : Function.Injective (fun w => e (g w)) := by
      intro a b eq
      have le := h _ _ eq
      rw [hg,hg] at le
      by_contra ne
      have n : a.val ≠ b.val := fun he => ne (Subtype.ext he)
      exact le.elim (anti a.property b.property n) (anti b.property a.property n.symm)
    simpa using Fintype.card_le_of_injective _ inj
  intro width
  have bound : ∀ s : Finset (Set.range A), IsAntichain (· ≤ ·) (s : Set (Set.range A)) →
      s.card ≤ r := by
    intro s ha
    have b := width (s.image Subtype.val) (by
      intro w hw
      obtain ⟨v,_,rfl⟩ := mem_image.mp hw
      exact v.property) (by
      intro a ha' b hb ne le
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
      exact ha hi hj (fun e => ne (congrArg Subtype.val e)) le)
    rwa [card_image_of_injective _ Subtype.val_injective] at b
  obtain ⟨c,hc⟩ := chains_iff.mpr bound
  exact ⟨fun x => c ⟨A x,x,rfl⟩,fun x y => hc ⟨A x,x,rfl⟩ ⟨A y,y,rfl⟩⟩

/-- Exact yes/no answers for arbitrary proposed witnesses, with public data. -/
def Verifies {Y : Type*} (o : X → Y) (A : X → Finset W) (r : ℕ) :=
  ∃ e : X → Fin r, ∃ test : Y → Fin r → W → Prop,
    ∀ x w, test (o x) (e x) w ↔ w ∈ A x

theorem verifies_iff {Y : Type*} [Finite X] (o : X → Y) :
    Verifies o A r ↔ ∀ y, (Choice.answers o A y).ncard ≤ r := by
  rw [← Choice.advice]
  constructor
  · rintro ⟨e,test,h⟩
    refine ⟨e,fun x y ho he => ?_⟩
    ext w
    rw [← h,← h,ho,he]
  · rintro ⟨e,h⟩
    refine ⟨e,fun y i w => ∃ x, o x = y ∧ e x = i ∧ w ∈ A x,fun x w =>
      ⟨?_,fun hw => ⟨x,rfl,rfl,hw⟩⟩⟩
    rintro ⟨z,ho,he,hw⟩
    exact h z x ho he ▸ hw

theorem verifies_late [Finite X] [Nonempty W] (h : Verifies (fun _ => ()) A r) :
    Late A allowed r := by
  classical
  obtain ⟨e,he⟩ := (Choice.advice _ _ _).mpr ((verifies_iff _).mp h)
  obtain ⟨e',h'⟩ := (late_chains (A := A) (allowed := fun _ => True) (r := r)
    (fun _ _ => trivial)).mpr ⟨e,fun x y heq => .inl (he x y rfl heq).le⟩
  exact ⟨e',fun t _ => h' t trivial⟩

theorem late_early [Nonempty W] (h : Late A allowed r) : Early A allowed r := by
  obtain ⟨e,hd⟩ := h
  apply early_decoder.mpr
  intro t ht
  obtain ⟨d,h⟩ := hd t ht
  exact ⟨d,fun x hx => ⟨e x,h x hx⟩⟩

end Mettapedia.Combinatorics.WitnessRigidity.Disclosure
