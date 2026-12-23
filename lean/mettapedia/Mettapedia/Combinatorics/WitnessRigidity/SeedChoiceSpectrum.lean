import Mettapedia.Combinatorics.WitnessRigidity.SeedChoiceSeparation
import Mettapedia.Combinatorics.WitnessRigidity.SeedChoiceWeights

/-!
# Every small budget forces many different weakness values within each verdict
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
variable {I W O Z : Type*} {r : ℕ} {f : (I → Bool) → Bool}
variable {p : W → Strategy I (Option Bool)}
variable [Fintype W] [Fintype I] [DecidableEq I] {d : ℕ}
open CompletionMoment
def cert (p : W → Strategy I (Option Bool)) (b : Bool) (x : I → Bool) (a : W) :=
  answer (p a) x = some b

def reads (p : W → Strategy I (Option Bool)) (x : I → Bool) (a : W) :=
  (run x (p a)).1.toFinset

omit [Fintype W] [Fintype I] in
theorem local_cert (p : W → Strategy I (Option Bool)) (b : Bool) :
    Local (reads p) (unit (cert p b)) := by
  apply replay.mpr
  intro x y a ha he
  have hh := agree (p a) x y (fun i hi => he i (List.mem_toFinset.mpr hi))
  simp only [cert,answer,reads,← hh] at ha ⊢
  exact ⟨trivial,ha⟩

omit [Fintype W] [Fintype I] [DecidableEq I] in
theorem cert_iff (he : Exact f p) (x : I → Bool) (a : W) (b : Bool) :
    cert p b x a ↔ works p x a ∧ f x = b := by
  unfold cert works
  cases h : answer (p a) x with
  | none => simp
  | some c => simp [he _ _ _ h]

omit [Fintype I] [DecidableEq I] in
theorem value (he : Exact f p) (hd : Dense p d) (hd' : 0 < d) (b : Bool) :
    accepted (cert p b) = JointTest.bit (fun x => f x = b) := by
  unfold accepted
  congr 1
  funext x
  have h := hd'.trans_le (hd x)
  obtain ⟨a,ha⟩ := card_pos.mp h
  exact propext ⟨fun ⟨a,hh⟩ => ((cert_iff he x a b).mp hh).2,
    fun hh => ⟨a,(cert_iff he x a b).mpr ⟨(mem_filter.mp ha).2,hh⟩⟩⟩

omit [Fintype I] [DecidableEq I] in
theorem how_many (he : Exact f p) (x : I → Bool) (b : Bool)
    (h : 0 < weak (cert p b) x) :
    f x = b ∧ weak (cert p b) x = count p x := by
  obtain ⟨a,ha⟩ := (accepts _ _).mp h
  have hh := ((cert_iff he x a b).mp ha).2
  refine ⟨hh,?_⟩
  unfold weak Mettapedia.Algebra.QuantaleWeakness.bennettWeakness count
  congr 1
  ext i
  simp [cert_iff he,hh]

def levels (p : W → Strategy I (Option Bool)) (f : (I → Bool) → Bool) (b : Bool) :=
  (univ.filter fun x => f x = b).image (count p)

theorem spectrum [Nonempty I] (h : Certificates f p d r) (hd : 0 < d) (b : Bool) :
    Fintype.card I ≤ (levels p f b).card * r := by
  obtain ⟨v,hv,ht⟩ := h.all
  refine width (side_law hv ht (d := 1) (by simp)) (side_law hv ht (d := -1) (by simp))
    (deleted hv) (local_cert p b) (levels p f b) ?_ ?_ ?_
  · intro x _ hx
    obtain ⟨hb,he⟩ := how_many h.accurate x b hx
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hb⟩,he.symm⟩
  · intro x a _
    exact (run x (p a)).1.toFinset_card_le.trans (h.width x a)
  rw [value h.accurate h.many hd]
  exact separate hv ht b

theorem variation [Nonempty I] (h : Certificates f p d r) (hd : 0 < d) (b : Bool)
    {l u : ℕ} (hlu : ∀ x, f x = b → l ≤ count p x ∧ count p x ≤ u) :
    Fintype.card I ≤ (u+1-l)*r := by
  have hh : levels p f b ⊆ Icc l u := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr (hlu x (mem_filter.mp hx).2)
  have hc := card_le_card hh
  rw [Nat.card_Icc] at hc
  exact (spectrum h hd b).trans (Nat.mul_le_mul_right _ hc)

end Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
