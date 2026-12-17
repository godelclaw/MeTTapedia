import Mettapedia.Combinatorics.WitnessRigidity.DecoderWidth

/-!
# Branching and independent products

One selector shared by all readings costs one bit and one degree.
Juxtaposing independent codes adds widths and takes the maximum of
their degrees. No assumption is made about the cost of finding a branch.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Observation

variable {X Y ι J K : Type*} [Field K] [DecidableEq ι] [DecidableEq J]
  {V : Set (X → K)} {W : Set (Y → K)} {p : X → Finset ι} {q : Y → Finset J} {d e : ℕ}

def tagged (t : X → Bool) (p : X → Finset ι) (x : X) : Finset (Option ι) :=
  if t x then insert none ((p x).map Function.Embedding.some)
  else (p x).map Function.Embedding.some

@[simp] theorem tag_mem (t : X → Bool) (p : X → Finset ι) (x : X) :
    none ∈ tagged t p x ↔ t x = true := by
  cases h : t x <;> simp [tagged,h,mem_map]

@[simp] theorem payload_mem (t : X → Bool) (p : X → Finset ι) (x : X) (i : ι) :
    some i ∈ tagged t p x ↔ i ∈ p x := by
  cases h : t x <;> simp [tagged,h,mem_map]

theorem tagged_inj {t : X → Bool} (h : Function.Injective fun x => (t x,p x)) :
    Function.Injective (tagged t p) := by
  intro x y he
  apply h
  apply Prod.ext
  · have eq := tag_mem t p x
    rw [he,tag_mem] at eq
    simpa using eq.symm
  · exact Finset.ext fun i => by rw [← payload_mem t p x, he, payload_mem]

theorem tagged_read (t : X → Bool) {f : X → K} {g : Bool → X → K}
    (b : ∀ s, g s ∈ power (bits K p) d) (h : ∀ x, f x = g (t x) x) :
    f ∈ power (bits K (tagged t p)) (d+1) := by
  let V := bits K (tagged t p)
  let a := fun x => bit K none (tagged t p x)
  have low (s) : g s ∈ power V d := by
    have r := pullback (W := V) (e := 1) id (by
      rintro _ ⟨i,rfl⟩
      simpa [bit] using read_bit K (tagged t p) (some i)) (b s)
    rwa [mul_one] at r
  have delta : g true - g false ∈ power V d := (power V d).sub_mem (low _) (low _)
  have z : a ∈ power V 1 := read_bit K (tagged t p) none
  have eq : f = g false + (fun x => (g true - g false) x * a x) := by
    funext x
    rw [h]
    cases he : t x <;> simp [a,bit,he]
  rw [eq]
  exact (power V (d+1)).add_mem (power_mono (Nat.le_succ _) (low _)) (multiply delta z)

theorem branch {t : X → Bool} (inj : Function.Injective fun x => (t x,p x))
    (localRead : ∀ f ∈ V, ∃ g : Bool → X → K,
      (∀ s, g s ∈ power (bits K p) d) ∧ ∀ x, f x = g (t x) x) :
    Decodes V (tagged t p) (d+1) := by
  refine ⟨tagged_inj inj,fun f hf => ?_⟩
  obtain ⟨g,b,h⟩ := localRead f hf
  exact tagged_read t b h

def juxtapose (p : X → Finset ι) (q : Y → Finset J) (u : X × Y) : Finset (ι ⊕ J) :=
  (p u.1).disjSum (q u.2)

def separateReads (V : Set (X → K)) (W : Set (Y → K)) : Set (X × Y → K) :=
  ((fun f => f ∘ Prod.fst) '' V) ∪ ((fun g => g ∘ Prod.snd) '' W)

theorem Decodes.product (h : Decodes V p d) (r : Decodes W q e) :
    Decodes (separateReads V W) (juxtapose p q) (max d e) := by
  constructor
  · intro x y eq
    exact Prod.ext (h.inj (Finset.ext fun i => by
      simpa [juxtapose] using congrArg (fun s => Sum.inl i ∈ s) eq |>.to_iff))
      (r.inj (Finset.ext fun i => by
      simpa [juxtapose] using congrArg (fun s => Sum.inr i ∈ s) eq |>.to_iff))
  rintro _ (⟨f,hf,rfl⟩ | ⟨g,hg,rfl⟩)
  · have a := pullback (W := bits K (juxtapose p q)) (e := 1) Prod.fst (by
      rintro _ ⟨i,rfl⟩
      simpa [bit,juxtapose] using read_bit K (juxtapose p q) (.inl i)) (h.read f hf)
    rw [mul_one] at a
    exact power_mono (le_max_left ..) a
  · have a := pullback (W := bits K (juxtapose p q)) (e := 1) Prod.snd (by
      rintro _ ⟨i,rfl⟩
      simpa [bit,juxtapose] using read_bit K (juxtapose p q) (.inr i)) (r.read g hg)
    rw [mul_one] at a
    exact power_mono (le_max_right ..) a

end Mettapedia.Combinatorics.WitnessRigidity.Observation
