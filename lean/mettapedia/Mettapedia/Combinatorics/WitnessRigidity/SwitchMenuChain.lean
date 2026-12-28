import Mettapedia.Combinatorics.WitnessRigidity.SwitchMenuPath
import Mettapedia.Combinatorics.WitnessRigidity.SwitchMenuSharp

/-!
# One selector on each prescribed chain uses at most two NOT gates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchMenu
open Finset InversionBatches SharedNot
open scoped Classical

variable {A B T J : Type*}

noncomputable section

variable [Fintype A] [Fintype B] {u : T → A} {v : T → B}
    {x y : Finset A × Finset B} {w : Option (Option T)} {n k : ℕ}
variable [Nonempty A] [Nonempty B]
variable {Z : Type*} [LinearOrder Z] [Fintype Z] {f : Z → Cube A B}

omit [Nonempty B] [Fintype A] [Fintype B] in
theorem first_bit (hf : Monotone f) :
    ∃ a : A, ∀ z, (f z).1 ≠ ∅ → a ∈ (f z).1 := by
  let L := univ.filter fun z => (f z).1 ≠ ∅
  by_cases h : L.Nonempty
  · have hh := (mem_filter.mp (L.min'_mem h)).2
    obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hh
    exact ⟨a,fun z hz => (hf (L.min'_le z (mem_filter.mpr ⟨mem_univ _,hz⟩))).1 ha⟩
  · exact ⟨Classical.arbitrary A,fun z hz => (h ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩).elim⟩

omit [Nonempty A] [Fintype A] in
theorem last_bit (hf : Monotone f) :
    ∃ b : B, ∀ z, (f z).2 ≠ univ → b ∉ (f z).2 := by
  let L := univ.filter fun z => (f z).2 ≠ univ
  by_cases h : L.Nonempty
  · have hh := (mem_filter.mp (L.max'_mem h)).2
    obtain ⟨b,hb⟩ := not_forall.mp (mt eq_univ_of_forall hh)
    exact ⟨b,fun z hz he => hb ((hf (L.le_max' z (mem_filter.mpr ⟨mem_univ _,hz⟩))).2 he)⟩
  · exact ⟨Classical.arbitrary B,fun z hz => (h ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩).elim⟩

theorem on_chain (hu : Function.Surjective u) (hv : Function.Surjective v)
    (hf : Monotone f) : Nonempty (Schedule (fun z w => Valid u v (f z) w) 4) := by
  obtain ⟨a,ha⟩ := first_bit hf
  obtain ⟨b,hb⟩ := last_bit hf
  obtain ⟨l,rfl⟩ := hu a
  obtain ⟨r,rfl⟩ := hv b
  exact ⟨fun z => decode l r (phase (f z)),fun z => phase (f z),
    fun z => decodes (ha z) (hb z),fun z => phase_lt (f z),phase_mono.comp hf,
    fun _ _ _ he => congrArg (decode l r) he⟩

def restrictInput (S : Pool (Cube A B)) (g : Z → Cube A B) : Pool Z :=
  S.image fun p => p ∘ g

omit [Nonempty A] [Nonempty B] in
theorem pull_reads (hs : StrictMono f) : OrderReads (restrictInput (input A B) f) := by
  have he : Seen (input A B) = (· ≤ ·) := read_order
  unfold OrderReads
  funext x y
  have hh : Seen (input A B) (f x) (f y) = (x ≤ y) := by rw [he];exact propext hs.le_iff_le
  rw [← hh]
  simp only [restrictInput,Seen,forall_mem_image,Function.comp_apply]

theorem restricted [Fintype J] {e : Label T → J → Bool} (he : Code e)
    (hu : Function.Surjective u) (hv : Function.Surjective v) (hf : StrictMono f) :
    Selects (restrictInput (input A B) f) e (fun z w => Valid u v (f z) w) 2 :=
  (select_iff (pull_reads hf) he).mpr (on_chain hu hv hf.monotone)

end

end Mettapedia.Combinatorics.WitnessRigidity.SwitchMenu
