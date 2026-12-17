import Mettapedia.Combinatorics.WitnessRigidity.DecoderFaces

/-!
# Where the cost of the missing point goes

A reading on either punctured face admits low degree precisely when the
two extensions of that degree can be chosen to agree at their missing
point. This yields a sharp degree bound for labelling the branches.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Observation

variable {X ι J K : Type*} [Field K] [DecidableEq ι] [Fintype ι]
  {V : Set (X → K)} {f g : Finset ι → K} {e : ℕ}

theorem unique_origin (small : e < Fintype.card ι) (hf : DegreeLE f e) (hg : DegreeLE g e)
    (agree : ∀ s, s ≠ ∅ → f s = g s) : f ∅ = g ∅ := by
  have t := (hf.cost.sub hg.cost).degree univ (by simpa using small)
  rw [sum_eq_single_of_mem ∅ (by simp)] at t
  · simpa [sub_eq_zero] using t
  intro s _ ne
  simp [agree s ne]

theorem read_through (p : X → Finset ι)
    (hp : ∀ i, (fun x => bit K i (p x)) ∈ power V 1) (h : DegreeLE f e) :
    (fun x => f (p x)) ∈ power V e := by
  have q := pullback (W := V) (e := 1) p (by
    rintro _ ⟨i,rfl⟩
    exact hp i) (power_id.mpr h)
  rwa [mul_one] at q

omit [DecidableEq ι] in
open scoped Classical in
theorem nonzero_read (p : ι → X → K) (hp : ∀ i, p i ∈ power V 1)
    (binary : ∀ i x, p i x = 0 ∨ p i x = 1) :
    (fun x => if ∃ i, p i x = 1 then (1:K) else 0) ∈ power V (Fintype.card ι) := by
  classical
  have b := product univ (fun i x => 1 - p i x) (fun _ => 1)
    (fun i _ => (power V 1).sub_mem (constant 1) (hp i))
  simp only [sum_const_nat (m := 1) (fun _ _ => rfl),card_univ,mul_one] at b
  convert (power V (Fintype.card ι)).sub_mem (constant 1) b using 1
  funext x
  simp only [Pi.sub_apply]
  split
  · rename_i h
    obtain ⟨i,hi⟩ := h
    rw [prod_eq_zero (mem_univ i) (by simp [hi]),sub_zero]
  · rename_i h
    have hz (i) := (binary i x).resolve_right (fun v => h ⟨i,v⟩)
    simp [hz]

namespace Faces

def project (b : Bool) (x : State ι) : Finset ι := if x.1 = b then x.2.val else ∅

theorem panel (b : Bool) (h : DegreeLE f e) :
    (fun x => f (project b x)) ∈ power (source K ι) e := by
  apply read_through _ _ h
  intro i
  have eq (x : State ι) : bit K i (project b x) = bit K (b,i) (physical x) := by
    by_cases hz : x.1 = b <;> simp [project,hz,physical,bit]
  simp_rw [eq]
  exact read_bit K _ _

/-- The extension across the common origin is the only consistency
requirement, even for an arbitrary field and arbitrary degree. -/
theorem glue {a : State ι → K} :
    a ∈ power (source K ι) e ↔
    ∃ u : Bool → Finset ι → K, (∀ b, DegreeLE (u b) e) ∧ u false ∅ = u true ∅ ∧
      ∀ b s hs, u b s = a (b,⟨s,hs⟩) := by
  constructor
  · intro h
    obtain ⟨v,hv,eq⟩ := power_bits.mp h
    refine ⟨fun b s => v (embed b s),fun b => power_id.mp (read_through _ ?_ hv.degree),
      by simp [embed],fun b s hs => (eq (b,⟨s,hs⟩)).symm⟩
    rintro ⟨t,i⟩
    by_cases hb : b = t
    · simpa [bit,hb] using read_bit K (id : Finset ι → Finset ι) i
    · simp [bit,hb,← Pi.zero_def]
  · rintro ⟨u,h,zero,eq⟩
    have ha : a = (fun x => u false (project false x)) +
        (fun x => u true (project true x)) - (fun _ => u true ∅) := by
      funext ⟨b,s,hs⟩
      cases b <;> simp [project,eq _ s hs,zero]
    rw [ha]
    exact (power (source K ι) e).sub_mem ((power (source K ι) e).add_mem (panel false (h false)) (panel true (h true)))
      (constant (u true ∅))

variable (K : Type*) [Field K]

theorem tag_cost : (fun x : State ι => bit K none (code x)) ∈ power (source K ι) e ↔
    Fintype.card ι ≤ e := by
  constructor
  · intro h
    obtain ⟨u,d,eq,v⟩ := glue.mp h
    by_contra! lt
    have z (b : Bool) : u b ∅ = (if b then (1:K) else 0) := by
      apply unique_origin (g := fun _ => if b then 1 else 0) lt (d b)
        (((Cost.constant _).mono (Nat.zero_le _)).degree)
      intro s hs
      simp [v b s hs,bit,code]
    simp [z] at eq
  · intro le
    suffices h : (fun x : State ι => bit K none (code x)) ∈
        power (source K ι) (Fintype.card ι) from power_mono le h
    classical
    have h := nonzero_read (V := source K ι) (fun i x => bit K (true,i) (physical x))
      (fun i => read_bit K _ _) (fun i x => bit_eq_zero_or_one ..)
    convert h using 1
    funext x
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr x.2.property
    cases b : x.1 <;> simp [code,bit,physical,b]
    exact ⟨i,hi⟩

theorem encoder (r : 0 < Fintype.card ι) :
    EncodesAt (source K ι) code e ↔ Fintype.card ι ≤ e := by
  refine ⟨fun h => (tag_cost K).mp (h none),fun h => ?_⟩
  rintro (_|i)
  · exact (tag_cost K).mpr h
  exact power_mono (r.trans_le h) (payload_read K i)

theorem validity : ValidAt K (code (ι := ι)) (Fintype.card ι) := by
  classical
  have h := nonzero_read (V := bits K (id : Finset (Option ι) → _))
    (fun i : ι => bit K (some i)) (fun _ => read_bit K id _)
    (fun _ _ => bit_eq_zero_or_one ..)
  refine ⟨_,power_id.mp h,fun z => ?_⟩
  rw [code_image]
  simp [bit]

end Faces
end Mettapedia.Combinatorics.WitnessRigidity.Observation
