import Mettapedia.Combinatorics.WitnessRigidity.ParityFaceOptimal

/-!
# The price of committing to a single candidate mask
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} {p f : (I → Bool) → Bool}
variable [Fintype I] [DecidableEq I] {d : ℕ}
variable {x y : I → Bool} {s t : Finset I} {w : Finset I → ℝ}

def Rigid (p f : (I → Bool) → Bool) (d : ℕ) :=
  ∀ x y, p x ≠ f x → p y ≠ f y → choices f d x = choices f d y

def total (w : Finset I → ℝ) (Q : (I → Bool) → Finset I) : ℝ := ∑ x, w (Q x)

/-- A fixed mask is tried after inspecting its complement. -/
def Fixed (f : (I → Bool) → Bool) :=
  ∀ w : Finset I → ℝ, w ∅ = 0 →
    ∃ s, ∀ {k : ℕ} (u : QueryTree I Bool Bool k), Solves (Value f) u →
      total w (omitted u) ≤ total w (leave f s)

omit [Fintype I] [DecidableEq I] in
theorem smaller (h : Face f x s) (ht : t ⊆ s) : Face f x t :=
  fun y hy => h y fun i hi => hy i (fun hh => hi (ht hh))

omit [DecidableEq I] in
theorem Rigid.move (hp : Alternates p) (h : Extremal p f d) (hc : Faced f d)
    (hr : Rigid p f d) (hx : p x ≠ f x) (hy : p y ≠ f y) (hs : Face f x s) :
    Face f y s := by
  obtain ⟨t,ht,hh⟩ := extend hp h hc hs
  have he := choice_iff.mpr hh
  rw [hr x y hx hy] at he
  exact smaller (choice_iff.mp he).2 ht

theorem fixed_of_rigid (hp : Alternates p) (h : Extremal p f d) (hc : Faced f d)
    (hd : 0 < d) (hr : Rigid p f d) : Fixed f := by
  intro w hw
  have hn : (errors p f).Nonempty := by
    have he := (equality hp hc.many).mpr h
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh,card_empty,zero_mul] at he
    exact (by positivity : 0 < 2 ^ Fintype.card I * d).ne he.symm
  obtain ⟨x,hx⟩ := hn
  let A := univ.filter (Face f x)
  have he : A.Nonempty := by
    obtain ⟨t,_,ht⟩ := hc x
    exact ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  obtain ⟨s,hs,hh⟩ := exists_max_image A w he
  refine ⟨s,?_⟩
  intro k u hu
  have hq := record_of_tree (fun _ _ z => z) hu
  rw [total,total,savings hp hq w hw,savings hp (record_leave _ _) w hw]
  apply add_le_add
  all_goals
    apply sum_le_sum
    intro y hy
    have hx' := (mem_error x).mp hx
    have hy' := (mem_error y).mp hy
    have hyf := hr.move hp h hc hx' hy' (mem_filter.mp hs).2
    rw [leave,ite_eq_left hyf]
    exact hh _ (mem_filter.mpr ⟨mem_univ _,hr.move hp h hc hy' hx' (hq.face _)⟩)

end Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
