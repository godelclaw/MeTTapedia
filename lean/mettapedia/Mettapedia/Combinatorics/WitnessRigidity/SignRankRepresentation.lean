import Mettapedia.Combinatorics.WitnessRigidity.SignRankContributions

/-!
# A separating readout of the product must be injective
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SignRank
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord Mettapedia.Combinatorics.WitnessRigidity.NormalSpace Twins Detach
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {S : Finset I} {s : I → F} {i j : I}

theorem distinguish : ∀ (b : Bool) (t : F), (b = true → t ≠ 0) →
    ∀ x y, symbol b t x = symbol b t y → allowed x → allowed y := by
  decide +kernel

/-- All the local readings together form a minimal linear representation
of their verdict. The decoder after the readout can be arbitrary. -/
theorem faithful (h : ∀ i ∈ S, s i ≠ 0) (T : Code S →ₗ[F] Y) :
    (∀ x, legal x → ∀ y, ¬legal y → T (encode S s x) ≠ T (encode S s y)) ↔
      Function.Injective T := by
  constructor
  · intro sep a b e
    by_contra v
    obtain ⟨x,y,g,n,t⟩ := across h (a-b) (sub_ne_zero.mpr v)
    apply sep x g y n
    rw [← sub_eq_zero,← map_sub]
    rcases t with t|t <;> simp [t,e]
  intro inj x g y n e
  apply n
  intro i
  have t := congrArg (fun z => atSite S z i) (inj e)
  rw [read_encode,read_encode] at t
  exact distinguish _ _ (fun u => h i (of_decide_eq_true u)) _ _ t (g i)

variable [Fintype I]

def readout (S : Finset I) (u v : I → Y) : Code S →ₗ[F] Y where
  toFun w := ∑ i, blend (u i) (v i) (atSite S w i)
  map_add' x y := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← map_add]
    by_cases h : i ∈ S <;> simp [atSite,h]
  map_smul' t w := by
    rw [RingHom.id_apply,Finset.smul_sum]
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ S <;> simp [atSite,h,blend,smul_add,smul_smul]

theorem representation (p : Test d L B) :
    let S := flats B univ
    ∃ (s : I → F) (T : Code S →ₗ[F] Y), (∀ i ∈ S, s i ≠ 0) ∧ Function.Injective T ∧
      ∀ x, eval d L B x = d + T (encode S s x) := by
  intro S
  choose s u v n r using form p
  let T := readout S u v
  have t (x : Word I) : eval d L B x = d + T (encode S s x) := by
    rw [together p]
    congr 1
    change _ = ∑ i, blend (u i) (v i) (atSite S (encode S s x) i)
    apply sum_congr rfl
    intro i _
    rw [read_encode]
    exact r i (x i)
  refine ⟨s,T,n,(faithful n T).mp ?_,t⟩
  intro x a y b g
  exact p.sep x a y b (by rw [t,t,g])

theorem dimension [FiniteDimensional F Y] (p : Test d L B) :
    Fintype.card I + (flats B univ).card ≤ finrank F Y := by
  obtain ⟨s,T,_,inj,_⟩ := representation p
  simpa only [Code,finrank_prod,finrank_pi,Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective inj

end Mettapedia.Combinatorics.WitnessRigidity.SignRank
