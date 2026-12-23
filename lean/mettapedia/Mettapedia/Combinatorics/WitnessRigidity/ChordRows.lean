import Mettapedia.Combinatorics.WitnessRigidity.ChordIsolation

/-!
# Independent control of every slope across all sign choices
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Chord
open scoped Classical
open Finset Module Cross Cross.Ternary Turn
variable {I : Type*} [Fintype I]

abbrev Row (I : Type*) := Form (I → F)
abbrev coord (i : I) : Row I := LinearMap.proj i

def slope (b : I → Row I) (t d : I → F) (i : I) := t i • b i + d i • coord i

def bright (t : I → F) := ∀ i, t i ≠ 0

def active (d : I → F) := univ.filter (fun i => d i ≠ 0)

def ever (d : (I → F) → I → F) := univ.filter (fun i => ∃ t, bright t ∧ d t i ≠ 0)

abbrev Slot (d : (I → F) → I → F) := ↥(ever d) × Bool

def site {d : (I → F) → I → F} (s : Slot d) : I := s.1.val

def rows (b : I → Row I) (d : (I → F) → I → F) (s : Slot d) :=
  b (site s) + sign s.2 • coord (site s)

variable {b : I → Row I} {d : (I → F) → I → F} {t : I → F}

theorem seen (b : I → Row I) (d : (I → F) → I → F) (h : bright t) :
    Listed (rows b d) site (active (d t)) (slope b t (d t)) := by
  intro i hi
  have n := (mem_filter.mp hi).2
  have m : i ∈ ever d := mem_filter.mpr ⟨mem_univ _,t,h,n⟩
  obtain ⟨e,he⟩ := (by decide : ∀ a c : F, a ≠ 0 → c ≠ 0 →
    ∃ e, c = a * sign e) _ _ (h i) n
  refine ⟨(⟨i,m⟩,e),rfl,t i,h i,?_⟩
  change t i • b i + d t i • coord i = t i • (b i + sign e • coord i)
  rw [smul_add,← mul_smul,he]

theorem occurs (b : I → Row I) (op : ∀ t, bright t → ∀ i, ∃ t',
    bright t' ∧ t' i = -t i ∧ d t' i = d t i) (x : Slot d) :
    ∃ t, bright t ∧ site x ∈ active (d t) ∧ along (slope b t (d t) (site x)) (rows b d x) := by
  obtain ⟨t,h,n⟩ := (mem_filter.mp x.1.property).2
  obtain ⟨t',h',a,e⟩ := op t h (site x)
  obtain ⟨u,s,v,q⟩ : ∃ u, bright u ∧ d u (site x) ≠ 0 ∧
      d u (site x) = u (site x) * sign x.2 := by
    rcases (by decide : ∀ a c : F, ∀ e, a ≠ 0 → c ≠ 0 →
        c = a * sign e ∨ c = -a * sign e) _ _ x.2 (h (site x)) n with g|g
    · exact ⟨t,h,n,g⟩
    exact ⟨t',h',e ▸ n,by rw [e,a];exact g⟩
  refine ⟨u,s,mem_filter.mpr ⟨mem_univ _,v⟩,u (site x),s _,?_⟩
  rw [slope,rows,smul_add,← mul_smul,q]

theorem full_rows {a : (I → F) → I → F}
    (op : ∀ t, bright t → ∀ i, ∃ t', bright t' ∧ t' i = -t i ∧ d t' i = d t i)
    (pair : ∀ t, bright t → Paired (active (d t)) (slope b t (d t)) (a t)) :
    Full (rows b d) := by
  apply fill
  · intro l
    obtain ⟨t,h,m,g⟩ := occurs b op l
    obtain ⟨j,hj,n,q⟩ := (pair t h).partner m
    obtain ⟨k,z,v⟩ := seen b d h j hj
    exact ⟨k,fun e => n (z.symm.trans (congrArg site e)),v.symm.trans (q.trans g)⟩
  let w := LinearMap.funLeft F F (Subtype.val : ↥(ever d) → I)
  have e := exhaustive (rows b d) w (LinearMap.funLeft_surjective_of_injective
    _ _ _ Subtype.val_injective) (by
      intro y h
      funext i
      have g (a : Bool) : b i y + sign a * y i = 0 := h (i,a)
      exact (by decide : ∀ a c : F, a + sign true * c = 0 →
        a + sign false * c = 0 → c = 0) _ _ (g true) (g false))
  unfold Slot
  rw [Fintype.card_prod,Fintype.card_bool,mul_comm]
  exact Nat.mul_le_mul_left 2 e

end Mettapedia.Combinatorics.WitnessRigidity.Chord
