import MettapediaFourColor.FaceSaturation
import Mathlib.Tactic

/-!
# Coverage from overlaps of adjacent stars

A first centre of degree d pays d+1 positions. An adjacent centre
shares at least four of them, including the two different triangular
witnesses on their common edge. Grow the set one centre at a time,
or start a fresh component with an edge if no centre is isolated.
-/
namespace FourColor.WingCoverage
open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

def star (x : V) := insert x (G.neighborFinset x)
def region (S : Finset V) := S.biUnion (star G)

theorem mem_star (x y : V) : y ∈ star G x ↔ y = x ∨ G.Adj x y := by
  simp only [star,Finset.mem_insert,mem_neighborFinset]

theorem size (x : V) : (star G x).card = G.degree x + 1 := by
  rw [star,Finset.card_insert_of_notMem (by simp),card_neighborFinset_eq_degree]

theorem overlap (wing : FaceSaturation.Wings G) {x y : V} (e : G.Adj x y) :
    4 ≤ (star G x ∩ star G y).card := by
  obtain ⟨a,b,ab,xa,ya,xb,yb⟩ := wing e
  have count : ({x,y,a,b} : Finset V).card = 4 := by
    simp [e.ne,xa.ne,xb.ne,ya.ne,yb.ne,ab]
  rw [← count]
  apply Finset.card_le_card
  intro v mem
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl | rfl | rfl | rfl <;>
    simp [mem_star,e,e.symm,xa,ya,xb,yb]

variable {S : Finset V} {d : ℕ}

theorem extend (wing : FaceSaturation.Wings G) (T : Finset V)
    {x y : V} (hit : x ∈ T) (e : G.Adj x y) (deg : G.degree y = d + 3) :
    (region G (insert y T)).card ≤ (region G T).card + d := by
  have sub : star G x ∩ star G y ⊆ star G y ∩ region G T := by
    intro v h
    obtain ⟨l,r⟩ := Finset.mem_inter.mp h
    exact Finset.mem_inter.mpr ⟨r, Finset.mem_biUnion.mpr ⟨x,hit,l⟩⟩
  have common := (overlap G wing e).trans (Finset.card_le_card sub)
  have both := Finset.card_union_add_card_inter (star G y) (region G T)
  rw [size,deg] at both
  rw [region, Finset.biUnion_insert]
  unfold region at both common ⊢
  omega

/-- R contains at least one seed in each component of the induced graph on S.
The cut formulation lets the caller supply paths or direct contacts. -/
def Seeds (S R : Finset V) : Prop := R ⊆ S ∧ ∀ T, R ⊆ T → T ⊆ S → T ≠ S →
  ∃ x ∈ T, ∃ y ∈ S, y ∉ T ∧ G.Adj x y

omit [Fintype V] [DecidableEq V] in
private theorem maximize (S : Finset V) (P : Finset V → Prop)
    (start : ∃ T, T ⊆ S ∧ P T)
    (grow : ∀ T, T ⊆ S → P T → T ≠ S → ∃ U, U ⊆ S ∧ P U ∧ T.card < U.card) :
    P S := by
  classical
  obtain ⟨A,sub,init⟩ := start
  obtain ⟨T,mem,best⟩ := (S.powerset.filter P).exists_max_image Finset.card
    ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,init⟩⟩
  obtain ⟨inc,good⟩ := Finset.mem_filter.mp mem
  by_cases eq : T = S
  · exact eq ▸ good
  obtain ⟨U,inside,ok,more⟩ := grow T (Finset.mem_powerset.mp inc) good eq
  exact (more.not_ge (best U (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr inside,ok⟩))).elim

theorem seeded (wing : FaceSaturation.Wings G) (deg : ∀ x ∈ S, G.degree x = d + 3)
    {R : Finset V} (seeds : Seeds G S R) :
    (region G S).card ≤ d * S.card + 4 * R.card := by
  suffices R ⊆ S ∧ (region G S).card ≤ d * S.card + 4 * R.card from this.2
  apply maximize S (fun T => R ⊆ T ∧ (region G T).card ≤ d * T.card + 4 * R.card)
  · refine ⟨R,seeds.1,Finset.Subset.refl _,?_⟩
    calc
      _ ≤ ∑ x ∈ R, (star G x).card := Finset.card_biUnion_le
      _ = ∑ _x ∈ R, (d + 3 + 1) := Finset.sum_congr rfl fun x h =>
        by rw [size,deg x (seeds.1 h)]
      _ = _ := by simp only [Finset.sum_const,smul_eq_mul]; ring
  rintro T sub ⟨incl,bound⟩ ne
  obtain ⟨x,hx,y,hy,fresh,e⟩ := seeds.2 T incl sub ne
  refine ⟨insert y T,Finset.insert_subset hy sub,
    ⟨incl.trans (Finset.subset_insert _ _),?_⟩,?_⟩
  · have cost := extend G wing T hx e (deg y hy)
    rw [Finset.card_insert_of_notMem fresh,Nat.mul_succ]
    omega
  · rw [Finset.card_insert_of_notMem fresh]; omega

/-- No component count or chosen matching is needed. A new component
costs four extra positions and consumes at least two fresh centres. -/
theorem paired (wing : FaceSaturation.Wings G) (deg : ∀ x ∈ S, G.degree x = d + 3)
    (live : ∀ x ∈ S, ∃ y ∈ S, G.Adj x y) :
    (region G S).card ≤ d * S.card + 4 * (S.card / 2) := by
  apply maximize S (fun T => (region G T).card ≤ d * T.card + 4 * (T.card / 2))
  · exact ⟨∅,Finset.empty_subset _,by simp [region]⟩
  intro T sub bound ne
  obtain ⟨y,hy,fresh⟩ := Finset.exists_of_ssubset (show T ⊂ S from ⟨sub,fun h =>
    ne (Finset.Subset.antisymm sub h)⟩)
  obtain ⟨x,hx,e⟩ := live y hy
  by_cases hit : x ∈ T
  · refine ⟨insert y T,Finset.insert_subset hy sub,?_,?_⟩
    · have cost := extend G wing T hit e.symm (deg y hy)
      rw [Finset.card_insert_of_notMem fresh,Nat.mul_succ]
      omega
    · rw [Finset.card_insert_of_notMem fresh]; omega
  · have first : (region G (insert x T)).card ≤ d + 4 + (region G T).card := by
      rw [region,Finset.biUnion_insert]
      have h := Finset.card_union_le (star G x) (region G T)
      rw [size,deg x hx] at h
      exact h
    have second := extend G wing (insert x T) (Finset.mem_insert_self _ _) e.symm (deg y hy)
    have free : y ∉ insert x T := by simp [e.ne,fresh]
    refine ⟨insert y (insert x T),Finset.insert_subset hy (Finset.insert_subset hx sub),?_,?_⟩
    · rw [Finset.card_insert_of_notMem free, Finset.card_insert_of_notMem hit,
        Nat.mul_succ,Nat.mul_succ]
      omega
    · rw [Finset.card_insert_of_notMem free,Finset.card_insert_of_notMem hit]; omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem one_seed (connected : (G.induce (S : Set V)).Connected) {x : V} (hx : x ∈ S) :
    Seeds G S {x} := by
  classical
  refine ⟨Finset.singleton_subset_iff.mpr hx,?_⟩
  intro T seed sub ne
  by_contra stuck
  have along {u v : ↥(S : Set V)} (walk : (G.induce (S : Set V)).Walk u v)
      (start : u.val ∈ T) : v.val ∈ T := by
    induction walk with
    | nil => exact start
    | @cons a b c e _ ih =>
      apply ih
      by_contra missed
      exact stuck ⟨a.val,start,b.val,b.property,missed,e⟩
  apply ne
  refine Finset.Subset.antisymm sub ?_
  intro v hv
  obtain ⟨path⟩ := connected ⟨x,hx⟩ ⟨v,hv⟩
  exact along path (Finset.singleton_subset_iff.mp seed)

end FourColor.WingCoverage
