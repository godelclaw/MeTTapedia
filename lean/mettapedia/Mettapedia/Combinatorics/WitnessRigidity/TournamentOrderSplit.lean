import Mettapedia.Combinatorics.WitnessRigidity.TournamentOrderModel

/-!
# Preserving cuts and all modules under a pivot split
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TournamentOrder
open Finset
open scoped Classical

variable {A : Type*} {T : A → A → Prop} {s : Finset A} {B : A → Prop}
variable {f g : A → ℕ} {a b c p : A}

noncomputable section

theorem Split.before (h : Split s T p f) (ha : a ∈ s) (lt : f a < f p) :
    a ∈ left s T p := mem_left.mpr ⟨ha,(h.lower _ ha).mp lt⟩

theorem Split.after (h : Split s T p f) (ha : a ∈ s) (lt : f p < f a) :
    a ∈ right s T p := mem_right.mpr ⟨ha,(h.upper _ ha).mp lt⟩

theorem Split.at_pivot (h : Split s T p f) (ht : Tournament T) (ha : a ∈ s)
    (he : f a = f p) : a = p := by
  by_contra hn
  exact he.not_lt ((h.lower _ ha).mpr ((ht.swap _ _ hn).mpr
    fun hp => he.not_gt ((h.upper _ ha).mpr hp)))

theorem Split.separate (h : Split s T p f) (ht : Tournament T) :
    ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y := by
  intro x hx y hy he
  rcases lt_trichotomy (f x) (f p) with hl|hm|hr
  · exact h.lo.sep _ (h.before hx hl) _ (h.before hy (he ▸ hl)) he
  · exact (h.at_pivot ht hx hm).trans (h.at_pivot ht hy (he.symm.trans hm)).symm
  · exact h.hi.sep _ (h.after hx hr) _ (h.after hy (he ▸ hr)) he

theorem Split.across (h : Split s T p f) (hb : Across T s B) :
    Across (fun x y => f x < f y) s B := by
  intro x hx bx y hy by'
  by_cases bp : B p
  · have ly := (h.upper _ hy).mpr (hb p h.pivot bp y hy by')
    rcases lt_or_ge (f p) (f x) with lx|lx
    · exact h.hi.cut _ (hb.shrink (filter_subset _ _)) _
        (h.after hx lx) bx _ (h.after hy ly) by'
    · exact lt_of_le_of_lt lx ly
  · have lx := (h.lower _ hx).mpr (hb x hx bx p h.pivot bp)
    rcases lt_or_ge (f y) (f p) with ly|ly
    · exact h.lo.cut _ (hb.shrink (filter_subset _ _)) _
        (h.before hx lx) bx _ (h.before hy ly) by'
    · exact lt_of_lt_of_le lx ly

/-- If the pivot is inside a module, the left part is a final segment
and the right part is an initial segment. -/
theorem Split.inside (h : Split s T p f) (ht : Tournament T) (hb : Uniform T s B)
    (bp : B p) : Interval f s B := by
  intro x hx y hy z hz hxy hyz bx bz
  by_contra ny
  rcases lt_trichotomy (f y) (f p) with l|m|r
  · have front : Across T (left s T p) (fun a => ¬ B a) := by
      intro a ha na b hb' nb
      obtain ⟨ha,hap⟩ := mem_left.mp ha
      exact (hb a ha na p h.pivot bp b (mem_left.mp hb').1 (not_not.mp nb)).mp hap
    exact hxy.not_ge (h.lo.cut _ front _ (h.before hy l) ny _
      (h.before hx (hxy.trans l)) (not_not.mpr bx)).le
  · exact ny ((h.at_pivot ht hy m).symm ▸ bp)
  · have back : Across T (right s T p) B := by
      intro a ha ba b hb' nb
      obtain ⟨hb',hpb⟩ := mem_right.mp hb'
      apply (ht.swap _ _ (show a ≠ b from fun he => nb (he ▸ ba))).mpr
      exact fun he => ht.asymm hpb
        ((hb b hb' nb a (mem_right.mp ha).1 ba p h.pivot bp).mp he)
    exact hyz.not_ge (h.hi.cut _ back _ (h.after hz (r.trans hyz)) bz _
      (h.after hy r) ny).le

theorem Split.outside (h : Split s T p f) (ht : Tournament T) (hb : Uniform T s B)
    (np : ¬ B p) : Interval f s B := by
  intro x hx y hy z hz hxy hyz bx bz
  by_cases hp : T p x
  · have lx := (h.upper _ hx).mpr hp
    exact h.hi.convex _ (hb.shrink (filter_subset _ _)) _
      (h.after hx lx) _ (h.after hy (lx.trans hxy)) _ (h.after hz (lx.trans (hxy.trans hyz)))
      hxy hyz bx bz
  · have nz : ¬ T p z := fun hpz => hp ((hb p h.pivot np z hz bz x hx bx).mp hpz)
    have ne : z ≠ p := fun he => np (he ▸ bz)
    have lz := (h.lower _ hz).mpr ((ht.swap _ _ ne).mpr nz)
    exact h.lo.convex _ (hb.shrink (filter_subset _ _)) _
      (h.before hx ((hxy.trans hyz).trans lz)) _ (h.before hy (hyz.trans lz)) _
      (h.before hz lz) hxy hyz bx bz

theorem Split.layout (h : Split s T p f) (ht : Tournament T) : Layout T s f :=
  ⟨h.separate ht,fun _ => h.across,fun D hb => by
    by_cases bp : D p
    · exact h.inside ht hb bp
    · exact h.outside ht hb bp⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.TournamentOrder
