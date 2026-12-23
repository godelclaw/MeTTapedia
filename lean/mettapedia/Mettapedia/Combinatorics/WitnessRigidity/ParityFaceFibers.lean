import Mettapedia.Combinatorics.WitnessRigidity.ParityFaceLabels

/-!
# Every label class is an optimal mask when its color applies
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ParityFace
open Finset LocalCertificate.Cylinder
open scoped Classical
namespace Labels
variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G]
variable {p : (I → Bool) → Bool} {a : I → G} {d : ℕ}

theorem in_pair (ha : Balanced a d) (x : I → Bool) (c : G)
    (hx : color a x = 0 ∨ color a x = c) (y : I → Bool)
    (hy : ∀ i, a i ≠ c → x i = y i) : color a y = 0 ∨ color a y = c := by
  let s := univ.filter (fun i => a i ≠ c)
  let b := fun z => decide (color a z = 0 ∨ color a z = c)
  have he : b x = b y := by
    refine connected x s ?_ y (fun i hi => hy i (mem_filter.mp hi).2)
    intro z _ i hi
    have hc : a i = c := by simpa [s] using hi
    change decide _ = decide _
    apply decide_eq_decide.mpr
    rw [shift ha.twice,hc]
    constructor
    · rintro (hh|hh)
      · exact Or.inr (by rw [hh,zero_add])
      exact Or.inl (by rw [hh,ha.twice])
    rintro (hh|hh)
    · exact Or.inr (add_right_cancel (hh.trans (ha.twice c).symm))
    exact Or.inl (add_right_cancel (hh.trans (zero_add c).symm))
  exact (decide_eq_decide.mp he).mp hx

theorem fiber (hp : Alternates p) (ha : Balanced a d) (x : I → Bool) (c : G)
    (hx : color a x = 0 ∨ color a x = c) :
    Face (read a p) x (univ.filter (fun i => a i = c)) := by
  intro y hy
  let s := univ.filter (fun i => a i ≠ c)
  refine connected x s ?_ y (fun i hi => hy i (by simpa using (mem_filter.mp hi).2))
  intro z hz i hi
  have hc : a i = c := by simpa [s] using hi
  by_cases he : color a z = 0
  · exact (extremal hp ha).isolated z (mt (agree a p z).mp (by simp [he])) i
  have hh := in_pair ha x c hx z (fun j hj => hz _ (by simp [s,hj]))
  exact (safe hp ha z i he).mpr (hc.trans (hh.resolve_left he).symm)

theorem faced [Nonempty I] (hp : Alternates p) (ha : Balanced a d) :
    Faced (read a p) d := by
  intro x
  by_cases hx : color a x = 0
  · obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨_,ha.count _ (ha.nonzero i),fiber hp ha x _ (Or.inl hx)⟩
  exact ⟨_,ha.count _ hx,fiber hp ha x _ (Or.inr rfl)⟩

end Labels

end Mettapedia.Combinatorics.WitnessRigidity.ParityFace
