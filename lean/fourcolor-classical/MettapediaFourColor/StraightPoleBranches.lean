import MettapediaFourColor.StraightPoleApartFan

/-!
# Measuring the set of branching faces
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

open Port.Height.Flood

def NoTriangle (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ v, 7 ≤ G.degree v → ApartAt G v

/-- A large face with at least two other large faces within three steps. -/
def Branch (G : SimpleGraph W) [G.LocallyFinite] (v : W) :=
  7 ≤ G.degree v ∧ Fork G v

open Classical in
def branches (G : SimpleGraph W) [Fintype W] [G.LocallyFinite] :=
  (LargeFaces G).filter (Fork G)

theorem mem_branches [Fintype W] : x ∈ branches G ↔ Branch G x := by
  simp [branches,LargeFaces,Branch]

theorem PartnerOf.back (e : PartnerOf G x y) (d : 7 ≤ G.degree x) : PartnerOf G y x := by
  obtain ⟨ne,_,w,t⟩ := e
  exact ⟨ne.symm,d,w.reverse,by simpa using t⟩

variable [Fintype W] {a b c d : W}

theorem three_only (few : (branches G).card ≤ 3) (ha : Branch G a)
    (hb : Branch G b) (hc : Branch G c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hd : Branch G d) : d = a ∨ d = b ∨ d = c := by
  classical
  have full : ({a,b,c} : Finset W) = branches G := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · simp [Finset.insert_subset_iff,mem_branches,ha,hb,hc]
    simpa [ab,ac,bc] using few
  have m := mem_branches.mpr hd
  rw [← full] at m
  simpa using m

omit [Fintype W] in
/-- A nearby pair cannot be two different companions of a third
large face. This tests triangle exclusion on an ordered path. -/
theorem apart_partner (h : NoTriangle G) (d : 7 ≤ G.degree a) (t : PartnerOf G a b)
    (u : PartnerOf G a c) (j : PartnerOf G b c) : False :=
  j.1 (h a d b c t u j.2.2)

end
end FourColor.Augment.Local.Straight.Surround
