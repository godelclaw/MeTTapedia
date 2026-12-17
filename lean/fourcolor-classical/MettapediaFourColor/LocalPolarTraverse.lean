import MettapediaFourColor.LocalPolarRail
import MettapediaFourColor.LocalPolarValue

/-! Advancing the boundary between the two periodic sign patterns -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {n : ℕ}

variable {d e : ℕ} (a : n % 12 = 1) (p : Ready n d) (q : Ready n e)

theorem confined (h : d < e) (l : e ≤ d + 12) {x : V n}
    (m : (march n d a p).tag x ≠ (march n e a q).tag x) : x ∈ patch n d := by
  rcases x with ⟨b,t⟩|⟨i,b,t⟩
  · simp [cap_march] at m
  rw [read_march,read_march] at m
  obtain rfl : t = 0 := by by_contra z; simp [z] at m
  rw [← pin_val]
  apply in_patch
  · by_contra! r
    simp [r,r.trans h] at m
  by_cases y : i.val < e
  · exact .inl (by omega)
  have f : i.val = e ∧ b = false := by
    have r : ¬i.val < d := by omega
    cases b
    · refine ⟨?_,rfl⟩
      by_contra u
      simp [r,y,u,show i.val ≠ d by omega] at m
    simp [r,y] at m
  rcases lt_or_eq_of_le (f.1.le.trans l) with r|r
  · exact .inl r
  exact .inr ⟨r,f.2⟩

theorem motion (g : 12 ≤ n) (h : d < e) (l : e ≤ d + 12) :
    Leg (Localized (graph n) 24 12) (march n d a p).play (march n e a q).play := by
  apply zone (k := 12) (A := patch n d) (w := rail n (2*d+12))
  · intro x y w
    exact confined a p q h l (different_tag (march n d a p).accepts (march n e a q).accepts w)
  · exact Finset.card_image_le.trans (by simp)
  exact patch_ball g d

theorem traverse {d : ℕ} (g : 12 ≤ n) (p : Ready n d) :
    NeutralPath (Localized (graph n) 24 12) (march n d a p).play
      (march n (n + 1) a (Ready.finish n)).play := by
  by_cases f : d ≤ n
  · obtain ⟨j,r,h,l⟩ := Ready.jump a p f
    have z : value (march n j a r).play ≤ value (march n d a p).play := by
      rw [active a p f]
      by_cases m : j ≤ n
      · exact le_of_eq (active a r m)
      obtain rfl : j = n + 1 := Or.resolve_left r (fun x => m x.1)
      exact (finished a).le.trans (by decide)
    exact .head ⟨motion a p r g h l,z⟩ (traverse g r)
  obtain rfl : d = n + 1 := Or.resolve_left p (fun x => f x.1)
  exact .refl
termination_by n + 1-d
decreasing_by omega

end
end FourColor.Augment.Local.Polar
