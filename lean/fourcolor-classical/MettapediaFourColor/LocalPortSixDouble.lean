import MettapediaFourColor.LocalPortSixSlack

/-!
# Two active rectangles at the sharp bound

When two consecutive positions have equal opening counts and
their flanking counts sum to three times that value, the middle
rectangle loses both of its exclusive entries. Positive openings
at the two opposite positions force the other two rectangles.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Six
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p : W → Ink} {z : Fin 6 → W} {w : Word 6}
  {S : Finset (W → Ink)}


theorem sharp (disk : Divides H z) (cl : Closed H S)
    (rim : ∀ p ∈ S, Proper (p ∘ z)) (all : ∀ p ∈ S, Full (p ∘ z))
    (eq : openings S z 0 = openings S z 1)
    (flanks : openings S z 2 + openings S z 5 = 3 * openings S z 0) :
    ∃ a c : ℤ, 0 ≤ a ∧ 0 ≤ c ∧ frequency S z = counts a 0 c c a ∧
      openings S z 3 = 6 * c ∧ openings S z 4 = 6 * a := by
  obtain ⟨a,b,c,d,e,ha,hb,hc,_,_,total,_,freq⟩ := distribution disk cl rim all
  have bound := exact_slack disk cl rim all
  have load := (read_openings rim all).trans ((congrArg loads freq).trans (load_eq a b c d e))
  rw [load] at eq flanks
  rw [freq,load] at bound
  simp [counts,values] at eq flanks bound
  have z0 : b = 0 := by omega
  have zd : d = c := by omega
  have ze : e = a := by omega
  subst b d e
  refine ⟨a,c,ha,hc,freq,?_⟩
  rw [load]
  simp [values]
  omega

theorem two_rectangles (disk : Divides H z) (cl : Closed H S)
    (rim : ∀ p ∈ S, Proper (p ∘ z)) (all : ∀ p ∈ S, Full (p ∘ z))
    (eq : openings S z 0 = openings S z 1)
    (flanks : openings S z 2 + openings S z 5 = 3 * openings S z 0)
    (three : 0 < openings S z 3) (four : 0 < openings S z 4) :
    frequency S z 2 = 0 ∧ frequency S z 5 = 0 ∧
      ∀ k : Fin 3, k ≠ 1 → ∀ i j, ∃ p ∈ S, PairAt (p ∘ z) (left k i) (right k j) := by
  obtain ⟨a,c,_,_,h,fa,fc⟩ := sharp disk cl rim all eq flanks
  refine ⟨by rw [h]; rfl,by rw [h]; rfl,fun k off i j => ?_⟩
  have yes : 0 < frequency S z (cell k i j) := by
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [h,cell,counts] at off ⊢ <;> omega
  obtain ⟨p,hp,sig⟩ := witness yes
  exact ⟨p,hp,read_cell (rim p hp) (all p hp) k i j sig⟩

theorem supports (disk : Divides H z) (cl : Closed H S)
    (rim : ∀ p ∈ S, Proper (p ∘ z)) (all : ∀ p ∈ S, Full (p ∘ z))
    (eq : openings S z 0 = openings S z 1)
    (flanks : openings S z 2 + openings S z 5 = 3 * openings S z 0)
    (three : 0 < openings S z 3) (four : 0 < openings S z 4)
    (j : Fin 6) : ∃ p ∈ S, PairAt (p ∘ z) j (j + 3) := by
  have cells := (two_rectangles disk cl rim all eq flanks three four).2.2
  obtain ⟨k,off,i,b⟩ := (show ∀ x : Fin 6, ∃ k : Fin 3, k ≠ 1 ∧ ∃ i,
    (left k i = x ∧ right k i = x + 3) ∨ (left k i = x + 3 ∧ right k i = x) by decide) j
  obtain ⟨p,hp,m⟩ := cells k off i i
  refine ⟨p,hp,?_⟩
  rcases b with ⟨u,v⟩|⟨u,v⟩
  · rwa [u,v] at m
  rw [u,v] at m
  simpa only [PairAt,or_comm] using m

end
end FourColor.Augment.Local.Port.Dual.Moment.Six
