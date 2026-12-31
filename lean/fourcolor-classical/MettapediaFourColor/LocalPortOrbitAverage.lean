import MettapediaFourColor.LocalPortOrbitPrice
import MettapediaFourColor.LocalPortChallenge

/-!
# Test the negative entries of an orbit price

It suffices to add the two prices before and after each of a list
of exchanges. The list can even omit legal exchanges. If a resulting
sum is negative, one term is negative and gives the same sum when
used as the starting word.
-/
namespace FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {k : ℕ} [NeZero k] {b : Measure k} {a : Ink}
  {m : Fin k → Fin k} {t : Fin k → F2} {X : Set (Word k)} {cost : Word k → ℤ}

abbrev Arcs (k : ℕ) := List (Fin k × Fin k)

omit [NeZero k] in
def roll (f : Word k → ℤ) (a : Ink) : Arcs k → Word k → ℤ
  | [], w => f w
  | (i,j) :: ps, w => roll f a ps w + roll f a ps (paint w a (arcBit i j))

def supplied (m : Fin k → Fin k) (ps : Arcs k) :=
  ∀ ij ∈ ps, arcBit ij.1 ij.2 ∈ choices m

theorem add_mem {u : Fin k → F2} (x : t ∈ choices m) (y : u ∈ choices m) :
    t+u ∈ choices m := by
  obtain ⟨x₀,xs⟩ := (Finset.mem_filter.mp x).2
  obtain ⟨y₀,ys⟩ := (Finset.mem_filter.mp y).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [x₀,y₀], xs.sum_masks ys⟩

omit [NeZero k] in
theorem commute (w : Word k) (a : Ink) (t u : Fin k → F2) :
    paint (paint w a t) a u = paint (paint w a u) a t := by
  rw [paint_add, paint_add, add_comm t]

omit [NeZero k] in
theorem roll_invariant (a : Ink) (f : Word k → ℤ) (ps : Arcs k)
    {ij} (inList : ij ∈ ps) (w : Word k) :
    roll f a ps (paint w a (arcBit ij.1 ij.2)) = roll f a ps w := by
  induction ps generalizing w with
  | nil => simp at inList
  | cons xy ps ih =>
    obtain ⟨i,j⟩ := xy
    rcases List.mem_cons.mp inList with h|h
    · subst ij
      rw [roll, roll, twice, add_comm]
    simp only [roll, commute w a (arcBit ij.1 ij.2), ih h]

theorem negative_seed (a : Ink) (f : Word k → ℤ) (w : Word k)
    (ps : Arcs k) (ok : supplied m ps) (neg : roll f a ps w < 0) :
    ∃ t ∈ choices m, f (paint w a t) < 0 ∧
      ∀ g : Word k → ℤ, (∀ v, ∀ ij ∈ ps, g (paint v a (arcBit ij.1 ij.2)) = g v) →
        g (paint w a t) = g w := by
  induction ps generalizing w with
  | nil =>
    have zero : (0 : Fin k → F2) ∈ choices m := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,fun _ => by simp [changes]⟩
    have same : paint w a 0 = w := by funext i; simp [paint]
    refine ⟨0,zero,?_,?_⟩
    · rw [same]
      exact neg
    · intro g _
      rw [same]
  | cons xy ps ih =>
    obtain ⟨i,j⟩ := xy
    have tail : supplied m ps := fun _ h => ok _ (List.mem_cons_of_mem _ h)
    rw [roll] at neg
    by_cases hn : roll f a ps w < 0
    · obtain ⟨u,hu,low,stay⟩ := ih w tail hn
      exact ⟨u,hu,low,fun g h => stay g (fun v _ hv => h v _ (List.mem_cons_of_mem _ hv))⟩
    obtain ⟨u,hu,low,stay⟩ := ih (paint w a (arcBit i j)) tail (by omega)
    refine ⟨arcBit i j + u, add_mem (ok _ List.mem_cons_self) hu, ?_, ?_⟩
    · rw [← paint_add]
      exact low
    · intro g h
      rw [← paint_add, stay g (fun v _ hv => h v _ (List.mem_cons_of_mem _ hv))]
      exact h _ _ List.mem_cons_self

theorem translate_sum (f : Word k → ℤ) (w : Word k) (a : Ink) (yes : t ∈ choices m) :
    (∑ u ∈ choices m, f (paint (paint w a u) a t)) =
      ∑ u ∈ choices m, f (paint w a u) := by
  have inv (u : Fin k → F2) : u + t + t = u := by
    funext j
    exact (show ∀ x y : F2, x+y+y=x by decide +kernel) _ _
  refine Finset.sum_bij' (fun u _ => u+t) (fun u _ => u+t) (fun _ hu => add_mem hu yes)
    (fun _ hu => add_mem hu yes) (fun u _ => inv u) (fun u _ => inv u) ?_
  intro u _
  rw [paint_add]

theorem roll_sum (f : Word k → ℤ) (w : Word k) (a : Ink) (ps : Arcs k)
    (ok : supplied m ps) :
    (∑ u ∈ choices m, roll f a ps (paint w a u)) =
      2^ps.length * ∑ u ∈ choices m, f (paint w a u) := by
  induction ps with
  | nil => simp [roll]
  | cons xy ps ih =>
    obtain ⟨i,j⟩ := xy
    simp only [roll, Finset.sum_add_distrib, List.length_cons]
    rw [translate_sum _ w a (ok _ List.mem_cons_self),
        ih (fun _ h => ok _ (List.mem_cons_of_mem _ h)), pow_succ]
    ring

/-- A negative average would have a negative starting word in that
same orbit. The check never has to start from a nonnegative word. -/
theorem by_negative (f : Word k → ℤ) (w : Word k) (a : Ink)
    (ps : Arcs k) (ok : supplied m ps)
    (checked : ∀ t ∈ choices m, f (paint w a t) < 0 →
      0 ≤ roll f a ps (paint w a t)) :
    0 ≤ ∑ t ∈ choices m, f (paint w a t) := by
  have pos : (0:ℤ) < 2 ^ ps.length := by positivity
  apply nonneg_of_mul_nonneg_right _ pos
  rw [← roll_sum f w a ps ok]
  apply Finset.sum_nonneg
  intro u hu
  by_contra! neg
  obtain ⟨v,hv,low,stay⟩ := negative_seed a f (paint w a u) ps ok neg
  have good := checked (u+v) (add_mem hu hv) (by rwa [← paint_add])
  rw [← paint_add,stay _ (fun x _ hx => roll_invariant a f ps hx x)] at good
  exact (not_lt_of_ge good) neg

end
end FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure
