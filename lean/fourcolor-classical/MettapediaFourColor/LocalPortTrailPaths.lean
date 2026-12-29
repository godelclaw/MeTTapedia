import MettapediaFourColor.LocalPortTrailShore

/-!
# Two paths witness the separation of two specified rim sites
-/
namespace FourColor.Augment.Local.Port.Vertex.Trail
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {k : ℕ} [NeZero k] {z : Fin k → W}

variable {i j l r : Fin k} {b : W → F2}

/-- A cut at two gaps is witnessed on both sides by paths of opposite colours. -/
def Sides (H : SimpleGraph W) (z : Fin k → W) (b : W → F2) (l r : Fin k) :=
  b (z l) ≠ b (z (l+1)) ∧ (graph H b).Reachable (z l) (z (r+1)) ∧
    (graph H b).Reachable (z (l+1)) (z r)

theorem sides_of_shore (disk : PlanarCuts H z) (ne : l ≠ r) (d : b (z l) ≠ b (z (l + 1)))
    (e : ∃ v, Barrier.respects H b v ∧ ∀ a, v (z a) ≠ 0 ↔ between l r a) :
    Sides H z b l r := by
  classical
  let f (x) : Ink := (b x,0)
  have read (x) : bit (ink 1) (f x) = b x :=
    (show ∀ x : F2, bit (ink 1) (x,0) = x by decide +kernel) _
  obtain ⟨v,res,tag⟩ := e
  have sep : Dual.Separates H f (ink 1) z l r :=
    ⟨v,fun _ _ g eq => res g (by rwa [← read,← read]),tag⟩
  let y (a x : W) : F2 := if (graph H b).Reachable a x then 1 else 0
  have t (a : W) := disk.reflect ne sep (y a) (by
    intro x w adj eq
    rw [read,read] at eq
    have e : (graph H b).Adj x w := ⟨adj,eq⟩
    have same : (graph H b).Reachable a x ↔ (graph H b).Reachable a w :=
      ⟨fun h => h.trans e.reachable,fun h => h.trans e.symm.reachable⟩
    simp only [y,same])
  have seek (a x) (eq : y a a = y a x) : (graph H b).Reachable a x := by
    by_contra no
    rw [show y a a = 1 from ite_eq_left Reachable.rfl,show y a x = 0 from ite_eq_right no] at eq
    exact one_ne_zero eq
  exact ⟨d,seek _ _ (t _).1,seek _ _ (t _).2⟩

theorem sides_of_separate (disk : PlanarCuts H z)
    (miss : ¬ (graph H b).Reachable (z i) (z j)) :
    ∃ l r, l ≠ r ∧ ¬ (between l r i ↔ between l r j) ∧ Sides H z b l r := by
  obtain ⟨u,bond,res⟩ := Barrier.separate miss (connected disk.rim i j)
  obtain ⟨l,r,n,d,op,e⟩ := interval disk.divides disk.rim bond res
  exact ⟨l,r,n,op,sides_of_shore disk n d e⟩

theorem Sides.divide (disk : Divides H z) (ne : l ≠ r) (paths : Sides H z b l r) :
    ∃ v, Barrier.respects H b v ∧ ∀ a, v (z a) ≠ 0 ↔ between l r a := by
  let f (x) : Ink := (b x,0)
  have read (x) : bit (ink 1) (f x) = b x :=
    (show ∀ x : F2, bit (ink 1) (x,0) = x by decide +kernel) _
  have t : Turn (f ∘ z) (ink 1) l := by
    simp only [Turn,Function.comp_apply,read]
    exact paths.1
  obtain ⟨u,n,_,a,v,w⟩ := disk _ _ _ t
  have ok : Barrier.respects H b a := fun _ _ g eq => v g (by rwa [read,read])
  have p := along_bit paths.2.1 ok
  have q := along_bit paths.2.2 ok
  have flips := shore_jumps (t := a ∘ z) n.symm w
  have d : a (z r) ≠ a (z (r+1)) := by
    rw [← p,← q]
    exact ((flips l).mpr (.inl rfl)).symm
  have e := ((flips r).mp d).resolve_left ne.symm
  exact ⟨a,ok,e.symm ▸ w⟩

theorem separate_iff (disk : PlanarCuts H z) :
    ¬ (graph H b).Reachable (z i) (z j) ↔
      ∃ l r, l ≠ r ∧ ¬ (between l r i ↔ between l r j) ∧ Sides H z b l r := by
  refine ⟨sides_of_separate disk,?_⟩
  rintro ⟨l,r,n,s,paths⟩ hit
  obtain ⟨v,flat,tag⟩ := paths.divide disk.divides n
  exact s (by rw [← tag,← tag,along_bit hit flat])

end
end FourColor.Augment.Local.Port.Vertex.Trail
