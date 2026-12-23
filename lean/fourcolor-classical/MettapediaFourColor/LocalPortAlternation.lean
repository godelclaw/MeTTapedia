import MettapediaFourColor.LocalPortCircuit

/-!
# Alternation on the disk

Partition the four colours into two pairs. Three changes of pair
already force two occurrences of the same pair on the boundary to
belong to different components. Indeed the path from the first change
closes on the rim and induces a potential with just two jumps there.
If both pairs were connected this potential would have to jump at
every change.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}

variable {a : Ink} {l : G.Dart}

def crosses (D : Data G) (p : Face D → Ink) (a : Ink) (d : G.Dart) :=
  bit a (p (outer D d)) ≠ bit a (p (outer D (advance D d)))

include sphere in
theorem split_pair (g : Geometry G)
    (s : left D m = u) (t : left D n = u) (v : left D l = u)
    (d : m ≠ n) (e : m ≠ l) (f : n ≠ l)
    (j : crosses D p a m) (k : crosses D p a n) (h : crosses D p a l) :
    ∃ i ∈ rim D u, ∃ r ∈ rim D u,
      bit a (p (outer D i)) = bit a (p (outer D r)) ∧
      ¬ (Vertex.chains (disk D u) p a).Reachable (outer D i) (outer D r) := by
  by_contra! same
  let c (x) : Ink := (bit a (p x),0)
  have change : c (outer D m) ≠ c (outer D (advance D m)) :=
    fun z => j (congrArg Prod.fst z)
  obtain ⟨y,_,q,ny,flat,read⟩ := close sphere g s change (0,1)
  have diff : q (outer D m) ≠ q (outer D (advance D m)) := by
    intro eq
    have r := read m s
    rw [eq,ink_twice,pin,pin,ite_eq_left rfl,ite_eq_right ny.symm,add_zero] at r
    exact (by decide : (0:Ink) ≠ (0,1)) r
  have const {i r} (b : (Vertex.chains (disk D u) p a).Reachable i r) : q i = q r := by
    rw [reachable_iff_reflTransGen] at b
    induction b with
    | refl => rfl
    | tail _ step ih =>
      have x := (show ∀ x y a : Ink, x+y = a → bit a x = bit a y
        by decide +kernel) _ _ _ step.2
      exact ih.trans (flat step.1 (congrArg (fun z : F2 => (z,(0:F2))) x))
  have copy (i r : G.Dart) (a₀ : left D i = u) (a₁ : left D r = u)
      (b : bit a (p (outer D i)) = bit a (p (outer D r))) :
      q (outer D i) = q (outer D r) :=
    const (same i ((on_rim _).mpr a₀) r ((on_rim _).mpr a₁) b)
  have only (i : G.Dart) (b : left D i = u) (ne : m ≠ i) (w : crosses D p a i) :
      i.snd = y.snd := by
    by_contra other
    have x := read i b
    have z : m.snd ≠ i.snd := mt (inject_end sphere g s b) ne
    rw [pin,pin,ite_eq_right z.symm,ite_eq_right other,zero_add,ink_zero] at x
    have b' := (advance_left i).trans b
    have s' := (advance_left m).trans s
    apply diff
    rcases (show ∀ a b c d : F2, a ≠ b → c ≠ d → a = c ∧ b = d ∨ a = d ∧ b = c
      by decide +kernel) _ _ _ _ j w with r|r
    · exact (copy m i s b r.1).trans (x.trans (copy _ _ s' b' r.2).symm)
    exact (copy _ _ s b' r.1).trans (x.symm.trans (copy _ _ s' b r.2).symm)
  exact f (inject_end sphere g t v ((only n t d k).trans (only l v e h).symm))

end
end FourColor.Augment.Local.Port.Dual
