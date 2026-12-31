import MettapediaFourColor.LocalPortPrismWheel

/-!
# Sharpness of the two-round guarantee

Every single sweep has zero XOR on the marked hexagon. First
interchange the second and third rim colours. Then the fourth
rim vertex can change alone.
-/
namespace FourColor.Augment.Local.Port.Dual.Prism
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {n : ℕ} [NeZero n]
  {z : Fin n → W} {i j b c d e f : Fin n} {a : Ink}
namespace Wheel

def switched (k : Ink) (f : Fin 6 → F2) := paint (p0 ∘ ring) k f

private theorem bit_check :
    ∀ x : Ink, ∀ b c d : F2,
      (labels all (switched x ![b,c,c,b,d,d])).sum = 0 ∧
      (labels all (switched x ![d,b,c,c,b,d])).sum = 0 ∧
      (labels all (switched x ![d,d,b,c,c,b])).sum = 0 := by decide +kernel

theorem single {q : Site → Ink} (path : Rounds graph 1 p0 q) :
    (labels all (q ∘ ring)).sum = 0 := by
  cases path with
  | stay => exact start
  | @step _ _ _ _ k nz round more =>
    cases more
    obtain ⟨f,flat,rfl⟩ := round.read ok nz
    let v := f ∘ ring
    change (labels all (switched k v)).sum = 0
    have link : paired k v := pairs nz flat
    unfold paired at link
    split at link
    · have h : v = ![v 0,v 1,v 1,v 0,v 4,v 4] := by
        funext i; fin_cases i <;> simp [link.1,link.2.1,link.2.2]
      rw [h]; exact (bit_check k (v 0) (v 1) (v 4)).1
    split at link
    · have h : v = ![v 5,v 1,v 2,v 2,v 1,v 5] := by
        funext i; fin_cases i <;> simp [link.1,link.2.1,link.2.2]
      rw [h]; exact (bit_check k (v 1) (v 2) (v 5)).2.1
    have h : v = ![v 0,v 0,v 2,v 3,v 3,v 2] := by
      funext i; fin_cases i <;> simp [link.1,link.2.1,link.2.2]
    rw [h]; exact (bit_check k (v 2) (v 3) (v 0)).2.2

def firstMask : Site → F2
  | none => 0
  | some i => ![0,1,1,0,0,0] i

def lastMask : Site → F2
  | none => 0
  | some i => ![0,0,0,1,0,0] i

def p1 := paint p0 axis firstMask
def p2 := paint p1 test lastMask

private theorem flat (p : Site → Ink) (k : Ink) (b : Site → F2)
    (hub : ∀ i, bit k (p none) = bit k (p (some i)) → b none = b (some i))
    (next : ∀ i, bit k (p (some i)) = bit k (p (some (i + 1))) →
        b (some i) = b (some (i + 1))) : Flat graph p k b := by
  rintro (_|i) (_|j) e h
  · rfl
  · exact hub _ h
  · exact (hub _ h.symm).symm
  change i+1 = j ∨ j+1 = i at e
  rcases e with rfl|rfl
  · exact next _ h
  exact (next _ h.symm).symm

theorem both : Rounds graph 2 p0 p2 ∧ Vertex.Proper graph p2 ∧
    (labels all (p2 ∘ ring)).sum = test := by
  have one : sweep graph axis p0 p1 :=
    (flat p0 axis firstMask (by decide +kernel) (by decide +kernel)).run ok (by decide +kernel)
  have two : sweep graph test p1 p2 :=
    (flat p1 test lastMask (by decide +kernel) (by decide +kernel)).run
      (Vertex.route_proper ok (one.route (by decide +kernel))) (by decide +kernel)
  have path : Rounds graph 2 p0 p2 :=
    .step (by decide +kernel : axis ≠ 0) one (.step (by decide +kernel : test ≠ 0) two .stay)
  exact ⟨path,Vertex.route_proper ok path.route,by decide +kernel⟩

end Wheel
end
end FourColor.Augment.Local.Port.Dual.Prism
