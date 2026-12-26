import MettapediaFourColor.LocalPortChamberFrame

/-!
# The two interior faces determined by the rotation

Reading the boundary in the dual and in the cubic graph gives
the same patch. In particular every internal edge borders one
of the two removed faces, and those faces have no other darts.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber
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
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y t : V} {u' : Fin 6 ↪ V}


abbrev top := left D (dart b.top.mi)
abbrev bottom := left D (dart b.bottom.mi)

variable {j' k : V} (r : Local.Rim G (around D) x y t j' k)

theorem pentagon (l : G.Dart) :
    left D l = left D (dart r.mi) ↔
      l = dart r.mi ∨ l = dart r.ij ∨ l = dart r.jk ∨ l = dart r.kl ∨ l = dart r.lm := by
  let R := D.toRotationSystem
  constructor
  · intro h
    have mem : l ∈ R.faceOrbit (dart r.mi) := by
      rw [← orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
      exact (on_rim _).mpr h
    obtain ⟨i,rfl⟩ := (R.mem_faceOrbit.mp mem).exists_nat_pow_eq
    clear h mem
    induction i with
    | zero => exact .inl rfl
    | succ i ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      rcases ih with a|a|a|a|a
      · rw [a]; exact .inr (.inl (turn r.mi r.ij r.ri))
      · rw [a]; exact .inr (.inr (.inl (turn r.ij r.jk r.rj)))
      · rw [a]; exact .inr (.inr (.inr (.inl (turn r.jk r.kl r.rk))))
      · rw [a]; exact .inr (.inr (.inr (.inr (turn r.kl r.lm r.rl))))
      · rw [a]; exact .inl (turn r.lm r.mi r.rm)
  have link {a c e : V} (p : G.Adj a c) (q : G.Adj c e) (h : around D c a = e) :
      left D (dart q) = left D (dart p) :=
    (congrArg (left D) (turn p q h)).symm.trans (advance_left _)
  have l₁ := link r.mi r.ij r.ri
  have l₂ := (link r.ij r.jk r.rj).trans l₁
  have l₃ := (link r.jk r.kl r.rk).trans l₂
  rintro (rfl|rfl|rfl|rfl|rfl)
  · rfl
  · exact l₁
  · exact l₂
  · exact l₃
  exact (link r.kl r.lm r.rl).trans l₃

def inPatch (v : Fin 8 ↪ V) (l : G.Dart) :=
  l.fst ∈ rimSet v ∧ l.snd ∈ rimSet v

def hub (b : Joined G (around D) v) (u : Face D) := u = top b ∨ u = bottom b

theorem interior {l : G.Dart} (h : hub b (left D l)) : inPatch v l := by
  rcases h with a|a
  · rcases (pentagon b.top l).mp a with rfl|rfl|rfl|rfl|rfl <;>
      exact ⟨Barrier.on_rim v _,Barrier.on_rim v _⟩
  rcases (pentagon b.bottom l).mp a with rfl|rfl|rfl|rfl|rfl <;>
    exact ⟨Barrier.on_rim v _,Barrier.on_rim v _⟩

private abbrev Inner (i j : Fin 8) := (i = 4 ∧ j = 0) ∨ (i = 0 ∧ j = 4) ∨
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨
  (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 0)

private theorem facing {l : G.Dart} (a c : Fin 8) (one : l.fst = v a) (two : l.snd = v c)
    (pair : Inner a c) : hub b (left D l) := by
  unfold hub top bottom
  rw [pentagon b.top,pentagon b.bottom]
  have eq {e : G.Dart} (i : e.fst = v a) (j : e.snd = v c) : l = e :=
    SimpleGraph.Dart.ext _ _ (Prod.ext (one.trans i.symm) (two.trans j.symm))
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · left; left; exact eq rfl rfl
  · right; left; exact eq rfl rfl
  · left; right; left; exact eq rfl rfl
  · left; right; right; left; exact eq rfl rfl
  · left; right; right; right; left; exact eq rfl rfl
  · left; right; right; right; right; exact eq rfl rfl
  · right; right; left; exact eq rfl rfl
  · right; right; right; left; exact eq rfl rfl
  · right; right; right; right; left; exact eq rfl rfl
  · right; right; right; right; right; exact eq rfl rfl

theorem internal (f : Figure G v index8 u' net8) (l : G.Dart) (h : inPatch v l) :
    hub b (left D l) ∨ hub b (outer D l) := by
  obtain ⟨i,_,a⟩ := Finset.mem_image.mp h.1
  obtain ⟨j,_,c⟩ := Finset.mem_image.mp h.2
  have side := (f.internal i j).mp (by rw [a,c]; exact l.adj)
  have order : ∀ i j, j ∈ net8 i → Inner i j ∨ Inner j i := by decide +kernel
  rcases order i j side with p|p
  · exact .inl (facing b i j a.symm c.symm p)
  exact .inr (facing b (l := l.symm) j i c.symm a.symm p)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber
