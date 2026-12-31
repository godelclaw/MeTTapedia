import MettapediaFourColor.LocalSignEquation
import MettapediaFourColor.LocalPortTriadInk

/-!
# A linear space of simultaneous orientation assignments
-/
namespace FourColor.Augment.Local.Sign
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open GoertzelV24TwoDefectParity Port Port.Vertex.Tally.Triad
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (g : Geometry G) {A : Chart G} {f : Sym2 V → Trit} {i j k : V}

def Balanced (G : SimpleGraph V) (f : Sym2 V → Trit) :=
  ∀ i j k l, G.Adj i j → G.Adj i k → G.Adj i l →
    j ≠ k → j ≠ l → k ≠ l → f s(i,j) + f s(i,k) + f s(i,l) = 0

def Chart.row (A : Chart G) (f : Sym2 V → Trit) (i : V) :=
  f s(i,A.b i) - f s(i,A.a i)

def Chart.image (A : Chart G) (x : V → Trit) : Prop :=
  ∃ f, Balanced G f ∧ A.row f = x

def stain (f : Sym2 V → Trit) : Sym2 V → Ink := fun e => dye (f e)

def only (x : V → Trit) (u v : V) := ∀ i, x i = 0 ↔ i = u ∨ i = v

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem combine {x y : V → Trit} (p : A.image x) (q : A.image y) (a b : Trit) :
    A.image (fun i => a * x i + b * y i) := by
  obtain ⟨f,h,rfl⟩ := p
  obtain ⟨k,s,rfl⟩ := q
  refine ⟨fun e => a * f e + b * k e,?_,?_⟩
  · intro i j l m ij il im jl jm lm
    dsimp only
    rw [add_add_add_comm (a * f s(i,j)),add_add_add_comm,← mul_add,← mul_add,← mul_add,← mul_add,
      h i j l m ij il im jl jm lm,s i j l m ij il im jl jm lm]
    simp
  funext i
  simp only [Chart.row,mul_sub]
  abel

theorem collapse : ∀ a b c : Trit, a + b + c = 0 →
    dye a + (dye b + dye c) = if b - a = 0 then dye a else 0 := by decide +kernel

theorem repeated : ∀ a b c : Trit, a + b + c = 0 → b - a = 0 → b = a ∧ c = a :=
  by decide +kernel

include g in
theorem reading (A : Chart G) (h : Balanced G f) (i : V) :
    amount G (stain f) i = if A.row f i = 0 then dye (f s(i,A.a i)) else 0 := by
  obtain ⟨l,la,lb,m⟩ := last_neighbor g (A.left i) (A.right i) (A.ne i)
  have il := (m l).mpr (.inr (.inl rfl))
  rw [amount_at g (A.left i) (A.right i) il (A.ne i) la.symm lb.symm]
  exact collapse _ _ _ (h _ _ _ _ (A.left i) (A.right i) il (A.ne i) la.symm lb.symm)

omit [DecidableEq V] in
include g in
theorem flat (h : Balanced G f) (z : A.row f i = 0) (e : G.Adj i j) :
    f s(i,j) = f s(i,A.a i) := by
  obtain ⟨l,la,lb,m⟩ := last_neighbor g (A.left i) (A.right i) (A.ne i)
  have il := (m l).mpr (.inr (.inl rfl))
  have b := repeated _ _ _ (h _ _ _ _ (A.left i) (A.right i) il (A.ne i) la.symm lb.symm) z
  rcases (m _).mp e with rfl|rfl|rfl
  · rfl
  · exact b.2
  exact b.1

omit [DecidableEq V] in
include g in
theorem equal (h : Balanced G f) {x y : V} (n : x ≠ y) (p : only (A.row f) x y) :
    dye (f s(x,A.a x)) = dye (f s(y,A.a y)) := by
  classical
  have b : ∑ i ∈ ({x,y} : Finset V), amount G (stain f) i = 0 := by
    refine sum_vertexKirchhoffSum_on_boundary_eq_zero (G := G) (fun e => stain f e.val) _ ?_
    intro i hi
    have d : ¬(i = x ∨ i = y) := by simpa using hi
    change amount G (stain f) i = 0
    rw [reading g A h,ite_eq_right (mt (p i).mp d)]
  rw [Finset.sum_pair n,ink_zero,reading g A h,reading g A h,ite_eq_left ((p x).mpr (.inl rfl)),
    ite_eq_left ((p y).mpr (.inr rfl))] at b
  exact b

omit [DecidableEq V] in
include g in
/-- Two and only two zero positions cannot be neighbours of the same vertex. -/
theorem separated {x : V → Trit} (h : A.image x) (p : only x i j)
    (n : i ≠ j) (ki : G.Adj k i) (kj : G.Adj k j) : False := by
  classical
  obtain ⟨f,z,rfl⟩ := h
  have b : stain f s(k,i) = stain f s(k,j) := by
    unfold stain
    rw [Sym2.eq_swap (a := k),Sym2.eq_swap (a := k),
      flat g z ((p i).mpr (.inl rfl)) ki.symm,flat g z ((p j).mpr (.inr rfl)) kj.symm]
    exact equal g z n p
  obtain ⟨l,li,lj,m⟩ := last_neighbor g ki kj n
  have kl := (m l).mpr (.inr (.inl rfl))
  have away : ¬(k = i ∨ k = j) := not_or.mpr ⟨ki.ne,kj.ne⟩
  have atK := reading g A z k
  rw [ite_eq_right (mt (p k).mp away),amount_at g kl ki kj li lj n,b,ink_twice,add_zero] at atK
  exact bright _ atK

end
end FourColor.Augment.Local.Sign
