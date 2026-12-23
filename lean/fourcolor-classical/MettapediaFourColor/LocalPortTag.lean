import MettapediaFourColor.LocalPortDivide

/-!
# Carrying two labels along a separating strand

Give a face two bits. The second bit indicates a shore. On crossing
the shore read the first bit on each side, in shore order. In the
exterior triangle at a cubic vertex at most two bit pairs occur.
The two readings therefore cancel. Only the two ends of the strand
can contribute to the boundary sum.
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

variable {k : ℕ} [NeZero k] {S : V → Prop} {d : Fin k → G.Dart} {i j : Fin k}

namespace PortRing

def tag (u v : Ink) : Ink :=
  if u.2 = v.2 then 0 else if u.2 = 0 then (u.1,v.1) else (v.1,u.1)

theorem tag_comm (u v : Ink) : tag u v = tag v u :=
  (show ∀ x y, tag x y = tag y x by decide +kernel) u v

def field (D : Data G) (S : V → Prop) (p : Face D → Ink) : Sym2 V → Ink :=
  Sym2.lift ⟨fun x y => if S x ∧ S y then 0 else tag (Cap.side D p x y) (Cap.side D p y x),
    fun x y => by dsimp only; rw [tag_comm]; simp only [and_comm]⟩

theorem read_field (x y : V) :
    field D S p s(x,y) =
      if S x ∧ S y then 0 else tag (Cap.side D p x y) (Cap.side D p y x) := rfl

variable (b : PortRing D S d)

include b in
theorem field_port (g : Geometry G) (p : Face D → Ink) (i : Fin k) :
    amount G (field D S p) (d i).fst =
      tag (p (left D (d i))) (p (left D (d (i+1)))) := by
  obtain ⟨x,y,u,v,hx,hy,c⟩ := arms g (d i).adj
  rw [amount_at g (d i).adj u v hx hy c]
  have z {j} (h : G.Adj (d i).fst j) (e : (d i).snd ≠ j) :
      field D S p s((d i).fst,j) = 0 := by
    rw [read_field,ite_eq_left ⟨b.root i,b.unique j e.symm h⟩]
  rw [z u hx,z v hy,add_zero,add_zero,← b.order,read_field,
    ite_eq_right (fun h => b.tip i h.2),Cap.side_val D p (d i).adj,Cap.side_val D p (d i).adj.symm]
  rfl

include sphere in
theorem field_off (g : Geometry G) {x : V} (out : ¬ S x)
    (label : Face D → F2)
    (agree : ∀ ⦃u v⦄, (Outside D S).Adj u v → label u = label v → p u = p v)
    {a b c : V} (e : G.Adj x a) (f : G.Adj x b) (h : G.Adj x c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    field D S p s(x,a) + (field D S p s(x,b) + field D S p s(x,c)) = 0 := by
  let R := around D
  let w := Cap.side D p
  let t := Cap.side D (fun u => (label u,0))
  have r := around_rho D sphere g
  have glue (m : Face D → Ink) (y : V) (a : G.Adj x y) :
      Cap.side D m x (R x y) = Cap.side D m y x := by
    rw [show R x y = around D x y from rfl,Cap.side_val D m (around_edge D a),
      Cap.side_val D m a.symm,← around_dart D a]
    exact congrArg m (dartOrbitFace_phi_eq D.toRotationSystem ⟨(y,x),a.symm⟩)
  have link (y : V) (a : G.Adj x y) :
      (t x y).1 = (t x (R x y)).1 → w x y = w x (R x y) := by
    unfold t w
    rw [glue _ _ a,glue p _ a,Cap.side_val D p a,Cap.side_val D p a.symm,
      Cap.side_val D _ a,Cap.side_val D _ a.symm]
    exact agree (outside_link sphere (e := ⟨(x,y),a⟩) (fun u => out u.1))
  have one (u v z : V) (xu : G.Adj x u) (xv : G.Adj x v) (xz : G.Adj x z)
      (uv : u ≠ v) (uz : u ≠ z) (vz : v ≠ z) (eq : R x u = v) :
      field D S p s(x,u) + (field D S p s(x,v) + field D S p s(x,z)) = 0 := by
    obtain ⟨l,m⟩ := r.cycle xu xv xz uv uz vz eq
    change R x v = z at l
    change R x z = u at m
    have hu := link _ xu
    have hv := link _ xv
    have hz := link _ xz
    rw [eq] at hu
    rw [l] at hv
    rw [m] at hz
    have cases := (show ∀ a b c : F2, a = b ∨ b = c ∨ c = a by decide +kernel)
      (t x u).1 (t x v).1 (t x z).1
    simp only [read_field,out,false_and,ite_false,← glue p _ xu,← glue p _ xv,
      ← glue p _ xz,eq,l,m]
    exact (show ∀ a b c : Ink, a = b ∨ b = c ∨ c = a →
      tag a b + (tag b c + tag c a) = 0 by decide +kernel) _ _ _ (cases.imp hu (Or.imp hv hz))
  rcases eq_or_ne (R x a) b with t|t
  · exact one _ _ _ e f h ab ac bc t
  have t' := ((list_three g e f h ab ac bc _ (r.near e)).resolve_left (r.away e)).resolve_left t
  rw [add_comm (field _ _ _ s(x,b))]
  exact one _ _ _ e h f ac ab bc.symm t'

end PortRing

end
end FourColor.Augment.Local.Port.Dual
