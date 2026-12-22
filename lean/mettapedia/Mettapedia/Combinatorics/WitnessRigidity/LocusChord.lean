import Mettapedia.Combinatorics.WitnessRigidity.LocusLevel
import Mettapedia.Combinatorics.WitnessRigidity.LocusVolume

/-!
# The sign cube in a ternary quadratic projection

The third point of every nontrivial chord is forbidden, even after
adding any diagonal linear function of the signs to the second input.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Locus
open scoped Classical
open Finset Module
variable {I W Y : Type*} [AddCommGroup W] [Module F W] [AddCommGroup Y] [Module F Y]

abbrev Point (I W : Type*) := Vec I × Vec I × W
abbrev Form (I W Y : Type*) [AddCommGroup W] [Module F W] [AddCommGroup Y] [Module F Y] :=
  Quad (Point I W) Y

def Valid (t x : Vec I) := ∀ i, t i = 0 → x i = 0

def Exact (o : Y) (L : Point I W →ₗ[F] Y) (Q : Form I W Y) :=
  ∀ t x : Vec I, Valid t x ↔ ∃ w, value o L Q (t,x,w) = 0

def query (b : Vec I) (x : Cube I) : Vec I := fun i => 1 + b i * sign x i

def lift (b : Vec I) (w : Cube I → W) (x : Cube I) : Point I W := (sign x,query b x,w x)

variable {o : Y} {L : Point I W →ₗ[F] Y} {Q : Form I W Y}

theorem Exact.choose (h : Exact o L Q) (b : Vec I) :
    ∃ w : Cube I → W, ∀ x, value o L Q (lift b w x) = 0 := by
  have p (x : Cube I) : ∃ w, value o L Q (sign x,query b x,w) = 0 := by
    refine (h _ _).mp (fun i z => False.elim ?_)
    cases e : x i <;> simp [sign,e] at z
  exact Classical.skolem.mp p

theorem third (b : Vec I) (x y : Cube I)
    (h : Valid (sign x - (sign y - sign x)) (query b x - (query b y - query b x))) :
    y = x := by
  funext i
  have t := h i
  have q : ∀ (a : F) (s t : Bool),
      let f : Bool → F := fun u => if u then 1 else -1
      (f s - (f t - f s) = 0 →
        (1+a*f s) - ((1+a*f t) - (1+a*f s)) = 0) → t = s := by decide
  exact q (b i) (x i) (y i) t

theorem Exact.chord (h : Exact o L Q) {b : Vec I} {w : Cube I → W}
    (ok : ∀ x, value o L Q (lift b w x) = 0) (x y : Cube I)
    (e : Q (lift b w y - lift b w x) (lift b w y - lift b w x) = 0) : y = x := by
  have v := (opposite ((ok y).trans (ok x).symm) e).trans (ok x)
  exact third b x y ((h _ _).mpr ⟨w x - (w y - w x),v⟩)

def direction (b d : Vec I) (w : W) : Point I W :=
  (d,fun i => b i * d i,w)

omit [Module F W] in
theorem chord_direction (b : Vec I) (w : Cube I → W) (x y : Cube I) :
    lift b w y - lift b w x = direction b (sign y - sign x) (w y - w x) := by
  simp only [lift,direction,Prod.mk_sub_mk]
  have r : query b y - query b x = fun i => b i * (sign y - sign x) i := by
    funext i
    simp [query,mul_sub]
  rw [r]

end Mettapedia.Combinatorics.WitnessRigidity.Locus
