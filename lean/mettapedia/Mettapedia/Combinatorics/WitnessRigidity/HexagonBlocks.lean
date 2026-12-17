import Mettapedia.Combinatorics.WitnessRigidity.HexagonTest
import Mettapedia.Combinatorics.WitnessRigidity.HexagonPair

/-!
# One shared trit for any number of six-site blocks
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Hexagon

open Lift

open Routing
variable {I G : Type*} (e : I ≃ G × Cell)

abbrev Pack (G : Type*) := F × (G → Vec Disk)

def part (m : Vec I) (g : G) : Word := fun i => m (e.symm (g,i))

def write (m : Vec I) (g : G) : Vec Disk := project (part e m g)

@[simp] theorem write_zero : write e 0 = 0 := by
  funext g; exact project_zero

theorem write_add (m n : Vec I) : write e (m+n) = write e m + write e n := by
  funext g; exact project_add (part e m g) (part e n g)

def check (m : Vec I) (z : Pack G) : F × (G → Vec Tests) :=
  (z.1^2-z.1,fun g => test (part e m g) (z.2 g) z.1)

theorem check_eq (m : Vec I) (z : Pack G) :
    check e m z = 0 ↔ Bit z.1 ∧ write e m = z.2 ∧ ∀ g, Accepts z.1 (part e m g) := by
  constructor
  · intro p
    have q (g : G) := (test_eq (part e m g) (z.2 g) z.1).mp (congrFun (congrArg Prod.snd p) g)
    exact ⟨(bit_test _).mp (congrArg Prod.fst p),funext fun g => (q g).1,fun g => (q g).2⟩
  rintro ⟨b,w,v⟩
  exact Prod.ext ((bit_test _).mpr b) (funext fun g =>
    (test_eq ..).mpr ⟨congrFun w g,v g⟩)

theorem check_zero : check e 0 0 = 0 :=
  (check_eq ..).mpr ⟨.inl rfl,write_zero e,fun _ => blank_accepts (.inl rfl)⟩

theorem check_sound {m : Vec I} {z : Pack G} (sol : check e m z = 0) (i : I) : Bit (m i) := by
  obtain ⟨b,_,h⟩ := (check_eq ..).mp sol
  have t := ((shape _ _ b).mp (h (e i).1)).1 (e i).2
  simpa [part] using t

theorem check_quad {X : Type*} [AddCommGroup X] {m : X → Vec I} {z : X → Pack G}
    (mq : Quadratic m) (za : ∀ x y, z (x+y) = z x + z y) :
    Quadratic (fun x => check e (m x) (z x)) := by
  have zz : z 0 = 0 := by simpa using (za 0 0).symm
  intro u v w
  apply Prod.ext
  · simp [polar,check,za,zz]; ring
  funext g
  have p : Quadratic (fun x => part e (m x) g) :=
    components.mpr fun i => components.mp mq _
  exact eqs (w := fun x => (z x).2 g) (h := fun x => (z x).1)
    p (fun x y => by rw [za]; rfl) (fun x y => by rw [za]; rfl) u v w

end Hexagon
end Mettapedia.Combinatorics.WitnessRigidity
