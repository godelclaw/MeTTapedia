import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphFlip

/-!
# Independent copies of a marked graph behave like additional planes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead PortLine TripleCNF SkipLaw
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I A : Type*} {n : ℕ} {s : Slots I I n} {G : I → I → Prop}
variable {x : Bits I} {d y : I → Bits A}

variable {J K : Type*} {t : Slots (J × I) (J × I) n}

def copies (J : Type*) (G : I → I → Prop) (p q : J × I) := p.1 = q.1 ∧ G p.2 q.2

def repeatBits (J : Type*) (x : Bits I) : Bits (J × I) := fun p => x p.2

def split (J I A : Type*) : (J × I → Bits A) ≃ ((J × A) → Bits I) :=
  ⟨fun y p i => y (p.1,i) p.2,fun z p a => z (p.1,a) p.2,fun _ => rfl,fun _ => rfl⟩

theorem Proper.repeat {Y : Type*} {R : Y → Y → Prop} {g : Y → K} (hg : Proper R g)
    (A : Type*) : Proper (Power A R) (fun u a => g (u a)) :=
  fun _ _ h hu => funext (fun a => hg _ _ (h a) (congrFun hu a))

theorem Proper.transfer {U Y : Type*} {R : Y → Y → Prop} {f : Y → K} (h : Proper R f)
    (e : U ≃ Y) : Proper (fun u v => R (e u) (e v)) (f ∘ e) :=
  fun _ _ h' he => e.injective (h _ _ h' he)

theorem Proper.back {U Y : Type*} {R : Y → Y → Prop} {f : U → K} {e : U ≃ Y}
    (h : Proper (fun u v => R (e u) (e v)) f) : Proper R (f ∘ e.symm) := by
  intro u v hr he
  exact e.symm.injective (h _ _ (by simpa using hr) he)

variable [Fintype I] [Fintype J]

theorem copy_nb (G : I → I → Prop) (j : J) (i : I) :
    nb (copies J G) (j,i) = (nb G i).image (Prod.mk j) := by
  ext p
  rcases p with ⟨k,v⟩
  simp [copies,and_comm]

theorem copy_card (G : I → I → Prop) (j : J) (i : I) :
    (nb (copies J G) (j,i)).card = (nb G i).card := by
  rw [copy_nb,card_image_of_injective]
  exact fun _ _ h => congrArg Prod.snd h

theorem copy_bit (G : I → I → Prop) (j : J) (i : I) (y : Bits (J × I)) :
    neighborBit (copies J G) (j,i) y = neighborBit G i (fun v => y (j,v)) := by
  unfold neighborBit
  rw [copy_nb,filter_image,card_image_of_injective]
  exact fun _ _ h => congrArg Prod.snd h

theorem copies_eq (h : Listing t (copies J G)) :
    At t (repeatBits J x) (A := A) = fun u v =>
      Power (J × A) (Touch (neighborBit G) x) (split J I A u) (split J I A v) := by
  funext u v
  apply propext
  rw [planes_iff h]
  constructor
  · intro hu ⟨j,a⟩ i hi
    have hh := hu a (j,i) hi
    rw [copy_bit,copy_bit] at hh
    exact hh
  intro hu a ⟨j,i⟩ hi
  rw [copy_bit,copy_bit]
  exact hu (j,a) i hi

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
