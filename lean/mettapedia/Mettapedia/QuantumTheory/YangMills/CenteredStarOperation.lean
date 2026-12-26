import Mettapedia.QuantumTheory.YangMills.CenteredStarPerturbation
import Mettapedia.QuantumTheory.YangMills.SU2PlaquetteMoment

/-!
# Changing the eight outward links at a vertex

A prescribed left multiplier in each outward direction gives a
Haar-preserving operation, also with every nonincident link pinned.
Express the change in action as a sum over the signed corners at the
vertex. Each of the 24 stored plaquettes occurs exactly once.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.StarPaths

open CenteredConnectors CenteredWords Exterior
open WilsonPathDispersion (Letter back)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential)
open SU2WilsonAveragedCenter (minusOne)
open StrongCouplingCrossing (Plane)
open SU2RectangularTrace (Square energy)
open WilsonBianchi (potential_inverse potential_conjugate)

variable {n : Axis → ℕ}

def pair (a : Pattern) (l : Letter) := if l.2 then minusOne * a l.1 else a l.1

def frame (h : SU2) (q : Letter → SU2) : Letter → SU2 := fun l => h * q l * h⁻¹

def insertStar (q : Letter → SU2) (U : Field (Box n) SU2) : Field (Box n) SU2 :=
  fun l => (if l.1 = 0 then q (l.2,false) else 1) * U l *
    (if l.1 + unit n l.2 = 0 then q (l.2,true) else 1)⁻¹

theorem undo (q : Letter → SU2) (U : Field (Box n) SU2) :
    insertStar q⁻¹ (insertStar q U) = U := by
  funext l
  unfold insertStar
  split_ifs <;> (try simp only [Pi.inv_apply]) <;> group

theorem insert_agree (q : Letter → SU2) (U : Field (Box n) SU2) :
    Agree {0} (insertStar q U) U := by
  intro l hl
  have ha : l.1 ≠ 0 := (not_or.mp hl).1
  have hb : l.1 + unit n l.2 ≠ 0 := (not_or.mp hl).2
  simp [insertStar,ha,hb]

theorem frame_gauge (q : Letter → SU2) (U : Field (Box n) SU2) (g : Box n → SU2) :
    insertStar (frame (g 0) q) (gauge (unit n) g U) =
      gauge (unit n) g (insertStar q U) := by
  funext l
  simp only [insertStar,CenteredWords.gauge,frame]
  split_ifs <;> rename_i h k <;> (try rw [k]) <;> (try rw [h]) <;> group

variable [∀ i, NeZero (n i)]

attribute [local instance] instIsInvInvariantSubtypeMatrixFinOfNatNatComplexMemSubmonoidSU2Volume

theorem insert_preserving (q : Letter → SU2) :
    MeasurePreserving (insertStar (n := n) q) volume volume :=
  measurePreserving_pi (fun _ => (volume : Measure SU2)) (fun _ => volume)
    (fun _ => (measurePreserving_mul_right volume _).comp (measurePreserving_mul_left volume _))

open WilsonPinnedIntegral (pin)

theorem insert_pin (q : Letter → SU2) (v U : Config n) :
    insertStar q (pin (kept {0}) v U) = pin (kept {0}) v (insertStar q U) := by
  funext l
  by_cases hl : l ∈ kept ({0} : Set (Box n))
  · have hh : ¬ touches {0} l := (mem_filter.mp hl).2
    rw [insert_agree _ _ _ hh]
    simp [pin,hl]
  · simp [insertStar,pin,hl]

omit [∀ i, NeZero (n i)] in
theorem insert_read (hn : ∀ i, 2 ≤ n i) (q : Letter → SU2) (U : Config n) (l : Letter) :
    CenteredWords.read (unit n) (insertStar q U) 0 l =
      q l * CenteredWords.read (unit n) U 0 l := by
  rcases l with ⟨i,_|_⟩ <;> simp [CenteredWords.read,insertStar,unit_ne hn]

omit [∀ i, NeZero (n i)] in
theorem insert_face (hn : ∀ i, 2 ≤ n i) (q : Letter → SU2) (U : Config n)
    (l m : Letter) (hlm : l.1 ≠ m.1) :
    face (unit n) (insertStar q U) 0 l m =
      q l * face (unit n) U 0 l m * (q m)⁻¹ := by
  have ha (a : Letter) : delta (unit n) a ≠ 0 := by
    rcases a with ⟨i,_|_⟩ <;> simp [delta,unit_ne hn]
  have hb : delta (unit n) l + delta (unit n) m ≠ 0 := by
    have : Fact (1 < n l.1) := ⟨hn _⟩
    intro he
    have := congrFun he l.1
    unfold delta at this
    split_ifs at this <;> simp [unit,hlm] at this
  unfold face
  rw [insert_read hn,insert_read hn,zero_add,zero_add,
    (insert_agree q U).read_eq _ _ (ha l) hb,
    (insert_agree q U).read_eq _ _ (ha m) (by rwa [add_comm])]
  group


abbrev Corner := Plane 4 × Bool × Bool

def fstDir (c : Corner) : Letter := (c.1.1.1,c.2.1)

def sndDir (c : Corner) : Letter := (c.1.1.2,c.2.2)

theorem dirs_ne (c : Corner) : (fstDir c).1 ≠ (sndDir c).1 := ne_of_lt c.1.2

def origin (n : Axis → ℕ) (c : Corner) : Square n :=
  ((if c.2.1 then -unit n c.1.1.1 else 0) +
   (if c.2.2 then -unit n c.1.1.2 else 0),c.1)

omit [∀ i, NeZero (n i)] in
theorem origin_inj (hn : ∀ i, 2 ≤ n i) : Function.Injective (origin n) := by
  rintro ⟨p,a,b⟩ ⟨p',a',b'⟩ he
  obtain rfl : p = p' := congrArg Prod.snd he
  have hh := congrArg Prod.fst he
  have ha : a = a' := by
    have : Fact (1 < n p.1.1) := ⟨hn _⟩
    have hx := congrFun hh p.1.1
    cases a <;> cases a' <;> cases b <;> cases b' <;>
      simp [origin,unit,p.2.ne] at hx ⊢
  subst a'
  have hb : b = b' := by
    have ht := add_left_cancel hh
    cases b <;> cases b' <;> simp [unit_ne hn] at ht ⊢
  rw [hb]

def incident (n : Axis → ℕ) : Finset (Square n) := univ.image (origin n)

theorem corner_count : Fintype.card Corner = 24 := by decide

omit [∀ i, NeZero (n i)] in
theorem incident_card (hn : ∀ i, 2 ≤ n i) : #(incident n) = 24 := by
  rw [incident,card_image_of_injective _ (origin_inj hn),card_univ,corner_count]

omit [∀ i, NeZero (n i)] in
theorem corner_cost (U : Config n) (c : Corner) :
    energy U (origin n c) = potential (face (unit n) U 0 (fstDir c) (sndDir c)) := by
  have he (x : Box n) (i : Axis) (b : Bool) (m : Letter) :
      potential (face (unit n) U (x + if b then -unit n i else 0) (i,false) m) =
        potential (face (unit n) U x (i,b) m) := by
    cases b
    · simp
    · exact face_back (unit n) U x (i,true) m
  unfold energy origin fstDir sndDir
  simp only
  rw [add_comm,he,face_swap (a := (_,false)),potential_inverse]
  rw [← zero_add (if c.2.2 then -unit n c.1.1.2 else 0)]
  rw [he,face_swap,potential_inverse]


omit [∀ i, NeZero (n i)] in
theorem cost_outside {U V : Config n} (h : Agree {0} U V)
    {p : Square n} (hp : p ∉ incident n) : energy U p = energy V p := by
  obtain ⟨x,p⟩ := p
  have hh (a b : Bool) : origin n (p,a,b) ≠ (x,p) :=
    fun he => hp (mem_image.mpr ⟨_,mem_univ _,he⟩)
  have h₀ : x ≠ 0 := by simpa [origin,eq_comm] using hh false false
  have hi : x + unit n p.1.1 ≠ 0 := by
    simpa [origin,eq_neg_iff_add_eq_zero,eq_comm] using hh true false
  have hj : x + unit n p.1.2 ≠ 0 := by
    simpa [origin,eq_neg_iff_add_eq_zero,eq_comm] using hh false true
  have hij : x + unit n p.1.1 + unit n p.1.2 ≠ 0 := by
    intro he
    apply hh true true
    simp [origin]
    rw [← add_neg_cancel_right x (unit n p.1.1),eq_neg_of_add_eq_zero_left he]
    abel
  have hji : x + unit n p.1.2 + unit n p.1.1 ≠ 0 := by rwa [add_right_comm]
  simp only [energy,face,delta,Bool.false_eq_true,ite_false]
  rw [h.read_eq _ (p.1.1,false) h₀ hi,h.read_eq _ (p.1.2,false) hi hij,
    h.read_eq _ (p.1.1,false) hj hji,h.read_eq _ (p.1.2,false) h₀ hj]

omit [∀ i, NeZero (n i)] in
theorem sum_corners (hn : ∀ i, 2 ≤ n i) (U : Config n) :
    ∑ p ∈ incident n, energy U p =
      ∑ c : Corner, potential (face (unit n) U 0 (fstDir c) (sndDir c)) := by
  rw [incident,sum_image (origin_inj hn).injOn]
  simp only [corner_cost]

def around (U : Config n) (c : Corner) : SU2 :=
  face (unit n) U 0 (fstDir c) (sndDir c)

theorem action_diff (hn : ∀ i, 2 ≤ n i) (q : Letter → SU2) (U : Config n) :
    action (unit n) (insertStar q U) - action (unit n) U =
      ∑ c : Corner, (potential (q (fstDir c) * around U c * (q (sndDir c))⁻¹) -
        potential (around U c)) := by
  have he (V : Config n) : action (unit n) V = ∑ p, energy V p := by
    rw [Fintype.sum_prod_type,sum_comm]; rfl
  rw [he,he,← sum_sub_distrib,← sum_subset (subset_univ (incident n)) (fun p _ hp =>
    sub_eq_zero.mpr (cost_outside (insert_agree q U) hp)),sum_sub_distrib,sum_corners hn,
    sum_corners hn,← sum_sub_distrib]
  exact sum_congr rfl fun c _ => by rw [insert_face hn q U _ _ (dirs_ne c)]; rfl

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.StarPaths
