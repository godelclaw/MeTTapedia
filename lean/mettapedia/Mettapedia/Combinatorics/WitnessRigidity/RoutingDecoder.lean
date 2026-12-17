import Mettapedia.Combinatorics.WitnessRigidity.RoutingRates
import Mettapedia.Combinatorics.WitnessRigidity.BallRigidity

/-!
# Quadratic decoding of Hamming balls over any field

Sparse matching supplies actual binary codes. At most one summand
can be nonzero in each reconstruction, so the same code and formula
work in every characteristic. The sparse data itself always admits
degree-n interpolation, but shortening the code requires writer
degree strictly greater than n/2 under quadratic reconstruction.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Routing

open Lift Observation

variable {G B D L K : Type*} [Field K] [Fintype D] [DecidableEq D]
  {f : G → D → L} {n : ℕ}

def transferBit (K : Type*) [Field K] (a : F) : K := if a = 1 then 1 else 0

omit [DecidableEq D] in
theorem Admissible.transfer (K : Type*) [Field K] {z : Vec (Aux G B D L)}
    (a : Admissible z) (f : G → D → L) (i : G × B) :
    transferBit K (decode f z i) =
      ∑ d, transferBit K (selectBit z i.1 d) * transferBit K (payload z (f i.1 d) i.2) := by
  by_cases used : ∃ d, selectBit z i.1 d = 1
  · obtain ⟨d,hd⟩ := used
    have off (e) (ne : e ≠ d) : selectBit z i.1 e = 0 := by
      simpa [hd] using a.unique i.1 e d ne
    rw [decode,sum_eq_single d,sum_eq_single d,hd,one_mul]
    · simp [transferBit]
    · intro e _ ne; simp [off e ne,transferBit]
    · simp
    · intro e _ ne; simp [off e ne]
    simp
  have zero (d) := (a.choices i.1 d).resolve_right (fun v => used ⟨_,v⟩)
  simp [decode,zero,transferBit]

variable [Fintype G] [Fintype B] [Fintype L] [DecidableEq G] [DecidableEq B] [DecidableEq L]

def asBits (z : Vec (Aux G B D L)) := univ.filter fun k => z k = 1

theorem lift_bit (K : Type*) [Field K] (z : Vec (Aux G B D L)) (k : Aux G B D L) :
    bit K k (asBits z) = transferBit K (z k) := by simp [asBits,bit,transferBit]

def Reads (K : Type*) [Field K] (f : G → D → L)
    (c : Ball (G × B) n → Finset (Aux G B D L)) :=
  ∀ i : G × B, ∀ s : Ball (G × B) n, bit K i s.val =
    ∑ d, bit K (.inl (i.1,d)) (c s) * bit K (.inr (f i.1 d,i.2)) (c s)

theorem Routes.reads (r : Routes f n) :
    ∃ c : Ball (G × B) n → Finset (Aux G B D L), ∀ (K : Type) [Field K], Reads K f c := by
  let v (s : Ball (G × B) n) (i : G × B) := bit F i s.val
  have written (s) : Stores f (v s) := by
    refine r.sparse _ (fun i => ?_) ?_
    · unfold v bit
      split <;> simp [Bit]
    have eq : (univ.filter fun i => v s i ≠ 0) = s.val := by ext i; simp [v,bit]
    rw [weight,eq]
    exact s.property
  choose z hz using written
  let c (s) := asBits (z s)
  refine ⟨c,fun K _ i s => ?_⟩
  have eq := (hz s).1.transfer K f i
  rw [(hz s).2] at eq
  simp only [c,lift_bit]
  rw [← show transferBit K (v s i) = bit K i s.val by simp [v,transferBit,bit]]
  exact eq

omit [DecidableEq D] in
theorem pair_formula {X C : Type*} [DecidableEq C] (c : X → Finset C)
    (u v : D → C) (K : Type*) [Field K] :
    (fun s => ∑ d, bit K (u d) (c s) * bit K (v d) (c s)) ∈ power (bits K c) 2 := by
  rw [show (2:ℕ) = 1+1 by rfl]
  apply Observation.sum univ (fun d s => bit K (u d) (c s) * bit K (v d) (c s))
  intro d _
  exact multiply (read_bit K c (u d)) (read_bit K c (v d))

omit [Fintype G] [Fintype B] [Fintype L] in
theorem Reads.decode {c : Ball (G × B) n → Finset (Aux G B D L)}
    (p : Reads K f c) : Decodes (bits K Subtype.val) c 2 := by
  have inj : Function.Injective c := by
    intro x y he
    apply Subtype.ext
    ext i
    have t : bit K i x.val = bit K i y.val := by rw [p i x,p i y,he]
    simpa [bit] using (congrArg (· = (1:K)) t).to_iff
  refine ⟨inj,?_⟩
  rintro _ ⟨i,rfl⟩
  change (fun x : Ball (G × B) n => bit K i x.val) ∈ power (bits K c) 2
  rw [funext (p i)]
  exact pair_formula c (fun d => .inl (i.1,d)) (fun d => .inr (f i.1 d,i.2)) K

theorem ball_width {q a : ℕ} (hq : 0 < q) (hn : 0 < n) (fit : 18*q ≤ 2^a)
    (K : Type) [Field K] :
    let V := bits K (Subtype.val : Ball (Sites a q n) n → Finset (Sites a q n))
    width V 1 = ↑(2*(a+2)*q^2*n : ℕ) ∧ CanDecode V 2 (4*(a+2)*q*n) := by
  obtain ⟨_,r⟩ := tables hq hn fit
  obtain ⟨_,p⟩ := r.reads (B := Fields a q)
  rw [← (sizes a q n).1,← (sizes a q n).2]
  exact ⟨ball_affine K _ hn,(p K).decode.can⟩

end Mettapedia.Combinatorics.WitnessRigidity.Routing
