import Mettapedia.Combinatorics.WitnessRigidity.LayerTransportUnique

/-!
# The least common denominator is exponential in the number of states
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw
open scoped Classical


variable {X Z : Type*} {m n : ℕ} {p q : World n → ℝ}

def Counts (m : ℕ) (u : X → ℝ) := ∀ x, ∃ a : ℕ, (m:ℝ) * u x = a

theorem Counts.mul {u : X → ℝ} (h : Counts m u) (k : ℕ) : Counts (m*k) u := by
  intro x
  obtain ⟨a,ha⟩ := h x
  exact ⟨a*k,by rw [Nat.cast_mul,Nat.cast_mul,← ha]; ring⟩

theorem exact_counts (n : ℕ) (b : Bool) : Counts (denom n) (pop n b) := by
  have hn : (0:ℝ) < denom n := by exact_mod_cast denom_pos n
  rintro ⟨l,c,x⟩
  by_cases h : c = b
  · exact ⟨2^l.val,by simp [pop,ramp,h]; field_simp⟩
  exact ⟨0,by simp [pop,ramp,h]⟩

theorem precision (b : Bool) : Counts m (pop n b) ↔ denom n ∣ m := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := h (0,b,0)
    simp [pop,ramp] at hk
    have hn : (0:ℝ) < denom n := by exact_mod_cast denom_pos n
    have he := (mul_inv_eq_iff_eq_mul₀ hn.ne').mp hk
    exact ⟨k,by rw [mul_comm]; exact_mod_cast he⟩
  rintro ⟨k,rfl⟩
  exact (exact_counts n b).mul k

theorem necessary (hp : Law p) (hq : Law q)
    (he : saving (tariff n) p q = 2) (hc : Counts m p) : denom n ∣ m := by
  obtain ⟨b,rfl,_⟩ := (only hp hq).mp he
  exact (precision b).mp hc

theorem realizable (n m : ℕ) :
    (∃ p q, Law p ∧ Law q ∧ Counts m p ∧ Counts m q ∧ saving (tariff n) p q = 2) ↔
      denom n ∣ m := by
  constructor
  · rintro ⟨p,q,hp,hq,hc,_,he⟩
    exact necessary hp hq he hc
  intro h
  exact ⟨_,_,pop_law n false,pop_law n true,(precision _).mpr h,(precision _).mpr h,
    pop_full n false⟩

theorem world_size (n : ℕ) : Fintype.card (World n) = 6 * (n+1) := by
  simp [World,Level,Fintype.card_prod]
  ring

theorem no_uniform (hn : 0 < n) {s : Finset (World n)} (hs : s.Nonempty)
    {q : World n → ℝ} (hq : Law q) : saving (tariff n) (uniform s) q ≠ 2 := by
  intro h
  obtain ⟨b,he,_⟩ := (only (uniform_law hs) hq).mp h
  let x : World n := (0,b,0)
  let y : World n := (⟨1,by omega⟩,b,0)
  have heq : pop n b x = pop n b y := by
    have hv (z : World n) (hz : z.2.1 = b) : z ∈ s := uniform_pos.mp
      (by rw [he]; exact pop_pos.mpr hz)
    rw [← he]
    simp [uniform,mark,hv x rfl,hv y rfl]
  simp [pop,ramp,x,y] at heq
  have hu : (0:ℝ) < denom n := by exact_mod_cast denom_pos n
  linarith [inv_pos.mpr hu]

end Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
